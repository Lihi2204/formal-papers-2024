

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kiessling, Sven Leyffer, Charlie
   Vanaret, "A Unified Funnel Restoration SQP Algorithm", arXiv:2409.09208,
   https://arxiv.org/abs/2409.09208. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_2409_09208.FunnelMechanism
public import Papers.arxiv_2409_09208.ProblemFormulation

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment

/-!
# SQP, Trust-Region, and Feasibility Restoration Subproblems (`(QP)`, `(TR-QP)`, `(FQP)`)

Formalization of the subproblems, step-size/phase-switch mechanics, and `Uno` termination
criteria from Sections 3, 4, and 6 of Kiessling, Leyffer, and Vanaret (`arXiv:2409.09208`):

1. **Constraint Jacobian and `(QP(x))`** (`03:37-58`, `02:15-17`): `ncoJacobian`,
   `IsQPSubproblemFeasible`, `qpSubproblemFeasibleSet`, `IsQPSubproblemOpt`, `IsQPSubproblemKKT`,
   `PosDef` uniqueness, `PosSemidef` sufficiency, KKT existence, and `IsNCOKKT` at `d = 0`.
2. **Trust-Region Subproblem `(TR-QP)`** (`03:66-81`, `04:93`): `IsTRQPFeasible`,
   `trqpFeasibleSet`, `IsTRQPPrimalOpt`, `IsTRQPKKT`, compactness, unconditional attainment,
   symmetric KKT existence, multiplier reset for `‖d‖_∞ < Δ`, and `IsNCOKKT` at `d = 0`.
3. **Line-Search Backtracking Geometry** (`03:82-88`, `04:114-160`): `lsStepSize`, monotonicity,
   limit `0`, orthant preservation, and linearized residual `(1 - α) * c`.
4. **Feasibility Restoration and `(FQP)`** (`03:90-132`, `06:53-72`): `IsFeasibilityProblemSol`,
   `fqpObj`, `IsFQPLsFeasible`, `IsFQPTrFeasible`, `IsFQPLsOpt`, `IsFQPTrOpt`, `IsFQPLsKKT`,
   `IsFQPTrKKT`, elastic parts, Frank–Wolfe attainment, KKT existence, and `[J(x), -I_m, I_m]`.
5. **Algorithms 3–5 and `Uno` Termination** (`03:14-32`, `04:71-184`, `06:18,42-76`):
   `directionPhaseAfterSwitch`, orthant & funnel invariants, `unoDefaultTol`, `unoMaxIter`,
   `unoUnboundedTol`, `unoSmallStepTol`, `unoTermKKT`, `unoTermInfeasibleStationary`,
   `unoTermMaxIter`, `unoTermUnbounded`, `unoTermSmallStep`.
6. **Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses**: `(QP)` uniqueness, indefinite `(TR-QP)` vs
   unbounded `(QP)`, infeasible `(QP)` vs feasible `(FQP)`, and `Uno` termination witnesses.

## Main declarations

- `Optimization.ncoJacobian`, `Optimization.IsQPSubproblemFeasible`,
  `Optimization.qpSubproblemFeasibleSet`, `Optimization.IsQPSubproblemOpt`,
  `Optimization.IsQPSubproblemKKT`, `Optimization.existsUnique_isQPSubproblemOpt_of_posDef`,
  `Optimization.isQPSubproblemOpt_of_kkt`, `Optimization.exists_isQPSubproblemKKT_of_opt`,
  `Optimization.isNCOKKT_iff_qpSubproblemKKT_zero`.
- `Optimization.IsTRQPFeasible`, `Optimization.trqpFeasibleSet`, `Optimization.IsTRQPPrimalOpt`,
  `Optimization.IsTRQPKKT`, `Optimization.isCompact_trqpFeasibleSet`,
  `Optimization.exists_isTRQPPrimalOpt`, `Optimization.exists_isTRQPKKT_of_opt`,
  `Optimization.isQPSubproblemKKT_of_trqpKKT_of_lt`, `Optimization.isNCOKKT_of_zero_solves_trqp`.
- `Optimization.lsStepSize`, `Optimization.add_smul_mem_nonnegOrthant`,
  `Optimization.linearized_con_add_smul_of_qpSubproblemFeasible`,
  `Optimization.not_isTRQPFeasible_smul_of_c_ne_zero`.
- `Optimization.IsFeasibilityProblemSol`, `Optimization.fqpObj`, `Optimization.IsFQPLsFeasible`,
  `Optimization.IsFQPTrFeasible`, `Optimization.IsFQPLsOpt`, `Optimization.IsFQPTrOpt`,
  `Optimization.IsFQPLsKKT`, `Optimization.IsFQPTrKKT`, `Optimization.fqpElasticPosPart`,
  `Optimization.fqpElasticNegPart`, `Optimization.fqpEqJacobian`, `Optimization.exists_isFQPLsOpt`,
  `Optimization.exists_isFQPTrOpt`, `Optimization.exists_isFQPLsKKT_of_opt`,
  `Optimization.exists_isFQPTrKKT_of_opt`, `Optimization.linearIndependent_fqpEqJacobian`,
  `Optimization.range_mulVecLin_fqpEqJacobian`.
- `Optimization.directionPhaseAfterSwitch`, `Optimization.unoDefaultTol`, `Optimization.unoMaxIter`,
  `Optimization.unoUnboundedTol`, `Optimization.unoSmallStepTol`, `Optimization.unoTermKKT`,
  `Optimization.unoTermInfeasibleStationary`, `Optimization.unoTermMaxIter`,
  `Optimization.unoTermUnbounded`, `Optimization.unoTermSmallStep`.
- `Optimization.exists_qpSubproblem_posDef_unique_fin2`,
  `Optimization.exists_trqp_opt_of_unbounded_qp_fin2`,
  `Optimization.exists_infeasible_qp_fqp_opt_fin2`,
  `Optimization.exists_uno_kkt_and_infeasible_stationary_fin2`.

## Source correspondence

- `02-preliminary.tex`: `15–17` (`\label{eq:statKKT}`).
- `03-unified-abstraction.tex`: `37–58`, `66–88`, `90–132`.
- `04-funnel-sqp-algorithm.tex`: `71–184` (Algorithms 3, 4, 5).
- `06-results.tex`: `18`, `42–76` (`Uno` defaults & criteria).

## Formalization notes

1. At `03-unified-abstraction.tex:131`, `[J(x), -I_m, I_m]` unconditionally has full row rank `m`,
   whereas full `NonlinearProgram.HasLICQ` including inequality bounds
   `(x + d ≥ 0, u ≥ 0, v ≥ 0)` does not hold unconditionally (e.g. when `u_j = v_j = 0`). Thus we
   prove full row rank & surjectivity strictly for `[J(x), -I_m, I_m]`.
2. At `06-results.tex:54-68`, the infeasible-stationary termination display omits the `(FQP)`
   linearized primal-feasibility condition `c(x^*) - u^* + v^* = 0` (at `d = 0`); without
   `‖c x - u + v‖ ≤ ε`, the remaining conditions are vacuously satisfiable for any infeasible
   `x ≥ 0` even at `ε = 0` via `u = v = 0`, `λ = 0`, `μ = 0`, `μ_u = μ_v = 1`. Accordingly,
   `unoTermInfeasibleStationary` includes `‖c x - u + v‖ ≤ ε`.
-/

@[expose] public section

open Filter Matrix Optimization Set
open scoped BigOperators Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2409_09208

/-! ### 1. Constraint Jacobian and Optimality Subproblem `(QP(x))` -/

section QPSubproblem

variable {n m : ℕ}

section Defs
variable (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (W : Matrix (Fin n) (Fin n) ℝ) (x d : EuclideanSpace ℝ (Fin n))
  (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n))

/-- Constraint Jacobian matrix `J(x) ∈ ℝ^{m × n}` with `(j, i)`-entry `(∇ c_j(x))_i`. -/
noncomputable def ncoJacobian : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j i ↦ (∇ (fun y ↦ c y j) x) i
theorem ncoJacobian_def :
    ncoJacobian c x = Matrix.of fun j i ↦ (∇ (fun y ↦ c y j) x) i := rfl
@[simp, grind =] theorem ncoJacobian_apply (j : Fin m) (i : Fin n) :
    ncoJacobian c x j i = (∇ (fun y ↦ c y j) x) i := rfl

/-- Evaluating `J(x) *ᵥ d` at coordinate `j` yields `⟪∇ c_j(x), d⟫_ℝ`. -/
theorem ncoJacobian_mulVec_eq_inner (j : Fin m) :
    (ncoJacobian c x *ᵥ d.ofLp) j = ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [mulVec, dotProduct, ncoJacobian_apply, star_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Transpose product `J(x)ᵀ *ᵥ λ` equals `∑ j, λ_j • ∇ c_j(x)`. -/
theorem ncoJacobian_transpose_mulVec_eq_sum :
    WithLp.toLp 2 ((ncoJacobian c x)ᵀ *ᵥ lam.ofLp) = ∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x := by
  ext i; change ((ncoJacobian c x)ᵀ *ᵥ lam.ofLp) i =
    (EuclideanSpace.proj (𝕜 := ℝ) i) (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x)
  rw [map_sum]; simp only [mulVec, dotProduct, transpose_apply, ncoJacobian_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (∇ (fun y ↦ c y j) x) i * lam j = (lam j • ∇ (fun y ↦ c y j) x) i; simp [mul_comm]

/-- Feasibility for `(QP(x))`: `c_j(x) + ⟪∇ c_j(x), d⟫_ℝ = 0` and `0 ≤ x_i + d_i`. -/
noncomputable def IsQPSubproblemFeasible : Prop :=
  (∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) ∧ ∀ i : Fin n, 0 ≤ x i + d i
theorem isQPSubproblemFeasible_def : IsQPSubproblemFeasible c x d =
    ((∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) ∧ ∀ i : Fin n, 0 ≤ x i + d i) := rfl
@[simp, grind =] theorem isQPSubproblemFeasible_iff : IsQPSubproblemFeasible c x d ↔
    (∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) ∧ ∀ i : Fin n, 0 ≤ x i + d i := Iff.rfl

/-- Feasible set of `(QP(x))`. -/
noncomputable def qpSubproblemFeasibleSet : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | IsQPSubproblemFeasible c x d}
theorem qpSubproblemFeasibleSet_def :
    qpSubproblemFeasibleSet c x = {d | IsQPSubproblemFeasible c x d} := rfl
@[simp, grind =] theorem mem_qpSubproblemFeasibleSet_iff :
    d ∈ qpSubproblemFeasibleSet c x ↔ IsQPSubproblemFeasible c x d := Iff.rfl

/-- Primal optimality for `(QP(x))`: `d` is feasible and minimizes `qpObj W (∇f(x))`. -/
noncomputable def IsQPSubproblemOpt : Prop :=
  IsQPSubproblemFeasible c x d ∧ ∀ q : EuclideanSpace ℝ (Fin n), IsQPSubproblemFeasible c x q →
    qpObj W (∇ f x).ofLp d.ofLp ≤ qpObj W (∇ f x).ofLp q.ofLp
theorem isQPSubproblemOpt_def : IsQPSubproblemOpt f c W x d = (IsQPSubproblemFeasible c x d ∧
    ∀ q : EuclideanSpace ℝ (Fin n), IsQPSubproblemFeasible c x q →
      qpObj W (∇ f x).ofLp d.ofLp ≤ qpObj W (∇ f x).ofLp q.ofLp) := rfl
@[simp, grind =] theorem isQPSubproblemOpt_iff : IsQPSubproblemOpt f c W x d ↔
    IsQPSubproblemFeasible c x d ∧ ∀ q : EuclideanSpace ℝ (Fin n), IsQPSubproblemFeasible c x q →
      qpObj W (∇ f x).ofLp d.ofLp ≤ qpObj W (∇ f x).ofLp q.ofLp := Iff.rfl
theorem isQPSubproblemOpt_iff_isMinOn : IsQPSubproblemOpt f c W x d ↔
    d ∈ qpSubproblemFeasibleSet c x ∧
      IsMinOn (fun q : EuclideanSpace ℝ (Fin n) ↦ qpObj W (∇ f x).ofLp q.ofLp)
        (qpSubproblemFeasibleSet c x) d := Iff.rfl

/-- KKT conditions for `(QP(x))` at `(d, λ, μ)`: primal feasibility, `μ ≥ 0`, complementarity
`(x + d) ⊙ μ = 0`, and stationarity `W d + ∇_x L(x, 1, λ, μ) = 0`. -/
noncomputable def IsQPSubproblemKKT : Prop :=
  IsQPSubproblemFeasible c x d ∧ (∀ i : Fin n, 0 ≤ mu i) ∧ hadamardProd (x + d) mu = 0 ∧
    WithLp.toLp 2 (W *ᵥ d.ofLp) + scaledLagrangianGrad f c x 1 lam mu = 0
theorem isQPSubproblemKKT_def : IsQPSubproblemKKT f c W x d lam mu =
    (IsQPSubproblemFeasible c x d ∧ (∀ i : Fin n, 0 ≤ mu i) ∧ hadamardProd (x + d) mu = 0 ∧
      WithLp.toLp 2 (W *ᵥ d.ofLp) + scaledLagrangianGrad f c x 1 lam mu = 0) := rfl
@[simp, grind =] theorem isQPSubproblemKKT_iff : IsQPSubproblemKKT f c W x d lam mu ↔
    IsQPSubproblemFeasible c x d ∧ (∀ i : Fin n, 0 ≤ mu i) ∧ hadamardProd (x + d) mu = 0 ∧
      WithLp.toLp 2 (W *ᵥ d.ofLp) + scaledLagrangianGrad f c x 1 lam mu = 0 := Iff.rfl
end Defs

/-- Primal feasibility projection of `Optimization.IsQPSubproblemOpt`. -/
theorem IsQPSubproblemOpt.feasible {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W : Matrix (Fin n) (Fin n) ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    (h : IsQPSubproblemOpt f c W x d) : IsQPSubproblemFeasible c x d := h.1

/-- Objective optimality inequality for `Optimization.IsQPSubproblemOpt`. -/
theorem IsQPSubproblemOpt.le_of_feasible {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W : Matrix (Fin n) (Fin n) ℝ} {x d q : EuclideanSpace ℝ (Fin n)}
    (h : IsQPSubproblemOpt f c W x d) (hq : IsQPSubproblemFeasible c x q) :
    qpObj W (∇ f x).ofLp d.ofLp ≤ qpObj W (∇ f x).ofLp q.ofLp := h.2 q hq

private noncomputable def qpSubMat (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m ⊕ Fin m ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of fun r i ↦ match r with
    | Sum.inl j => ncoJacobian c x j i | Sum.inr (Sum.inl j) => -(ncoJacobian c x j i)
    | Sum.inr (Sum.inr k) => if k = i then -1 else 0

private def qpSubRhs (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Fin m ⊕ Fin m ⊕ Fin n → ℝ
  | Sum.inl j => -(c x j) | Sum.inr (Sum.inl j) => c x j | Sum.inr (Sum.inr i) => x i

private lemma isQPFeasible_qpSubMat_iff (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) :
    IsQPFeasible (qpSubMat c x) (qpSubRhs c x) d.ofLp ↔ IsQPSubproblemFeasible c x d := by
  have h1 : ∀ j, (qpSubMat c x *ᵥ d.ofLp) (Sum.inl j) = ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ := fun j ↦ by
    rw [← ncoJacobian_mulVec_eq_inner]; simp [qpSubMat, mulVec, dotProduct]
  have h2 : ∀ j, (qpSubMat c x *ᵥ d.ofLp) (Sum.inr (Sum.inl j)) = -⟪∇ (fun y ↦ c y j) x, d⟫_ℝ :=
    fun j ↦ by rw [← ncoJacobian_mulVec_eq_inner]; simp [qpSubMat, mulVec, dotProduct,
      Finset.sum_neg_distrib]
  have h3 : ∀ i, (qpSubMat c x *ᵥ d.ofLp) (Sum.inr (Sum.inr i)) = -(d i) := fun i ↦ by
    simp [qpSubMat, mulVec, dotProduct]
  rw [isQPFeasible_iff, isQPSubproblemFeasible_iff]
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun i ↦ ?_⟩, fun ⟨heq, hineq⟩ r ↦ ?_⟩
  · have a := h (Sum.inl j); rw [h1] at a; have b := h (Sum.inr (Sum.inl j)); rw [h2] at b
    change _ ≤ -(c x j) at a; change -(_) ≤ c x j at b; linarith
  · have c₃ := h (Sum.inr (Sum.inr i)); rw [h3] at c₃; change -(d i) ≤ x i at c₃; linarith
  · rcases r with j | j | i
    · rw [h1]; change _ ≤ -(c x j); linarith [heq j]
    · rw [h2]; change -(_) ≤ c x j; linarith [heq j]
    · rw [h3]; change -(d i) ≤ x i; linarith [hineq i]

/-- Existence and uniqueness of the `(QP(x))` optimal step when `W` is positive definite and
`(QP(x))` is feasible. -/
theorem existsUnique_isQPSubproblemOpt_of_posDef {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hW : W.PosDef) (hfeas : ∃ d₀ : EuclideanSpace ℝ (Fin n), IsQPSubproblemFeasible c x d₀) :
    ∃! d : EuclideanSpace ℝ (Fin n), IsQPSubproblemOpt f c W x d := by
  obtain ⟨d₀, hd₀⟩ := hfeas
  obtain ⟨p, hp, huniq⟩ := existsUnique_isQPPrimalOpt_of_posDef hW (∇ f x).ofLp
    (qpSubMat c x) (qpSubRhs c x) ⟨d₀.ofLp, (isQPFeasible_qpSubMat_iff c x d₀).2 hd₀⟩
  have hopt_iff : ∀ q : EuclideanSpace ℝ (Fin n), IsQPSubproblemOpt f c W x q ↔
      IsQPPrimalOpt W (∇ f x).ofLp (qpSubMat c x) (qpSubRhs c x) q.ofLp := fun q ↦ by
    rw [isQPSubproblemOpt_iff, isQPPrimalOpt_iff, isQPFeasible_qpSubMat_iff]
    exact ⟨fun ⟨hf, hm⟩ ↦ ⟨hf, fun r hr ↦ hm (WithLp.toLp 2 r)
      ((isQPFeasible_qpSubMat_iff c x (WithLp.toLp 2 r)).1 hr)⟩,
      fun ⟨hf, hm⟩ ↦ ⟨hf, fun r hr ↦ hm r.ofLp ((isQPFeasible_qpSubMat_iff c x r).2 hr)⟩⟩
  exact ⟨WithLp.toLp 2 p, (hopt_iff _).2 hp, fun q hq ↦
    WithLp.ofLp_injective 2 (huniq q.ofLp ((hopt_iff q).1 hq))⟩

/-- Sufficiency of `(QP(x))` KKT conditions for `(QP(x))` global optimality when `W` is positive
semidefinite. -/
theorem isQPSubproblemOpt_of_kkt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W : Matrix (Fin n) (Fin n) ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin m)} {mu : EuclideanSpace ℝ (Fin n)}
    (hW : W.PosSemidef) (hkkt : IsQPSubproblemKKT f c W x d lam mu) :
    IsQPSubproblemOpt f c W x d := by
  rw [isQPSubproblemKKT_iff] at hkkt; rcases hkkt with ⟨hfeas, hmu, hcomp, hstat⟩
  refine ⟨hfeas, fun q hq ↦ ?_⟩
  have hsymm : W.IsSymm := by
    ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hW.isHermitian.eq i) j
  have hdiff := qpObj_sub_eq hsymm (∇ f x).ofLp d.ofLp q.ofLp
  have hquad : 0 ≤ (q.ofLp - d.ofLp) ⬝ᵥ (W *ᵥ (q.ofLp - d.ofLp)) := by
    simpa using hW.dotProduct_mulVec_nonneg (q.ofLp - d.ofLp)
  have hlin_eq : ((∇ f x).ofLp + W *ᵥ d.ofLp) ⬝ᵥ (q.ofLp - d.ofLp) =
      ⟪WithLp.toLp 2 (W *ᵥ d.ofLp) + ∇ f x, q - d⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply, PiLp.add_apply, Pi.add_apply, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hgrad_id : WithLp.toLp 2 (W *ᵥ d.ofLp) + ∇ f x =
      (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + mu := by
    have hst := congr_arg (· + ((∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) + mu)) hstat
    rw [scaledLagrangianGrad_def, one_smul] at hst
    simpa [add_assoc, sub_eq_add_neg, add_comm, add_left_comm] using hst
  have hinner_c : ⟪∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x, q - d⟫_ℝ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_right]
    rw [show ⟪∇ (fun y ↦ c y j) x, q⟫_ℝ - ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0 by
      linarith [hq.1 j, hfeas.1 j], mul_zero]
  have hinner_mu : 0 ≤ ⟪mu, q - d⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hci := (hadamardProd_eq_zero_iff (x + d) mu).1 hcomp i
    simp only [PiLp.add_apply] at hci
    have hnonneg : 0 ≤ (x i + q i) * mu i := mul_nonneg (hq.2 i) (hmu i)
    linarith
  rw [hlin_eq, hgrad_id, inner_add_left, hinner_c, zero_add] at hdiff; linarith

/-- `d = 0` is a KKT point of `(QP(x))` iff `(x, λ, μ)` is an `(NCO)` KKT point. -/
theorem isNCOKKT_iff_qpSubproblemKKT_zero (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (W : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)) :
    IsNCOKKT f c x lam mu ↔ IsQPSubproblemKKT f c W x 0 lam mu := by
  rw [isNCOKKT_iff, isQPSubproblemKKT_iff, isQPSubproblemFeasible_iff]
  have hc0 : (∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, 0⟫_ℝ = 0) ↔ c x = 0 := by
    simp only [inner_zero_right, add_zero, PiLp.ext_iff, PiLp.zero_apply]
  have hx0 : (∀ i : Fin n, 0 ≤ x i + (0 : EuclideanSpace ℝ (Fin n)) i) ↔
      ∀ i : Fin n, 0 ≤ x i := by simp
  have hst0 : WithLp.toLp 2 (W *ᵥ (0 : EuclideanSpace ℝ (Fin n)).ofLp) +
      scaledLagrangianGrad f c x 1 lam mu = 0 ↔ scaledLagrangianGrad f c x 1 lam mu = 0 := by
    have h0 : WithLp.toLp 2 (W *ᵥ (0 : EuclideanSpace ℝ (Fin n)).ofLp) = 0 := by ext i; simp
    rw [h0, zero_add]
  rw [hc0, hx0, hst0, add_zero]; tauto
end QPSubproblem

/-! ### 2. Trust-Region Subproblem `(TR-QP)` -/

section TRQPSubproblem

variable {n m : ℕ}

section Defs
variable (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (W₁ : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
  (d : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
  (mu nuPos nuNeg : EuclideanSpace ℝ (Fin n))

/-- Feasibility for `(TR-QP)`: `(QP(x))`-feasibility together with `‖d‖_∞ ≤ Δ`. -/
noncomputable def IsTRQPFeasible : Prop := IsQPSubproblemFeasible c x d ∧ linfVecNorm d ≤ Δ
theorem isTRQPFeasible_def :
    IsTRQPFeasible c x Δ d = (IsQPSubproblemFeasible c x d ∧ linfVecNorm d ≤ Δ) := rfl
@[simp, grind =] theorem isTRQPFeasible_iff :
    IsTRQPFeasible c x Δ d ↔ IsQPSubproblemFeasible c x d ∧ linfVecNorm d ≤ Δ := Iff.rfl

/-- Feasible set of `(TR-QP)`. -/
noncomputable def trqpFeasibleSet : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | IsTRQPFeasible c x Δ d}
theorem trqpFeasibleSet_def : trqpFeasibleSet c x Δ = {d | IsTRQPFeasible c x Δ d} := rfl
@[simp, grind =] theorem mem_trqpFeasibleSet_iff :
    d ∈ trqpFeasibleSet c x Δ ↔ IsTRQPFeasible c x Δ d := Iff.rfl

/-- Primal optimality for `(TR-QP)`: `d` is `(TR-QP)`-feasible and minimizes `qpObj W₁ (∇f(x))`. -/
noncomputable def IsTRQPPrimalOpt : Prop :=
  IsTRQPFeasible c x Δ d ∧ ∀ q : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c x Δ q →
    qpObj W₁ (∇ f x).ofLp d.ofLp ≤ qpObj W₁ (∇ f x).ofLp q.ofLp
theorem isTRQPPrimalOpt_def : IsTRQPPrimalOpt f c W₁ x Δ d = (IsTRQPFeasible c x Δ d ∧
    ∀ q : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c x Δ q →
      qpObj W₁ (∇ f x).ofLp d.ofLp ≤ qpObj W₁ (∇ f x).ofLp q.ofLp) := rfl
@[simp, grind =] theorem isTRQPPrimalOpt_iff : IsTRQPPrimalOpt f c W₁ x Δ d ↔
    IsTRQPFeasible c x Δ d ∧ ∀ q : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c x Δ q →
      qpObj W₁ (∇ f x).ofLp d.ofLp ≤ qpObj W₁ (∇ f x).ofLp q.ofLp := Iff.rfl
theorem isTRQPPrimalOpt_iff_isMinOn : IsTRQPPrimalOpt f c W₁ x Δ d ↔
    d ∈ trqpFeasibleSet c x Δ ∧
      IsMinOn (fun q : EuclideanSpace ℝ (Fin n) ↦ qpObj W₁ (∇ f x).ofLp q.ofLp)
        (trqpFeasibleSet c x Δ) d := Iff.rfl

/-- KKT conditions for `(TR-QP)` at `(d, λ, μ, ν₊, ν₋)`. -/
noncomputable def IsTRQPKKT : Prop :=
  IsTRQPFeasible c x Δ d ∧ (∀ i : Fin n, 0 ≤ mu i) ∧ (∀ i : Fin n, 0 ≤ nuPos i) ∧
    (∀ i : Fin n, 0 ≤ nuNeg i) ∧ hadamardProd (x + d) mu = 0 ∧
    (∀ i : Fin n, nuPos i * (d i - Δ) = 0) ∧ (∀ i : Fin n, nuNeg i * (-d i - Δ) = 0) ∧
    WithLp.toLp 2 (W₁ *ᵥ d.ofLp) + scaledLagrangianGrad f c x 1 lam mu + (nuPos - nuNeg) = 0
theorem isTRQPKKT_def : IsTRQPKKT f c W₁ x Δ d lam mu nuPos nuNeg = (IsTRQPFeasible c x Δ d ∧
    (∀ i : Fin n, 0 ≤ mu i) ∧ (∀ i : Fin n, 0 ≤ nuPos i) ∧ (∀ i : Fin n, 0 ≤ nuNeg i) ∧
    hadamardProd (x + d) mu = 0 ∧ (∀ i : Fin n, nuPos i * (d i - Δ) = 0) ∧
    (∀ i : Fin n, nuNeg i * (-d i - Δ) = 0) ∧ WithLp.toLp 2 (W₁ *ᵥ d.ofLp) +
      scaledLagrangianGrad f c x 1 lam mu + (nuPos - nuNeg) = 0) := rfl
@[simp, grind =] theorem isTRQPKKT_iff : IsTRQPKKT f c W₁ x Δ d lam mu nuPos nuNeg ↔
    IsTRQPFeasible c x Δ d ∧ (∀ i : Fin n, 0 ≤ mu i) ∧ (∀ i : Fin n, 0 ≤ nuPos i) ∧
    (∀ i : Fin n, 0 ≤ nuNeg i) ∧ hadamardProd (x + d) mu = 0 ∧
    (∀ i : Fin n, nuPos i * (d i - Δ) = 0) ∧ (∀ i : Fin n, nuNeg i * (-d i - Δ) = 0) ∧
    WithLp.toLp 2 (W₁ *ᵥ d.ofLp) + scaledLagrangianGrad f c x 1 lam mu + (nuPos - nuNeg) = 0 :=
  Iff.rfl
end Defs

/-- Monotonicity of `trqpFeasibleSet` in the trust-region radius `Δ`. -/
theorem trqpFeasibleSet_mono (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) {Δ₁ Δ₂ : ℝ} (hΔ : Δ₁ ≤ Δ₂) :
    trqpFeasibleSet c x Δ₁ ⊆ trqpFeasibleSet c x Δ₂ := fun _ hd ↦ ⟨hd.1, hd.2.trans hΔ⟩

/-- Primal feasibility projection of `Optimization.IsTRQPPrimalOpt`. -/
theorem IsTRQPPrimalOpt.feasible {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₁ : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    {d : EuclideanSpace ℝ (Fin n)} (h : IsTRQPPrimalOpt f c W₁ x Δ d) :
    IsTRQPFeasible c x Δ d := h.1

/-- Objective optimality inequality for `Optimization.IsTRQPPrimalOpt`. -/
theorem IsTRQPPrimalOpt.le_of_feasible {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₁ : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    {d q : EuclideanSpace ℝ (Fin n)} (h : IsTRQPPrimalOpt f c W₁ x Δ d)
    (hq : IsTRQPFeasible c x Δ q) :
    qpObj W₁ (∇ f x).ofLp d.ofLp ≤ qpObj W₁ (∇ f x).ofLp q.ofLp := h.2 q hq

/-- The `(TR-QP)` feasible set is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_trqpFeasibleSet (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) : IsClosed (trqpFeasibleSet c x Δ) := by
  have heq : trqpFeasibleSet c x Δ =
      (⋂ j : Fin m, {d : EuclideanSpace ℝ (Fin n) | c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0}) ∩
        (⋂ i : Fin n, {d : EuclideanSpace ℝ (Fin n) | 0 ≤ x i + d i}) ∩
        ({d : EuclideanSpace ℝ (Fin n) | 0 ≤ Δ} ∩
          ⋂ i : Fin n, {d : EuclideanSpace ℝ (Fin n) | |d i| ≤ Δ}) := by
    ext d; simp only [mem_trqpFeasibleSet_iff, isTRQPFeasible_iff, isQPSubproblemFeasible_iff,
      linfVecNorm_le_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact ((isClosed_iInter fun j ↦ isClosed_eq
    (continuous_const.add (innerSL ℝ (∇ (fun y ↦ c y j) x)).continuous) continuous_const).inter
    (isClosed_iInter fun i ↦ isClosed_le continuous_const
      (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) i).continuous))).inter
    (isClosed_const.inter (isClosed_iInter fun i ↦
      isClosed_le (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)
        continuous_const))

/-- The `(TR-QP)` feasible set is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_trqpFeasibleSet (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) : IsCompact (trqpFeasibleSet c x Δ) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (Real.sqrt n * Δ)).of_isClosed_subset
    (isClosed_trqpFeasibleSet c x Δ) fun d hd ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_sqrt_card_mul_linfVecNorm d).trans
    (mul_le_mul_of_nonneg_left hd.2 (Real.sqrt_nonneg n))

/-- Unconditional attainment for `(TR-QP)` on any nonempty feasible set (arbitrary `W₁`). -/
theorem exists_isTRQPPrimalOpt (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (W₁ : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
    (hfeas : ∃ d₀ : EuclideanSpace ℝ (Fin n), IsTRQPFeasible c x Δ d₀) :
    ∃ d : EuclideanSpace ℝ (Fin n), IsTRQPPrimalOpt f c W₁ x Δ d := by
  have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin n) ↦ qpObj W₁ (∇ f x).ofLp q.ofLp) := by
    have heq : (fun q : EuclideanSpace ℝ (Fin n) ↦ qpObj W₁ (∇ f x).ofLp q.ofLp) =
        fun q ↦ (∑ i : Fin n, (∇ f x) i * q i) +
          (1 / 2 : ℝ) * (∑ i : Fin n, q i * (∑ j : Fin n, W₁ i j * q j)) := by
      ext q; rw [qpObj_def]; simp [dotProduct, mulVec]
    rw [heq]; refine (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).add (continuous_const.mul
        (continuous_finsetSum _ fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
          (continuous_finsetSum _ fun j _ ↦
            continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)))
  obtain ⟨d, hd, hmin⟩ := (isCompact_trqpFeasibleSet c x Δ).exists_isMinOn hfeas hcont.continuousOn
  exact ⟨d, (isTRQPPrimalOpt_iff_isMinOn f c W₁ x Δ d).2 ⟨hd, hmin⟩⟩

private noncomputable def trqpMat (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix ((Fin m ⊕ Fin m ⊕ Fin n) ⊕ Fin n ⊕ Fin n) (Fin n) ℝ :=
  Matrix.of fun r i ↦ match r with
    | Sum.inl r₀ => qpSubMat c x r₀ i
    | Sum.inr (Sum.inl k) => if k = i then 1 else 0
    | Sum.inr (Sum.inr k) => if k = i then -1 else 0

private def trqpRhs (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) : (Fin m ⊕ Fin m ⊕ Fin n) ⊕ Fin n ⊕ Fin n → ℝ
  | Sum.inl r₀ => qpSubRhs c x r₀ | Sum.inr _ => Δ

private lemma isQPFeasible_trqpMat_iff {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} (hΔ : 0 ≤ Δ) (d : EuclideanSpace ℝ (Fin n)) :
    IsQPFeasible (trqpMat c x) (trqpRhs c x Δ) d.ofLp ↔ IsTRQPFeasible c x Δ d := by
  rw [isQPFeasible_iff, isTRQPFeasible_iff]
  refine ⟨fun h ↦ ⟨(isQPFeasible_qpSubMat_iff c x d).1 fun r₀ ↦ ?_, ?_⟩,
    fun ⟨hsub, hlinf⟩ r ↦ ?_⟩
  · simpa [trqpMat, trqpRhs, mulVec, dotProduct] using h (Sum.inl r₀)
  · rw [linfVecNorm_le_iff]; refine ⟨hΔ, fun i ↦ abs_le.2 ⟨?_, ?_⟩⟩
    · have hneg : -(d i) ≤ Δ := by
        simpa [trqpMat, trqpRhs, mulVec, dotProduct] using h (Sum.inr (Sum.inr i))
      linarith
    · simpa [trqpMat, trqpRhs, mulVec, dotProduct] using h (Sum.inr (Sum.inl i))
  · have hsub' := (isQPFeasible_qpSubMat_iff c x d).2 hsub
    rcases r with r₀ | i | i
    · simpa [trqpMat, trqpRhs, mulVec, dotProduct] using hsub' r₀
    · simpa [trqpMat, trqpRhs, mulVec, dotProduct] using
        (abs_le.1 ((abs_apply_le_linfVecNorm d i).trans hlinf)).2
    · simpa [trqpMat, trqpRhs, mulVec, dotProduct] using
        neg_le_of_neg_le (abs_le.1 ((abs_apply_le_linfVecNorm d i).trans hlinf)).1

/-- Existence of `(TR-QP)` KKT multipliers at any primal optimal step when `W₁` is symmetric. -/
theorem exists_isTRQPKKT_of_opt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₁ : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    {d : EuclideanSpace ℝ (Fin n)} (hW : W₁.IsSymm) (hopt : IsTRQPPrimalOpt f c W₁ x Δ d) :
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu nuPos nuNeg : EuclideanSpace ℝ (Fin n)),
      IsTRQPKKT f c W₁ x Δ d lam mu nuPos nuNeg := by
  have hΔ : 0 ≤ Δ := (linfVecNorm_nonneg d).trans hopt.feasible.2
  have hqp_opt : IsQPPrimalOpt W₁ (∇ f x).ofLp (trqpMat c x) (trqpRhs c x Δ) d.ofLp :=
    isQPPrimalOpt_iff.2 ⟨(isQPFeasible_trqpMat_iff hΔ d).2 hopt.feasible, fun q hq ↦
      hopt.le_of_feasible ((isQPFeasible_trqpMat_iff hΔ (WithLp.toLp 2 q)).1 hq)⟩
  obtain ⟨nu, hnu⟩ := exists_isQPKKT_of_isQPPrimalOpt hW hqp_opt
  let lam : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun j ↦ nu (Sum.inl (Sum.inr (Sum.inl j))) - nu (Sum.inl (Sum.inl j))
  let mu : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ nu (Sum.inl (Sum.inr (Sum.inr i)))
  let nuPos : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ nu (Sum.inr (Sum.inl i))
  let nuNeg : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ nu (Sum.inr (Sum.inr i))
  refine ⟨lam, mu, nuPos, nuNeg, hopt.feasible,
    fun i ↦ hnu.lam_nonneg (Sum.inl (Sum.inr (Sum.inr i))),
    fun i ↦ hnu.lam_nonneg (Sum.inr (Sum.inl i)),
    fun i ↦ hnu.lam_nonneg (Sum.inr (Sum.inr i)), ?_, ?_, ?_, ?_⟩
  · rw [hadamardProd_eq_zero_iff]; intro i
    have hci := hnu.comp_slack (Sum.inl (Sum.inr (Sum.inr i)))
    have hm : (trqpMat c x *ᵥ d.ofLp) (Sum.inl (Sum.inr (Sum.inr i))) = -(d i) := by
      simp [trqpMat, qpSubMat, mulVec, dotProduct]
    rw [hm] at hci; change mu i * (-(d i) - x i) = 0 at hci; simp only [PiLp.add_apply]; linarith
  · intro i; simpa [trqpMat, trqpRhs, mulVec, dotProduct] using hnu.comp_slack (Sum.inr (Sum.inl i))
  · intro i; simpa [trqpMat, trqpRhs, mulVec, dotProduct] using hnu.comp_slack (Sum.inr (Sum.inr i))
  · rw [scaledLagrangianGrad_def, one_smul]; ext i
    have hst := congr_fun hnu.stationarity i
    change (∇ f x) i + (W₁ *ᵥ d.ofLp) i + ((trqpMat c x)ᵀ *ᵥ nu) i = 0 at hst
    have hjac := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i)
      (ncoJacobian_transpose_mulVec_eq_sum c x lam)
    have htr_i : ((trqpMat c x)ᵀ *ᵥ nu) i =
        -(∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) i - mu i + (nuPos i - nuNeg i) := by
      rw [← hjac]; change ((trqpMat c x)ᵀ *ᵥ nu) i = -((ncoJacobian c x)ᵀ *ᵥ lam.ofLp) i -
        mu i + (nuPos i - nuNeg i)
      simp only [mulVec, dotProduct, transpose_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [trqpMat, qpSubMat, Matrix.of_apply, ite_mul, one_mul, neg_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ncoJacobian_apply, lam, mu, nuPos, nuNeg]
      have hneg : (∑ j : Fin m, (∇ (fun y ↦ c y j) x) i * nu (Sum.inl (Sum.inl j))) +
          (∑ j : Fin m, -((∇ (fun y ↦ c y j) x) i * nu (Sum.inl (Sum.inr (Sum.inl j))))) =
          -(∑ j : Fin m, (∇ (fun y ↦ c y j) x) i *
            (nu (Sum.inl (Sum.inr (Sum.inl j))) - nu (Sum.inl (Sum.inl j)))) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [hneg]
    change (W₁ *ᵥ d.ofLp) i + ((∇ f x) i -
      (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) i - mu i) + (nuPos i - nuNeg i) = 0; linarith

/-- Trust-region multiplier reset: when `‖d‖_∞ < Δ`, `ν₊ = ν₋ = 0` and `(d, λ, μ)`
satisfies `(QP(x))` KKT conditions. -/
theorem isQPSubproblemKKT_of_trqpKKT_of_lt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₁ : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    {d : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    {mu nuPos nuNeg : EuclideanSpace ℝ (Fin n)}
    (hkkt : IsTRQPKKT f c W₁ x Δ d lam mu nuPos nuNeg) (hlt : linfVecNorm d < Δ) :
    nuPos = 0 ∧ nuNeg = 0 ∧ IsQPSubproblemKKT f c W₁ x d lam mu := by
  rw [isTRQPKKT_iff] at hkkt; rcases hkkt with ⟨hfeas, hmu, _, _, hcomp, hcpos, hcneg, hstat⟩
  have hpos0 : nuPos = 0 := by
    ext i; exact (mul_eq_zero.1 (hcpos i)).resolve_right (sub_ne_zero.2
      (abs_lt.1 ((abs_apply_le_linfVecNorm d i).trans_lt hlt)).2.ne)
  have hneg0 : nuNeg = 0 := by
    ext i; have hlti : -d i < Δ := by
      linarith [(abs_lt.1 ((abs_apply_le_linfVecNorm d i).trans_lt hlt)).1]
    exact (mul_eq_zero.1 (hcneg i)).resolve_right (sub_ne_zero.2 hlti.ne)
  exact ⟨hpos0, hneg0, (isQPSubproblemKKT_iff _ _ _ _ _ _ _).2
    ⟨hfeas.1, hmu, hcomp, by simpa [hpos0, hneg0] using hstat⟩⟩

/-- Existence of KKT multipliers `(λ, μ)` at any primal optimal step of `(QP(x))` (`W.IsSymm`). -/
theorem exists_isQPSubproblemKKT_of_opt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W : Matrix (Fin n) (Fin n) ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    (hW : W.IsSymm) (hopt : IsQPSubproblemOpt f c W x d) :
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)),
      IsQPSubproblemKKT f c W x d lam mu := by
  have hlt : linfVecNorm d < linfVecNorm d + 1 := lt_add_one _
  obtain ⟨lam, mu, _, _, hkkt⟩ := exists_isTRQPKKT_of_opt hW
    ⟨⟨hopt.feasible, hlt.le⟩, fun q hq ↦ hopt.le_of_feasible hq.1⟩
  exact ⟨lam, mu, (isQPSubproblemKKT_of_trqpKKT_of_lt hkkt hlt).2.2⟩

/-- If `W₁` is symmetric, `0 < Δ`, and `d = 0` solves `(TR-QP)` at `(x, Δ)`, then `x` is an
`(NCO)` KKT point. -/
theorem isNCOKKT_of_zero_solves_trqp {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₁ : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    (hW : W₁.IsSymm) (hΔ : 0 < Δ) (hopt : IsTRQPPrimalOpt f c W₁ x Δ 0) :
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)),
      IsNCOKKT f c x lam mu := by
  obtain ⟨lam, mu, _, _, hkkt⟩ := exists_isTRQPKKT_of_opt hW hopt
  have hlt : linfVecNorm (0 : EuclideanSpace ℝ (Fin n)) < Δ := by
    rwa [(linfVecNorm_eq_zero_iff (0 : EuclideanSpace ℝ (Fin n))).2 rfl]
  exact ⟨lam, mu, (isNCOKKT_iff_qpSubproblemKKT_zero f c W₁ x lam mu).2
    (isQPSubproblemKKT_of_trqpKKT_of_lt hkkt hlt).2.2⟩
end TRQPSubproblem

/-! ### 3. Line-Search Backtracking Geometry (`03:82-88`, `04:114-160`) -/

section LineSearchGeometry

/-- Dyadic line-search backtracking step size `α⁽ˡ⁾ = (1 / 2) ^ l`. -/
noncomputable def lsStepSize (l : ℕ) : ℝ := (1 / 2 : ℝ) ^ l

theorem lsStepSize_def (l : ℕ) : lsStepSize l = (1 / 2 : ℝ) ^ l := rfl
@[simp] theorem lsStepSize_zero : lsStepSize 0 = 1 := by simp [lsStepSize_def]
theorem lsStepSize_succ (l : ℕ) : lsStepSize (l + 1) = lsStepSize l / 2 := by
  simp only [lsStepSize_def, pow_succ]; ring
/-- Every line-search step size `lsStepSize l` is strictly positive. -/
theorem lsStepSize_pos (l : ℕ) : 0 < lsStepSize l := by rw [lsStepSize_def]; positivity
/-- Every line-search step size `lsStepSize l` is at most `1`. -/
theorem lsStepSize_le_one (l : ℕ) : lsStepSize l ≤ 1 := by
  rw [lsStepSize_def]; exact pow_le_one₀ (by norm_num) (by norm_num)
/-- Every line-search step size lies in `(0, 1]`. -/
theorem lsStepSize_mem_Ioc (l : ℕ) : lsStepSize l ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨lsStepSize_pos l, lsStepSize_le_one l⟩
/-- The dyadic step-size sequence `lsStepSize` is antitone. -/
theorem lsStepSize_antitone : Antitone lsStepSize := fun _ _ hab ↦ by
  rw [lsStepSize_def, lsStepSize_def]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
/-- As `l → ∞`, `lsStepSize l → 0`. -/
theorem tendsto_lsStepSize_zero : Filter.Tendsto lsStepSize Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
/-- For any `αMin > 0`, backtracking reaches `lsStepSize l < αMin` in finitely many steps. -/
theorem exists_lsStepSize_lt {αMin : ℝ} (hαMin : 0 < αMin) : ∃ l : ℕ, lsStepSize l < αMin :=
  (tendsto_lsStepSize_zero.eventually (gt_mem_nhds hαMin)).exists

/-- Convexity of the nonnegative orthant preserves `x + α • d ≥ 0` for `α ∈ [0, 1]`. -/
theorem add_smul_mem_nonnegOrthant {n : ℕ} {x d : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    (hx : x ∈ nonnegOrthant n) (hxd : x + d ∈ nonnegOrthant n) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    x + α • d ∈ nonnegOrthant n := by
  rw [mem_nonnegOrthant_iff] at hx hxd ⊢; intro i; have hxd_i := hxd i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hxd_i ⊢; nlinarith [hx i]

/-- Scaling identity for the `ℓ∞` vector norm under nonnegative scalar multiplication. -/
theorem linfVecNorm_smul_of_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (d : EuclideanSpace ℝ (Fin n)) :
    linfVecNorm (α • d) = α * linfVecNorm d := by
  rw [linfVecNorm_def, linfVecNorm_def]
  have hsmul : (α • d).ofLp = α • d.ofLp := rfl; rw [hsmul, norm_smul, Real.norm_of_nonneg hα]

/-- Along any `(QP(x))`-feasible step `d`, scaling by `α` leaves the linearized constraint residual
`c(x) + J(x) (α • d) = (1 - α) * c(x)`. -/
theorem linearized_con_add_smul_of_qpSubproblemFeasible {n m : ℕ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x d : EuclideanSpace ℝ (Fin n)} (hfeas : IsQPSubproblemFeasible c x d) (α : ℝ) (j : Fin m) :
    c x j + ⟪∇ (fun y ↦ c y j) x, α • d⟫_ℝ = (1 - α) * c x j := by
  have heq : ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = -(c x j) := by linarith [hfeas.1 j]
  rw [inner_smul_right, heq]; ring

/-- When `c(x) ≠ 0` and `α < 1`, `α • d` is never `(TR-QP)`-feasible. -/
theorem not_isTRQPFeasible_smul_of_c_ne_zero {n m : ℕ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x d : EuclideanSpace ℝ (Fin n)} (hfeas : IsQPSubproblemFeasible c x d) (hc : c x ≠ 0)
    {α : ℝ} (hα : α < 1) (Δ : ℝ) : ¬ IsTRQPFeasible c x Δ (α • d) := by
  intro htr; apply hc; ext j; have hj := htr.1.1 j
  rw [linearized_con_add_smul_of_qpSubproblemFeasible hfeas α j] at hj
  exact (mul_eq_zero.1 hj).resolve_left (sub_ne_zero.2 hα.ne')

end LineSearchGeometry

/-! ### 4. Feasibility Restoration Problem and `(FQP)` (`03:90-132`, `06:53-72`) -/

section FeasibilityRestoration

variable {n m : ℕ}

section Defs
variable (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (W₀ : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ)
  (d : EuclideanSpace ℝ (Fin n)) (u v lam : EuclideanSpace ℝ (Fin m))
  (mu : EuclideanSpace ℝ (Fin n)) (muU muV : EuclideanSpace ℝ (Fin m))
  (nuPos nuNeg : EuclideanSpace ℝ (Fin n))

/-- Solution predicate for feasibility restoration. -/
def IsFeasibilityProblemSol : Prop :=
  x ∈ nonnegOrthant n ∧ IsMinOn (ncoInfeasibility c) (nonnegOrthant n) x
theorem isFeasibilityProblemSol_def : IsFeasibilityProblemSol c x =
    (x ∈ nonnegOrthant n ∧ IsMinOn (ncoInfeasibility c) (nonnegOrthant n) x) := rfl
@[simp, grind =] theorem isFeasibilityProblemSol_iff : IsFeasibilityProblemSol c x ↔
    x ∈ nonnegOrthant n ∧ IsMinOn (ncoInfeasibility c) (nonnegOrthant n) x := Iff.rfl

/-- Objective function of `(FQP)`: `(1 / 2) * dᵀ W₀ d + ⟨e, u⟩ + ⟨e, v⟩`. -/
noncomputable def fqpObj : ℝ :=
  (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W₀ *ᵥ d.ofLp)) + ⟪allOnesVec m, u⟫_ℝ + ⟪allOnesVec m, v⟫_ℝ
theorem fqpObj_def : fqpObj W₀ d u v =
    (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W₀ *ᵥ d.ofLp)) + ⟪allOnesVec m, u⟫_ℝ + ⟪allOnesVec m, v⟫_ℝ := rfl
@[simp, grind =] theorem fqpObj_apply : fqpObj W₀ d u v =
    (1 / 2 : ℝ) * (d.ofLp ⬝ᵥ (W₀ *ᵥ d.ofLp)) + (∑ j : Fin m, u j) + (∑ j : Fin m, v j) := by
  rw [fqpObj_def, inner_allOnesVec_left, inner_allOnesVec_left]

/-- Line-search `(FQP)` feasibility: `c(x) + J(x) d - u + v = 0`, `x + d ≥ 0`, `u ≥ 0`, `v ≥ 0`. -/
noncomputable def IsFQPLsFeasible : Prop :=
  (∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ - u j + v j = 0) ∧
    (∀ i : Fin n, 0 ≤ x i + d i) ∧ (∀ j : Fin m, 0 ≤ u j) ∧ (∀ j : Fin m, 0 ≤ v j)
theorem isFQPLsFeasible_def : IsFQPLsFeasible c x d u v =
    ((∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ - u j + v j = 0) ∧
      (∀ i : Fin n, 0 ≤ x i + d i) ∧ (∀ j : Fin m, 0 ≤ u j) ∧ (∀ j : Fin m, 0 ≤ v j)) := rfl
@[simp, grind =] theorem isFQPLsFeasible_iff : IsFQPLsFeasible c x d u v ↔
    (∀ j : Fin m, c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ - u j + v j = 0) ∧
      (∀ i : Fin n, 0 ≤ x i + d i) ∧ (∀ j : Fin m, 0 ≤ u j) ∧ (∀ j : Fin m, 0 ≤ v j) := Iff.rfl

/-- Trust-region `(FQP)` feasibility: `IsFQPLsFeasible` together with `‖d‖_∞ ≤ Δ`. -/
noncomputable def IsFQPTrFeasible : Prop := IsFQPLsFeasible c x d u v ∧ linfVecNorm d ≤ Δ
theorem isFQPTrFeasible_def :
    IsFQPTrFeasible c x Δ d u v = (IsFQPLsFeasible c x d u v ∧ linfVecNorm d ≤ Δ) := rfl
@[simp, grind =] theorem isFQPTrFeasible_iff :
    IsFQPTrFeasible c x Δ d u v ↔ IsFQPLsFeasible c x d u v ∧ linfVecNorm d ≤ Δ := Iff.rfl

/-- Global primal optimality for line-search `(FQP(x))`. -/
noncomputable def IsFQPLsOpt : Prop :=
  IsFQPLsFeasible c x d u v ∧ ∀ (d' : EuclideanSpace ℝ (Fin n)) (u' v' : EuclideanSpace ℝ (Fin m)),
    IsFQPLsFeasible c x d' u' v' → fqpObj W₀ d u v ≤ fqpObj W₀ d' u' v'
theorem isFQPLsOpt_def : IsFQPLsOpt c W₀ x d u v = (IsFQPLsFeasible c x d u v ∧
    ∀ (d' : EuclideanSpace ℝ (Fin n)) (u' v' : EuclideanSpace ℝ (Fin m)),
      IsFQPLsFeasible c x d' u' v' → fqpObj W₀ d u v ≤ fqpObj W₀ d' u' v') := rfl
@[simp, grind =] theorem isFQPLsOpt_iff : IsFQPLsOpt c W₀ x d u v ↔ IsFQPLsFeasible c x d u v ∧
    ∀ (d' : EuclideanSpace ℝ (Fin n)) (u' v' : EuclideanSpace ℝ (Fin m)),
      IsFQPLsFeasible c x d' u' v' → fqpObj W₀ d u v ≤ fqpObj W₀ d' u' v' := Iff.rfl

/-- Global primal optimality for trust-region `(FQP(x, Δ))`. -/
noncomputable def IsFQPTrOpt : Prop :=
  IsFQPTrFeasible c x Δ d u v ∧
    ∀ (d' : EuclideanSpace ℝ (Fin n)) (u' v' : EuclideanSpace ℝ (Fin m)),
      IsFQPTrFeasible c x Δ d' u' v' → fqpObj W₀ d u v ≤ fqpObj W₀ d' u' v'
theorem isFQPTrOpt_def : IsFQPTrOpt c W₀ x Δ d u v = (IsFQPTrFeasible c x Δ d u v ∧
    ∀ (d' : EuclideanSpace ℝ (Fin n)) (u' v' : EuclideanSpace ℝ (Fin m)),
      IsFQPTrFeasible c x Δ d' u' v' → fqpObj W₀ d u v ≤ fqpObj W₀ d' u' v') := rfl
@[simp, grind =] theorem isFQPTrOpt_iff : IsFQPTrOpt c W₀ x Δ d u v ↔
    IsFQPTrFeasible c x Δ d u v ∧
      ∀ (d' : EuclideanSpace ℝ (Fin n)) (u' v' : EuclideanSpace ℝ (Fin m)),
        IsFQPTrFeasible c x Δ d' u' v' → fqpObj W₀ d u v ≤ fqpObj W₀ d' u' v' := Iff.rfl

/-- KKT conditions for line-search `(FQP(x))`. -/
noncomputable def IsFQPLsKKT : Prop :=
  IsFQPLsFeasible c x d u v ∧ (∀ i : Fin n, 0 ≤ mu i) ∧ (∀ j : Fin m, 0 ≤ muU j) ∧
    (∀ j : Fin m, 0 ≤ muV j) ∧ hadamardProd (x + d) mu = 0 ∧ hadamardProd u muU = 0 ∧
    hadamardProd v muV = 0 ∧
    WithLp.toLp 2 (W₀ *ᵥ d.ofLp) - WithLp.toLp 2 ((ncoJacobian c x)ᵀ *ᵥ lam.ofLp) - mu = 0 ∧
    allOnesVec m + lam - muU = 0 ∧ allOnesVec m - lam - muV = 0
theorem isFQPLsKKT_def : IsFQPLsKKT c W₀ x d u v lam mu muU muV = (IsFQPLsFeasible c x d u v ∧
    (∀ i : Fin n, 0 ≤ mu i) ∧ (∀ j : Fin m, 0 ≤ muU j) ∧ (∀ j : Fin m, 0 ≤ muV j) ∧
    hadamardProd (x + d) mu = 0 ∧ hadamardProd u muU = 0 ∧ hadamardProd v muV = 0 ∧
    WithLp.toLp 2 (W₀ *ᵥ d.ofLp) - WithLp.toLp 2 ((ncoJacobian c x)ᵀ *ᵥ lam.ofLp) - mu = 0 ∧
    allOnesVec m + lam - muU = 0 ∧ allOnesVec m - lam - muV = 0) := rfl
@[simp, grind =] theorem isFQPLsKKT_iff : IsFQPLsKKT c W₀ x d u v lam mu muU muV ↔
    IsFQPLsFeasible c x d u v ∧ (∀ i : Fin n, 0 ≤ mu i) ∧ (∀ j : Fin m, 0 ≤ muU j) ∧
    (∀ j : Fin m, 0 ≤ muV j) ∧ hadamardProd (x + d) mu = 0 ∧ hadamardProd u muU = 0 ∧
    hadamardProd v muV = 0 ∧
    WithLp.toLp 2 (W₀ *ᵥ d.ofLp) - WithLp.toLp 2 ((ncoJacobian c x)ᵀ *ᵥ lam.ofLp) - mu = 0 ∧
    allOnesVec m + lam - muU = 0 ∧ allOnesVec m - lam - muV = 0 := Iff.rfl

/-- KKT conditions for trust-region `(FQP(x, Δ))`. -/
noncomputable def IsFQPTrKKT : Prop :=
  IsFQPTrFeasible c x Δ d u v ∧ (∀ i : Fin n, 0 ≤ mu i) ∧ (∀ j : Fin m, 0 ≤ muU j) ∧
    (∀ j : Fin m, 0 ≤ muV j) ∧ (∀ i : Fin n, 0 ≤ nuPos i) ∧ (∀ i : Fin n, 0 ≤ nuNeg i) ∧
    hadamardProd (x + d) mu = 0 ∧ hadamardProd u muU = 0 ∧ hadamardProd v muV = 0 ∧
    (∀ i : Fin n, nuPos i * (d i - Δ) = 0) ∧ (∀ i : Fin n, nuNeg i * (-d i - Δ) = 0) ∧
    WithLp.toLp 2 (W₀ *ᵥ d.ofLp) - WithLp.toLp 2 ((ncoJacobian c x)ᵀ *ᵥ lam.ofLp) - mu +
      (nuPos - nuNeg) = 0 ∧ allOnesVec m + lam - muU = 0 ∧ allOnesVec m - lam - muV = 0
theorem isFQPTrKKT_def : IsFQPTrKKT c W₀ x Δ d u v lam mu muU muV nuPos nuNeg =
    (IsFQPTrFeasible c x Δ d u v ∧ (∀ i : Fin n, 0 ≤ mu i) ∧ (∀ j : Fin m, 0 ≤ muU j) ∧
      (∀ j : Fin m, 0 ≤ muV j) ∧ (∀ i : Fin n, 0 ≤ nuPos i) ∧ (∀ i : Fin n, 0 ≤ nuNeg i) ∧
      hadamardProd (x + d) mu = 0 ∧ hadamardProd u muU = 0 ∧ hadamardProd v muV = 0 ∧
      (∀ i : Fin n, nuPos i * (d i - Δ) = 0) ∧ (∀ i : Fin n, nuNeg i * (-d i - Δ) = 0) ∧
      WithLp.toLp 2 (W₀ *ᵥ d.ofLp) - WithLp.toLp 2 ((ncoJacobian c x)ᵀ *ᵥ lam.ofLp) - mu +
        (nuPos - nuNeg) = 0 ∧ allOnesVec m + lam - muU = 0 ∧ allOnesVec m - lam - muV = 0) :=
  rfl
@[simp, grind =] theorem isFQPTrKKT_iff : IsFQPTrKKT c W₀ x Δ d u v lam mu muU muV nuPos nuNeg ↔
    IsFQPTrFeasible c x Δ d u v ∧ (∀ i : Fin n, 0 ≤ mu i) ∧ (∀ j : Fin m, 0 ≤ muU j) ∧
      (∀ j : Fin m, 0 ≤ muV j) ∧ (∀ i : Fin n, 0 ≤ nuPos i) ∧ (∀ i : Fin n, 0 ≤ nuNeg i) ∧
      hadamardProd (x + d) mu = 0 ∧ hadamardProd u muU = 0 ∧ hadamardProd v muV = 0 ∧
      (∀ i : Fin n, nuPos i * (d i - Δ) = 0) ∧ (∀ i : Fin n, nuNeg i * (-d i - Δ) = 0) ∧
      WithLp.toLp 2 (W₀ *ᵥ d.ofLp) - WithLp.toLp 2 ((ncoJacobian c x)ᵀ *ᵥ lam.ofLp) - mu +
        (nuPos - nuNeg) = 0 ∧ allOnesVec m + lam - muU = 0 ∧ allOnesVec m - lam - muV = 0 :=
  Iff.rfl
end Defs

/-- Any solution of the feasibility restoration problem that is infeasible for `(NCO)` has strictly
positive constraint violation. -/
theorem ncoInfeasibility_pos_of_isFeasibilityProblemSol_not_feasible
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hsol : IsFeasibilityProblemSol c x)
    (hnf : ¬ IsNCOFeasible c x) :
    0 < ncoInfeasibility c x := by
  have hc_ne : c x ≠ 0 := fun hc0 ↦
    hnf ((isNCOFeasible_iff c x).2 ⟨hc0, (mem_nonnegOrthant_iff x).1 hsol.1⟩)
  exact lt_of_le_of_ne (ncoInfeasibility_nonneg c x) fun h0 ↦
    hc_ne ((ncoInfeasibility_eq_zero_iff c x).1 h0.symm)

theorem IsFQPLsOpt.feasible {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₀ : Matrix (Fin n) (Fin n) ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    {u v : EuclideanSpace ℝ (Fin m)} (h : IsFQPLsOpt c W₀ x d u v) :
    IsFQPLsFeasible c x d u v := h.1
theorem IsFQPLsOpt.le_of_feasible {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₀ : Matrix (Fin n) (Fin n) ℝ} {x d d' : EuclideanSpace ℝ (Fin n)}
    {u v u' v' : EuclideanSpace ℝ (Fin m)} (h : IsFQPLsOpt c W₀ x d u v)
    (h' : IsFQPLsFeasible c x d' u' v') : fqpObj W₀ d u v ≤ fqpObj W₀ d' u' v' := h.2 d' u' v' h'
theorem IsFQPTrOpt.feasible {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₀ : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    {d : EuclideanSpace ℝ (Fin n)} {u v : EuclideanSpace ℝ (Fin m)}
    (h : IsFQPTrOpt c W₀ x Δ d u v) : IsFQPTrFeasible c x Δ d u v := h.1
theorem IsFQPTrOpt.le_of_feasible {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₀ : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    {d d' : EuclideanSpace ℝ (Fin n)} {u v u' v' : EuclideanSpace ℝ (Fin m)}
    (h : IsFQPTrOpt c W₀ x Δ d u v) (h' : IsFQPTrFeasible c x Δ d' u' v') :
    fqpObj W₀ d u v ≤ fqpObj W₀ d' u' v' := h.2 d' u' v' h'

section Elastic
variable (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))

/-- Elastic positive part `u₀ = max c(x) 0` for `(FQP)` at `d = 0`. -/
def fqpElasticPosPart : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦ max (c x j) 0
theorem fqpElasticPosPart_def :
    fqpElasticPosPart c x = WithLp.toLp 2 fun j ↦ max (c x j) 0 := rfl
@[simp, grind =] theorem fqpElasticPosPart_apply (j : Fin m) :
    fqpElasticPosPart c x j = max (c x j) 0 := rfl

/-- Elastic negative part `v₀ = max (-c(x)) 0` for `(FQP)` at `d = 0`. -/
def fqpElasticNegPart : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun j ↦ max (-(c x j)) 0
theorem fqpElasticNegPart_def :
    fqpElasticNegPart c x = WithLp.toLp 2 fun j ↦ max (-(c x j)) 0 := rfl
@[simp, grind =] theorem fqpElasticNegPart_apply (j : Fin m) :
    fqpElasticNegPart c x j = max (-(c x j)) 0 := rfl
end Elastic

/-- At `d = 0`, `(0, fqpElasticPosPart c x, fqpElasticNegPart c x)` evaluates `fqpObj W₀` to
`ncoInfeasibility c x = ‖c(x)‖₁`. -/
theorem fqpObj_zero_elastic (W₀ : Matrix (Fin n) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    fqpObj W₀ 0 (fqpElasticPosPart c x) (fqpElasticNegPart c x) = ncoInfeasibility c x := by
  rw [fqpObj_apply, ncoInfeasibility_def, l1VecNorm_def]
  simp only [WithLp.ofLp_zero, mulVec_zero, dotProduct_zero, mul_zero, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [fqpElasticPosPart_apply, fqpElasticNegPart_apply]
  rcases le_total (c x j) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), abs_of_nonpos h, zero_add]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), abs_of_nonneg h, add_zero]

/-- Line-search `(FQP(x))` is unconditionally feasible for every `x ∈ nonnegOrthant n`. -/
theorem isFQPLsFeasible_zero_elastic {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) :
    IsFQPLsFeasible c x 0 (fqpElasticPosPart c x) (fqpElasticNegPart c x) := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_, fun j ↦ le_max_right _ _, fun j ↦ le_max_right _ _⟩
  · simp only [inner_zero_right, add_zero, fqpElasticPosPart_apply, fqpElasticNegPart_apply]
    rcases le_total (c x j) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  · simpa using (mem_nonnegOrthant_iff x).1 hx i

/-- Trust-region `(FQP(x, Δ))` is unconditionally feasible for every `x ∈ nonnegOrthant n` and
`0 ≤ Δ`. -/
theorem isFQPTrFeasible_zero_elastic {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    IsFQPTrFeasible c x Δ 0 (fqpElasticPosPart c x) (fqpElasticNegPart c x) :=
  ⟨isFQPLsFeasible_zero_elastic hx,
    by rwa [(linfVecNorm_eq_zero_iff (0 : EuclideanSpace ℝ (Fin n))).2 rfl]⟩

private def fqpQuadMat (W₀ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin m ⊕ Fin m) (Fin n ⊕ Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun a b ↦ match a, b with | Sum.inl i, Sum.inl k => W₀ i k | _, _ => 0
private def fqpGradVec (n m : ℕ) : Fin n ⊕ Fin m ⊕ Fin m → ℝ
  | Sum.inl _ => 0 | Sum.inr _ => 1
private def fqpPack (d : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin m)) :
    Fin n ⊕ Fin m ⊕ Fin m → ℝ
  | Sum.inl i => d i | Sum.inr (Sum.inl j) => u j | Sum.inr (Sum.inr j) => v j
private lemma fqpPack_split (z : Fin n ⊕ Fin m ⊕ Fin m → ℝ) :
    z = fqpPack (WithLp.toLp 2 fun i ↦ z (Sum.inl i))
      (WithLp.toLp 2 fun j ↦ z (Sum.inr (Sum.inl j)))
      (WithLp.toLp 2 fun j ↦ z (Sum.inr (Sum.inr j))) := by ext k; rcases k with i | j | j <;> rfl
private lemma qpObj_fqpQuadMat (W₀ : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin m)) :
    qpObj (fqpQuadMat W₀) (fqpGradVec n m) (fqpPack d u v) = fqpObj W₀ d u v := by
  rw [qpObj_def, fqpObj_apply]
  have hlin : fqpGradVec n m ⬝ᵥ fqpPack d u v = (∑ j : Fin m, u j) + (∑ j : Fin m, v j) := by
    simp [dotProduct, Fintype.sum_sum_type, fqpGradVec, fqpPack]
  have hquad : fqpPack d u v ⬝ᵥ (fqpQuadMat W₀ *ᵥ fqpPack d u v) = d.ofLp ⬝ᵥ (W₀ *ᵥ d.ofLp) := by
    simp [dotProduct, mulVec, Fintype.sum_sum_type, fqpQuadMat, fqpPack]
  rw [hlin, hquad]; ring
private lemma isSymm_fqpQuadMat {W₀ : Matrix (Fin n) (Fin n) ℝ} (hW : W₀.IsSymm) :
    (fqpQuadMat (m := m) W₀).IsSymm := by
  ext a b; rcases a with i | j | j <;> rcases b with k | l | l <;>
    simp only [transpose_apply, fqpQuadMat, Matrix.of_apply]
  exact congr_fun (congr_fun hW.eq i) k

private noncomputable def fqpLsMat (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m ⊕ Fin m ⊕ Fin n ⊕ Fin m ⊕ Fin m) (Fin n ⊕ Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun r k ↦ match r, k with
    | Sum.inl j, Sum.inl i => ncoJacobian c x j i
    | Sum.inl j, Sum.inr (Sum.inl j') => if j' = j then -1 else 0
    | Sum.inl j, Sum.inr (Sum.inr j') => if j' = j then 1 else 0
    | Sum.inr (Sum.inl j), Sum.inl i => -(ncoJacobian c x j i)
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inl j') => if j' = j then 1 else 0
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr j') => if j' = j then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl i)), Sum.inl i' => if i' = i then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr _ => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))), Sum.inr (Sum.inl j') => if j' = j then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), _ => 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr j))), Sum.inr (Sum.inr j') => if j' = j then -1 else 0
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))), _ => 0

private def fqpLsRhs (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Fin m ⊕ Fin m ⊕ Fin n ⊕ Fin m ⊕ Fin m → ℝ
  | Sum.inl j => -(c x j) | Sum.inr (Sum.inl j) => c x j
  | Sum.inr (Sum.inr (Sum.inl i)) => x i | Sum.inr (Sum.inr (Sum.inr _)) => 0

private lemma isQPFeasible_fqpLsMat_iff (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin m)) :
    IsQPFeasible (fqpLsMat c x) (fqpLsRhs c x) (fqpPack d u v) ↔ IsFQPLsFeasible c x d u v := by
  have hm1 : ∀ j, (fqpLsMat c x *ᵥ fqpPack d u v) (Sum.inl j) =
      ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ - u j + v j := fun j ↦ by
    rw [← ncoJacobian_mulVec_eq_inner]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, fqpLsMat, Matrix.of_apply, fqpPack,
      ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  have hm2 : ∀ j, (fqpLsMat c x *ᵥ fqpPack d u v) (Sum.inr (Sum.inl j)) =
      -(⟪∇ (fun y ↦ c y j) x, d⟫_ℝ - u j + v j) := fun j ↦ by
    rw [← ncoJacobian_mulVec_eq_inner]
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, fqpLsMat, Matrix.of_apply, fqpPack,
      ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]; ring
  have hmd : ∀ i, (fqpLsMat c x *ᵥ fqpPack d u v) (Sum.inr (Sum.inr (Sum.inl i))) = -(d i) :=
    fun i ↦ by simp [mulVec, dotProduct, Fintype.sum_sum_type, fqpLsMat, fqpPack]
  have hmu : ∀ j, (fqpLsMat c x *ᵥ fqpPack d u v)
      (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = -(u j) :=
    fun j ↦ by simp [mulVec, dotProduct, Fintype.sum_sum_type, fqpLsMat, fqpPack]
  have hmv : ∀ j, (fqpLsMat c x *ᵥ fqpPack d u v)
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))) = -(v j) :=
    fun j ↦ by simp [mulVec, dotProduct, Fintype.sum_sum_type, fqpLsMat, fqpPack]
  rw [isQPFeasible_iff, isFQPLsFeasible_iff]
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩, fun ⟨he, hd, hu, hv⟩ r ↦ ?_⟩
  · have a := h (Sum.inl j); rw [hm1] at a; have b := h (Sum.inr (Sum.inl j)); rw [hm2] at b
    change _ ≤ -(c x j) at a; change -(_) ≤ c x j at b; linarith
  · have c₃ := h (Sum.inr (Sum.inr (Sum.inl i))); rw [hmd] at c₃
    change -(d i) ≤ x i at c₃; linarith
  · have d₄ := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))); rw [hmu] at d₄
    change -(u j) ≤ 0 at d₄; linarith
  · have e₅ := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))); rw [hmv] at e₅
    change -(v j) ≤ 0 at e₅; linarith
  · rcases r with j | j | i | j | j
    · rw [hm1]; change _ ≤ -(c x j); linarith [he j]
    · rw [hm2]; change -(_) ≤ c x j; linarith [he j]
    · rw [hmd]; change -(d i) ≤ x i; linarith [hd i]
    · rw [hmu]; change -(u j) ≤ 0; linarith [hu j]
    · rw [hmv]; change -(v j) ≤ 0; linarith [hv j]

private noncomputable def fqpTrMat (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix ((Fin m ⊕ Fin m ⊕ Fin n ⊕ Fin m ⊕ Fin m) ⊕ Fin n ⊕ Fin n) (Fin n ⊕ Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun r k ↦ match r, k with
    | Sum.inl r₀, k => fqpLsMat c x r₀ k
    | Sum.inr (Sum.inl i), Sum.inl i' => if i' = i then 1 else 0
    | Sum.inr (Sum.inl _), Sum.inr _ => 0
    | Sum.inr (Sum.inr i), Sum.inl i' => if i' = i then -1 else 0
    | Sum.inr (Sum.inr _), Sum.inr _ => 0

private def fqpTrRhs (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    (Fin m ⊕ Fin m ⊕ Fin n ⊕ Fin m ⊕ Fin m) ⊕ Fin n ⊕ Fin n → ℝ
  | Sum.inl r₀ => fqpLsRhs c x r₀ | Sum.inr _ => Δ

private lemma isQPFeasible_fqpTrMat_iff {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (d : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin m)) :
    IsQPFeasible (fqpTrMat c x) (fqpTrRhs c x Δ) (fqpPack d u v) ↔
      IsFQPTrFeasible c x Δ d u v := by
  rw [isQPFeasible_iff, isFQPTrFeasible_iff]
  refine ⟨fun h ↦ ⟨(isQPFeasible_fqpLsMat_iff c x d u v).1 fun r₀ ↦ ?_, ?_⟩,
    fun ⟨hls, hlinf⟩ r ↦ ?_⟩
  · simpa [fqpTrMat, fqpTrRhs, mulVec, dotProduct] using h (Sum.inl r₀)
  · rw [linfVecNorm_le_iff]; refine ⟨hΔ, fun i ↦ abs_le.2 ⟨?_, ?_⟩⟩
    · have hn : -(d i) ≤ Δ := by
        simpa [fqpTrMat, fqpTrRhs, mulVec, dotProduct, Fintype.sum_sum_type, fqpPack] using
          h (Sum.inr (Sum.inr i))
      linarith
    · simpa [fqpTrMat, fqpTrRhs, mulVec, dotProduct, Fintype.sum_sum_type, fqpPack] using
        h (Sum.inr (Sum.inl i))
  · have hls' := (isQPFeasible_fqpLsMat_iff c x d u v).2 hls
    rcases r with r₀ | i | i
    · simpa [fqpTrMat, fqpTrRhs, mulVec, dotProduct] using hls' r₀
    · simpa [fqpTrMat, fqpTrRhs, mulVec, dotProduct, Fintype.sum_sum_type, fqpPack] using
        (abs_le.1 ((abs_apply_le_linfVecNorm d i).trans hlinf)).2
    · simpa [fqpTrMat, fqpTrRhs, mulVec, dotProduct, Fintype.sum_sum_type, fqpPack] using
        neg_le_of_neg_le (abs_le.1 ((abs_apply_le_linfVecNorm d i).trans hlinf)).1

/-- Frank–Wolfe attainment for line-search `(FQP(x))`: for any `x ∈ nonnegOrthant n` and any
positive semidefinite `W₀`, `(FQP(x))` attains a global minimum `(d, u, v)`. -/
theorem exists_isFQPLsOpt (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {W₀ : Matrix (Fin n) (Fin n) ℝ} (hW : W₀.PosSemidef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) :
    ∃ (d : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin m)),
      IsFQPLsOpt c W₀ x d u v := by
  have hfeas0 : ∃ z₀, IsQPFeasible (fqpLsMat c x) (fqpLsRhs c x) z₀ :=
    ⟨fqpPack 0 (fqpElasticPosPart c x) (fqpElasticNegPart c x),
      (isQPFeasible_fqpLsMat_iff c x 0 _ _).2 (isFQPLsFeasible_zero_elastic hx)⟩
  have hbdd : BddBelow (qpObj (fqpQuadMat W₀) (fqpGradVec n m) ''
      qpFeasibleSet (fqpLsMat c x) (fqpLsRhs c x)) := by
    refine ⟨0, ?_⟩; rintro _ ⟨z, hz, rfl⟩; rw [fqpPack_split z] at hz ⊢
    rw [qpObj_fqpQuadMat, fqpObj_apply]; have hf := (isQPFeasible_fqpLsMat_iff c x _ _ _).1 hz
    let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ z (Sum.inl i)
    have hq : 0 ≤ d.ofLp ⬝ᵥ (W₀ *ᵥ d.ofLp) := by simpa using hW.dotProduct_mulVec_nonneg d.ofLp
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hf.2.2.1 j,
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hf.2.2.2 j]
  obtain ⟨z, hz⟩ := exists_isQPPrimalOpt_of_bddBelow (fqpQuadMat W₀) (fqpGradVec n m)
    (fqpLsMat c x) (fqpLsRhs c x) hfeas0 hbdd
  rw [fqpPack_split z] at hz
  refine ⟨_, _, _, (isQPFeasible_fqpLsMat_iff c x _ _ _).1 hz.feasible, fun d' u' v' h' ↦ ?_⟩
  simpa [qpObj_fqpQuadMat] using hz.le_of_feasible ((isQPFeasible_fqpLsMat_iff c x d' u' v').2 h')

/-- Frank–Wolfe attainment for trust-region `(FQP(x, Δ))`: for `x ∈ nonnegOrthant n`, `0 ≤ Δ`,
and arbitrary `W₀`, `(FQP(x, Δ))` attains a global minimum `(d, u, v)`. -/
theorem exists_isFQPTrOpt (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (W₀ : Matrix (Fin n) (Fin n) ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ (d : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin m)),
      IsFQPTrOpt c W₀ x Δ d u v := by
  have hfeas0 : ∃ z₀, IsQPFeasible (fqpTrMat c x) (fqpTrRhs c x Δ) z₀ :=
    ⟨fqpPack 0 (fqpElasticPosPart c x) (fqpElasticNegPart c x),
      (isQPFeasible_fqpTrMat_iff hΔ 0 _ _).2 (isFQPTrFeasible_zero_elastic hx hΔ)⟩
  have hbdd : BddBelow (qpObj (fqpQuadMat W₀) (fqpGradVec n m) ''
      qpFeasibleSet (fqpTrMat c x) (fqpTrRhs c x Δ)) := by
    refine ⟨-(1 / 2 : ℝ) * (‖W₀‖ * ((n : ℝ) * Δ ^ 2)), ?_⟩
    rintro _ ⟨z, hz, rfl⟩; rw [fqpPack_split z] at hz ⊢; rw [qpObj_fqpQuadMat, fqpObj_apply]
    have hf := (isQPFeasible_fqpTrMat_iff hΔ _ _ _).1 hz
    let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ z (Sum.inl i)
    have hq_lb : -(‖W₀‖ * ((n : ℝ) * Δ ^ 2)) ≤ d.ofLp ⬝ᵥ (W₀ *ᵥ d.ofLp) :=
      (abs_le.1 ((abs_dotProduct_mulVec_self_le_l2OpNorm W₀ d).trans (mul_le_mul_of_nonneg_left
        ((norm_sq_le_card_mul_linfVecNorm_sq d).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (linfVecNorm_nonneg d) hf.2 2) (Nat.cast_nonneg n)))
        (norm_nonneg W₀)))).1
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hf.1.2.2.1 j,
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ hf.1.2.2.2 j]
  obtain ⟨z, hz⟩ := exists_isQPPrimalOpt_of_bddBelow (fqpQuadMat W₀) (fqpGradVec n m)
    (fqpTrMat c x) (fqpTrRhs c x Δ) hfeas0 hbdd
  rw [fqpPack_split z] at hz
  refine ⟨_, _, _, (isQPFeasible_fqpTrMat_iff hΔ _ _ _).1 hz.feasible, fun d' u' v' h' ↦ ?_⟩
  simpa [qpObj_fqpQuadMat] using hz.le_of_feasible ((isQPFeasible_fqpTrMat_iff hΔ d' u' v').2 h')

/-- Existence of `(FQP(x, Δ))` KKT multipliers at any primal minimizer (`W₀.IsSymm`). -/
theorem exists_isFQPTrKKT_of_opt {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₀ : Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)} {Δ : ℝ}
    {d : EuclideanSpace ℝ (Fin n)} {u v : EuclideanSpace ℝ (Fin m)}
    (hW : W₀.IsSymm) (hopt : IsFQPTrOpt c W₀ x Δ d u v) :
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n))
      (muU muV : EuclideanSpace ℝ (Fin m)) (nuPos nuNeg : EuclideanSpace ℝ (Fin n)),
      IsFQPTrKKT c W₀ x Δ d u v lam mu muU muV nuPos nuNeg := by
  have hΔ : 0 ≤ Δ := (linfVecNorm_nonneg d).trans hopt.feasible.2
  have hqp_opt : IsQPPrimalOpt (fqpQuadMat W₀) (fqpGradVec n m)
      (fqpTrMat c x) (fqpTrRhs c x Δ) (fqpPack d u v) :=
    isQPPrimalOpt_iff.2 ⟨(isQPFeasible_fqpTrMat_iff hΔ d u v).2 hopt.feasible, fun z hz ↦ by
      rw [fqpPack_split z] at hz ⊢; rw [qpObj_fqpQuadMat, qpObj_fqpQuadMat]
      exact hopt.le_of_feasible ((isQPFeasible_fqpTrMat_iff hΔ _ _ _).1 hz)⟩
  obtain ⟨nu, hnu⟩ := exists_isQPKKT_of_isQPPrimalOpt (isSymm_fqpQuadMat hW) hqp_opt
  let lam : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun j ↦ nu (Sum.inl (Sum.inr (Sum.inl j))) - nu (Sum.inl (Sum.inl j))
  let mu : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ nu (Sum.inl (Sum.inr (Sum.inr (Sum.inl i))))
  let muU : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun j ↦ nu (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
  let muV : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun j ↦ nu (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))))
  let nuPos : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ nu (Sum.inr (Sum.inl i))
  let nuNeg : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ nu (Sum.inr (Sum.inr i))
  refine ⟨lam, mu, muU, muV, nuPos, nuNeg, hopt.feasible,
    fun i ↦ hnu.lam_nonneg (Sum.inl (Sum.inr (Sum.inr (Sum.inl i)))),
    fun j ↦ hnu.lam_nonneg (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))),
    fun j ↦ hnu.lam_nonneg (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr j))))),
    fun i ↦ hnu.lam_nonneg (Sum.inr (Sum.inl i)),
    fun i ↦ hnu.lam_nonneg (Sum.inr (Sum.inr i)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hadamardProd_eq_zero_iff]; intro i
    have hci : mu i * (-(d i) - x i) = 0 := by
      simpa [fqpTrMat, fqpLsMat, fqpTrRhs, fqpLsRhs, mulVec, dotProduct, Fintype.sum_sum_type,
        fqpPack] using hnu.comp_slack (Sum.inl (Sum.inr (Sum.inr (Sum.inl i))))
    rcases mul_eq_zero.1 hci with h | h; · simp [h]
    · have hxd : x.ofLp i + d.ofLp i = 0 := by linarith
      simp [hxd]
  · rw [hadamardProd_eq_zero_iff]; intro j
    have hci : muU j * (-(u j)) = 0 := by
      simpa [fqpTrMat, fqpLsMat, fqpTrRhs, fqpLsRhs, mulVec, dotProduct, Fintype.sum_sum_type,
        fqpPack] using hnu.comp_slack (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))))
    rw [mul_comm]; simpa [mul_neg, neg_eq_zero] using hci
  · rw [hadamardProd_eq_zero_iff]; intro j
    have hci : muV j * (-(v j)) = 0 := by
      simpa [fqpTrMat, fqpLsMat, fqpTrRhs, fqpLsRhs, mulVec, dotProduct, Fintype.sum_sum_type,
        fqpPack] using hnu.comp_slack (Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr j)))))
    rw [mul_comm]; simpa [mul_neg, neg_eq_zero] using hci
  · intro i; simpa [fqpTrMat, fqpTrRhs, mulVec, dotProduct, Fintype.sum_sum_type, fqpPack] using
      hnu.comp_slack (Sum.inr (Sum.inl i))
  · intro i; simpa [fqpTrMat, fqpTrRhs, mulVec, dotProduct, Fintype.sum_sum_type, fqpPack] using
      hnu.comp_slack (Sum.inr (Sum.inr i))
  · ext i; have hst := congr_fun hnu.stationarity (Sum.inl i)
    have hq : (fqpQuadMat W₀ *ᵥ fqpPack d u v) (Sum.inl i) = (W₀ *ᵥ d.ofLp) i := by
      simp [mulVec, dotProduct, Fintype.sum_sum_type, fqpQuadMat, fqpPack]
    have htr : ((fqpTrMat c x)ᵀ *ᵥ nu) (Sum.inl i) =
        -((ncoJacobian c x)ᵀ *ᵥ lam.ofLp) i - mu i + (nuPos i - nuNeg i) := by
      simp only [mulVec, dotProduct, transpose_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [fqpTrMat, fqpLsMat, Matrix.of_apply, ite_mul, one_mul, neg_mul, zero_mul,
        Finset.sum_const_zero, add_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ncoJacobian_apply, lam, mu, nuPos, nuNeg]
      have heq : (∑ j : Fin m, (∇ (fun y ↦ c y j) x) i * nu (Sum.inl (Sum.inl j))) +
          (∑ j : Fin m, -((∇ (fun y ↦ c y j) x) i * nu (Sum.inl (Sum.inr (Sum.inl j))))) =
          -(∑ j : Fin m, (∇ (fun y ↦ c y j) x) i *
            (nu (Sum.inl (Sum.inr (Sum.inl j))) - nu (Sum.inl (Sum.inl j)))) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith [heq]
    change (0 : ℝ) + (fqpQuadMat W₀ *ᵥ fqpPack d u v) (Sum.inl i) +
      ((fqpTrMat c x)ᵀ *ᵥ nu) (Sum.inl i) = 0 at hst
    rw [hq, htr] at hst
    change (W₀ *ᵥ d.ofLp) i - ((ncoJacobian c x)ᵀ *ᵥ lam.ofLp) i - mu i + (nuPos i - nuNeg i) = 0
    linarith
  · ext j; have hst := congr_fun hnu.stationarity (Sum.inr (Sum.inl j))
    have hq : (fqpQuadMat W₀ *ᵥ fqpPack d u v) (Sum.inr (Sum.inl j)) = 0 := by
      simp [mulVec, dotProduct, fqpQuadMat]
    have htr : ((fqpTrMat c x)ᵀ *ᵥ nu) (Sum.inr (Sum.inl j)) = lam j - muU j := by
      simp only [mulVec, dotProduct, transpose_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [fqpTrMat, fqpLsMat, lam, muU]; ring
    change (1 : ℝ) + (fqpQuadMat W₀ *ᵥ fqpPack d u v) (Sum.inr (Sum.inl j)) +
      ((fqpTrMat c x)ᵀ *ᵥ nu) (Sum.inr (Sum.inl j)) = 0 at hst
    rw [hq, htr] at hst; change (1 : ℝ) + lam j - muU j = 0; linarith
  · ext j; have hst := congr_fun hnu.stationarity (Sum.inr (Sum.inr j))
    have hq : (fqpQuadMat W₀ *ᵥ fqpPack d u v) (Sum.inr (Sum.inr j)) = 0 := by
      simp [mulVec, dotProduct, fqpQuadMat]
    have htr : ((fqpTrMat c x)ᵀ *ᵥ nu) (Sum.inr (Sum.inr j)) = -lam j - muV j := by
      simp only [mulVec, dotProduct, transpose_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [fqpTrMat, fqpLsMat, lam, muV]; ring
    change (1 : ℝ) + (fqpQuadMat W₀ *ᵥ fqpPack d u v) (Sum.inr (Sum.inr j)) +
      ((fqpTrMat c x)ᵀ *ᵥ nu) (Sum.inr (Sum.inr j)) = 0 at hst
    rw [hq, htr] at hst; change (1 : ℝ) - lam j - muV j = 0; linarith

/-- Existence of `(FQP(x))` KKT multipliers at any line-search primal minimizer (`W₀.IsSymm`). -/
theorem exists_isFQPLsKKT_of_opt {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {W₀ : Matrix (Fin n) (Fin n) ℝ} {x d : EuclideanSpace ℝ (Fin n)}
    {u v : EuclideanSpace ℝ (Fin m)} (hW : W₀.IsSymm) (hopt : IsFQPLsOpt c W₀ x d u v) :
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n))
      (muU muV : EuclideanSpace ℝ (Fin m)), IsFQPLsKKT c W₀ x d u v lam mu muU muV := by
  have hlt : linfVecNorm d < linfVecNorm d + 1 := lt_add_one _
  obtain ⟨lam, mu, muU, muV, nuPos, nuNeg, hkkt⟩ := exists_isFQPTrKKT_of_opt hW
    ⟨⟨hopt.feasible, hlt.le⟩, fun d' u' v' h' ↦ hopt.le_of_feasible h'.1⟩
  rw [isFQPTrKKT_iff] at hkkt
  rcases hkkt with ⟨hfeas, hmu, hmuU, hmuV, _, _, hcd, hcu, hcv, hcpos, hcneg, hstd, hstu, hstv⟩
  have hpos0 : nuPos = 0 := by
    ext i; exact (mul_eq_zero.1 (hcpos i)).resolve_right (sub_ne_zero.2
      (abs_lt.1 ((abs_apply_le_linfVecNorm d i).trans_lt hlt)).2.ne)
  have hneg0 : nuNeg = 0 := by
    ext i; have hlti : -d i < linfVecNorm d + 1 := by
      linarith [(abs_lt.1 ((abs_apply_le_linfVecNorm d i).trans_lt hlt)).1]
    exact (mul_eq_zero.1 (hcneg i)).resolve_right (sub_ne_zero.2 hlti.ne)
  exact ⟨lam, mu, muU, muV, hfeas.1, hmu, hmuU, hmuV, hcd, hcu, hcv,
    by simpa [hpos0, hneg0] using hstd, hstu, hstv⟩

section EqJac
variable (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))

/-- Equality Jacobian `[J(x), -I_m, I_m]` of `(FQP)`. -/
noncomputable def fqpEqJacobian : Matrix (Fin m) (Fin n ⊕ Fin m ⊕ Fin m) ℝ :=
  Matrix.of fun j k ↦ match k with
    | Sum.inl i => ncoJacobian c x j i
    | Sum.inr (Sum.inl j') => if j' = j then -1 else 0
    | Sum.inr (Sum.inr j') => if j' = j then 1 else 0
theorem fqpEqJacobian_def : fqpEqJacobian c x = Matrix.of fun j k ↦ match k with
    | Sum.inl i => ncoJacobian c x j i
    | Sum.inr (Sum.inl j') => if j' = j then -1 else 0
    | Sum.inr (Sum.inr j') => if j' = j then 1 else 0 := rfl
@[simp, grind =] theorem fqpEqJacobian_apply_inl (j : Fin m) (i : Fin n) :
    fqpEqJacobian c x j (Sum.inl i) = ncoJacobian c x j i := rfl
@[simp, grind =] theorem fqpEqJacobian_apply_inr_inl (j j' : Fin m) :
    fqpEqJacobian c x j (Sum.inr (Sum.inl j')) = if j' = j then -1 else 0 := rfl
@[simp, grind =] theorem fqpEqJacobian_apply_inr_inr (j j' : Fin m) :
    fqpEqJacobian c x j (Sum.inr (Sum.inr j')) = if j' = j then 1 else 0 := rfl

/-- Evaluating `[J(x), -I_m, I_m] *ᵥ (d, u, v)` yields `⟪∇c_j(x), d⟫_ℝ - u_j + v_j`. -/
theorem fqpEqJacobian_mulVec_apply (d : EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (fqpEqJacobian c x *ᵥ Sum.elim d.ofLp (Sum.elim u.ofLp v.ofLp)) j =
      ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ - u j + v j := by
  rw [← ncoJacobian_mulVec_eq_inner]
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, fqpEqJacobian_apply_inl,
    fqpEqJacobian_apply_inr_inl, fqpEqJacobian_apply_inr_inr, Sum.elim_inl, Sum.elim_inr,
    ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- The rows of `[J(x), -I_m, I_m]` are unconditionally linearly independent. -/
theorem linearIndependent_fqpEqJacobian : LinearIndependent ℝ (fqpEqJacobian c x) := by
  let rows : Fin m → (Fin n ⊕ Fin m ⊕ Fin m → ℝ) := fqpEqJacobian c x
  change LinearIndependent ℝ rows; rw [Fintype.linearIndependent_iff]
  intro a ha j₀; simpa [rows, Finset.sum_apply] using congr_fun ha (Sum.inr (Sum.inr j₀))

/-- The linear map `(fqpEqJacobian c x).mulVecLin` is unconditionally surjective. -/
theorem range_mulVecLin_fqpEqJacobian : LinearMap.range (fqpEqJacobian c x).mulVecLin = ⊤ := by
  rw [eq_top_iff]; intro y _; refine ⟨Sum.elim 0 (Sum.elim 0 y), ?_⟩
  ext j; simp [mulVec, dotProduct, Fintype.sum_sum_type]
end EqJac
end FeasibilityRestoration

/-! ### 5. Algorithms 3–5 & `Uno` Termination (`03:14-32`, `04:71-184`, `06:18,42-76`) -/

section AlgorithmsAndTermination

/-- Phase-switch rule: `.optimality` stays `.optimality` iff the optimality subproblem is feasible,
switching to `.restoration` otherwise. -/
noncomputable def directionPhaseAfterSwitch (phase : FunnelPhase) (subFeas : Prop) :
    FunnelPhase := by
  classical
  exact match phase with
    | .optimality => if subFeas then .optimality else .restoration
    | .restoration => .restoration
theorem directionPhaseAfterSwitch_def (phase : FunnelPhase) (subFeas : Prop) [Decidable subFeas] :
    directionPhaseAfterSwitch phase subFeas = match phase with
      | .optimality => if subFeas then .optimality else .restoration
      | .restoration => .restoration := by
  classical
  cases phase
  · by_cases h : subFeas <;> simp [directionPhaseAfterSwitch, h]
  · rfl
@[simp, grind =] theorem directionPhaseAfterSwitch_restoration (subFeas : Prop) :
    directionPhaseAfterSwitch .restoration subFeas = .restoration := rfl
theorem directionPhaseAfterSwitch_optimality_of_feasible {subFeas : Prop} (h : subFeas) :
    directionPhaseAfterSwitch .optimality subFeas = .optimality := by
  classical
  simp [directionPhaseAfterSwitch, h]
theorem directionPhaseAfterSwitch_optimality_of_infeasible {subFeas : Prop} (h : ¬ subFeas) :
    directionPhaseAfterSwitch .optimality subFeas = .restoration := by
  classical
  simp [directionPhaseAfterSwitch, h]
theorem directionPhaseAfterSwitch_eq_restoration_iff (phase : FunnelPhase) (subFeas : Prop) :
    directionPhaseAfterSwitch phase subFeas = .restoration ↔ phase = .restoration ∨ ¬ subFeas := by
  classical
  cases phase <;> simp [directionPhaseAfterSwitch]

variable {n m : ℕ}

/-- Every `(TR-QP)`-feasible step keeps `x + d ∈ nonnegOrthant n`. -/
theorem add_mem_nonnegOrthant_of_isTRQPFeasible
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x d : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} (h : IsTRQPFeasible c x Δ d) :
    x + d ∈ nonnegOrthant n := (mem_nonnegOrthant_iff _).2 h.1.2
/-- Every `(FQP(x, Δ))`-feasible step keeps `x + d ∈ nonnegOrthant n`. -/
theorem add_mem_nonnegOrthant_of_isFQPTrFeasible
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x d : EuclideanSpace ℝ (Fin n)} {Δ : ℝ} {u v : EuclideanSpace ℝ (Fin m)}
    (h : IsFQPTrFeasible c x Δ d u v) :
    x + d ∈ nonnegOrthant n := (mem_nonnegOrthant_iff _).2 h.1.2.1
/-- Backtracking trial points `x + lsStepSize l • d` remain in `nonnegOrthant n`. -/
theorem add_lsStepSize_smul_mem_nonnegOrthant {x d : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hxd : x + d ∈ nonnegOrthant n) (l : ℕ) :
    x + lsStepSize l • d ∈ nonnegOrthant n :=
  add_smul_mem_nonnegOrthant hx hxd (lsStepSize_pos l).le (lsStepSize_le_one l)
/-- All iterates of step-update sequences remain in `nonnegOrthant n`. -/
theorem mem_nonnegOrthant_seq {x d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (hx0 : x 0 ∈ nonnegOrthant n) (hstep : ∀ k, x (k + 1) = x k + α k • d k)
    (hα : ∀ k, 0 ≤ α k ∧ α k ≤ 1) (hxd : ∀ k, x k + d k ∈ nonnegOrthant n) :
    ∀ k, x k ∈ nonnegOrthant n := by
  intro k; induction k with
  | zero => exact hx0
  | succ k ih => rw [hstep k]; exact add_smul_mem_nonnegOrthant ih (hxd k) (hα k).1 (hα k).2

/-- Accepted `(TR-QP)` optimality-phase steps preserve `nonnegOrthant n`, `0 < τ k`,
and `funnelViolation c (x k) ≤ τ k`. -/
theorem funnelInvariant_of_optimality_tr_seq
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {W₁ : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {τ Δ : ℕ → ℝ} {β δ σ κ τBar κBar : ℝ}
    (hκ₀ : 0 < κ) (hκ₁ : κ ≤ 1) (hτBar : 0 < τBar) (hκBar : 1 ≤ κBar)
    (hx0 : x 0 ∈ nonnegOrthant n)
    (hτ0 : τ 0 = funnelInitWidth τBar κBar (funnelViolation (fun j y ↦ c y j) (x 0)))
    (hopt : ∀ k, IsTRQPPrimalOpt f c (W₁ k) (x k) (Δ k) (d k))
    (hx_step : ∀ k, x (k + 1) = x k + d k)
    (h_acc : ∀ k, funnelOptimalityAccepted β δ σ (τ k) (funnelViolation (fun j y ↦ c y j) (x k))
      (funnelViolation (fun j y ↦ c y j) (x (k + 1))) (funnelPredObjRed f (W₁ k) (x k) (d k))
      (funnelActualObjRed f (x k) (d k)))
    (h_f_width : ∀ k, funnelSwitching δ (funnelPredObjRed f (W₁ k) (x k) (d k))
      (funnelViolation (fun j y ↦ c y j) (x k)) → τ (k + 1) = τ k)
    (h_h_width : ∀ k, ¬ funnelSwitching δ (funnelPredObjRed f (W₁ k) (x k) (d k))
      (funnelViolation (fun j y ↦ c y j) (x k)) →
      τ (k + 1) = funnelUpdateWidth κ (τ k) (funnelViolation (fun j y ↦ c y j) (x (k + 1)))) :
    ∀ k, x k ∈ nonnegOrthant n ∧ 0 < τ k ∧ funnelViolation (fun j y ↦ c y j) (x k) ≤ τ k := by
  have hmem := mem_nonnegOrthant_seq hx0 (fun k ↦ by rw [hx_step k, one_smul])
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    (fun k ↦ add_mem_nonnegOrthant_of_isTRQPFeasible (hopt k).feasible)
  exact fun k ↦ ⟨hmem k,
    pos_funnelWidth_of_optimality_accepted_seq hκ₀ hκ₁ hτBar hτ0 h_f_width h_h_width k,
    funnelInvariant_of_optimality_accepted_seq hκ₀.le hκBar hτ0 h_acc h_f_width h_h_width k⟩

/-- Default optimality/feasibility tolerance `10⁻⁶`, max iterations `4000`, unbounded objective
threshold `-10²⁰`, and small-step threshold `10⁻¹⁶` in `Uno`. -/
noncomputable def unoDefaultTol : ℝ := 1 / 1000000
def unoMaxIter : ℕ := 4000
noncomputable def unoUnboundedTol : ℝ := -(10 : ℝ) ^ 20
noncomputable def unoSmallStepTol : ℝ := 1 / 10 ^ 16

section UnoDefs
variable (f : EuclideanSpace ℝ (Fin n) → ℝ)
  (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
  (x : EuclideanSpace ℝ (Fin n)) (u v lam : EuclideanSpace ℝ (Fin m))
  (mu : EuclideanSpace ℝ (Fin n)) (muU muV : EuclideanSpace ℝ (Fin m))
  (Δ fTol smallTol ε : ℝ)

/-- `Uno` KKT termination criterion. -/
noncomputable def unoTermKKT : Prop := (∀ i : Fin n, 0 ≤ x i) ∧ (∀ i : Fin n, 0 ≤ mu i) ∧
  ‖scaledLagrangianGrad f c x 1 lam mu‖ ≤ ε ∧ ‖c x‖ ≤ ε ∧ ‖hadamardProd x mu‖ ≤ ε
theorem unoTermKKT_def : unoTermKKT f c x lam mu ε =
    ((∀ i : Fin n, 0 ≤ x i) ∧ (∀ i : Fin n, 0 ≤ mu i) ∧
      ‖scaledLagrangianGrad f c x 1 lam mu‖ ≤ ε ∧ ‖c x‖ ≤ ε ∧ ‖hadamardProd x mu‖ ≤ ε) := rfl
@[simp, grind =] theorem unoTermKKT_iff : unoTermKKT f c x lam mu ε ↔
    (∀ i : Fin n, 0 ≤ x i) ∧ (∀ i : Fin n, 0 ≤ mu i) ∧
      ‖scaledLagrangianGrad f c x 1 lam mu‖ ≤ ε ∧ ‖c x‖ ≤ ε ∧ ‖hadamardProd x mu‖ ≤ ε := Iff.rfl

/-- `Uno` infeasible stationary point termination criterion, including linearized primal
feasibility `‖c x - u + v‖ ≤ ε` from `(FQP)`. -/
noncomputable def unoTermInfeasibleStationary : Prop :=
  (∀ i : Fin n, 0 ≤ x i) ∧ (∀ j : Fin m, 0 ≤ u j) ∧ (∀ j : Fin m, 0 ≤ v j) ∧
    (∀ i : Fin n, 0 ≤ mu i) ∧ (∀ j : Fin m, 0 ≤ muU j) ∧ (∀ j : Fin m, 0 ≤ muV j) ∧
    ‖c x - u + v‖ ≤ ε ∧
    ‖(scaledLagrangianGrad f c x 0 lam mu, allOnesVec m + lam - muU,
      allOnesVec m - lam - muV)‖ ≤ ε ∧ ε < ‖c x‖ ∧
    ‖(hadamardProd x mu, hadamardProd u muU, hadamardProd v muV)‖ ≤ ε
theorem unoTermInfeasibleStationary_def : unoTermInfeasibleStationary f c x u v lam mu muU muV ε =
    ((∀ i : Fin n, 0 ≤ x i) ∧ (∀ j : Fin m, 0 ≤ u j) ∧ (∀ j : Fin m, 0 ≤ v j) ∧
      (∀ i : Fin n, 0 ≤ mu i) ∧ (∀ j : Fin m, 0 ≤ muU j) ∧ (∀ j : Fin m, 0 ≤ muV j) ∧
      ‖c x - u + v‖ ≤ ε ∧
      ‖(scaledLagrangianGrad f c x 0 lam mu, allOnesVec m + lam - muU,
        allOnesVec m - lam - muV)‖ ≤ ε ∧ ε < ‖c x‖ ∧
      ‖(hadamardProd x mu, hadamardProd u muU, hadamardProd v muV)‖ ≤ ε) := rfl
@[simp, grind =] theorem unoTermInfeasibleStationary_iff :
    unoTermInfeasibleStationary f c x u v lam mu muU muV ε ↔
      (∀ i : Fin n, 0 ≤ x i) ∧ (∀ j : Fin m, 0 ≤ u j) ∧ (∀ j : Fin m, 0 ≤ v j) ∧
        (∀ i : Fin n, 0 ≤ mu i) ∧ (∀ j : Fin m, 0 ≤ muU j) ∧ (∀ j : Fin m, 0 ≤ muV j) ∧
        ‖c x - u + v‖ ≤ ε ∧
        ‖(scaledLagrangianGrad f c x 0 lam mu, allOnesVec m + lam - muU,
          allOnesVec m - lam - muV)‖ ≤ ε ∧ ε < ‖c x‖ ∧
        ‖(hadamardProd x mu, hadamardProd u muU, hadamardProd v muV)‖ ≤ ε := Iff.rfl

/-- `Uno` maximum iteration termination criterion. -/
def unoTermMaxIter (k kMax : ℕ) : Prop := kMax ≤ k
theorem unoTermMaxIter_def (k kMax : ℕ) : unoTermMaxIter k kMax = (kMax ≤ k) := rfl
@[simp, grind =] theorem unoTermMaxIter_iff (k kMax : ℕ) :
    unoTermMaxIter k kMax ↔ kMax ≤ k := Iff.rfl
/-- `Uno` unbounded objective termination criterion. -/
def unoTermUnbounded : Prop := f x < fTol ∧ ‖c x‖ ≤ ε
theorem unoTermUnbounded_def : unoTermUnbounded f c x fTol ε = (f x < fTol ∧ ‖c x‖ ≤ ε) := rfl
@[simp, grind =] theorem unoTermUnbounded_iff :
    unoTermUnbounded f c x fTol ε ↔ f x < fTol ∧ ‖c x‖ ≤ ε := Iff.rfl
/-- `Uno` small feasible step termination criterion. -/
def unoTermSmallStep : Prop := Δ ≤ smallTol ∧ ‖c x‖ ≤ ε
theorem unoTermSmallStep_def : unoTermSmallStep c x Δ smallTol ε = (Δ ≤ smallTol ∧ ‖c x‖ ≤ ε) := rfl
@[simp, grind =] theorem unoTermSmallStep_iff :
    unoTermSmallStep c x Δ smallTol ε ↔ Δ ≤ smallTol ∧ ‖c x‖ ≤ ε := Iff.rfl
end UnoDefs

theorem unoTermKKT_of_isNCOKKT {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin m)} {mu : EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε : 0 ≤ ε) (hkkt : IsNCOKKT f c x lam mu) : unoTermKKT f c x lam mu ε := by
  rw [isNCOKKT_iff] at hkkt; rcases hkkt with ⟨hstat, hc0, hx0, hmu, hcomp⟩
  exact ⟨hx0, hmu, by simpa [hstat], by simpa [hc0], by simpa [hcomp]⟩

theorem unoTermKKT_zero_iff_isNCOKKT (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)) :
    unoTermKKT f c x lam mu 0 ↔ IsNCOKKT f c x lam mu := by
  rw [unoTermKKT_iff, isNCOKKT_iff]; simp only [norm_le_zero_iff]; tauto

theorem unoTermInfeasibleStationary_of_fqpKKT {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {W₀ : Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {u v lam muU muV : EuclideanSpace ℝ (Fin m)}
    {mu : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hε : 0 ≤ ε) (hcx : ε < ‖c x‖)
    (hx : ∀ i : Fin n, 0 ≤ x i) (hkkt : IsFQPLsKKT c W₀ x 0 u v lam mu muU muV) :
    unoTermInfeasibleStationary f c x u v lam mu muU muV ε := by
  rw [isFQPLsKKT_iff] at hkkt
  rcases hkkt with ⟨hfeas, hmu, hmuU, hmuV, hcxm, hcu, hcv, hstd, hstu, hstv⟩
  have hst0 : scaledLagrangianGrad f c x 0 lam mu = 0 := by
    rw [scaledLagrangianGrad_def, zero_smul, zero_sub, ← ncoJacobian_transpose_mulVec_eq_sum]
    have h0 : WithLp.toLp 2 (W₀ *ᵥ (0 : EuclideanSpace ℝ (Fin n)).ofLp) = 0 := by ext i; simp
    rw [h0, zero_sub] at hstd; simpa [sub_eq_add_neg] using hstd
  have hcuv : c x - u + v = 0 := by ext j; simpa using hfeas.1 j
  have hcmpx : hadamardProd x mu = 0 := by simpa using hcxm
  exact ⟨hx, hfeas.2.2.1, hfeas.2.2.2, hmu, hmuU, hmuV,
    by simp [hcuv, hε], by simp [hst0, hstu, hstv, hε], hcx, by simp [hcmpx, hcu, hcv, hε]⟩
end AlgorithmsAndTermination

/-! ### 6. Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Fin2Witnesses
private lemma grad_affine_fin2 (a b k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * y 0 + b * y 1 + k) x = WithLp.toLp 2 ![a, b] := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    a • EuclideanSpace.proj (𝕜 := ℝ) 0 + b • EuclideanSpace.proj (𝕜 := ℝ) 1
  have hL : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![a, b]) = L := by
    ext v; change ⟪WithLp.toLp 2 ![a, b], v⟫_ℝ = a * v 0 + b * v 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a * y 0 + b * y 1 + k)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![a, b])) x := by
    rw [hL]; exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_smul a).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_smul b)).add_const k
  exact (hasGradientAt_iff_hasFDerivAt.2 hf).gradient

private lemma one_posDef_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; simp [Matrix.conjTranspose]
  · have hq : star x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) = x 0 ^ 2 + x 1 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_two, sq]
    rw [hq]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])
    rcases hne with h0 | h1 <;> positivity

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness of a strictly convex `(QP)` subproblem with a
unique optimal step. -/
theorem exists_qpSubproblem_posDef_unique_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (W : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      W.PosDef ∧ ∃! d : EuclideanSpace ℝ (Fin 2), IsQPSubproblemOpt f c W x d := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 * y 0 + 1 * y 1 + 0
  let c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ WithLp.toLp 2 ![1 * y 0 + 1 * y 1 + (-1)]
  refine ⟨f, c, 1, 0, one_posDef_fin2,
    existsUnique_isQPSubproblemOpt_of_posDef one_posDef_fin2 ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], ?_⟩⟩
  refine ⟨Fin.forall_fin_one.2 ?_, Fin.forall_fin_two.2 ⟨by norm_num, by norm_num⟩⟩
  have hgc : ∇ (fun y ↦ c y 0) 0 = WithLp.toLp 2 ![1, 1] := grad_affine_fin2 1 1 (-1) 0
  rw [hgc, EuclideanSpace.inner_eq_star_dotProduct]; simp [c]; norm_num

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness separating unbounded `(QP)` from `(TR-QP)`. -/
theorem exists_trqp_opt_of_unbounded_qp_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (W₁ : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      W₁.IsSymm ∧ (¬ ∃ d : EuclideanSpace ℝ (Fin 2), IsQPSubproblemOpt f c W₁ x d) ∧
        ∀ Δ : ℝ, 0 ≤ Δ → ∃ d : EuclideanSpace ℝ (Fin 2), IsTRQPPrimalOpt f c W₁ x Δ d := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 0 * y 0 + 0 * y 1 + 0
  let c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ WithLp.toLp 2 ![0 * y 0 + 1 * y 1 + 0]
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(-1 : ℝ), 1]
  refine ⟨f, c, W₁, 0, Matrix.isSymm_diagonal _, ?_, fun Δ hΔ ↦ ?_⟩
  · rintro ⟨d, hd⟩
    let t : ℝ := max 2 (2 * (1 + |qpObj W₁ (∇ f 0).ofLp d.ofLp|))
    have ht2 : 2 ≤ t := le_max_left _ _
    have hqt : IsQPSubproblemFeasible c 0 (WithLp.toLp 2 ![t, 0]) := by
      refine ⟨Fin.forall_fin_one.2 ?_, Fin.forall_fin_two.2 ⟨by simp; linarith, by simp⟩⟩
      have hgc : ∇ (fun y ↦ c y 0) 0 = WithLp.toLp 2 ![0, 1] := grad_affine_fin2 0 1 0 0
      rw [hgc, EuclideanSpace.inner_eq_star_dotProduct]; simp [c]
    have hle := hd.le_of_feasible hqt
    have hobj : qpObj W₁ (∇ f 0).ofLp (WithLp.toLp 2 ![t, 0]).ofLp = -(t ^ 2 / 2) := by
      rw [qpObj_def, grad_affine_fin2 0 0 0 0]; simp [W₁, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hobj] at hle
    have htb : 2 * (1 + |qpObj W₁ (∇ f 0).ofLp d.ofLp|) ≤ t := le_max_right _ _
    have hsq : 2 * t ≤ t ^ 2 := by nlinarith
    linarith [neg_abs_le (qpObj W₁ (∇ f 0).ofLp d.ofLp)]
  · refine exists_isTRQPPrimalOpt f c W₁ 0 Δ ⟨0, ⟨Fin.forall_fin_one.2 (by simp [c]),
      Fin.forall_fin_two.2 ⟨by simp, by simp⟩⟩,
      by rwa [(linfVecNorm_eq_zero_iff (0 : EuclideanSpace ℝ (Fin 2))).2 rfl]⟩

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness where `(QP(0))` is infeasible while `(FQP(0))`
attains both a global minimum and KKT multipliers. -/
theorem exists_infeasible_qp_fqp_opt_fin2 :
    ∃ (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (W₀ : Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      x ∈ nonnegOrthant 2 ∧ W₀.PosDef ∧
        (¬ ∃ d : EuclideanSpace ℝ (Fin 2), IsQPSubproblemFeasible c x d) ∧
        ∃ (d : EuclideanSpace ℝ (Fin 2)) (u v lam muU muV : EuclideanSpace ℝ (Fin 1))
          (mu : EuclideanSpace ℝ (Fin 2)),
          IsFQPLsOpt c W₀ x d u v ∧ IsFQPLsKKT c W₀ x d u v lam mu muU muV := by
  let c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ WithLp.toLp 2 ![1 * y 0 + 1 * y 1 + 1]
  have hx : (0 : EuclideanSpace ℝ (Fin 2)) ∈ nonnegOrthant 2 :=
    (mem_nonnegOrthant_iff _).2 fun _ ↦ le_rfl
  refine ⟨c, 1, 0, hx, one_posDef_fin2, ?_, ?_⟩
  · rintro ⟨d, h1, h2⟩; have hc0 := h1 0
    have hgc : ∇ (fun y ↦ c y 0) 0 = WithLp.toLp 2 ![1, 1] := grad_affine_fin2 1 1 1 0
    rw [hgc, EuclideanSpace.inner_eq_star_dotProduct] at hc0
    simp only [c, star_trivial, dotProduct, Fin.sum_univ_two, PiLp.zero_apply, mul_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add] at hc0
    simp only [PiLp.zero_apply, zero_add] at h2; linarith [h2 0, h2 1]
  · obtain ⟨d, u, v, hopt⟩ := exists_isFQPLsOpt c one_posDef_fin2.posSemidef hx
    obtain ⟨lam, mu, muU, muV, hkkt⟩ := exists_isFQPLsKKT_of_opt Matrix.isSymm_one hopt
    exact ⟨d, u, v, lam, muU, muV, mu, hopt, hkkt⟩

/-- Concrete `EuclideanSpace ℝ (Fin 2)` witness of both a `Uno` KKT point and an infeasible
stationary point (which is not an approximate KKT point for any multipliers). -/
theorem exists_uno_kkt_and_infeasible_stationary_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c₁ c₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) (lam₁ u₂ v₂ lam₂ muU₂ muV₂ : EuclideanSpace ℝ (Fin 1))
      (mu₁ mu₂ : EuclideanSpace ℝ (Fin 2)),
      unoTermKKT f c₁ x₁ lam₁ mu₁ unoDefaultTol ∧
        unoTermInfeasibleStationary f c₂ x₂ u₂ v₂ lam₂ mu₂ muU₂ muV₂ unoDefaultTol ∧
        ∀ (lam' : EuclideanSpace ℝ (Fin 1)) (mu' : EuclideanSpace ℝ (Fin 2)),
          ¬ unoTermKKT f c₂ x₂ lam' mu' unoDefaultTol := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ 1 * y 0 + 1 * y 1 + 0
  let c₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ WithLp.toLp 2 ![1 * y 0 + 0 * y 1 + (-1)]
  let c₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) :=
    fun y ↦ WithLp.toLp 2 ![1 * y 0 + 1 * y 1 + 1]
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let lam₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let mu₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let u₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let lam₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
  let mu₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let muV₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  have htol : (0 : ℝ) ≤ unoDefaultTol := by rw [unoDefaultTol]; norm_num
  have hnco : IsNCOKKT f c₁ x₁ lam₁ mu₁ := by
    rw [isNCOKKT_iff]; refine ⟨?_, ?_, Fin.forall_fin_two.2 ⟨by simp [x₁], by simp [x₁]⟩,
      Fin.forall_fin_two.2 ⟨by simp [mu₁], by simp [mu₁]⟩, ?_⟩
    · have hgc₁ : ∇ (fun y ↦ c₁ y 0) x₁ = WithLp.toLp 2 ![1, 0] := grad_affine_fin2 1 0 (-1) x₁
      rw [scaledLagrangianGrad_def, grad_affine_fin2, Fin.sum_univ_one, hgc₁]
      ext i; fin_cases i <;> simp [lam₁, mu₁]
    · ext j; fin_cases j; simp [c₁, x₁]
    · rw [hadamardProd_eq_zero_iff]; intro i; fin_cases i <;> simp [x₁, mu₁]
  have hfqp : IsFQPLsKKT c₂ (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 u₂ 0 lam₂ mu₂ 0 muV₂ := by
    refine ⟨⟨Fin.forall_fin_one.2 (by simp [c₂, u₂]), Fin.forall_fin_two.2 ⟨by simp, by simp⟩,
        Fin.forall_fin_one.2 (by simp [u₂]), Fin.forall_fin_one.2 (by simp)⟩,
      Fin.forall_fin_two.2 ⟨by simp [mu₂], by simp [mu₂]⟩, Fin.forall_fin_one.2 (by simp),
      Fin.forall_fin_one.2 (by simp [muV₂]), by simp [hadamardProd_eq_zero_iff],
      by simp [hadamardProd_eq_zero_iff], by simp [hadamardProd_eq_zero_iff], ?_, ?_, ?_⟩
    · have hgc₂ : ∇ (fun y ↦ c₂ y 0) 0 = WithLp.toLp 2 ![1, 1] := grad_affine_fin2 1 1 1 0
      rw [ncoJacobian_transpose_mulVec_eq_sum, Fin.sum_univ_one, hgc₂]
      ext i; fin_cases i <;> simp [lam₂, mu₂]
    · ext j; fin_cases j; simp [allOnesVec_apply, lam₂]
    · ext j; fin_cases j; simp [allOnesVec_apply, lam₂, muV₂]; norm_num
  have hnorm : ‖c₂ 0‖ = 1 := by simp [c₂, EuclideanSpace.norm_eq]
  have hgt : unoDefaultTol < ‖c₂ 0‖ := by rw [hnorm, unoDefaultTol]; norm_num
  exact ⟨f, c₁, c₂, x₁, 0, lam₁, u₂, 0, lam₂, 0, muV₂, mu₁, mu₂,
    unoTermKKT_of_isNCOKKT htol hnco,
    unoTermInfeasibleStationary_of_fqpKKT htol hgt (fun _ ↦ le_rfl) hfqp,
    fun lam' mu' hbad ↦ by linarith [hbad.2.2.2.1]⟩
end Fin2Witnesses
end Papers.arxiv_2409_09208
