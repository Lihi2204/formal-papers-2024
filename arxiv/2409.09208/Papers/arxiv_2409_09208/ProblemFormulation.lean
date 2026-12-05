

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

public import PaperLib.Optimization.NonlinearProgramming.FritzJohn
public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Problem Formulation, Optimality Conditions, and Standard Assumptions (Funnel-SQP)

Formalization of the nonconvex equality- and bound-constrained nonlinear optimization problem
`(NCO)`, scaled Lagrangian calculus, constraint qualifications, first-order optimality conditions,
and standard compactness/smoothness/bounded-Hessian assumptions from David Kiessling, Sven
Leyffer, and Charlie Vanaret, *A Unified Funnel Restoration SQP Algorithm* (`arXiv:2409.09208`).

## Main declarations

- **Vector norms, Hadamard product, and `EuclideanSpace` calculus**:
  `Optimization.allOnesVec`, `Optimization.hadamardProd`, `Optimization.l1VecNorm`,
  `Optimization.linfVecNorm`, `Optimization.norm_sq_le_card_mul_linfVecNorm_sq`,
  `Optimization.contDiffOn_euclidean_iff`, `Optimization.contDiff_euclidean_iff`,
  `Optimization.differentiableAt_euclidean_iff`, `Optimization.fderiv_euclidean_apply`,
  `Optimization.fderiv_euclidean_eq_inner_gradient`,
  `Optimization.abs_dotProduct_mulVec_le_l2OpNorm`,
  `Optimization.abs_dotProduct_mulVec_self_le_l2OpNorm`,
  `Optimization.opNorm_hessianMatrix_eq_opNorm_fderiv2`,
  `Optimization.continuousOn_hessianMatrix_of_contDiffOn`,
  `Optimization.second_order_taylor_bound_of_hessian_bound`.
- **`(NCO)` problem and `NonlinearProgram` bridge**:
  `Optimization.ncoProgram`, `Optimization.IsNCOFeasible`, `Optimization.ncoFeasibleSet`,
  `Optimization.nonnegOrthant`, `Optimization.ncoActiveSet`, `Optimization.ncoInfeasibility`,
  `Optimization.isFeasible_ncoProgram_iff`, `Optimization.feasibleSet_ncoProgram_eq`,
  `Optimization.activeSet_ncoProgram_eq`, `Optimization.ncoInfeasibility_eq_l1Violation`.
- **Scaled Lagrangian calculus**:
  `Optimization.scaledLagrangian`, `Optimization.scaledLagrangianGrad`,
  `Optimization.scaledLagrangianHessian`,
  `Optimization.hasGradientAt_scaledLagrangian`,
  `Optimization.gradient_scaledLagrangian_eq`,
  `Optimization.hessianMatrix_scaledLagrangian_eq`,
  `Optimization.scaledLagrangian_one_eq_ncoProgram`,
  `Optimization.scaledLagrangianHessian_one_eq_ncoProgram`.
- **Constraint qualifications and first-order optimality**:
  `Optimization.IsNCOMFCQ`, `Optimization.isNCOMFCQ_iff_ncoProgram`,
  `Optimization.IsNCOKKT`, `Optimization.isNCOKKT_iff_isKKTPoint`,
  `Optimization.exists_isNCOKKT_of_isLocalMinOn_hasNCOMFCQ`,
  `Optimization.IsNCOFritzJohn`, `Optimization.isNCOFritzJohn_iff_isFritzJohnPoint`,
  `Optimization.IsNCOFritzJohn.rho_pos_of_isNCOMFCQ`,
  `Optimization.IsNCOFritzJohn.toKKT_of_isNCOMFCQ`, `Optimization.IsNCOKKT.toFritzJohn`.
- **Standard Funnel-SQP assumptions**:
  `Optimization.HasNCOAssumptions`, `Optimization.HasNCOAssumptions.of_compact_contDiffOn`,
  `Optimization.HasNCOAssumptions.bddBelow_obj`,
  `Optimization.HasNCOAssumptions.exists_obj_bounds`,
  `Optimization.HasNCOAssumptions.exists_grad_bound`,
  `Optimization.HasNCOAssumptions.exists_infeasibility_bound`,
  `Optimization.HasNCOAssumptions.ncoInfeasibility_quad_error_le`.
- **Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  `Optimization.exists_nco_mfcq_kkt_assumptions_fin2`,
  `Optimization.exists_nco_active_mfcq_kkt_fin2`,
  `Optimization.exists_nco_feasible_not_mfcq_not_kkt_fin2`.

## Source correspondence

- `01-intro.tex`:
  - `\label{eq:NCO}` (`ncoProgram`, `IsNCOFeasible`, `ncoFeasibleSet`, `nonnegOrthant`).
- `02-preliminary.tex`:
  - Scaled Lagrangian $\mathcal{L}(x, \rho, \lambda, \mu)$, gradient
    $\nabla_x \mathcal{L}(x, \rho, \lambda, \mu)$, and Hessian $W_\rho(x, \lambda)$
    (`scaledLagrangian`, `scaledLagrangianGrad`, `scaledLagrangianHessian`).
  - Notations $\mathbf{1}$, $a \odot b$, $\| \cdot \|_1$, $\| \cdot \|_2$, $\| \cdot \|_\infty$
    (`allOnesVec`, `hadamardProd`, `l1VecNorm`, `linfVecNorm`, norm comparison lemmas).
  - MFCQ (`IsNCOMFCQ`, `isNCOMFCQ_iff_ncoProgram`) and KKT necessity under MFCQ
    `\label{eq:kkt}`–`\label{eq:kkt_compl}` (`IsNCOKKT`, `isNCOKKT_iff_isKKTPoint`,
    `exists_isNCOKKT_of_isLocalMinOn_hasNCOMFCQ`).
- `05-convergence.tex`:
  - `\label{assumption:unified_feasibility_convergence}` (`HasNCOAssumptions`,
    `HasNCOAssumptions.of_compact_contDiffOn`, boundedness and Taylor error bounds) and active
    bound set $\mathcal{A}(x)$ (`ncoActiveSet`).

## Formalization notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace Matrix.Norms.L2Operator Topology

open Optimization

namespace Papers.arxiv_2409_09208

/-! ### 1. Vector Norms, Hadamard Product, and `EuclideanSpace` Calculus -/

section VectorAndNorms

/-- The all-ones vector `1 ∈ ℝⁿ` in `EuclideanSpace ℝ (Fin n)`. -/
def allOnesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

theorem allOnesVec_def (n : ℕ) :
    allOnesVec n = WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ)) := rfl

@[simp, grind =]
theorem allOnesVec_apply (n : ℕ) (i : Fin n) : allOnesVec n i = 1 := rfl

/-- Inner product with the all-ones vector equals the sum of coordinates. -/
theorem inner_allOnesVec_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ⟪allOnesVec n, v⟫_ℝ = ∑ i : Fin n, v i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, allOnesVec_apply]

/-- Componentwise Hadamard product `a ⊙ b` on `EuclideanSpace ℝ (Fin n)`. -/
def hadamardProd {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ a i * b i)

theorem hadamardProd_def {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    hadamardProd a b = WithLp.toLp 2 (fun i ↦ a i * b i) := rfl

@[simp, grind =]
theorem hadamardProd_apply {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hadamardProd a b i = a i * b i := rfl

/-- Commutativity of the componentwise Hadamard product. -/
theorem hadamardProd_comm {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    hadamardProd a b = hadamardProd b a := by
  ext i; simp [mul_comm]

/-- Vanishing of `a ⊙ b` is equivalent to componentwise complementarity `a i * b i = 0`. -/
theorem hadamardProd_eq_zero_iff {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    hadamardProd a b = 0 ↔ ∀ i : Fin n, a i * b i = 0 :=
  ⟨fun h i ↦ by simpa using congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) h,
   fun h ↦ by ext i; simp [h i]⟩

/-- The `ℓ₁` vector norm `‖v‖₁ = ∑ i, |v i|` on `EuclideanSpace ℝ (Fin n)`. -/
def l1VecNorm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |v i|

theorem l1VecNorm_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    l1VecNorm v = ∑ i : Fin n, |v i| := rfl

/-- Identification of `Optimization.l1VecNorm` with the `PiLp 1` norm. -/
theorem l1VecNorm_eq_piLp_one {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    l1VecNorm v = ‖WithLp.toLp 1 v.ofLp‖ := by
  rw [PiLp.norm_eq_of_L1]; rfl

theorem l1VecNorm_nonneg {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ l1VecNorm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
theorem l1VecNorm_eq_zero_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    l1VecNorm v = 0 ↔ v = 0 := by
  rw [l1VecNorm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _]
  exact ⟨fun h ↦ by ext i; exact abs_eq_zero.1 (h i (Finset.mem_univ i)),
    fun h i _ ↦ by simp [h]⟩

/-- Triangle inequality for `Optimization.l1VecNorm`. -/
theorem l1VecNorm_add_le {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    l1VecNorm (u + v) ≤ l1VecNorm u + l1VecNorm v := by
  simp only [l1VecNorm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (u i) (v i)

/-- The `ℓ∞` vector norm `‖v‖_∞ = ‖v.ofLp‖` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def linfVecNorm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖v.ofLp‖

theorem linfVecNorm_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    linfVecNorm v = ‖v.ofLp‖ := rfl

theorem linfVecNorm_nonneg {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ linfVecNorm v :=
  norm_nonneg _

/-- Coordinate absolute value is bounded by `linfVecNorm`. -/
theorem abs_apply_le_linfVecNorm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |v i| ≤ linfVecNorm v := by
  simpa [linfVecNorm_def, Real.norm_eq_abs] using norm_le_pi_norm v.ofLp i

/-- Upper bound `linfVecNorm v ≤ r` in terms of coordinate bounds and `0 ≤ r`. -/
theorem linfVecNorm_le_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} {r : ℝ} :
    linfVecNorm v ≤ r ↔ 0 ≤ r ∧ ∀ i : Fin n, |v i| ≤ r :=
  ⟨fun h ↦ ⟨(norm_nonneg _).trans h, fun i ↦ (abs_apply_le_linfVecNorm v i).trans h⟩,
   fun ⟨hr, h⟩ ↦ (pi_norm_le_iff_of_nonneg hr).2 fun i ↦ by
     simpa [Real.norm_eq_abs] using h i⟩

@[simp, grind =]
theorem linfVecNorm_eq_zero_iff {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    linfVecNorm v = 0 ↔ v = 0 := by
  rw [linfVecNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ by ext i; exact congr_fun h i, fun h ↦ by simp [h]⟩

/-- Squared Euclidean norm is at most `n` times the squared `ℓ∞` norm: `‖v‖₂² ≤ n * ‖v‖_∞²`. -/
theorem norm_sq_le_card_mul_linfVecNorm_sq {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ^ 2 ≤ (n : ℝ) * (linfVecNorm v) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin n, ‖v i‖ ^ 2
      ≤ ∑ _i : Fin n, (linfVecNorm v) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (v i), abs_apply_le_linfVecNorm v i])
          (abs_apply_le_linfVecNorm v i)
    _ = (n : ℝ) * (linfVecNorm v) ^ 2 := by simp

/-- Euclidean norm is bounded by `√n * ‖v‖_∞`. -/
theorem norm_le_sqrt_card_mul_linfVecNorm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ Real.sqrt n * linfVecNorm v := by
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt n * linfVecNorm v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact norm_sq_le_card_mul_linfVecNorm_sq v
  exact (abs_le_of_sq_le_sq' hsq (mul_nonneg (Real.sqrt_nonneg _) (linfVecNorm_nonneg v))).2

/-- `ℓ∞` norm is bounded by the `ℓ₂` norm: `‖v‖_∞ ≤ ‖v‖₂`. -/
theorem linfVecNorm_le_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    linfVecNorm v ≤ ‖v‖ := by
  rw [linfVecNorm_def, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  simpa using PiLp.norm_apply_le v i

/-- `ℓ₂` norm is bounded by the `ℓ₁` norm: `‖v‖₂ ≤ ‖v‖₁`. -/
theorem norm_le_l1VecNorm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ ≤ l1VecNorm v := by
  have hsq : ‖v‖ ^ 2 ≤ (l1VecNorm v) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, l1VecNorm_def]
    calc ∑ i : Fin n, ‖v i‖ ^ 2
        = ∑ i : Fin n, |v i| ^ 2 := by simp [Real.norm_eq_abs]
      _ ≤ (∑ i : Fin n, |v i|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  exact (abs_le_of_sq_le_sq' hsq (l1VecNorm_nonneg v)).2

/-- `ℓ₁` norm is bounded by `√n * ‖v‖₂`. -/
theorem l1VecNorm_le_sqrt_card_mul_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    l1VecNorm v ≤ Real.sqrt n * ‖v‖ := by
  let absV : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |v i|)
  have hnorm_absV : ‖absV‖ = ‖v‖ := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.1 ?_
    simp [EuclideanSpace.norm_sq_eq, absV, Real.norm_eq_abs]
  have hnorm_ones : ‖allOnesVec n‖ = Real.sqrt n := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [allOnesVec_apply]
  have hinner : l1VecNorm v = ⟪allOnesVec n, absV⟫_ℝ := by
    rw [inner_allOnesVec_left, l1VecNorm_def]
  rw [hinner, ← hnorm_ones, ← hnorm_absV]
  exact real_inner_le_norm (allOnesVec n) absV

end VectorAndNorms

section EuclideanCalculus

/-- A map `c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` is `ContDiffOn ℝ r` on `U`
iff each coordinate function `fun x ↦ c x j` is `ContDiffOn ℝ r` on `U`. -/
theorem contDiffOn_euclidean_iff {n m : ℕ} {r : WithTop ℕ∞}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin n))} :
    ContDiffOn ℝ r c U ↔ ∀ j : Fin m, ContDiffOn ℝ r (fun x ↦ c x j) U := by
  refine ⟨fun hc j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.comp_contDiffOn hc,
    fun h ↦ ?_⟩
  let e : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm
  have heq : (fun x ↦ e (fun j : Fin m ↦ c x j)) = c := by ext x j; rfl
  rw [← heq]
  exact e.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_pi.2 h)

/-- A map `c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` is `ContDiff ℝ r`
iff each coordinate function `fun x ↦ c x j` is `ContDiff ℝ r`. -/
theorem contDiff_euclidean_iff {n m : ℕ} {r : WithTop ℕ∞}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    ContDiff ℝ r c ↔ ∀ j : Fin m, ContDiff ℝ r (fun x ↦ c x j) := by
  simp only [← contDiffOn_univ, contDiffOn_euclidean_iff]

/-- A map `c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)` is differentiable at `x`
iff each coordinate function `fun y ↦ c y j` is differentiable at `x`. -/
theorem differentiableAt_euclidean_iff {n m : ℕ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    DifferentiableAt ℝ c x ↔ ∀ j : Fin m, DifferentiableAt ℝ (fun y ↦ c y j) x := by
  refine ⟨fun hc j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).differentiableAt.comp x hc,
    fun h ↦ ?_⟩
  let e : (Fin m → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm
  have heq : (fun y ↦ e (fun j : Fin m ↦ c y j)) = c := by ext y j; rfl
  rw [← heq]
  exact e.toContinuousLinearMap.differentiableAt.comp x (differentiableAt_pi.2 h)

/-- Coordinate evaluation of `fderiv ℝ c x d` when `c` is differentiable at `x`. -/
theorem fderiv_euclidean_apply {n m : ℕ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x d : EuclideanSpace ℝ (Fin n)} (hc : DifferentiableAt ℝ c x) (j : Fin m) :
    (fderiv ℝ c x d) j = fderiv ℝ (fun y ↦ c y j) x d := by
  have hcomp := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).hasFDerivAt.comp x
    hc.hasFDerivAt
  have hfun : ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) ∘ c) =
      fun y ↦ c y j := rfl
  rw [hfun] at hcomp
  simpa [ContinuousLinearMap.comp_apply] using
    congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L d) hcomp.fderiv.symm

/-- Inner-product representation `(fderiv ℝ c x d) j = ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ`
when `c` is differentiable at `x`. -/
theorem fderiv_euclidean_eq_inner_gradient {n m : ℕ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x d : EuclideanSpace ℝ (Fin n)} (hc : DifferentiableAt ℝ c x) (j : Fin m) :
    (fderiv ℝ c x d) j = ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ := by
  rw [fderiv_euclidean_apply hc j]
  change fderiv ℝ (fun y ↦ c y j) x d = InnerProductSpace.toDual ℝ _ (∇ (fun y ↦ c y j) x) d
  simp [gradient]

/-- Quadratic-form bound `|pᵀ (H *ᵥ q)| ≤ ‖H‖ * ‖p‖ * ‖q‖` under the `L2Operator` matrix norm. -/
theorem abs_dotProduct_mulVec_le_l2OpNorm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (p q : EuclideanSpace ℝ (Fin n)) :
    |p.ofLp ⬝ᵥ (H *ᵥ q.ofLp)| ≤ ‖H‖ * ‖p‖ * ‖q‖ := by
  have hinner : p.ofLp ⬝ᵥ (H *ᵥ q.ofLp) = ⟪p, H.toEuclideanLin q⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
  rw [hinner]
  calc |⟪p, H.toEuclideanLin q⟫_ℝ|
      ≤ ‖p‖ * ‖H.toEuclideanLin q‖ := abs_real_inner_le_norm p (H.toEuclideanLin q)
    _ ≤ ‖p‖ * (‖H‖ * ‖q‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg p)
        simpa [Matrix.l2_opNorm_def] using (H.toEuclideanLin.toContinuousLinearMap).le_opNorm q
    _ = ‖H‖ * ‖p‖ * ‖q‖ := by ring

/-- Quadratic diagonal bound `|dᵀ (H *ᵥ d)| ≤ ‖H‖ * ‖d‖²` under the `L2Operator` norm. -/
theorem abs_dotProduct_mulVec_self_le_l2OpNorm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    |d.ofLp ⬝ᵥ (H *ᵥ d.ofLp)| ≤ ‖H‖ * ‖d‖ ^ 2 := by
  simpa [sq, mul_assoc] using abs_dotProduct_mulVec_le_l2OpNorm H d d

/-- Unconditional identification `‖hessianMatrix φ x‖ = ‖fderiv ℝ (fderiv ℝ φ) x‖`. -/
theorem opNorm_hessianMatrix_eq_opNorm_fderiv2 {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖hessianMatrix φ x‖ = ‖fderiv ℝ (fderiv ℝ φ) x‖ := by
  let H := hessianMatrix φ x
  let T := fderiv ℝ (fderiv ℝ φ) x
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun q ↦ ?_
    by_cases hq0 : H.toEuclideanLin q = 0
    · change ‖H.toEuclideanLin q‖ ≤ ‖T‖ * ‖q‖
      rw [hq0, norm_zero]
      exact mul_nonneg (norm_nonneg T) (norm_nonneg q)
    · have hpos : 0 < ‖H.toEuclideanLin q‖ := norm_pos_iff.2 hq0
      have heq : ‖H.toEuclideanLin q‖ ^ 2 = T (H.toEuclideanLin q) q := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct_comm]
        exact (fderiv_fderiv_eq_dotProduct_mulVec φ x (H.toEuclideanLin q) q).symm
      have hle : ‖H.toEuclideanLin q‖ ^ 2 ≤ ‖T‖ * ‖H.toEuclideanLin q‖ * ‖q‖ := by
        rw [heq]
        exact (Real.le_norm_self _).trans ((T (H.toEuclideanLin q)).le_opNorm q) |>.trans
          (mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg q))
      have hdiv : ‖H.toEuclideanLin q‖ ≤ ‖T‖ * ‖q‖ := by nlinarith
      simpa using hdiv
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg H) fun p ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg H) (norm_nonneg p)) fun q ↦ ?_
    rw [Real.norm_eq_abs, fderiv_fderiv_eq_dotProduct_mulVec]
    exact abs_dotProduct_mulVec_le_l2OpNorm H p q

/-- Continuity of `x ↦ hessianMatrix φ x` on `U` when `ContDiffOn ℝ 2 φ U` and `IsOpen U`. -/
theorem continuousOn_hessianMatrix_of_contDiffOn {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U) :
    ContinuousOn (hessianMatrix φ) U := by
  have h2 : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ φ) x) U := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ φ) U := by
      have := hφ.fderivWithin (m := 1) hU.uniqueDiffOn (by norm_num)
      exact this.congr fun x hx ↦
        (fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hx)
          ((hφ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx))).symm
    have hfd2 := hfd.fderivWithin (m := 0) hU.uniqueDiffOn (by norm_num)
    exact (hfd2.continuousOn).congr fun x hx ↦
      (fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hx)
        ((hfd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx))).symm
  let φLin : (EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n))) →ₗ[ℝ]
      Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun T ↦ Matrix.of fun j k ↦
        T (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ))
      map_add' := fun A B ↦ by ext j k; simp
      map_smul' := fun r A ↦ by ext j k; simp }
  exact (φLin.continuous_of_finiteDimensional.comp_continuousOn h2).congr fun x _ ↦
    (hessianMatrix_def φ x).symm

/-- Second-order Taylor remainder bound along the segment `[x, x + d]` from a Hessian `L2`
operator norm bound `‖hessianMatrix φ z‖ ≤ M`. -/
theorem second_order_taylor_bound_of_hessian_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {x d : EuclideanSpace ℝ (Fin n)} {M : ℝ} (hU : IsOpen U) (hφ : ContDiffOn ℝ 2 φ U)
    (hseg : segment ℝ x (x + d) ⊆ U)
    (hM : ∀ z ∈ segment ℝ x (x + d), ‖hessianMatrix φ z‖ ≤ M) :
    |φ (x + d) - φ x - ⟪∇ φ x, d⟫_ℝ| ≤ (M / 2) * ‖d‖ ^ 2 := by
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, x + t • d ∈ segment ℝ x (x + d) := fun t ht ↦ by
    refine ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
    rw [smul_add, sub_smul, one_smul]; abel
  have hdiff1 : ∀ z ∈ U, DifferentiableAt ℝ φ z := fun z hz ↦
    (hφ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  have hdiff2 : ∀ z ∈ U, DifferentiableAt ℝ (fderiv ℝ φ) z := fun z hz ↦ by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ φ) U := by
      have := hφ.fderivWithin (m := 1) hU.uniqueDiffOn (by norm_num)
      exact this.congr fun w hw ↦
        (fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hw) (hdiff1 w hw)).symm
    exact (hfd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  let g : ℝ → ℝ := fun t ↦ φ (x + t • d) - φ x - t * fderiv ℝ φ x d
  let g' : ℝ → ℝ := fun t ↦ (fderiv ℝ φ (x + t • d) - fderiv ℝ φ x) d
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
    have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ φ x d) (fderiv ℝ φ x d) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (fderiv ℝ φ x d)
    exact (((hdiff1 _ (hseg (hsub t ht))).hasFDerivAt.comp_hasDerivAt t hline).sub_const
      (φ x)).fun_sub hlin |>.congr_deriv (by simp [g'])
  have hg'_bound : ∀ t ∈ Icc (0 : ℝ) 1, |g' t| ≤ M * ‖d‖ ^ 2 * t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [g']
    · let ψ : ℝ → ℝ := fun s ↦ fderiv ℝ φ (x + s • d) d
      let ψ' : ℝ → ℝ := fun s ↦ fderiv ℝ (fderiv ℝ φ) (x + s • d) d d
      have hψ_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt ψ (ψ' s) s := fun s hs ↦ by
        have hline : HasDerivAt (fun r : ℝ ↦ x + r • d) d s := by
          simpa only [one_smul] using ((hasDerivAt_id' s).smul_const d).const_add x
        have hfd := (hdiff2 _ (hseg (hsub s ⟨hs.1, hs.2.trans ht.2⟩))).hasFDerivAt.comp_hasDerivAt
          s hline
        simpa [ψ, ψ'] using hfd.clm_apply (hasDerivAt_const s d)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht_pos
        (fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hψ_deriv s (Ioo_subset_Icc_self hs))
      have hgt : g' t = t * ψ' c := by
        have hs0 : ψ t - ψ 0 = g' t := by simp [ψ, g']
        have hmul : ψ t - ψ 0 = t * ψ' c := by
          rw [sub_zero] at hslope
          rw [hslope]
          field_simp [ht_pos.ne']
        rw [← hs0, hmul]
      have hψc : |ψ' c| ≤ M * ‖d‖ ^ 2 := by
        rw [show ψ' c = fderiv ℝ (fderiv ℝ φ) (x + c • d) d d from rfl,
          fderiv_fderiv_eq_dotProduct_mulVec]
        exact (abs_dotProduct_mulVec_self_le_l2OpNorm _ d).trans
          (mul_le_mul_of_nonneg_right
            (hM _ (hsub c ⟨hc.1.le, hc.2.le.trans ht.2⟩)) (sq_nonneg _))
      rw [hgt, abs_mul, abs_of_pos ht_pos]
      nlinarith
  let K : ℝ := (M / 2) * ‖d‖ ^ 2
  have hsq_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ K * s ^ 2) (M * ‖d‖ ^ 2 * t) t := fun t ↦ by
    have hs := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul K
    exact (hs.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [sq])).congr_deriv
      (by simp [K]; ring)
  let u : ℝ → ℝ := fun t ↦ g t - K * t ^ 2
  let l : ℝ → ℝ := fun t ↦ g t + K * t ^ 2
  obtain ⟨c₁, hc₁, hu⟩ := exists_hasDerivAt_eq_slope u (fun t ↦ g' t - M * ‖d‖ ^ 2 * t)
    zero_lt_one (fun t ht ↦ ((hg_deriv t ht).fun_sub (hsq_deriv t)).continuousAt.continuousWithinAt)
    fun t ht ↦ (hg_deriv t (Ioo_subset_Icc_self ht)).fun_sub (hsq_deriv t)
  obtain ⟨c₂, hc₂, hl⟩ := exists_hasDerivAt_eq_slope l (fun t ↦ g' t + M * ‖d‖ ^ 2 * t)
    zero_lt_one (fun t ht ↦ ((hg_deriv t ht).fun_add (hsq_deriv t)).continuousAt.continuousWithinAt)
    fun t ht ↦ (hg_deriv t (Ioo_subset_Icc_self ht)).fun_add (hsq_deriv t)
  have hg0 : g 0 = 0 := by simp [g]
  have hu1 : u 1 - u 0 = g 1 - K := by simp [u, hg0]
  have hl1 : l 1 - l 0 = g 1 + K := by simp [l, hg0]
  rw [sub_zero, div_one, hu1] at hu
  rw [sub_zero, div_one, hl1] at hl
  have h1 : g 1 ≤ K := by
    linarith [(abs_le.1 (hg'_bound c₁ (Ioo_subset_Icc_self hc₁))).2, hu]
  have h2 : -K ≤ g 1 := by
    linarith [(abs_le.1 (hg'_bound c₂ (Ioo_subset_Icc_self hc₂))).1, hl]
  have hg1 : g 1 = φ (x + d) - φ x - ⟪∇ φ x, d⟫_ℝ := by
    have hgrad : fderiv ℝ φ x d = ⟪∇ φ x, d⟫_ℝ := by
      change fderiv ℝ φ x d = InnerProductSpace.toDual ℝ _ (∇ φ x) d
      simp [gradient]
    simp only [g, one_smul, one_mul, hgrad]
  rw [← hg1]
  exact abs_le.2 ⟨h2, h1⟩

end EuclideanCalculus

/-! ### 2. `(NCO)` Program, Feasibility, Active Set, and `NonlinearProgram` Bridge -/

section NCOBridge

/-- Canonical `NonlinearProgram` corresponding to `(NCO)`:
`min_{x ∈ ℝⁿ} f(x)` subject to `c(x) = 0` and `x ≥ 0`. -/
def ncoProgram {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) (Fin n) where
  obj := f
  eqCon := fun j x ↦ c x j
  ineqCon := fun i x ↦ x i

@[simp, grind =]
theorem ncoProgram_obj {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    (ncoProgram f c).obj = f := rfl

@[simp, grind =]
theorem ncoProgram_eqCon {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (j : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    (ncoProgram f c).eqCon j x = c x j := rfl

theorem ncoProgram_eqCon_fun {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    (ncoProgram f c).eqCon j = fun x ↦ c x j := rfl

@[simp, grind =]
theorem ncoProgram_ineqCon {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (ncoProgram f c).ineqCon i x = x i := rfl

/-- Primal feasibility predicate for `(NCO)`: `c(x) = 0` and `x ≥ 0` componentwise. -/
def IsNCOFeasible {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  c x = 0 ∧ ∀ i : Fin n, 0 ≤ x i

theorem isNCOFeasible_def {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsNCOFeasible c x = (c x = 0 ∧ ∀ i : Fin n, 0 ≤ x i) := rfl

@[simp, grind =]
theorem isNCOFeasible_iff {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsNCOFeasible c x ↔ c x = 0 ∧ ∀ i : Fin n, 0 ≤ x i := Iff.rfl

/-- Feasible set `{x ∈ ℝⁿ | c(x) = 0 ∧ x ≥ 0}` of `(NCO)`. -/
def ncoFeasibleSet {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | IsNCOFeasible c x}

@[simp, grind =]
theorem mem_ncoFeasibleSet_iff {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ ncoFeasibleSet c ↔ c x = 0 ∧ ∀ i : Fin n, 0 ≤ x i := Iff.rfl

/-- Bridge equating `(ncoProgram f c).IsFeasible x` with `IsNCOFeasible c x`. -/
theorem isFeasible_ncoProgram_iff {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (ncoProgram f c).IsFeasible x ↔ IsNCOFeasible c x := by
  rw [(ncoProgram f c).isFeasible_iff, isNCOFeasible_iff]
  simp only [ncoProgram_eqCon, ncoProgram_ineqCon]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by ext j; exact h1 j, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun j ↦ by simp [h1], h2⟩⟩

/-- Bridge equating `(ncoProgram f c).feasibleSet` with `ncoFeasibleSet c`. -/
theorem feasibleSet_ncoProgram_eq {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    (ncoProgram f c).feasibleSet = ncoFeasibleSet c := by
  ext x; rw [(ncoProgram f c).mem_feasibleSet_iff, isFeasible_ncoProgram_iff]; rfl

/-- Nonnegative orthant `{x ∈ ℝⁿ | ∀ i, 0 ≤ x i}`. -/
def nonnegOrthant (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, 0 ≤ x i}

@[simp, grind =]
theorem mem_nonnegOrthant_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ nonnegOrthant n ↔ ∀ i : Fin n, 0 ≤ x i := Iff.rfl

/-- Active bound set `A(x) = {i | x i = 0}` for the nonnegativity constraints `x ≥ 0`. -/
def ncoActiveSet {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Set (Fin n) :=
  {i | x i = 0}

@[simp, grind =]
theorem mem_ncoActiveSet_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    i ∈ ncoActiveSet x ↔ x i = 0 := Iff.rfl

/-- Bridge equating `(ncoProgram f c).activeSet x` with `ncoActiveSet x`. -/
theorem activeSet_ncoProgram_eq {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    (ncoProgram f c).activeSet x = ncoActiveSet x := by
  ext i; rw [(ncoProgram f c).mem_activeSet_iff]; rfl

/-- Infeasibility measure `h(x) := ‖c(x)‖₁ = ∑ j, |c x j|` for `(NCO)`. -/
def ncoInfeasibility {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  l1VecNorm (c x)

theorem ncoInfeasibility_def {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : ncoInfeasibility c x = l1VecNorm (c x) := rfl

theorem ncoInfeasibility_nonneg {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ ncoInfeasibility c x :=
  l1VecNorm_nonneg _

@[simp, grind =]
theorem ncoInfeasibility_eq_zero_iff {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ncoInfeasibility c x = 0 ↔ c x = 0 :=
  l1VecNorm_eq_zero_iff _

/-- Bridge identifying `ncoInfeasibility` with `Optimization.l1Violation` (empty inequalities). -/
theorem ncoInfeasibility_eq_l1Violation {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    ncoInfeasibility c x =
      l1Violation (fun j y ↦ c y j) (isEmptyElim : Empty → EuclideanSpace ℝ (Fin n) → ℝ) x := by
  rw [ncoInfeasibility_def, l1VecNorm_def, l1Violation_apply]
  simp

/-- Equivalence between `IsNCOFeasible` and zero infeasibility on the nonnegative orthant. -/
theorem isNCOFeasible_iff_infeasibility_and_nonneg {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsNCOFeasible c x ↔ ncoInfeasibility c x = 0 ∧ x ∈ nonnegOrthant n := by
  rw [isNCOFeasible_iff, ncoInfeasibility_eq_zero_iff, mem_nonnegOrthant_iff]

end NCOBridge

/-! ### 3. Scaled Lagrangian, Gradient, and Hessian `W_ρ(x, λ)` -/

section ScaledLagrangian

/-- The scaled Lagrangian `L(x, ρ, λ, μ) := ρ * f(x) - ⟨λ, c(x)⟩ - ⟨μ, x⟩` for `(NCO)`. -/
noncomputable def scaledLagrangian {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ρ * f x - ⟪lam, c x⟫_ℝ - ⟪mu, x⟫_ℝ

theorem scaledLagrangian_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)) :
    scaledLagrangian f c x ρ lam mu = ρ * f x - ⟪lam, c x⟫_ℝ - ⟪mu, x⟫_ℝ := rfl

/-- Coordinate expansion of `Optimization.scaledLagrangian`. -/
theorem scaledLagrangian_eq_sum {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)) :
    scaledLagrangian f c x ρ lam mu =
      ρ * f x - (∑ j : Fin m, lam j * c x j) - (∑ i : Fin n, mu i * x i) := by
  rw [scaledLagrangian_def, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Bridge equating `scaledLagrangian` at `ρ = 1` with `(ncoProgram f c).lagrangian`. -/
theorem scaledLagrangian_one_eq_ncoProgram {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)) :
    scaledLagrangian f c x 1 lam mu = (ncoProgram f c).lagrangian x lam.ofLp mu.ofLp := by
  rw [scaledLagrangian_eq_sum, (ncoProgram f c).lagrangian_apply]
  simp [one_mul]

/-- The gradient `∇ₓ L(x, ρ, λ, μ) := ρ • ∇f(x) - ∑ j, λ_j • ∇c_j(x) - μ` of the scaled
Lagrangian with respect to `x`. -/
noncomputable def scaledLagrangianGrad {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ρ • ∇ f x - (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) - mu

theorem scaledLagrangianGrad_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)) :
    scaledLagrangianGrad f c x ρ lam mu =
      ρ • ∇ f x - (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x) - mu := rfl

private lemma hasFDerivAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.single i (1 : ℝ))) x := by
  have heq : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace.single i (1 : ℝ)) = EuclideanSpace.proj i := by
    ext v; simp [EuclideanSpace.inner_single_left]
  rw [heq]
  exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt

private lemma gradient_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x = EuclideanSpace.single i (1 : ℝ) :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_coord i x)).gradient

private lemma sum_smul_single_eq {n : ℕ} (mu : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, mu i • EuclideanSpace.single i (1 : ℝ) = mu := by
  ext i; simp [Pi.single_apply]

/-- `scaledLagrangianGrad` is the exact gradient of `y ↦ scaledLagrangian f c y ρ lam mu`
when `f` and `c` are differentiable at `x`. -/
theorem hasGradientAt_scaledLagrangian {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (ρ : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ f x) (hc : DifferentiableAt ℝ c x) :
    HasGradientAt (fun y ↦ scaledLagrangian f c y ρ lam mu)
      (scaledLagrangianGrad f c x ρ lam mu) x := by
  have hc_j : ∀ j : Fin m, DifferentiableAt ℝ (fun y ↦ c y j) x :=
    (differentiableAt_euclidean_iff).1 hc
  have h1 : HasFDerivAt (fun y ↦ ρ * f y)
      (InnerProductSpace.toDual ℝ _ (ρ • ∇ f x)) x := by
    simpa [map_smul, toDual_gradient] using hf.hasFDerivAt.const_mul ρ
  have h2 : HasFDerivAt (fun y ↦ ∑ j : Fin m, lam j * c y j)
      (InnerProductSpace.toDual ℝ _ (∑ j : Fin m, lam j • ∇ (fun y ↦ c y j) x)) x := by
    simpa [map_sum, map_smul, toDual_gradient] using
      HasFDerivAt.fun_sum fun j _ ↦ (hc_j j).hasFDerivAt.const_mul (lam j)
  have h3 : HasFDerivAt (fun y ↦ ⟪mu, y⟫_ℝ) (InnerProductSpace.toDual ℝ _ mu) x :=
    (innerSL ℝ mu : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  have htot : HasFDerivAt (fun y ↦ scaledLagrangian f c y ρ lam mu)
      (InnerProductSpace.toDual ℝ _ (scaledLagrangianGrad f c x ρ lam mu)) x := by
    have hsub := (h1.fun_sub h2).fun_sub h3
    have hfun : (fun y ↦ ρ * f y - (∑ j : Fin m, lam j * c y j) - ⟪mu, y⟫_ℝ) =
        fun y ↦ scaledLagrangian f c y ρ lam mu := by
      ext y; rw [scaledLagrangian_eq_sum]; congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
    rw [hfun] at hsub
    simpa [scaledLagrangianGrad_def, map_sub] using hsub
  exact hasGradientAt_iff_hasFDerivAt.2 htot

/-- Gradient identity `∇ (y ↦ scaledLagrangian f c y ρ lam mu) x = scaledLagrangianGrad ...`
under differentiability at `x`. -/
theorem gradient_scaledLagrangian_eq {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (ρ : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n))
    (hf : DifferentiableAt ℝ f x) (hc : DifferentiableAt ℝ c x) :
    ∇ (fun y ↦ scaledLagrangian f c y ρ lam mu) x = scaledLagrangianGrad f c x ρ lam mu :=
  (hasGradientAt_scaledLagrangian ρ lam mu hf hc).gradient

/-- Hessian `W_ρ(x, λ) := ρ ∇²f(x) - ∑ j, λ_j ∇²c_j(x)` of the scaled Lagrangian. -/
noncomputable def scaledLagrangianHessian {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n) (Fin n) ℝ :=
  ρ • hessianMatrix f x - ∑ j : Fin m, lam j • hessianMatrix (fun y ↦ c y j) x

theorem scaledLagrangianHessian_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    scaledLagrangianHessian f c x ρ lam =
      ρ • hessianMatrix f x - ∑ j : Fin m, lam j • hessianMatrix (fun y ↦ c y j) x := rfl

/-- Symmetry of `W_ρ(x, λ)` when `f` and `c` are `C²` at `x`. -/
theorem scaledLagrangianHessian_isSymm {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (ρ : ℝ) (lam : EuclideanSpace ℝ (Fin m))
    (hf : ContDiffAt ℝ 2 f x) (hc : ContDiffAt ℝ 2 c x) :
    (scaledLagrangianHessian f c x ρ lam).IsSymm := by
  have hc_j : ∀ j : Fin m, ContDiffAt ℝ 2 (fun y ↦ c y j) x := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.contDiffAt.comp x hc
  rw [scaledLagrangianHessian_def]
  refine ((hessianMatrix_isSymm hf).smul ρ).sub ?_
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.transpose_smul, (hessianMatrix_isSymm (hc_j j)).eq]

/-- Under `C²` regularity at `x`, `hessianMatrix (y ↦ scaledLagrangian f c y ρ lam mu) x`
equals `W_ρ(x, λ)` independently of `mu`. -/
theorem hessianMatrix_scaledLagrangian_eq {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (ρ : ℝ)
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n))
    (hf : ContDiffAt ℝ 2 f x) (hc : ContDiffAt ℝ 2 c x) :
    hessianMatrix (fun y ↦ scaledLagrangian f c y ρ lam mu) x =
      scaledLagrangianHessian f c x ρ lam := by
  have hc_j : ∀ j : Fin m, ContDiffAt ℝ 2 (fun y ↦ c y j) x := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.contDiffAt.comp x hc
  have h1 : hessianMatrix (fun y ↦ ρ * f y) x = ρ • hessianMatrix f x := by
    have hfd : fderiv ℝ (fun y ↦ ρ * f y) =ᶠ[𝓝 x] fun y ↦ ρ • fderiv ℝ f y := by
      filter_upwards [(hf.eventually (by norm_num)).mono fun z hz ↦
        hz.differentiableAt (by norm_num)] with z hz
      exact (hz.hasFDerivAt.const_mul ρ).fderiv
    have hd2 : HasFDerivAt (fun y ↦ ρ • fderiv ℝ f y) (ρ • fderiv ℝ (fderiv ℝ f) x) x :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.const_smul
        ρ
    ext a b
    rw [hessianMatrix_apply, hfd.fderiv_eq, hd2.fderiv]
    simp [hessianMatrix_apply]
  have h2 : hessianMatrix (fun y ↦ ∑ j : Fin m, lam j * c y j) x =
      ∑ j : Fin m, lam j • hessianMatrix (fun y ↦ c y j) x := by
    have hfd : fderiv ℝ (fun y ↦ ∑ j : Fin m, lam j * c y j) =ᶠ[𝓝 x]
        fun y ↦ ∑ j : Fin m, lam j • fderiv ℝ (fun z ↦ c z j) y := by
      filter_upwards [Filter.eventually_all.2 fun j ↦
        ((hc_j j).eventually (by norm_num)).mono fun z hz ↦
          hz.differentiableAt (by norm_num)] with z hz
      exact (HasFDerivAt.fun_sum fun j _ ↦ (hz j).hasFDerivAt.const_mul (lam j)).fderiv
    have hsum : HasFDerivAt (fun y ↦ ∑ j : Fin m, lam j • fderiv ℝ (fun z ↦ c z j) y)
        (∑ j : Fin m, lam j • fderiv ℝ (fderiv ℝ (fun z ↦ c z j)) x) x :=
      HasFDerivAt.fun_sum fun j _ ↦
        (((hc_j j).fderiv_right (m := 1) (by norm_num)).differentiableAt
          one_ne_zero).hasFDerivAt.const_smul (lam j)
    ext a b
    rw [hessianMatrix_apply, hfd.fderiv_eq, hsum.fderiv]
    simp [Matrix.sum_apply, hessianMatrix_apply]
  have hLfd : fderiv ℝ (fun y ↦ scaledLagrangian f c y ρ lam mu) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun z ↦ ρ * f z) y - fderiv ℝ (fun z ↦ ∑ j : Fin m, lam j * c z j) y -
        (innerSL ℝ mu : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
    filter_upwards [(hf.eventually (by norm_num)).mono fun z hz ↦ hz.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun j ↦
        ((hc_j j).eventually (by norm_num)).mono fun z hz ↦
          hz.differentiableAt (by norm_num)] with z hzf hzc
    have hd1 := (hzf.const_mul ρ).hasFDerivAt
    have hd2 : HasFDerivAt (fun w ↦ ∑ j : Fin m, lam j * c w j)
        (∑ j : Fin m, lam j • fderiv ℝ (fun y ↦ c y j) z) z :=
      HasFDerivAt.fun_sum fun j _ ↦ (hzc j).hasFDerivAt.const_mul (lam j)
    have hd3 := (innerSL ℝ mu : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt (x := z)
    have hsub : HasFDerivAt (fun w ↦ scaledLagrangian f c w ρ lam mu)
        (fderiv ℝ (fun y ↦ ρ * f y) z - fderiv ℝ (fun y ↦ ∑ j : Fin m, lam j * c y j) z -
          (innerSL ℝ mu : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) z := by
      have heqL : (fun w ↦ scaledLagrangian f c w ρ lam mu) =
          fun w ↦ ρ * f w - (∑ j : Fin m, lam j * c w j) -
            (innerSL ℝ mu : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) w := funext fun w ↦ by
        rw [scaledLagrangian_eq_sum]; congr 1
        change ∑ i : Fin n, mu i * w i = ⟪mu, w⟫_ℝ
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
      rw [heqL, hd2.fderiv]
      exact (hd1.fun_sub hd2).fun_sub hd3
    exact hsub.fderiv
  have hd_f : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ ρ * f z)) x :=
    ((contDiffAt_const.mul hf).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_c : DifferentiableAt ℝ (fderiv ℝ (fun z ↦ ∑ j : Fin m, lam j * c z j)) x :=
    ((ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hc_j j)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  ext a b
  rw [hessianMatrix_apply, hLfd.fderiv_eq,
    ((hd_f.hasFDerivAt.fun_sub hd_c.hasFDerivAt).fun_sub (hasFDerivAt_const _ x)).fderiv]
  simp [scaledLagrangianHessian_def, ← h1, ← h2, hessianMatrix_apply]

/-- Bridge identifying `scaledLagrangianHessian` at `ρ = 1` with `lagrangianHessianMatrix`. -/
theorem scaledLagrangianHessian_one_eq_ncoProgram {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin n)) (hf : ContDiffAt ℝ 2 f x) (hc : ContDiffAt ℝ 2 c x) :
    scaledLagrangianHessian f c x 1 lam =
      (ncoProgram f c).lagrangianHessianMatrix x lam.ofLp mu.ofLp := by
  have hc_j : ∀ j : Fin m, ContDiffAt ℝ 2 ((ncoProgram f c).eqCon j) x := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.contDiffAt.comp x hc
  have hineq : ∀ i : Fin n, ContDiffAt ℝ 2 ((ncoProgram f c).ineqCon i) x := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt
  rw [(ncoProgram f c).lagrangianHessianMatrix_eq_sub lam.ofLp mu.ofLp hf hc_j hineq,
    scaledLagrangianHessian_def, one_smul]
  have hzero : ∑ i : Fin n, mu.ofLp i • hessianMatrix ((ncoProgram f c).ineqCon i) x = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hhi : hessianMatrix ((ncoProgram f c).ineqCon i) x = 0 := by
      ext a b
      rw [hessianMatrix_apply]
      have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) =
          fun _ ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
        ext y d
        exact congr_arg (fun L : StrongDual ℝ _ ↦ L d)
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.fderiv
      change fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)) x _ _ = 0
      rw [hfd]; simp
    simp [hhi]
  simp only [hzero, sub_zero, ncoProgram_obj, ncoProgram_eqCon_fun]

end ScaledLagrangian

/-! ### 4. Constraint Qualifications (MFCQ) and First-Order Optimality (KKT / Fritz-John) -/

section OptimalityConditions

/-- Mangasarian–Fromovitz Constraint Qualification (MFCQ) for `(NCO)` at `x`:
`x` is `(NCO)`-feasible, `{∇c_j(x)}_{j=1}^m` is linearly independent, and there exists
`d ∈ ℝⁿ` with `⟨∇c_j(x), d⟩ = 0` for all `j` and `d_i > 0` whenever `x_i = 0`. -/
def IsNCOMFCQ {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsNCOFeasible c x ∧
    LinearIndependent ℝ (fun j : Fin m ↦ ∇ (fun y ↦ c y j) x) ∧
    ∃ d : EuclideanSpace ℝ (Fin n),
      (∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) ∧
      (∀ i : Fin n, x i = 0 → 0 < d i)

theorem isNCOMFCQ_def {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsNCOMFCQ c x = (IsNCOFeasible c x ∧
      LinearIndependent ℝ (fun j : Fin m ↦ ∇ (fun y ↦ c y j) x) ∧
      ∃ d : EuclideanSpace ℝ (Fin n),
        (∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) ∧
        (∀ i : Fin n, x i = 0 → 0 < d i)) := rfl

@[simp, grind =]
theorem isNCOMFCQ_iff {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsNCOMFCQ c x ↔ IsNCOFeasible c x ∧
      LinearIndependent ℝ (fun j : Fin m ↦ ∇ (fun y ↦ c y j) x) ∧
      ∃ d : EuclideanSpace ℝ (Fin n),
        (∀ j : Fin m, ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ = 0) ∧
        (∀ i : Fin n, x i = 0 → 0 < d i) := Iff.rfl

/-- Bridge equating `IsNCOMFCQ` with feasibility plus `(ncoProgram f c).HasMFCQ`. -/
theorem isNCOMFCQ_iff_ncoProgram {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    IsNCOMFCQ c x ↔ IsNCOFeasible c x ∧ (ncoProgram f c).HasMFCQ x := by
  rw [isNCOMFCQ_iff, (ncoProgram f c).hasMFCQ_iff_gradient x]
  have hineq : ∀ (i : Fin n) (d : EuclideanSpace ℝ (Fin n)),
      ⟪∇ ((ncoProgram f c).ineqCon i) x, d⟫_ℝ = d i := fun i d ↦ by
    change ⟪∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x, d⟫_ℝ = d i
    simp [gradient_coord, EuclideanSpace.inner_single_left]
  simp only [ncoProgram_eqCon_fun, (ncoProgram f c).mem_activeSet_iff, ncoProgram_ineqCon, hineq]

/-- Karush–Kuhn–Tucker (KKT) conditions for `(NCO)` at `(x, λ, μ)`:
`∇ₓ L(x, 1, λ, μ) = 0`, `c(x) = 0`, `x ≥ 0`, `μ ≥ 0`, and `x ⊙ μ = 0`. -/
def IsNCOKKT {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin n)) : Prop :=
  scaledLagrangianGrad f c x 1 lam mu = 0 ∧
    c x = 0 ∧ (∀ i : Fin n, 0 ≤ x i) ∧
    (∀ i : Fin n, 0 ≤ mu i) ∧
    hadamardProd x mu = 0

theorem isNCOKKT_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin n)) :
    IsNCOKKT f c x lam mu = (scaledLagrangianGrad f c x 1 lam mu = 0 ∧
      c x = 0 ∧ (∀ i : Fin n, 0 ≤ x i) ∧
      (∀ i : Fin n, 0 ≤ mu i) ∧
      hadamardProd x mu = 0) := rfl

@[simp, grind =]
theorem isNCOKKT_iff {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (mu : EuclideanSpace ℝ (Fin n)) :
    IsNCOKKT f c x lam mu ↔ scaledLagrangianGrad f c x 1 lam mu = 0 ∧
      c x = 0 ∧ (∀ i : Fin n, 0 ≤ x i) ∧
      (∀ i : Fin n, 0 ≤ mu i) ∧
      hadamardProd x mu = 0 := Iff.rfl

private lemma sum_ineq_grad_eq {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (mu : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, mu.ofLp i • ∇ ((ncoProgram f c).ineqCon i) x = mu := by
  have hgrad : ∀ i : Fin n, ∇ ((ncoProgram f c).ineqCon i) x = EuclideanSpace.single i (1 : ℝ) :=
    fun i ↦ gradient_coord i x
  simp_rw [hgrad]
  exact sum_smul_single_eq mu

/-- Bridge equating `IsNCOKKT` with `(ncoProgram f c).IsKKTPoint`. -/
theorem isNCOKKT_iff_isKKTPoint {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)) :
    IsNCOKKT f c x lam mu ↔ (ncoProgram f c).IsKKTPoint x lam.ofLp mu.ofLp := by
  rw [(ncoProgram f c).isKKTPoint_iff_gradient, isFeasible_ncoProgram_iff, isNCOFeasible_iff,
    isNCOKKT_iff, hadamardProd_eq_zero_iff]
  have hstat : scaledLagrangianGrad f c x 1 lam mu =
      ∇ (ncoProgram f c).obj x - (∑ j : Fin m, lam.ofLp j • ∇ ((ncoProgram f c).eqCon j) x) -
        (∑ i : Fin n, mu.ofLp i • ∇ ((ncoProgram f c).ineqCon i) x) := by
    rw [sum_ineq_grad_eq, scaledLagrangianGrad_def, one_smul]; rfl
  rw [hstat]
  exact ⟨fun ⟨hs, hc, hx, hmu, hcomp⟩ ↦
      ⟨⟨hc, hx⟩, hmu, fun i ↦ by simpa [mul_comm] using hcomp i, hs⟩,
    fun ⟨⟨hc, hx⟩, hmu, hcomp, hs⟩ ↦
      ⟨hs, hc, hx, hmu, fun i ↦ by simpa [mul_comm] using hcomp i⟩⟩

/-- First-order KKT necessity under MFCQ for `(NCO)`. -/
theorem exists_isNCOKKT_of_isLocalMinOn_hasNCOMFCQ {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hmin : IsLocalMinOn f (ncoFeasibleSet c) x)
    (hf : DifferentiableAt ℝ f x) (hc : ContDiffAt ℝ 1 c x) (hmfcq : IsNCOMFCQ c x) :
    ∃ (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)),
      IsNCOKKT f c x lam mu := by
  have hmfcq' := (isNCOMFCQ_iff_ncoProgram f c x).1 hmfcq
  have hfeas : (ncoProgram f c).IsFeasible x := (isFeasible_ncoProgram_iff f c x).2 hmfcq'.1
  have hmin' : IsLocalMinOn (ncoProgram f c).obj (ncoProgram f c).feasibleSet x := by
    simpa [feasibleSet_ncoProgram_eq] using hmin
  have hEq : ∀ j : Fin m, ContDiffAt ℝ 1 ((ncoProgram f c).eqCon j) x := fun j ↦
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).contDiff.contDiffAt.comp x hc
  have hIneq : ∀ i : Fin n, ContDiffAt ℝ 1 ((ncoProgram f c).ineqCon i) x := fun i ↦
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt
  obtain ⟨lam, mu, hkkt⟩ :=
    (ncoProgram f c).exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasMFCQ hfeas hmin' hf hEq hIneq
      hmfcq'.2
  exact ⟨WithLp.toLp 2 lam, WithLp.toLp 2 mu,
    (isNCOKKT_iff_isKKTPoint f c x (WithLp.toLp 2 lam) (WithLp.toLp 2 mu)).2 hkkt⟩

/-- Normalized Fritz-John optimality for `(NCO)` at `(x, ρ, λ, μ)` using the scaled Lagrangian
with multiplier normalization `ρ + ‖λ‖₁ + ‖μ‖₁ = 1`. -/
def IsNCOFritzJohn {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)) : Prop :=
  0 ≤ ρ ∧ (∀ i : Fin n, 0 ≤ mu i) ∧ ρ + l1VecNorm lam + l1VecNorm mu = 1 ∧
    IsNCOFeasible c x ∧ hadamardProd x mu = 0 ∧ scaledLagrangianGrad f c x ρ lam mu = 0

theorem isNCOFritzJohn_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)) :
    IsNCOFritzJohn f c x ρ lam mu =
      (0 ≤ ρ ∧ (∀ i : Fin n, 0 ≤ mu i) ∧ ρ + l1VecNorm lam + l1VecNorm mu = 1 ∧
        IsNCOFeasible c x ∧ hadamardProd x mu = 0 ∧
        scaledLagrangianGrad f c x ρ lam mu = 0) := rfl

@[simp, grind =]
theorem isNCOFritzJohn_iff {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)) :
    IsNCOFritzJohn f c x ρ lam mu ↔
      0 ≤ ρ ∧ (∀ i : Fin n, 0 ≤ mu i) ∧ ρ + l1VecNorm lam + l1VecNorm mu = 1 ∧
        IsNCOFeasible c x ∧ hadamardProd x mu = 0 ∧
        scaledLagrangianGrad f c x ρ lam mu = 0 := Iff.rfl

/-- Bridge equating `IsNCOFritzJohn` with `(ncoProgram f c).IsFritzJohnPoint`. -/
theorem isNCOFritzJohn_iff_isFritzJohnPoint {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (ρ : ℝ) (lam : EuclideanSpace ℝ (Fin m)) (mu : EuclideanSpace ℝ (Fin n)) :
    IsNCOFritzJohn f c x ρ lam mu ↔
      (ncoProgram f c).IsFritzJohnPoint x ρ lam.ofLp mu.ofLp := by
  rw [(ncoProgram f c).isFritzJohnPoint_iff_gradient, isFeasible_ncoProgram_iff,
    isNCOFritzJohn_iff, hadamardProd_eq_zero_iff]
  have hstat : scaledLagrangianGrad f c x ρ lam mu =
      ρ • ∇ (ncoProgram f c).obj x - (∑ j : Fin m, lam.ofLp j • ∇ ((ncoProgram f c).eqCon j) x) -
        (∑ i : Fin n, mu.ofLp i • ∇ ((ncoProgram f c).ineqCon i) x) := by
    rw [sum_ineq_grad_eq, scaledLagrangianGrad_def]; rfl
  rw [hstat]
  have hl1_eq : ∀ (hmu : ∀ i : Fin n, 0 ≤ mu i),
      l1VecNorm lam + l1VecNorm mu = (∑ j : Fin m, |lam.ofLp j|) + (∑ i : Fin n, mu.ofLp i) :=
    fun hmu ↦ by
      rw [l1VecNorm_def, l1VecNorm_def]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hmu i)
  constructor
  · rintro ⟨hρ, hmu, hsum1, hfeas, hcomp, hst⟩
    rw [add_assoc, hl1_eq hmu, ← add_assoc] at hsum1
    exact ⟨hfeas, hρ, hmu, hsum1, fun i ↦ by simpa [mul_comm] using hcomp i, hst⟩
  · rintro ⟨hfeas, hρ, hmu, hsum1, hcomp, hst⟩
    refine ⟨hρ, hmu, ?_, hfeas, fun i ↦ by simpa [mul_comm] using hcomp i, hst⟩
    rw [add_assoc, hl1_eq hmu, ← add_assoc]
    exact hsum1

/-- Under MFCQ, the objective multiplier `ρ` in any `(NCO)` Fritz-John point is positive. -/
theorem IsNCOFritzJohn.rho_pos_of_isNCOMFCQ {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ} {lam : EuclideanSpace ℝ (Fin m)} {mu : EuclideanSpace ℝ (Fin n)}
    (hfj : IsNCOFritzJohn f c x ρ lam mu) (hmfcq : IsNCOMFCQ c x) : 0 < ρ :=
  ((isNCOFritzJohn_iff_isFritzJohnPoint f c x ρ lam mu).1 hfj).yObj_pos_of_hasMFCQ
    ((isNCOMFCQ_iff_ncoProgram f c x).1 hmfcq).2

/-- Under MFCQ, normalizing an `(NCO)` Fritz-John point by `ρ > 0` yields `(NCO)` KKT
multipliers `(ρ⁻¹ • λ, ρ⁻¹ • μ)`. -/
theorem IsNCOFritzJohn.toKKT_of_isNCOMFCQ {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ} {lam : EuclideanSpace ℝ (Fin m)} {mu : EuclideanSpace ℝ (Fin n)}
    (hfj : IsNCOFritzJohn f c x ρ lam mu) (hmfcq : IsNCOMFCQ c x) :
    IsNCOKKT f c x (ρ⁻¹ • lam) (ρ⁻¹ • mu) := by
  have hk := ((isNCOFritzJohn_iff_isFritzJohnPoint f c x ρ lam mu).1 hfj).toKKT_of_hasMFCQ
    ((isNCOMFCQ_iff_ncoProgram f c x).1 hmfcq).2
  have h1 : (ρ⁻¹ • lam).ofLp = fun j ↦ lam.ofLp j / ρ := by ext j; simp [div_eq_inv_mul]
  have h2 : (ρ⁻¹ • mu).ofLp = fun i ↦ mu.ofLp i / ρ := by ext i; simp [div_eq_inv_mul]
  rw [isNCOKKT_iff_isKKTPoint, h1, h2]
  exact hk

/-- Every `(NCO)` KKT point normalizes to an `(NCO)` Fritz-John point with `ρ > 0`. -/
theorem IsNCOKKT.toFritzJohn {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin n)}
    {lam : EuclideanSpace ℝ (Fin m)} {mu : EuclideanSpace ℝ (Fin n)}
    (hkkt : IsNCOKKT f c x lam mu) :
    let s : ℝ := 1 + l1VecNorm lam + l1VecNorm mu
    0 < 1 / s ∧ IsNCOFritzJohn f c x (1 / s) (s⁻¹ • lam) (s⁻¹ • mu) := by
  have hk' := (isNCOKKT_iff_isKKTPoint f c x lam mu).1 hkkt
  have hfj := hk'.toFritzJohn
  have hl1_mu : l1VecNorm mu = ∑ i : Fin n, mu.ofLp i := by
    rw [l1VecNorm_def]; exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hkkt.2.2.2.1 i)
  have hs_pos : 0 < 1 + l1VecNorm lam + l1VecNorm mu := by
    linarith [l1VecNorm_nonneg lam, l1VecNorm_nonneg mu]
  refine ⟨one_div_pos.2 hs_pos, ?_⟩
  have hs_eq : 1 + l1VecNorm lam + l1VecNorm mu =
      1 + (∑ i, |lam.ofLp i|) + (∑ j, mu.ofLp j) := by rw [← hl1_mu]; rfl
  have hlam : ((1 + l1VecNorm lam + l1VecNorm mu)⁻¹ • lam).ofLp =
      fun j ↦ lam.ofLp j / (1 + ∑ i, |lam.ofLp i| + ∑ j, mu.ofLp j) := by
    ext j; rw [← hs_eq]; simp [div_eq_inv_mul]
  have hmu : ((1 + l1VecNorm lam + l1VecNorm mu)⁻¹ • mu).ofLp =
      fun i ↦ mu.ofLp i / (1 + ∑ i, |lam.ofLp i| + ∑ j, mu.ofLp j) := by
    ext i; rw [← hs_eq]; simp [div_eq_inv_mul]
  rw [isNCOFritzJohn_iff_isFritzJohnPoint, hlam, hmu, hs_eq]
  exact hfj

end OptimalityConditions

/-! ### 5. Standard Assumptions and Compactness/Taylor Consequences -/

section StandardAssumptions

/-- Standard Funnel-SQP assumptions for `(NCO)` on a set `X ⊆ ℝⁿ` with Hessian bound `M > 0`:
1. `X` is nonempty and compact.
2. `f` and `c` are `C²` on an open set `U ⊇ X`.
3. Objective and constraint Hessians satisfy `‖H(x)‖₂ ≤ M` for all `x ∈ X`. -/
def HasNCOAssumptions {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n))) (M : ℝ) : Prop :=
  X.Nonempty ∧ IsCompact X ∧
    (∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ X ⊆ U ∧ ContDiffOn ℝ 2 f U ∧ ContDiffOn ℝ 2 c U) ∧
    0 < M ∧ ∀ x ∈ X,
      ‖hessianMatrix f x‖ ≤ M ∧ ∀ j : Fin m, ‖hessianMatrix (fun y ↦ c y j) x‖ ≤ M

theorem hasNCOAssumptions_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n))) (M : ℝ) :
    HasNCOAssumptions f c X M = (X.Nonempty ∧ IsCompact X ∧
      (∃ U : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ X ⊆ U ∧ ContDiffOn ℝ 2 f U ∧ ContDiffOn ℝ 2 c U) ∧
      0 < M ∧ ∀ x ∈ X,
        ‖hessianMatrix f x‖ ≤ M ∧ ∀ j : Fin m, ‖hessianMatrix (fun y ↦ c y j) x‖ ≤ M) := rfl

@[simp, grind =]
theorem hasNCOAssumptions_iff {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (X : Set (EuclideanSpace ℝ (Fin n))) (M : ℝ) :
    HasNCOAssumptions f c X M ↔ X.Nonempty ∧ IsCompact X ∧
      (∃ U : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen U ∧ X ⊆ U ∧ ContDiffOn ℝ 2 f U ∧ ContDiffOn ℝ 2 c U) ∧
      0 < M ∧ ∀ x ∈ X,
        ‖hessianMatrix f x‖ ≤ M ∧ ∀ j : Fin m, ‖hessianMatrix (fun y ↦ c y j) x‖ ≤ M := Iff.rfl

/-- Compactness and `C²` regularity on an open superset automatically yield a uniform positive
Hessian bound `M > 0` satisfying `HasNCOAssumptions`. -/
theorem HasNCOAssumptions.of_compact_contDiffOn {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {X U : Set (EuclideanSpace ℝ (Fin n))} (hXne : X.Nonempty) (hX : IsCompact X)
    (hU : IsOpen U) (hXU : X ⊆ U) (hf : ContDiffOn ℝ 2 f U) (hc : ContDiffOn ℝ 2 c U) :
    ∃ M > 0, HasNCOAssumptions f c X M := by
  have hf_cont : ContinuousOn (fun x ↦ ‖hessianMatrix f x‖) X :=
    ((continuousOn_hessianMatrix_of_contDiffOn hU hf).norm).mono hXU
  obtain ⟨xf, _, hxf⟩ := hX.exists_isMaxOn hXne hf_cont
  have hc_j : ∀ j : Fin m, ContDiffOn ℝ 2 (fun y ↦ c y j) U :=
    (contDiffOn_euclidean_iff).1 hc
  have hmax_c : ∀ j : Fin m, ∃ xj ∈ X, ∀ x ∈ X,
      ‖hessianMatrix (fun y ↦ c y j) x‖ ≤ ‖hessianMatrix (fun y ↦ c y j) xj‖ := fun j ↦ by
    obtain ⟨xj, hxjX, hxj⟩ := hX.exists_isMaxOn hXne
      (((continuousOn_hessianMatrix_of_contDiffOn hU (hc_j j)).norm).mono hXU)
    exact ⟨xj, hxjX, fun x hx ↦ hxj hx⟩
  choose xj _ hxj using hmax_c
  let fBound : ℝ := ‖hessianMatrix f xf‖
  let cBound : ℝ := ∑ k : Fin m, ‖hessianMatrix (fun y ↦ c y k) (xj k)‖
  let M : ℝ := max 1 (max fBound cBound)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M, hMpos, hXne, hX, ⟨U, hU, hXU, hf, hc⟩, hMpos, fun x hx ↦ ⟨?_, fun j ↦ ?_⟩⟩
  · exact (hxf hx).trans ((le_max_left fBound cBound).trans (le_max_right 1 _))
  · have hsum : ‖hessianMatrix (fun y ↦ c y j) (xj j)‖ ≤ cBound :=
      Finset.single_le_sum (f := fun k ↦ ‖hessianMatrix (fun y ↦ c y k) (xj k)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    exact (hxj j x hx).trans (hsum.trans ((le_max_right fBound cBound).trans (le_max_right 1 _)))

namespace HasNCOAssumptions

variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {X : Set (EuclideanSpace ℝ (Fin n))} {M : ℝ}

/-- Continuity of `f` on `X` under `HasNCOAssumptions`. -/
theorem continuousOn_obj (hA : HasNCOAssumptions f c X M) : ContinuousOn f X := by
  obtain ⟨_, _, ⟨U, _, hXU, hf, _⟩, _⟩ := (hasNCOAssumptions_iff f c X M).1 hA
  exact (hf.continuousOn).mono hXU

/-- Continuity of `c` on `X` under `HasNCOAssumptions`. -/
theorem continuousOn_con (hA : HasNCOAssumptions f c X M) : ContinuousOn c X := by
  obtain ⟨_, _, ⟨U, _, hXU, _, hc⟩, _⟩ := (hasNCOAssumptions_iff f c X M).1 hA
  exact (hc.continuousOn).mono hXU

/-- Objective `f` is bounded below on `X` under `HasNCOAssumptions`. -/
theorem bddBelow_obj (hA : HasNCOAssumptions f c X M) : BddBelow (f '' X) :=
  (hA.2.1.image_of_continuousOn hA.continuousOn_obj).bddBelow

/-- Objective `f` attains uniform lower and upper bounds on `X`. -/
theorem exists_obj_bounds (hA : HasNCOAssumptions f c X M) :
    ∃ fMin fMax : ℝ, ∀ x ∈ X, fMin ≤ f x ∧ f x ≤ fMax := by
  obtain ⟨hXne, hX, _⟩ := (hasNCOAssumptions_iff f c X M).1 hA
  obtain ⟨xmin, _, hxmin⟩ := hX.exists_isMinOn hXne hA.continuousOn_obj
  obtain ⟨xmax, _, hxmax⟩ := hX.exists_isMaxOn hXne hA.continuousOn_obj
  exact ⟨f xmin, f xmax, fun x hx ↦ ⟨hxmin hx, hxmax hx⟩⟩

/-- Infeasibility `h(x) = ‖c(x)‖₁` is uniformly bounded on `X`. -/
theorem exists_infeasibility_bound (hA : HasNCOAssumptions f c X M) :
    ∃ hMax : ℝ, ∀ x ∈ X, ncoInfeasibility c x ≤ hMax := by
  obtain ⟨hXne, hX, _⟩ := (hasNCOAssumptions_iff f c X M).1 hA
  have hcont : ContinuousOn (ncoInfeasibility c) X := by
    have h1 : Continuous (fun v : EuclideanSpace ℝ (Fin m) ↦
        ‖(PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin m ↦ ℝ)).symm
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ) v)‖) :=
      ((PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin m ↦ ℝ)).symm.continuous.comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).continuous).norm
    have heq : (fun v : EuclideanSpace ℝ (Fin m) ↦
        ‖(PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin m ↦ ℝ)).symm
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ) v)‖) = l1VecNorm := by
      ext v; exact (l1VecNorm_eq_piLp_one v).symm
    rw [heq] at h1
    exact h1.comp_continuousOn hA.continuousOn_con
  obtain ⟨xmax, _, hxmax⟩ := hX.exists_isMaxOn hXne hcont
  exact ⟨ncoInfeasibility c xmax, fun x hx ↦ hxmax hx⟩

private lemma continuousOn_grad_norm {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {X U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hXU : X ⊆ U)
    (hφ : ContDiffOn ℝ 2 φ U) : ContinuousOn (fun x ↦ ‖∇ φ x‖) X := by
  have hfd : ContinuousOn (fderiv ℝ φ) U := by
    have := (hφ.fderivWithin (m := 1) hU.uniqueDiffOn (by norm_num)).continuousOn
    exact this.congr fun x hx ↦
      (fderivWithin_eq_fderiv (hU.uniqueDiffWithinAt hx)
        ((hφ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx))).symm
  have hgrad : ContinuousOn (∇ φ) U :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn hfd
  exact (hgrad.norm).mono hXU

/-- Uniform gradient norm bound `G > 0` on `X` for `∇f` and all `∇c_j`. -/
theorem exists_grad_bound (hA : HasNCOAssumptions f c X M) :
    ∃ G > 0, ∀ x ∈ X, ‖∇ f x‖ ≤ G ∧ ∀ j : Fin m, ‖∇ (fun y ↦ c y j) x‖ ≤ G := by
  obtain ⟨hXne, hX, ⟨U, hU, hXU, hf, hc⟩, _⟩ := (hasNCOAssumptions_iff f c X M).1 hA
  obtain ⟨xf, _, hxf⟩ := hX.exists_isMaxOn hXne (continuousOn_grad_norm hU hXU hf)
  have hc_j : ∀ j : Fin m, ContDiffOn ℝ 2 (fun y ↦ c y j) U :=
    (contDiffOn_euclidean_iff).1 hc
  have hmax_c : ∀ j : Fin m, ∃ xj ∈ X, ∀ x ∈ X,
      ‖∇ (fun y ↦ c y j) x‖ ≤ ‖∇ (fun y ↦ c y j) xj‖ := fun j ↦ by
    obtain ⟨xj, hxjX, hxj⟩ := hX.exists_isMaxOn hXne (continuousOn_grad_norm hU hXU (hc_j j))
    exact ⟨xj, hxjX, fun x hx ↦ hxj hx⟩
  choose xj _ hxj using hmax_c
  let gF : ℝ := ‖∇ f xf‖
  let gC : ℝ := ∑ k : Fin m, ‖∇ (fun y ↦ c y k) (xj k)‖
  let G : ℝ := max 1 (max gF gC)
  have hGpos : 0 < G := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨G, hGpos, fun x hx ↦ ⟨?_, fun j ↦ ?_⟩⟩
  · exact (hxf hx).trans ((le_max_left gF gC).trans (le_max_right 1 _))
  · have hsum : ‖∇ (fun y ↦ c y j) (xj j)‖ ≤ gC :=
      Finset.single_le_sum (f := fun k ↦ ‖∇ (fun y ↦ c y k) (xj k)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    exact (hxj j x hx).trans (hsum.trans ((le_max_right gF gC).trans (le_max_right 1 _)))

/-- Quadratic Taylor bound on the `ℓ₁` infeasibility `h(x + d)` along a segment inside `X`:
`h(x + d) ≤ ∑ j, |c_j(x) + ⟨∇c_j(x), d⟩| + m * n * (M / 2) * ‖d‖_∞²`. -/
theorem ncoInfeasibility_quad_error_le (hA : HasNCOAssumptions f c X M)
    {x d : EuclideanSpace ℝ (Fin n)} (hseg : segment ℝ x (x + d) ⊆ X) :
    ncoInfeasibility c (x + d) ≤
      (∑ j : Fin m, |c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ|) +
        (m : ℝ) * (n : ℝ) * (M / 2) * (linfVecNorm d) ^ 2 := by
  obtain ⟨_, _, ⟨U, hU, hXU, _, hc⟩, hMpos, hM⟩ := (hasNCOAssumptions_iff f c X M).1 hA
  have hc_j : ∀ j : Fin m, ContDiffOn ℝ 2 (fun y ↦ c y j) U :=
    (contDiffOn_euclidean_iff).1 hc
  have hsegU : segment ℝ x (x + d) ⊆ U := hseg.trans hXU
  have hj_le : ∀ j : Fin m, |c (x + d) j| ≤
      |c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ| + (M / 2) * ‖d‖ ^ 2 := fun j ↦ by
    have hrem := second_order_taylor_bound_of_hessian_bound hU (hc_j j) hsegU
      fun z hz ↦ (hM z (hseg hz)).2 j
    have htri := abs_sub_abs_le_abs_sub (c (x + d) j) (c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ)
    have heq : c (x + d) j - (c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ) =
        c (x + d) j - c x j - ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ := by ring
    rw [heq] at htri
    linarith [htri, hrem]
  have hsum_le : ncoInfeasibility c (x + d) ≤
      (∑ j : Fin m, |c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ|) + (m : ℝ) * ((M / 2) * ‖d‖ ^ 2) := by
    calc ncoInfeasibility c (x + d)
        = ∑ j : Fin m, |c (x + d) j| := rfl
      _ ≤ ∑ j : Fin m, (|c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ| + (M / 2) * ‖d‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hj_le j
      _ = (∑ j : Fin m, |c x j + ⟪∇ (fun y ↦ c y j) x, d⟫_ℝ|) +
            (m : ℝ) * ((M / 2) * ‖d‖ ^ 2) := by
          rw [Finset.sum_add_distrib]; simp [Finset.sum_const, nsmul_eq_mul]
  have htail : (m : ℝ) * ((M / 2) * ‖d‖ ^ 2) ≤
      (m : ℝ) * (n : ℝ) * (M / 2) * (linfVecNorm d) ^ 2 := by
    have hsq := norm_sq_le_card_mul_linfVecNorm_sq d
    have hmn : 0 ≤ (m : ℝ) * (M / 2) := mul_nonneg (Nat.cast_nonneg m) (by linarith)
    nlinarith
  linarith

end HasNCOAssumptions

end StandardAssumptions

/-! ### 6. Concrete `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private abbrev R1 := EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ R2 :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma hasFDerivAt_coord_sq (i : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y i) ^ 2)
      (InnerProductSpace.toDual ℝ R2 ((2 * x i) • EuclideanSpace.single i (1 : ℝ))) x := by
  have hd := (hasFDerivAt_coord i x).mul (hasFDerivAt_coord i x)
  have hfun : (fun y : R2 ↦ (y i) ^ 2) = fun y : R2 ↦ y i * y i := funext fun y ↦ sq (y i)
  have heq : x i • InnerProductSpace.toDual ℝ R2 (EuclideanSpace.single i (1 : ℝ)) +
      x i • InnerProductSpace.toDual ℝ R2 (EuclideanSpace.single i (1 : ℝ)) =
      InnerProductSpace.toDual ℝ R2 ((2 * x i) • EuclideanSpace.single i (1 : ℝ)) := by
    ext v; simp [two_mul]; ring
  rw [hfun, ← heq]
  exact hd

private lemma gradient_coord_sq (i : Fin 2) (x : R2) :
    ∇ (fun y : R2 ↦ (y i) ^ 2) x = (2 * x i) • EuclideanSpace.single i (1 : ℝ) :=
  (hasGradientAt_iff_hasFDerivAt.2 (hasFDerivAt_coord_sq i x)).gradient

private lemma gradient_linear2 (a b d : ℝ) (x : R2) :
    ∇ (fun y : R2 ↦ a * y 0 + b * y 1 + d) x =
      a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ) := by
  have h1 := (((hasFDerivAt_coord 0 x).const_mul a).add
    ((hasFDerivAt_coord 1 x).const_mul b)).add_const d
  have heq : a • InnerProductSpace.toDual ℝ R2 (EuclideanSpace.single 0 (1 : ℝ)) +
      b • InnerProductSpace.toDual ℝ R2 (EuclideanSpace.single 1 (1 : ℝ)) =
      InnerProductSpace.toDual ℝ R2
        (a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ)) := by
    simp [map_add, map_smul]
  rw [heq] at h1
  exact (hasGradientAt_iff_hasFDerivAt.2 h1).gradient

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`:
`min {x₀² + x₁² | x₀ + x₁ - 1 = 0, x ≥ 0}` on `closedBall 0 2` at `x* = (1/2, 1/2)`
satisfies `IsNCOFeasible`, `IsNCOMFCQ`, `IsNCOKKT` (`λ* = 1`, `μ* = 0`), global optimality,
and `HasNCOAssumptions` with `M = 2`. -/
theorem exists_nco_mfcq_kkt_assumptions_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (x lam : _) (mu : EuclideanSpace ℝ (Fin 2)) (X : Set (EuclideanSpace ℝ (Fin 2))),
      x ∈ X ∧ IsNCOFeasible c x ∧ ncoInfeasibility c x = 0 ∧ ncoActiveSet x = ∅ ∧
      IsNCOMFCQ c x ∧ IsNCOKKT f c x lam mu ∧ IsMinOn f (ncoFeasibleSet c) x ∧
      HasNCOAssumptions f c X 2 := by
  let f : R2 → ℝ := fun y ↦ (y 0) ^ 2 + (y 1) ^ 2
  let c : R2 → R1 := fun y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ y 0 + y 1 - 1)
  let x : R2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let lam : R1 := WithLp.toLp 2 ![1]
  let mu : R2 := 0
  let X : Set R2 := Metric.closedBall 0 2
  have hx0 : x 0 = 1 / 2 := rfl
  have hx1 : x 1 = 1 / 2 := rfl
  have hfeas : IsNCOFeasible c x := by
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num [x]⟩
    ext j; fin_cases j; simp [c, hx0, hx1]; norm_num
  have hact : ncoActiveSet x = ∅ := by
    ext i; fin_cases i <;> simp [ncoActiveSet, hx0, hx1]
  have hgrad_c0 : ∇ (fun y : R2 ↦ c y 0) x =
      EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) := by
    have hc0 : (fun y : R2 ↦ c y 0) = fun y ↦ 1 * y 0 + 1 * y 1 + (-1) := by
      ext y; simp [c]; ring
    simpa [hc0] using gradient_linear2 1 1 (-1) x
  have hgrad_f : ∇ f x = EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) := by
    have hd : HasFDerivAt f (InnerProductSpace.toDual ℝ R2
        (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))) x := by
      convert (hasFDerivAt_coord_sq 0 x).add (hasFDerivAt_coord_sq 1 x) using 1
      ext v; simp [hx0, hx1, EuclideanSpace.inner_single_left]
    exact (hasGradientAt_iff_hasFDerivAt.2 hd).gradient
  have hmfcq : IsNCOMFCQ c x := by
    refine ⟨hfeas, ?_, 0, fun _ ↦ inner_zero_right _, fun i hi ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro a ha j; fin_cases j
      simpa [hgrad_c0] using congr_arg (fun v : R2 ↦ v 0) ha
    · fin_cases i <;> exact False.elim (by dsimp at hi; norm_num [hx0, hx1] at hi)
  have hkkt : IsNCOKKT f c x lam mu := by
    refine ⟨?_, hfeas.1, hfeas.2, fun _ ↦ le_rfl, by ext i; simp [mu]⟩
    rw [scaledLagrangianGrad_def]
    simp [lam, mu, hgrad_f, hgrad_c0]
  have hmin : IsMinOn f (ncoFeasibleSet c) x := fun y hy ↦ by
    have hy0 : c y 0 = 0 := by simp [hy.1]
    have hsum : y 0 + y 1 = 1 := by linarith [show y 0 + y 1 - 1 = 0 from hy0]
    change (x 0) ^ 2 + (x 1) ^ 2 ≤ (y 0) ^ 2 + (y 1) ^ 2
    rw [hx0, hx1]; nlinarith [sq_nonneg (y 0 - y 1)]
  have hxX : x ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, hx0, hx1]; norm_num
  have hf_cd : ContDiff ℝ 2 f := ((proj2 0).contDiff.pow 2).add ((proj2 1).contDiff.pow 2)
  have hc_cd : ContDiff ℝ 2 c := contDiff_euclidean_iff.2 fun _ ↦
    ((proj2 0).contDiff.add (proj2 1).contDiff).sub contDiff_const
  have hassump : HasNCOAssumptions f c X 2 := by
    refine ⟨⟨x, hxX⟩, isCompact_closedBall 0 2,
      ⟨Set.univ, isOpen_univ, Set.subset_univ _, hf_cd.contDiffOn, hc_cd.contDiffOn⟩,
      by norm_num, fun z _ ↦ ⟨?_, fun j ↦ ?_⟩⟩
    · let dual2 : R2 →L[ℝ] StrongDual ℝ R2 :=
        (2 : ℝ) • (InnerProductSpace.toDual ℝ R2).toContinuousLinearMap
      have hfd_f : fderiv ℝ f = fun y : R2 ↦ dual2 y := by
        ext y v
        have htot := (hasFDerivAt_coord_sq 0 y).add (hasFDerivAt_coord_sq 1 y)
        change (fderiv ℝ ((fun w ↦ (w 0) ^ 2) + fun w ↦ (w 1) ^ 2) y) v = dual2 y v
        rw [htot.fderiv]
        simp [dual2, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
        ring
      have hf2 : fderiv ℝ (fderiv ℝ f) z = dual2 := by
        rw [hfd_f]; exact dual2.hasFDerivAt.fderiv
      rw [opNorm_hessianMatrix_eq_opNorm_fderiv2, hf2]
      calc ‖dual2‖
          ≤ ‖(2 : ℝ)‖ * ‖(InnerProductSpace.toDual ℝ R2).toContinuousLinearMap‖ := norm_smul_le _ _
        _ ≤ 2 * 1 := by
            have h1 : ‖(InnerProductSpace.toDual ℝ R2).toContinuousLinearMap‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
            nlinarith [show ‖(2 : ℝ)‖ = (2 : ℝ) by norm_num]
        _ = 2 := by norm_num
    · have hfd_c : fderiv ℝ (fun y : R2 ↦ c y j) = fun _ ↦ (proj2 0 + proj2 1 : R2 →L[ℝ] ℝ) := by
        ext y v
        have hd := ((proj2 0).hasFDerivAt (x := y).add (proj2 1).hasFDerivAt).sub_const (1 : ℝ)
        exact congr_arg (fun L : StrongDual ℝ R2 ↦ L v) hd.fderiv
      have hc2 : fderiv ℝ (fderiv ℝ (fun y : R2 ↦ c y j)) z = 0 := by rw [hfd_c]; simp
      rw [opNorm_hessianMatrix_eq_opNorm_fderiv2, hc2, norm_zero]
      norm_num
  exact ⟨f, c, x, lam, mu, X, hxX, hfeas, (ncoInfeasibility_eq_zero_iff c x).2 hfeas.1,
    hact, hmfcq, hkkt, hmin, hassump⟩

/-- Active-bound witness on `EuclideanSpace ℝ (Fin 2)`:
`min {2 x₀ + x₁ | x₀ + x₁ - 1 = 0, x ≥ 0}` at `x* = (0, 1)` has `0 ∈ ncoActiveSet x*`,
satisfies `IsNCOMFCQ` (witnessed by `d = (1, -1)`), and satisfies `IsNCOKKT` with
`λ* = 1`, `μ* = (1, 0)` (positive multiplier on the active bound). -/
theorem exists_nco_active_mfcq_kkt_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (x lam : _) (mu : EuclideanSpace ℝ (Fin 2)),
      (0 : Fin 2) ∈ ncoActiveSet x ∧ (1 : Fin 2) ∉ ncoActiveSet x ∧
      IsNCOMFCQ c x ∧ IsNCOKKT f c x lam mu ∧ 0 < mu 0 := by
  let f : R2 → ℝ := fun y ↦ 2 * y 0 + y 1
  let c : R2 → R1 := fun y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ y 0 + y 1 - 1)
  let x : R2 := WithLp.toLp 2 ![0, 1]
  let lam : R1 := WithLp.toLp 2 ![1]
  let mu : R2 := WithLp.toLp 2 ![1, 0]
  have hx0 : x 0 = 0 := rfl
  have hx1 : x 1 = 1 := rfl
  have hfeas : IsNCOFeasible c x := by
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num [x]⟩
    ext j; fin_cases j; simp [c, hx0, hx1]
  have hgrad_c0 : ∇ (fun y : R2 ↦ c y 0) x =
      EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) := by
    have hc0 : (fun y : R2 ↦ c y 0) = fun y ↦ 1 * y 0 + 1 * y 1 + (-1) := by
      ext y; simp [c]; ring
    simpa [hc0] using gradient_linear2 1 1 (-1) x
  have hgrad_f : ∇ f x =
      (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) := by
    have hf0 : f = fun y : R2 ↦ 2 * y 0 + 1 * y 1 + 0 := by ext y; simp [f]
    simpa [hf0] using gradient_linear2 2 1 0 x
  have hmfcq : IsNCOMFCQ c x := by
    let d : R2 := WithLp.toLp 2 ![1, -1]
    refine ⟨hfeas, ?_, d, fun j ↦ ?_, fun i hi ↦ ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro a ha j; fin_cases j
      simpa [hgrad_c0] using congr_arg (fun v : R2 ↦ v 0) ha
    · fin_cases j
      simp [hgrad_c0, inner_add_left, EuclideanSpace.inner_single_left, d]
    · fin_cases i
      · norm_num [d]
      · dsimp at hi; norm_num [hx1] at hi
  have hkkt : IsNCOKKT f c x lam mu := by
    refine ⟨?_, hfeas.1, hfeas.2, fun i ↦ by fin_cases i <;> norm_num [mu], ?_⟩
    · rw [scaledLagrangianGrad_def]
      ext i
      fin_cases i
      · simp [lam, mu, hgrad_f, hgrad_c0]; norm_num
      · simp [lam, mu, hgrad_f, hgrad_c0]
    · ext i; fin_cases i <;> simp [x, mu]
  exact ⟨f, c, x, lam, mu, by simp [ncoActiveSet, hx0], by simp [ncoActiveSet, hx1],
    hmfcq, hkkt, by norm_num [mu]⟩

/-- Negative witness and abnormal Fritz-John sharpness on `EuclideanSpace ℝ (Fin 2)`:
`min {-x₀ | x₀² = 0, x ≥ 0}` at `x* = (0, 0)` is feasible and a global minimizer, yet
fails `IsNCOMFCQ`, admits no KKT multipliers `(λ, μ)`, and satisfies `IsNCOFritzJohn`
with `ρ = 0`. Moreover, `ncoInfeasibility` is strictly positive off the feasible set. -/
theorem exists_nco_feasible_not_mfcq_not_kkt_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (x xOff : EuclideanSpace ℝ (Fin 2)),
      IsNCOFeasible c x ∧ IsMinOn f (ncoFeasibleSet c) x ∧
      ¬ IsNCOMFCQ c x ∧ (∀ lam mu, ¬ IsNCOKKT f c x lam mu) ∧
      IsNCOFritzJohn f c x 0 (WithLp.toLp 2 ![1]) 0 ∧
      ¬ IsNCOFeasible c xOff ∧ 0 < ncoInfeasibility c xOff := by
  let f : R2 → ℝ := fun y ↦ -(y 0)
  let c : R2 → R1 := fun y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (y 0) ^ 2)
  let x : R2 := 0
  let xOff : R2 := WithLp.toLp 2 ![1, 0]
  have hfeas : IsNCOFeasible c x := ⟨by ext j; simp [c, x], fun i ↦ by simp [x]⟩
  have hmin : IsMinOn f (ncoFeasibleSet c) x := fun y hy ↦ by
    have hy0 : y 0 = 0 :=
      sq_eq_zero_iff.1 (by simpa [c] using congr_arg (fun z : R1 ↦ z 0) hy.1)
    simp [f, x, hy0]
  have hgrad_c0 : ∇ (fun y : R2 ↦ c y 0) x = 0 := by
    have hc0 : (fun y : R2 ↦ c y 0) = fun y ↦ (y 0) ^ 2 := rfl
    rw [hc0, gradient_coord_sq 0 x]; simp [x]
  have hgrad_f : ∇ f x = -(EuclideanSpace.single 0 (1 : ℝ)) := by
    have hf0 : f = fun y : R2 ↦ (-1) * y 0 + 0 * y 1 + 0 := by ext y; simp [f]
    simpa [hf0] using gradient_linear2 (-1) 0 0 x
  have hnot_mfcq : ¬ IsNCOMFCQ c x := fun hmfcq ↦
    one_ne_zero ((Fintype.linearIndependent_iff.1 hmfcq.2.1) (fun _ ↦ 1) (by simp [hgrad_c0]) 0)
  have hnot_kkt : ∀ lam mu, ¬ IsNCOKKT f c x lam mu := fun lam mu hkkt ↦ by
    have hst := congr_arg (fun v : R2 ↦ v 0) hkkt.1
    rw [scaledLagrangianGrad_def] at hst
    simp [hgrad_f, hgrad_c0] at hst
    linarith [hkkt.2.2.2.1 0]
  have hfj : IsNCOFritzJohn f c x 0 (WithLp.toLp 2 ![1]) 0 := by
    refine ⟨le_rfl, fun _ ↦ le_rfl, ?_, hfeas, by ext i; simp [x], ?_⟩
    · simp [l1VecNorm_def]
    · rw [scaledLagrangianGrad_def]; simp [hgrad_c0]
  have hnot_feas_off : ¬ IsNCOFeasible c xOff := fun h ↦ by
    have : (1 : ℝ) = 0 := by simpa [c, xOff] using congr_arg (fun z : R1 ↦ z 0) h.1
    norm_num at this
  have hinf_pos : 0 < ncoInfeasibility c xOff := by
    simp [ncoInfeasibility_def, l1VecNorm_def, c, xOff]
  exact ⟨f, c, x, xOff, hfeas, hmin, hnot_mfcq, hnot_kkt, hfj, hnot_feas_off, hinf_pos⟩

end Witnesses

end Papers.arxiv_2409_09208
