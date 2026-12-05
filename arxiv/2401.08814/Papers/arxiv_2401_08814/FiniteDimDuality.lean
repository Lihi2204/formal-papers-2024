module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya and Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814 (2024-01-16),
   https://arxiv.org/abs/2401.08814v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Finite-Dimensional Duality, Legendre–Fenchel Duality, and Circle–Line Base States

This module formalizes Appendices A and B of Kouskiya and Acharya,
*Inviscid Burgers as a degenerate elliptic problem* (arXiv:2401.08814):

1. **Appendix A.1 (Finite-Dimensional Optimization & Duality)**: `preDualAlg`, `dualAlg`,
   `IsDtPStationary`, the envelope theorem `hasFDerivAt_dualAlg`, its three consequences, and
   Least Squares (including $\mathrm{range}(\bar{A}\bar{A}^\top) = \mathrm{range}(\bar{A})$).
2. **Appendix A.2 (Abstract Legendre–Fenchel Duality)**: `abstractLagrangian`, identification with
   `-TauCeti.PDE.legendreHamiltonian M P` for convex $M$, and DtP uniqueness under strict convexity.
3. **Appendix B (Circle–Line Intersection & Base States)**: quadratic-auxiliary dual scheme for
   $x^2 + y^2 = 1, x = \alpha$ with base state $(\bar{x}, \bar{y})$, DtP map
   ($2\lambda + 1 \neq 0$), complete critical-point classification, primal recovery,
   $\lambda = -1/2$ degeneracy, and failure of $(\bar{x}, \bar{y}) = (0, 0)$ when $|\alpha| < 1$.

## Main declarations

* `preDualAlg`, `dualAlg`, `IsDtPStationary`,
  `hasFDerivAt_dualAlg`, `primal_eq_zero_of_criticalPoint`,
  `eq_unique_primal_of_criticalPoint`,
  `exists_nonunique_primal_unique_dual_witness`.
* `lsObj`, `ls_critical_not_sol_witness`,
  `range_mul_transpose_eq_range`, `exists_leastSquares_sol`,
  `exists_leastSquares_sol_inconsistent`, `exists_neg_mul_transpose_eq_iff`,
  `affineResidual`, `quadAux`, `quadLinearDtP`,
  `isDtPStationary_affineResidual_quadAux_iff`, `fderiv_dualAlg_affine_quadAux_eq_zero_iff`.
* `abstractLagrangian`, `abstractLagrangian_eq_neg_legendreHamiltonian`,
  `abstractLagrangian_split_eq_neg_legendreHamiltonian`, `eq_of_strictConvexOn_hasFDerivAt`.
* `circleLinePreDual`, `circleLineDtPX`, `circleLineDtPY`,
  `circleLineDual`, `circleLineDual_critical_iff`,
  `circleLineDual_necessary`, `circleLineDtP_solves_primal_of_critical`,
  `circleLineDual_critical_iff_of_abs_lt_one_ne_zero`,
  `circleLineDual_critical_iff_of_abs_eq_one_zero`,
  `circleLinePreDual_stationary_degenerate`,
  `circleLineDual_no_critical_zero_base_of_abs_lt_one`.

## Source correspondence

* Appendix A.1 (`\label{sec:fin_dim}`, `\eqref{eq:alg_sys}`, `\eqref{eq:H_fin_dim}`): `preDualAlg`,
  `dualAlg`, `IsDtPStationary`, `hasFDerivAt_dualAlg`, `primal_eq_zero_of_criticalPoint`,
  `eq_unique_primal_of_criticalPoint`, `exists_nonunique_primal_unique_dual_witness`, `lsObj`,
  `ls_critical_not_sol_witness`, `range_mul_transpose_eq_range`, `exists_leastSquares_sol`,
  `exists_leastSquares_sol_inconsistent`, `exists_neg_mul_transpose_eq_iff`,
  `mulVec_neg_transpose_eq_of_dual_eq`, `affineResidual`, `quadAux`, `quadLinearDtP`,
  `isDtPStationary_affineResidual_quadAux_iff`, `fderiv_dualAlg_affine_quadAux_eq_zero_iff`.
* Appendix A.2 (Legendre transform): `abstractLagrangian`, `subgradient_le_of_convexOn_hasFDerivAt`,
  `abstractLagrangian_eq_neg_legendreHamiltonian`,
  `abstractLagrangian_split_eq_neg_legendreHamiltonian`, `strictMono_grad_of_strictConvexOn`,
  `eq_of_strictConvexOn_hasFDerivAt`.
* Appendix B (`\label{app:base_state_example}`, `\eqref{eq:circle_line_primal}`,
  `\eqref{eq:line_circle_dtp}`, `\eqref{eq:circle_line_dual}`): `circleLinePreDual`,
  `circleLineDtPX`, `circleLineDtPY`, `circleLinePreDual_stationary_iff`, `circleLineDual`,
  `circleLineDual_critical_iff`, `circleLineDual_necessary`,
  `circleLineDtP_solves_primal_of_critical`, `circleLineDual_no_critical_of_one_lt_abs`,
  `circleLineDual_no_critical_of_abs_eq_one_ne_zero`,
  `circleLineDual_critical_iff_of_abs_lt_one_ne_zero`,
  `circleLineDtP_recovery_of_abs_lt_one_ne_zero`, `circleLineDual_critical_iff_of_abs_eq_one_zero`,
  `circleLineDtP_recovery_of_abs_eq_one_zero`, `circleLinePreDual_stationary_degenerate`,
  `circleLineDual_no_critical_zero_base_of_abs_lt_one`.

## Formalization Notes

* In Appendix A.1, the source writes the nonlinear least-squares objective as
  $A_\alpha(x)A_\alpha(x)$ and its optimality condition without the factor of $2$; we use
  `lsObj A x = (1 / 2) * ‖A x‖ ^ 2` so its derivative equals `v ↦ ⟪A x, fderiv ℝ A x v⟫_ℝ`.
* In Appendix B (`\lambda = -1/2`), `\eqref{eq:circle_line_dual}` divides by $2\lambda + 1 = 0$, so
  at $(\lambda, \gamma) = (-1/2, \bar{x})$ with $\bar{y} = 0$ only the pre-division DtP equations
  `\eqref{eq:line_circle_dtp}` and cleared-denominator condition are evaluated.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08814

open Filter Set Topology
open scoped InnerProductSpace Matrix

/-! ### Appendix A.1: Finite-Dimensional Optimization & Duality -/

section FiniteDimDuality

variable {n N : ℕ}

/-- The finite-dimensional pre-dual objective `\widehat{S}_H(x, z) = ⟪z, A x⟫_ℝ + H x`. -/
def preDualAlg (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin N)) : ℝ := ⟪z, A x⟫_ℝ + H x

theorem preDualAlg_def (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin n) → ℝ) : preDualAlg A H = fun x z ↦ ⟪z, A x⟫_ℝ + H x := (rfl)

@[simp, grind =]
theorem preDualAlg_apply (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin N)) :
    preDualAlg A H x z = ⟪z, A x⟫_ℝ + H x := (rfl)

/-- The finite-dimensional dual objective `S_H(z) = \widehat{S}_H(x_H(z), z)`. -/
def dualAlg (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (xH : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin N)) : ℝ := preDualAlg A H (xH z) z

theorem dualAlg_def (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (xH : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)) :
    dualAlg A H xH = fun z ↦ preDualAlg A H (xH z) z := (rfl)

@[simp, grind =]
theorem dualAlg_apply (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (xH : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin N)) : dualAlg A H xH z = ⟪z, A (xH z)⟫_ℝ + H (xH z) := (rfl)

/-- The finite-dimensional DtP stationarity condition: the derivative of
`x ↦ ⟪z, A x⟫_ℝ + H x` vanishes in every direction `v ∈ ℝ^n`. -/
def IsDtPStationary (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin n), ⟪z, fderiv ℝ A x v⟫_ℝ + fderiv ℝ H x v = 0

@[grind =]
theorem isDtPStationary_iff {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin N)} :
    IsDtPStationary A H x z ↔
      ∀ v : EuclideanSpace ℝ (Fin n), ⟪z, fderiv ℝ A x v⟫_ℝ + fderiv ℝ H x v = 0 := (Iff.rfl)

/-- Envelope theorem for `dualAlg`: whenever `A` and `H` are differentiable at `xH z`, `xH` is
differentiable at `z`, and `IsDtPStationary A H (xH z) z` holds, the Fréchet derivative of
`dualAlg A H xH` at `z` is `innerSL ℝ (A (xH z))`. -/
theorem hasFDerivAt_dualAlg {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {xH : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin N)}
    (hA : DifferentiableAt ℝ A (xH z)) (hH : DifferentiableAt ℝ H (xH z))
    (hxH : DifferentiableAt ℝ xH z) (hstat : IsDtPStationary A H (xH z) z) :
    HasFDerivAt (dualAlg A H xH) (innerSL ℝ (A (xH z))) z := by
  have hAx : HasFDerivAt (fun w ↦ A (xH w)) ((fderiv ℝ A (xH z)).comp (fderiv ℝ xH z)) z :=
    hA.hasFDerivAt.comp z hxH.hasFDerivAt
  have hHx : HasFDerivAt (fun w ↦ H (xH w)) ((fderiv ℝ H (xH z)).comp (fderiv ℝ xH z)) z :=
    hH.hasFDerivAt.comp z hxH.hasFDerivAt
  have hsum := ((hasFDerivAt_id z).inner ℝ hAx).add hHx
  have hfun : dualAlg A H xH = (fun t ↦ ⟪id t, A (xH t)⟫_ℝ) + fun w ↦ H (xH w) := by
    ext w; rw [dualAlg_apply]; rfl
  rw [hfun]
  refine hsum.congr_fderiv ?_
  ext v
  have hv := hstat (fderiv ℝ xH z v)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, innerSL_apply_apply,
    real_inner_comm (A (xH z)) v]
  linarith

/-- Explicit formula for `fderiv ℝ (dualAlg A H xH) z` under DtP stationarity. -/
theorem fderiv_dualAlg {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {xH : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin N)}
    (hA : DifferentiableAt ℝ A (xH z)) (hH : DifferentiableAt ℝ H (xH z))
    (hxH : DifferentiableAt ℝ xH z) (hstat : IsDtPStationary A H (xH z) z) :
    fderiv ℝ (dualAlg A H xH) z = innerSL ℝ (A (xH z)) :=
  (hasFDerivAt_dualAlg hA hH hxH hstat).fderiv

/-- Any critical point `z₀` of `dualAlg A H xH` yields a primal solution `A (xH z₀) = 0`. -/
theorem primal_eq_zero_of_criticalPoint {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {xH : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)} {z₀ : EuclideanSpace ℝ (Fin N)}
    (hA : DifferentiableAt ℝ A (xH z₀)) (hH : DifferentiableAt ℝ H (xH z₀))
    (hxH : DifferentiableAt ℝ xH z₀) (hstat : IsDtPStationary A H (xH z₀) z₀)
    (hcrit : fderiv ℝ (dualAlg A H xH) z₀ = 0) :
    A (xH z₀) = 0 := by
  have hinner : innerSL ℝ (A (xH z₀)) = 0 := by
    rw [← fderiv_dualAlg hA hH hxH hstat, hcrit]
  have hself : ⟪A (xH z₀), A (xH z₀)⟫_ℝ = 0 := by
    simpa [innerSL_apply_apply] using congrArg (fun L ↦ L (A (xH z₀))) hinner
  exact inner_self_eq_zero.mp hself

/-- If the primal equation `A x = 0` has a unique solution `y`, then every critical point `z₀` of
`dualAlg A H xH` recovers `xH z₀ = y`, regardless of `H`. -/
theorem eq_unique_primal_of_criticalPoint {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {H : EuclideanSpace ℝ (Fin n) → ℝ}
    {xH : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} {z₀ : EuclideanSpace ℝ (Fin N)}
    (huniq : ∀ x, A x = 0 ↔ x = y)
    (hA : DifferentiableAt ℝ A (xH z₀)) (hH : DifferentiableAt ℝ H (xH z₀))
    (hxH : DifferentiableAt ℝ xH z₀) (hstat : IsDtPStationary A H (xH z₀) z₀)
    (hcrit : fderiv ℝ (dualAlg A H xH) z₀ = 0) :
    xH z₀ = y :=
  (huniq (xH z₀)).mp (primal_eq_zero_of_criticalPoint hA hH hxH hstat hcrit)

/-- Selection witness: for `n = 2, N = 1`, there exist differentiable `A`, `H`, `xH` such that
`A x = 0` has multiple distinct solutions, `IsDtPStationary A H (xH z) z` holds globally, and
`dualAlg A H xH` has a unique critical point selecting a single solution. -/
theorem exists_nonunique_primal_unique_dual_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
      (H : EuclideanSpace ℝ (Fin 2) → ℝ)
      (xH : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)),
      Differentiable ℝ A ∧ Differentiable ℝ H ∧ Differentiable ℝ xH ∧
      (∃ x₁ x₂, x₁ ≠ x₂ ∧ A x₁ = 0 ∧ A x₂ = 0) ∧
      (∀ z, IsDtPStationary A H (xH z) z) ∧
      (∃! z₀, fderiv ℝ (dualAlg A H xH) z₀ = 0) := by
  let e0_2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1_2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let e0_1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) := (innerSL ℝ e0_2).smulRight e0_1
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦ L x - e0_1
  let H : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let xHMap : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (-(innerSL ℝ e0_1)).smulRight e0_2
  let xH : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2) := fun z ↦ xHMap z
  have hA_fderiv : ∀ x, HasFDerivAt A L x := fun x ↦ L.hasFDerivAt.sub_const e0_1
  have hH_fderiv : ∀ x, HasFDerivAt H (innerSL ℝ x) x := fun x ↦
    (((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv (by ext v; simp)
  have hA_diff : Differentiable ℝ A := fun x ↦ (hA_fderiv x).differentiableAt
  have hH_diff : Differentiable ℝ H := fun x ↦ (hH_fderiv x).differentiableAt
  have hxH_diff : Differentiable ℝ xH := xHMap.differentiable
  have hnonuniq : ∃ x₁ x₂, x₁ ≠ x₂ ∧ A x₁ = 0 ∧ A x₂ = 0 := by
    refine ⟨e0_2, e0_2 + e1_2, fun heq ↦ ?_, ?_, ?_⟩
    · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq; simp [e0_2, e1_2] at h1
    · ext i; fin_cases i; simp [A, L, e0_2, e0_1]
    · ext i; fin_cases i
      have horth : ⟪e0_2, e1_2⟫_ℝ = 0 := by simp [e0_2, e1_2, EuclideanSpace.inner_single_left]
      simp [A, L, e0_2, e1_2, e0_1, inner_add_right, horth]
  have hstat : ∀ z, IsDtPStationary A H (xH z) z := fun z v ↦ by
    rw [(hA_fderiv (xH z)).fderiv, (hH_fderiv (xH z)).fderiv]
    simp only [L, xH, xHMap, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      neg_apply, real_inner_smul_right, real_inner_smul_left, real_inner_comm e0_1 z]; ring
  refine ⟨A, H, xH, hA_diff, hH_diff, hxH_diff, hnonuniq, hstat, -e0_1, ?_, fun z₀ hz₀ ↦ ?_⟩
  · change fderiv ℝ (dualAlg A H xH) (-e0_1) = 0
    rw [fderiv_dualAlg (hA_diff _) (hH_diff _) (hxH_diff _) (hstat _)]
    have hzero : A (xH (-e0_1)) = 0 := by ext i; fin_cases i; simp [A, L, xH, xHMap, e0_2, e0_1]
    rw [hzero, map_zero]
  · have hAz₀ := primal_eq_zero_of_criticalPoint (hA_diff _) (hH_diff _) (hxH_diff _) (hstat _) hz₀
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hAz₀
    have he0_2_self : ⟪e0_2, e0_2⟫_ℝ = 1 := by simp [e0_2]
    have he0_1_z : ⟪e0_1, z₀⟫_ℝ = z₀ 0 := by simp [e0_1, EuclideanSpace.inner_single_left]
    simp only [A, L, xH, xHMap, PiLp.sub_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, neg_apply, real_inner_smul_right, he0_2_self, he0_1_z,
      PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hcoord
    rw [show e0_1 0 = 1 by simp [e0_1]] at hcoord
    ext i; fin_cases i; simp [e0_1, show z₀ 0 = -1 by linarith]

/-! #### Comparison with Least Squares -/

/-- The nonlinear Least-Squares objective `(1 / 2) * ‖A x‖ ^ 2`. -/
def lsObj (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := (1 / 2 : ℝ) * ‖A x‖ ^ 2

theorem lsObj_def (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) :
    lsObj A = fun x ↦ (1 / 2 : ℝ) * ‖A x‖ ^ 2 := (rfl)

@[simp, grind =]
theorem lsObj_apply (A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) : lsObj A x = (1 / 2 : ℝ) * ‖A x‖ ^ 2 := (rfl)

/-- Fréchet derivative of the nonlinear Least-Squares objective `lsObj A`. -/
theorem hasFDerivAt_lsObj {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin n)} (hA : DifferentiableAt ℝ A x) :
    HasFDerivAt (lsObj A) ((innerSL ℝ (A x)).comp (fderiv ℝ A x)) x := by
  refine ((hA.hasFDerivAt.norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v; simp

/-- Counterexample: `A x = (‖x‖^2 + 1) • e₀` has `fderiv ℝ (lsObj A) 0 = 0` yet `A 0 ≠ 0`. -/
theorem ls_critical_not_sol_witness :
    ∃ A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      Differentiable ℝ A ∧ fderiv ℝ (lsObj A) 0 = 0 ∧ A 0 ≠ 0 := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let A : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (‖x‖ ^ 2 + 1) • e0
  have hA_fderiv : ∀ x, HasFDerivAt A (((2 : ℕ) • innerSL ℝ x).smulRight e0) x := fun x ↦ by
    simpa [A] using (((hasFDerivAt_id x).norm_sq).add_const (1 : ℝ)).smul_const e0
  have hA_diff : Differentiable ℝ A := fun x ↦ (hA_fderiv x).differentiableAt
  refine ⟨A, hA_diff, ?_, fun h0 ↦ ?_⟩
  · rw [(hasFDerivAt_lsObj (hA_diff 0)).fderiv, (hA_fderiv 0).fderiv]; ext v; simp
  · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
    simp [A, e0] at hcoord

private lemma dotProduct_self_eq_zero_iff (w : Fin n → ℝ) : w ⬝ᵥ w = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hsum : ∑ i : Fin n, w i * w i = 0 := h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (w i))] at hsum
  ext i; exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))

/-- Kernel identity: `ker (Abar * Abarᵀ) = ker Abarᵀ` over `ℝ`. -/
theorem ker_mul_transpose_eq_ker_transpose (Abar : Matrix (Fin N) (Fin n) ℝ) :
    LinearMap.ker (Abar * Abarᵀ).mulVecLin = LinearMap.ker Abarᵀ.mulVecLin := by
  ext v; simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun hv ↦ (dotProduct_self_eq_zero_iff _).mp ?_, fun hv ↦ ?_⟩
  · calc
      (Abarᵀ *ᵥ v) ⬝ᵥ (Abarᵀ *ᵥ v) = (v ᵥ* Abar) ⬝ᵥ (Abarᵀ *ᵥ v) := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (Abar *ᵥ (Abarᵀ *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
      _ = v ⬝ᵥ ((Abar * Abarᵀ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv, dotProduct_zero]
  · rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

/-- Exact column-space identity: for every real matrix `Abar : Matrix (Fin N) (Fin n) ℝ`, the
column spaces of `Abar * Abarᵀ` and `Abar` are identical. -/
theorem range_mul_transpose_eq_range (Abar : Matrix (Fin N) (Fin n) ℝ) :
    LinearMap.range (Abar * Abarᵀ).mulVecLin = LinearMap.range Abar.mulVecLin := by
  have hle : LinearMap.range (Abar * Abarᵀ).mulVecLin ≤ LinearMap.range Abar.mulVecLin := by
    rintro y ⟨z, rfl⟩
    exact ⟨Abarᵀ *ᵥ z, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hr1 := LinearMap.finrank_range_add_finrank_ker (Abar * Abarᵀ).mulVecLin
  have hr2 := LinearMap.finrank_range_add_finrank_ker Abarᵀ.mulVecLin
  rw [ker_mul_transpose_eq_ker_transpose] at hr1
  have hrank : Module.finrank ℝ (LinearMap.range Abarᵀ.mulVecLin) =
      Module.finrank ℝ (LinearMap.range Abar.mulVecLin) := by
    simpa [Matrix.rank] using Matrix.rank_transpose Abar
  omega

/-- Existence of a linear Least-Squares solution: the normal equations
`Abarᵀ *ᵥ (Abar *ᵥ z) = Abarᵀ *ᵥ b` always admit a solution. -/
theorem exists_leastSquares_sol (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ) :
    ∃ z : Fin n → ℝ, Abarᵀ *ᵥ (Abar *ᵥ z) = Abarᵀ *ᵥ b := by
  have hmem : Abarᵀ *ᵥ b ∈ LinearMap.range (Abarᵀ * Abarᵀᵀ).mulVecLin := by
    rw [range_mul_transpose_eq_range Abarᵀ]; exact ⟨b, rfl⟩
  obtain ⟨z, hz⟩ := hmem
  rw [Matrix.mulVecLin_apply, Matrix.transpose_transpose, ← Matrix.mulVec_mulVec] at hz
  exact ⟨z, hz⟩

/-- Explicit inconsistent linear system: the normal equations admit a solution even when
`Abar *ᵥ x = b` has no solution. -/
theorem exists_leastSquares_sol_inconsistent :
    ∃ (Abar : Matrix (Fin 2) (Fin 1) ℝ) (b : Fin 2 → ℝ),
      (∃ z : Fin 1 → ℝ, Abarᵀ *ᵥ (Abar *ᵥ z) = Abarᵀ *ᵥ b) ∧
      (∀ x : Fin 1 → ℝ, Abar *ᵥ x ≠ b) := by
  let Abar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let b : Fin 2 → ℝ := ![0, 1]
  refine ⟨Abar, b, exists_leastSquares_sol Abar b, fun x hx ↦ ?_⟩
  have h1 := congrFun hx 1; simp [Abar, b, Matrix.mulVec, dotProduct] at h1

/-- Exact solvability equivalence for the quadratic dual linear equation:
`-((Abar * Abarᵀ) *ᵥ z) = b` has a solution if and only if `Abar *ᵥ x = b` has a solution. -/
theorem exists_neg_mul_transpose_eq_iff (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ) :
    (∃ z : Fin N → ℝ, -((Abar * Abarᵀ) *ᵥ z) = b) ↔ (∃ x : Fin n → ℝ, Abar *ᵥ x = b) := by
  have hrange := range_mul_transpose_eq_range Abar
  constructor
  · rintro ⟨z, hz⟩
    have hmem : b ∈ LinearMap.range (Abar * Abarᵀ).mulVecLin :=
      ⟨-z, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_neg, hz]⟩
    rw [hrange] at hmem; obtain ⟨x, hx⟩ := hmem; exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    have hmem : b ∈ LinearMap.range Abar.mulVecLin := ⟨x, hx⟩
    rw [← hrange] at hmem; obtain ⟨w, hw⟩ := hmem
    exact ⟨-w, by rw [Matrix.mulVec_neg, neg_neg]; exact hw⟩

/-- Primal recovery for the quadratic dual linear equation: any solution `z` to
`-((Abar * Abarᵀ) *ᵥ z) = b` yields the primal solution `x = -(Abarᵀ *ᵥ z)` to `Abar *ᵥ x = b`. -/
theorem mulVec_neg_transpose_eq_of_dual_eq {Abar : Matrix (Fin N) (Fin n) ℝ} {b z : Fin N → ℝ}
    (hz : -((Abar * Abarᵀ) *ᵥ z) = b) : Abar *ᵥ (-(Abarᵀ *ᵥ z)) = b := by
  rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hz]

/-- The affine residual map `x ↦ Abar *ᵥ x - b` on Euclidean spaces. -/
def affineResidual (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) :=
  fun x ↦ WithLp.toLp 2 (Abar *ᵥ x.ofLp - b)

theorem affineResidual_def (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ) :
    affineResidual Abar b = fun x ↦ WithLp.toLp 2 (Abar *ᵥ x.ofLp - b) := (rfl)

@[simp, grind =]
theorem affineResidual_apply (Abar : Matrix (Fin N) (Fin n) ℝ) (b : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    affineResidual Abar b x = WithLp.toLp 2 (Abar *ᵥ x.ofLp - b) := (rfl)

/-- The standard quadratic auxiliary potential `H(x) = (1 / 2) * ‖x‖ ^ 2`. -/
def quadAux (n : ℕ) : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem quadAux_def (n : ℕ) :
    quadAux n = fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := (rfl)

@[simp, grind =]
theorem quadAux_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    quadAux n x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := (rfl)

/-- The DtP mapping `z ↦ -(Abarᵀ *ᵥ z)` associated to `affineResidual Abar b` and `quadAux n`. -/
def quadLinearDtP (Abar : Matrix (Fin N) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n) :=
  fun z ↦ WithLp.toLp 2 (-(Abarᵀ *ᵥ z.ofLp))

theorem quadLinearDtP_def (Abar : Matrix (Fin N) (Fin n) ℝ) :
    quadLinearDtP Abar = fun z ↦ WithLp.toLp 2 (-(Abarᵀ *ᵥ z.ofLp)) := (rfl)

@[simp, grind =]
theorem quadLinearDtP_apply (Abar : Matrix (Fin N) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin N)) :
    quadLinearDtP Abar z = WithLp.toLp 2 (-(Abarᵀ *ᵥ z.ofLp)) := (rfl)

private def mulVecCLM (Abar : Matrix (Fin N) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (Abar *ᵥ x.ofLp)
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul] }

private lemma inner_mulVecCLM (Abar : Matrix (Fin N) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪z, mulVecCLM Abar v⟫_ℝ = ⟪WithLp.toLp 2 (Abarᵀ *ᵥ z.ofLp), v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVecCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  have h : z.ofLp ⬝ᵥ (Abar *ᵥ v.ofLp) = (Abarᵀ *ᵥ z.ofLp) ⬝ᵥ v.ofLp := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [dotProduct] at h; simpa [mul_comm] using h

/-- Exact DtP stationarity characterization for `affineResidual Abar b` and `quadAux n`. -/
theorem isDtPStationary_affineResidual_quadAux_iff (Abar : Matrix (Fin N) (Fin n) ℝ)
    (b : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin N)) :
    IsDtPStationary (affineResidual Abar b) (quadAux n) x z ↔ x = quadLinearDtP Abar z := by
  have hAf : HasFDerivAt (affineResidual Abar b) (mulVecCLM Abar) x := by
    have h := (mulVecCLM Abar).hasFDerivAt (x := x) |>.sub_const (WithLp.toLp 2 b)
    have hfun : affineResidual Abar b = fun y ↦ mulVecCLM Abar y - WithLp.toLp 2 b := by
      ext y i; simp [affineResidual_apply, mulVecCLM]
    rwa [hfun]
  have hHf : HasFDerivAt (quadAux n) (innerSL ℝ x) x := by
    refine (((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp
  rw [isDtPStationary_iff]
  simp only [hAf.fderiv, hHf.fderiv, innerSL_apply_apply, inner_mulVecCLM]
  constructor
  · intro h
    have hadd : WithLp.toLp 2 (Abarᵀ *ᵥ z.ofLp) + x = 0 := by
      have hv := h (WithLp.toLp 2 (Abarᵀ *ᵥ z.ofLp) + x)
      rw [← inner_add_left] at hv; exact inner_self_eq_zero.mp hv
    ext i
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) hadd
    simp only [PiLp.add_apply, PiLp.zero_apply] at hi
    simp only [quadLinearDtP_apply, WithLp.ofLp_toLp, Pi.neg_apply]; linarith
  · rintro rfl v
    rw [← inner_add_left]
    have h0 : WithLp.toLp 2 (Abarᵀ *ᵥ z.ofLp) + quadLinearDtP Abar z = 0 := by
      ext i; simp [quadLinearDtP_apply]
    rw [h0, inner_zero_left]

/-- Explicit link to `dualAlg`: for `A(x) = Abar *ᵥ x - b`, `H(x) = (1 / 2) * ‖x‖ ^ 2`, and
`xH(z) = -(Abarᵀ *ᵥ z)`, `z` is a critical point of `dualAlg` if and only if
`-((Abar * Abarᵀ) *ᵥ z) = b`. -/
theorem fderiv_dualAlg_affine_quadAux_eq_zero_iff (Abar : Matrix (Fin N) (Fin n) ℝ)
    (b : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (dualAlg (affineResidual Abar b) (quadAux n) (quadLinearDtP Abar)) z = 0 ↔
      -((Abar * Abarᵀ) *ᵥ z.ofLp) = b := by
  have hA : DifferentiableAt ℝ (affineResidual Abar b) (quadLinearDtP Abar z) := by
    have h := (mulVecCLM Abar).hasFDerivAt (x := quadLinearDtP Abar z) |>.sub_const
      (WithLp.toLp 2 b)
    have hfun : affineResidual Abar b = fun y ↦ mulVecCLM Abar y - WithLp.toLp 2 b := by
      ext y i; simp [affineResidual_apply, mulVecCLM]
    rw [hfun]; exact h.differentiableAt
  have hH : DifferentiableAt ℝ (quadAux n) (quadLinearDtP Abar z) :=
    (((hasFDerivAt_id (quadLinearDtP Abar z)).norm_sq).const_mul (1 / 2 : ℝ)).differentiableAt
  have hxH : DifferentiableAt ℝ (quadLinearDtP Abar) z := by
    have h : quadLinearDtP Abar = fun w ↦ -(mulVecCLM Abarᵀ w) := by
      ext w i; simp [quadLinearDtP_apply, mulVecCLM]
    rw [h]; exact (mulVecCLM Abarᵀ).differentiableAt.neg
  have hstat := (isDtPStationary_affineResidual_quadAux_iff Abar b _ z).mpr rfl
  rw [fderiv_dualAlg hA hH hxH hstat]
  constructor
  · intro h0
    have hres : affineResidual Abar b (quadLinearDtP Abar z) = 0 := by
      have hself : ⟪affineResidual Abar b (quadLinearDtP Abar z),
          affineResidual Abar b (quadLinearDtP Abar z)⟫_ℝ = 0 := by
        simpa only [innerSL_apply_apply, zero_apply] using
          congrArg (fun L ↦ L (affineResidual Abar b (quadLinearDtP Abar z))) h0
      exact inner_self_eq_zero.mp hself
    ext i
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin N) ↦ w i) hres
    simp only [affineResidual_apply, quadLinearDtP_apply, WithLp.ofLp_toLp, Pi.sub_apply,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, PiLp.zero_apply] at hi; linarith
  · intro hz
    have hres : affineResidual Abar b (quadLinearDtP Abar z) = 0 := by
      ext i; simp only [affineResidual_apply, quadLinearDtP_apply, WithLp.ofLp_toLp,
        Matrix.mulVec_neg, Matrix.mulVec_mulVec, PiLp.zero_apply, hz, sub_self, Pi.zero_apply]
    rw [hres, map_zero]

end FiniteDimDuality

/-! ### Appendix A.2: Abstract Legendre–Fenchel Duality -/

section AbstractLegendre

variable {d : ℕ}

/-- The abstract mixed Lagrangian `\mathcal{L}(P, U) = -⟪P, U⟫_ℝ + M U`. -/
def abstractLagrangian (P : EuclideanSpace ℝ (Fin d))
    (M : EuclideanSpace ℝ (Fin d) → ℝ) (U : EuclideanSpace ℝ (Fin d)) : ℝ := -⟪P, U⟫_ℝ + M U

theorem abstractLagrangian_def (P : EuclideanSpace ℝ (Fin d)) (M : EuclideanSpace ℝ (Fin d) → ℝ) :
    abstractLagrangian P M = fun U ↦ -⟪P, U⟫_ℝ + M U := (rfl)

@[simp, grind =]
theorem abstractLagrangian_apply (P : EuclideanSpace ℝ (Fin d))
    (M : EuclideanSpace ℝ (Fin d) → ℝ) (U : EuclideanSpace ℝ (Fin d)) :
    abstractLagrangian P M U = -⟪P, U⟫_ℝ + M U := (rfl)

/-- First-order subgradient inequality for a convex function `M` on `EuclideanSpace ℝ (Fin d)`:
if `HasFDerivAt M (innerSL ℝ P) UH`, then `M UH + ⟪P, U - UH⟫_ℝ ≤ M U` for every `U`. -/
theorem subgradient_le_of_convexOn_hasFDerivAt {M : EuclideanSpace ℝ (Fin d) → ℝ}
    {P UH : EuclideanSpace ℝ (Fin d)} (hM : ConvexOn ℝ Set.univ M)
    (hUH : HasFDerivAt M (innerSL ℝ P) UH) (U : EuclideanSpace ℝ (Fin d)) :
    M UH + ⟪P, U - UH⟫_ℝ ≤ M U := by
  let g : ℝ → ℝ := M ∘ fun t ↦ UH + t • (U - UH)
  have hline : HasDerivAt (fun t : ℝ ↦ UH + t • (U - UH)) (U - UH) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (U - UH)).const_add UH
  have hUH0 : HasFDerivAt M (innerSL ℝ P) (UH + (0 : ℝ) • (U - UH)) := by simpa using hUH
  have hg : HasDerivAt g ⟪P, U - UH⟫_ℝ 0 := hUH0.comp_hasDerivAt (0 : ℝ) hline
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] 0) (𝓝 ⟪P, U - UH⟫_ℝ) := by
    simpa [slope_def_field] using hg.tendsto_slope_zero_right
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (g t - g 0) ≤ M U - M UH := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : UH + t • (U - UH) = (1 - t) • UH + t • U := by
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    have hconv := hM.2 (mem_univ UH) (mem_univ U) (by linarith [ht.2] : 0 ≤ 1 - t) ht.1.le (by ring)
    rw [smul_eq_mul, smul_eq_mul] at hconv
    have hgt : g t ≤ (1 - t) * M UH + t * M U := by simpa [g, hpt] using hconv
    rw [inv_mul_le_iff₀ ht.1]; linarith [show g 0 = M UH by simp [g]]
  linarith [le_of_tendsto hslope hbound]

/-- Legendre–Fenchel identification: if `M` is convex on `EuclideanSpace ℝ (Fin d)` and
`HasFDerivAt M (innerSL ℝ P) UH`, then `U ↦ ⟪P, U⟫_ℝ - M U` is bounded above and
`abstractLagrangian P M UH = -TauCeti.PDE.legendreHamiltonian M P`. -/
theorem abstractLagrangian_eq_neg_legendreHamiltonian {M : EuclideanSpace ℝ (Fin d) → ℝ}
    {P UH : EuclideanSpace ℝ (Fin d)} (hM : ConvexOn ℝ Set.univ M)
    (hUH : HasFDerivAt M (innerSL ℝ P) UH) :
    BddAbove (Set.range fun U ↦ ⟪P, U⟫_ℝ - M U) ∧
      abstractLagrangian P M UH = -TauCeti.PDE.legendreHamiltonian M P := by
  have hle : ∀ U, ⟪P, U⟫_ℝ - M U ≤ ⟪P, UH⟫_ℝ - M UH := fun U ↦ by
    have hsub := subgradient_le_of_convexOn_hasFDerivAt hM hUH U
    rw [inner_sub_right] at hsub; linarith
  have hbdd : BddAbove (Set.range fun U ↦ ⟪P, U⟫_ℝ - M U) :=
    ⟨⟪P, UH⟫_ℝ - M UH, forall_mem_range.2 hle⟩
  have hsup : TauCeti.PDE.legendreHamiltonian M P = ⟪P, UH⟫_ℝ - M UH := by
    rw [TauCeti.PDE.legendreHamiltonian_apply]
    exact le_antisymm (ciSup_le hle) (le_ciSup hbdd UH)
  exact ⟨hbdd, by rw [abstractLagrangian_apply, hsup]; ring⟩

/-- Parameter-split Legendre–Fenchel form for `M U = f U + H U`: if `M` is convex on
`EuclideanSpace ℝ (Fin d)` and `fderiv ℝ f UH + fderiv ℝ H UH = innerSL ℝ P`, then
`-⟪P, UH⟫_ℝ + f UH + H UH = -TauCeti.PDE.legendreHamiltonian (fun U ↦ f U + H U) P`. -/
theorem abstractLagrangian_split_eq_neg_legendreHamiltonian
    {f H : EuclideanSpace ℝ (Fin d) → ℝ} {P UH : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f UH) (hH : DifferentiableAt ℝ H UH)
    (hM : ConvexOn ℝ Set.univ fun U ↦ f U + H U)
    (hstat : fderiv ℝ f UH + fderiv ℝ H UH = innerSL ℝ P) :
    -⟪P, UH⟫_ℝ + f UH + H UH = -TauCeti.PDE.legendreHamiltonian (fun U ↦ f U + H U) P := by
  have hsum : HasFDerivAt (fun U ↦ f U + H U) (innerSL ℝ P) UH := by
    rw [← hstat]
    exact hf.hasFDerivAt.add hH.hasFDerivAt
  have hres := (abstractLagrangian_eq_neg_legendreHamiltonian hM hsum).2
  rw [abstractLagrangian_apply] at hres
  linarith

/-- Strict monotonicity of the gradient of a strictly convex function on
`EuclideanSpace ℝ (Fin d)`. -/
theorem strictMono_grad_of_strictConvexOn {M : EuclideanSpace ℝ (Fin d) → ℝ}
    {P₁ P₂ U₁ U₂ : EuclideanSpace ℝ (Fin d)} (hM : StrictConvexOn ℝ Set.univ M)
    (h₁ : HasFDerivAt M (innerSL ℝ P₁) U₁) (h₂ : HasFDerivAt M (innerSL ℝ P₂) U₂) (hne : U₁ ≠ U₂) :
    0 < ⟪P₂ - P₁, U₂ - U₁⟫_ℝ := by
  let Um : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • U₁ + (1 / 2 : ℝ) • U₂
  have hstrict := hM.2 (mem_univ U₁) (mem_univ U₂) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [smul_eq_mul, smul_eq_mul] at hstrict
  have hsub₁ := subgradient_le_of_convexOn_hasFDerivAt hM.convexOn h₁ Um
  have hsub₂ := subgradient_le_of_convexOn_hasFDerivAt hM.convexOn h₂ Um
  rw [show Um - U₁ = (1 / 2 : ℝ) • (U₂ - U₁) by ext i; simp [Um]; ring,
    real_inner_smul_right] at hsub₁
  rw [show Um - U₂ = -(1 / 2 : ℝ) • (U₂ - U₁) by ext i; simp [Um]; ring,
    neg_smul, inner_neg_right, real_inner_smul_right] at hsub₂
  have hdiff : ⟪P₂ - P₁, U₂ - U₁⟫_ℝ = ⟪P₂, U₂ - U₁⟫_ℝ - ⟪P₁, U₂ - U₁⟫_ℝ :=
    inner_sub_left P₂ P₁ (U₂ - U₁)
  linarith

/-- Uniqueness of the Legendre–Fenchel DtP map under strict convexity. -/
theorem eq_of_strictConvexOn_hasFDerivAt {M : EuclideanSpace ℝ (Fin d) → ℝ}
    {P U₁ U₂ : EuclideanSpace ℝ (Fin d)} (hM : StrictConvexOn ℝ Set.univ M)
    (h₁ : HasFDerivAt M (innerSL ℝ P) U₁) (h₂ : HasFDerivAt M (innerSL ℝ P) U₂) : U₁ = U₂ := by
  by_contra hne
  have hpos := strictMono_grad_of_strictConvexOn hM h₁ h₂ hne
  rw [sub_self, inner_zero_left] at hpos; exact lt_irrefl 0 hpos

/-- Concrete witness: for `M = quadAux d`, `UH = P` yields
`abstractLagrangian P M P = -TauCeti.PDE.legendreHamiltonian M P = -(1 / 2) * ‖P‖ ^ 2`. -/
theorem abstractLagrangian_quadAux_eq_neg_legendreHamiltonian (P : EuclideanSpace ℝ (Fin d)) :
    abstractLagrangian P (quadAux d) P = -TauCeti.PDE.legendreHamiltonian (quadAux d) P ∧
      abstractLagrangian P (quadAux d) P = -((1 / 2 : ℝ) * ‖P‖ ^ 2) := by
  have hleg := TauCeti.PDE.legendreHamiltonian_half_norm_sq P
  have hl : abstractLagrangian P (quadAux d) P = -((1 / 2 : ℝ) * ‖P‖ ^ 2) := by
    rw [abstractLagrangian_apply, quadAux_apply, real_inner_self_eq_norm_sq]; ring
  exact ⟨by rw [hl]; simpa [quadAux_def] using congrArg Neg.neg hleg.symm, hl⟩

end AbstractLegendre

/-! ### Appendix B: Circle–Line Intersection & Base States -/

section CircleLineExample

/-- Primal solution characterization for `x ^ 2 + y ^ 2 = 1 ∧ x = α`. -/
theorem circleLine_primal_iff (α x y : ℝ) :
    (x ^ 2 + y ^ 2 = 1 ∧ x = α) ↔
      (|α| ≤ 1 ∧ x = α ∧ (y = Real.sqrt (1 - α ^ 2) ∨ y = -Real.sqrt (1 - α ^ 2))) := by
  constructor
  · rintro ⟨hcirc, rfl⟩
    have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith
    have habs : |x| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hy2 : y ^ 2 = (Real.sqrt (1 - x ^ 2)) ^ 2 := by rw [Real.sq_sqrt h1]; linarith
    exact ⟨habs, rfl, sq_eq_sq_iff_eq_or_eq_neg.mp hy2⟩
  · rintro ⟨habs, rfl, hy | hy⟩
    · have h1 : 0 ≤ 1 - x ^ 2 := by have := abs_le.mp habs; nlinarith
      exact ⟨by rw [hy, Real.sq_sqrt h1]; ring, rfl⟩
    · have h1 : 0 ≤ 1 - x ^ 2 := by have := abs_le.mp habs; nlinarith
      exact ⟨by rw [hy, neg_sq, Real.sq_sqrt h1]; ring, rfl⟩

/-- The pre-dual objective `\widehat{S}(x, y, \lambda, \gamma)` for circle–line intersection with
base state `(xBar, yBar)`. -/
def circleLinePreDual (α xBar yBar x y lam gam : ℝ) : ℝ :=
  lam * (x ^ 2 + y ^ 2 - 1) + gam * (x - α) +
    (1 / 2 : ℝ) * (x - xBar) ^ 2 + (1 / 2 : ℝ) * (y - yBar) ^ 2

theorem circleLinePreDual_def (α xBar yBar : ℝ) :
    circleLinePreDual α xBar yBar = fun x y lam gam ↦
      lam * (x ^ 2 + y ^ 2 - 1) + gam * (x - α) +
        (1 / 2 : ℝ) * (x - xBar) ^ 2 + (1 / 2 : ℝ) * (y - yBar) ^ 2 := (rfl)

@[simp, grind =]
theorem circleLinePreDual_apply (α xBar yBar x y lam gam : ℝ) :
    circleLinePreDual α xBar yBar x y lam gam =
      lam * (x ^ 2 + y ^ 2 - 1) + gam * (x - α) +
        (1 / 2 : ℝ) * (x - xBar) ^ 2 + (1 / 2 : ℝ) * (y - yBar) ^ 2 := (rfl)

/-- The `x`-component of the circle–line DtP mapping `x_H(\lambda, \gamma)`. -/
def circleLineDtPX (xBar lam gam : ℝ) : ℝ := (xBar - gam) / (2 * lam + 1)

theorem circleLineDtPX_def (xBar : ℝ) :
    circleLineDtPX xBar = fun lam gam ↦ (xBar - gam) / (2 * lam + 1) := (rfl)

@[simp, grind =]
theorem circleLineDtPX_apply (xBar lam gam : ℝ) :
    circleLineDtPX xBar lam gam = (xBar - gam) / (2 * lam + 1) := (rfl)

/-- The `y`-component of the circle–line DtP mapping `y_H(\lambda)`. -/
def circleLineDtPY (yBar lam : ℝ) : ℝ := yBar / (2 * lam + 1)

theorem circleLineDtPY_def (yBar : ℝ) :
    circleLineDtPY yBar = fun lam ↦ yBar / (2 * lam + 1) := (rfl)

@[simp, grind =]
theorem circleLineDtPY_apply (yBar lam : ℝ) :
    circleLineDtPY yBar lam = yBar / (2 * lam + 1) := (rfl)

/-- Exact `x`-partial derivative of `circleLinePreDual`. -/
theorem hasDerivAt_circleLinePreDual_x (α xBar yBar x y lam gam : ℝ) :
    HasDerivAt (fun x' ↦ circleLinePreDual α xBar yBar x' y lam gam)
      (2 * lam * x + gam + (x - xBar)) x := by
  have h1 : HasDerivAt (fun x' : ℝ ↦ lam * (x' ^ 2 + y ^ 2 - 1)) (lam * (2 * x)) x := by
    simpa [pow_one] using (((hasDerivAt_pow 2 x).add_const (y ^ 2)).sub_const 1).const_mul lam
  have h2 : HasDerivAt (fun x' : ℝ ↦ gam * (x' - α)) gam x := by
    simpa using ((hasDerivAt_id x).sub_const α).const_mul gam
  have h3 : HasDerivAt (fun x' : ℝ ↦ (1 / 2 : ℝ) * (x' - xBar) ^ 2) (x - xBar) x := by
    have hsq : HasDerivAt (fun x' : ℝ ↦ (x' - xBar) ^ 2) (2 * (x - xBar) ^ (2 - 1) * 1) x :=
      ((hasDerivAt_id x).sub_const xBar).pow 2
    have hmul := hsq.const_mul (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * (2 * (x - xBar) ^ (2 - 1) * 1) = x - xBar by ring] at hmul
  have hsum := ((h1.add h2).add h3).add (hasDerivAt_const x ((1 / 2 : ℝ) * (y - yBar) ^ 2))
  rwa [show lam * (2 * x) + gam + (x - xBar) + 0 = 2 * lam * x + gam + (x - xBar) by ring] at hsum

/-- Exact `y`-partial derivative of `circleLinePreDual`. -/
theorem hasDerivAt_circleLinePreDual_y (α xBar yBar x y lam gam : ℝ) :
    HasDerivAt (fun y' ↦ circleLinePreDual α xBar yBar x y' lam gam)
      (2 * lam * y + (y - yBar)) y := by
  have h1 : HasDerivAt (fun y' : ℝ ↦ lam * (x ^ 2 + y' ^ 2 - 1)) (lam * (2 * y)) y := by
    simpa [pow_one] using
      (((hasDerivAt_const y (x ^ 2)).add (hasDerivAt_pow 2 y)).sub_const 1).const_mul lam
  have h2 : HasDerivAt (fun _ : ℝ ↦ gam * (x - α)) 0 y := hasDerivAt_const y _
  have h3 : HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ) * (x - xBar) ^ 2) 0 y := hasDerivAt_const y _
  have h4 : HasDerivAt (fun y' : ℝ ↦ (1 / 2 : ℝ) * (y' - yBar) ^ 2) (y - yBar) y := by
    have hsq : HasDerivAt (fun y' : ℝ ↦ (y' - yBar) ^ 2) (2 * (y - yBar) ^ (2 - 1) * 1) y :=
      ((hasDerivAt_id y).sub_const yBar).pow 2
    have hmul := hsq.const_mul (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * (2 * (y - yBar) ^ (2 - 1) * 1) = y - yBar by ring] at hmul
  have hsum := ((h1.add h2).add h3).add h4
  rwa [show lam * (2 * y) + 0 + 0 + (y - yBar) = 2 * lam * y + (y - yBar) by ring] at hsum

/-- DtP stationarity equivalence: for `2 * lam + 1 ≠ 0`, `(x, y)` is stationary for
`circleLinePreDual` iff `x = circleLineDtPX xBar lam gam` and
`y = circleLineDtPY yBar lam`. -/
theorem circleLinePreDual_stationary_iff {α xBar yBar x y lam gam : ℝ}
    (hlam : 2 * lam + 1 ≠ 0) :
    (deriv (fun x' ↦ circleLinePreDual α xBar yBar x' y lam gam) x = 0 ∧
      deriv (fun y' ↦ circleLinePreDual α xBar yBar x y' lam gam) y = 0) ↔
    (x = circleLineDtPX xBar lam gam ∧ y = circleLineDtPY yBar lam) := by
  rw [(hasDerivAt_circleLinePreDual_x α xBar yBar x y lam gam).deriv,
    (hasDerivAt_circleLinePreDual_y α xBar yBar x y lam gam).deriv,
    circleLineDtPX_apply, circleLineDtPY_apply]
  refine ⟨fun ⟨hx, hy⟩ ↦ ⟨(eq_div_iff hlam).mpr (by linarith), (eq_div_iff hlam).mpr (by linarith)⟩,
    ?_⟩
  rintro ⟨rfl, rfl⟩
  constructor <;> field_simp <;> ring

/-- The circle–line dual objective `S(\lambda, \gamma)` obtained via the DtP mapping. -/
def circleLineDual (α xBar yBar lam gam : ℝ) : ℝ :=
  circleLinePreDual α xBar yBar
    (circleLineDtPX xBar lam gam) (circleLineDtPY yBar lam) lam gam

theorem circleLineDual_def (α xBar yBar : ℝ) :
    circleLineDual α xBar yBar = fun lam gam ↦
      circleLinePreDual α xBar yBar
        (circleLineDtPX xBar lam gam) (circleLineDtPY yBar lam) lam gam := (rfl)

@[simp, grind =]
theorem circleLineDual_apply (α xBar yBar lam gam : ℝ) :
    circleLineDual α xBar yBar lam gam =
      circleLinePreDual α xBar yBar
        (circleLineDtPX xBar lam gam) (circleLineDtPY yBar lam) lam gam := (rfl)

/-- Simplified rational formula for `circleLineDual` away from `2 * lam + 1 = 0`. -/
theorem circleLineDual_eq {α xBar yBar lam gam : ℝ} (hlam : 2 * lam + 1 ≠ 0) :
    circleLineDual α xBar yBar lam gam =
      -lam - α * gam + (1 / 2 : ℝ) * (xBar ^ 2 + yBar ^ 2) -
        ((xBar - gam) ^ 2 + yBar ^ 2) / (2 * (2 * lam + 1)) := by
  simp only [circleLineDual_apply, circleLinePreDual_apply, circleLineDtPX_apply,
    circleLineDtPY_apply]
  set d : ℝ := 2 * lam + 1
  have hlam_eq : lam = (d - 1) / 2 := by linarith
  rw [hlam_eq]; field_simp [hlam]; ring

/-- Exact `lam`-partial derivative of `circleLineDual` for `2 * lam + 1 ≠ 0`. -/
theorem hasDerivAt_circleLineDual_lam {α xBar yBar lam gam : ℝ} (hlam : 2 * lam + 1 ≠ 0) :
    HasDerivAt (fun l ↦ circleLineDual α xBar yBar l gam)
      ((xBar - gam) ^ 2 / (2 * lam + 1) ^ 2 + yBar ^ 2 / (2 * lam + 1) ^ 2 - 1) lam := by
  have hev : (fun l ↦ circleLineDual α xBar yBar l gam) =ᶠ[𝓝 lam]
      fun l ↦ -l - α * gam + (1 / 2 : ℝ) * (xBar ^ 2 + yBar ^ 2) -
        ((xBar - gam) ^ 2 + yBar ^ 2) * (2 * (2 * l + 1))⁻¹ := by
    have hopen : IsOpen {l : ℝ | 2 * l + 1 ≠ 0} :=
      isClosed_eq (by fun_prop) continuous_const |>.isOpen_compl
    filter_upwards [hopen.mem_nhds hlam] with l hl
    rw [circleLineDual_eq hl, ← div_eq_mul_inv]
  have hden : HasDerivAt (fun l : ℝ ↦ 2 * (2 * l + 1)) 4 lam := by
    have h := (((hasDerivAt_id lam).const_mul (2 : ℝ)).add_const (1 : ℝ)).const_mul (2 : ℝ)
    rwa [show (2 : ℝ) * ((2 : ℝ) * 1) = 4 by norm_num] at h
  have hinv := hden.inv (mul_ne_zero two_ne_zero hlam)
  have hlin : HasDerivAt (fun l : ℝ ↦ -l - α * gam + (1 / 2 : ℝ) * (xBar ^ 2 + yBar ^ 2))
      (-1) lam := by
    simpa using (((hasDerivAt_id lam).neg).sub_const (α * gam)).add_const
      ((1 / 2 : ℝ) * (xBar ^ 2 + yBar ^ 2))
  have hmain := hlin.sub (hinv.const_mul ((xBar - gam) ^ 2 + yBar ^ 2))
  rw [show -1 - ((xBar - gam) ^ 2 + yBar ^ 2) * (-4 / (2 * (2 * lam + 1)) ^ 2) =
      (xBar - gam) ^ 2 / (2 * lam + 1) ^ 2 + yBar ^ 2 / (2 * lam + 1) ^ 2 - 1 by
    field_simp [hlam]; ring] at hmain
  exact hmain.congr_of_eventuallyEq hev

/-- Exact `gam`-partial derivative of `circleLineDual` for `2 * lam + 1 ≠ 0`. -/
theorem hasDerivAt_circleLineDual_gam {α xBar yBar lam gam : ℝ} (hlam : 2 * lam + 1 ≠ 0) :
    HasDerivAt (fun g ↦ circleLineDual α xBar yBar lam g)
      ((xBar - gam) / (2 * lam + 1) - α) gam := by
  rw [show (fun g ↦ circleLineDual α xBar yBar lam g) =
      fun g ↦ -lam - α * g + (1 / 2 : ℝ) * (xBar ^ 2 + yBar ^ 2) -
        ((xBar - g) ^ 2 + yBar ^ 2) / (2 * (2 * lam + 1)) by ext g; exact circleLineDual_eq hlam]
  have hlin : HasDerivAt (fun g : ℝ ↦ -lam - α * g + (1 / 2 : ℝ) * (xBar ^ 2 + yBar ^ 2))
      (-α) gam := by
    have h := ((hasDerivAt_const gam (-lam)).sub ((hasDerivAt_id gam).const_mul α)).add_const
      ((1 / 2 : ℝ) * (xBar ^ 2 + yBar ^ 2))
    rwa [show (0 : ℝ) - α * 1 = -α by ring] at h
  have hquad : HasDerivAt (fun g : ℝ ↦ ((xBar - g) ^ 2 + yBar ^ 2) / (2 * (2 * lam + 1)))
      ((-2 * (xBar - gam)) / (2 * (2 * lam + 1))) gam := by
    have hsub : HasDerivAt (fun g : ℝ ↦ xBar - g) (-1) gam := (hasDerivAt_id gam).const_sub xBar
    have hsq : HasDerivAt (fun g : ℝ ↦ (xBar - g) ^ 2) (2 * (xBar - gam) ^ (2 - 1) * (-1)) gam :=
      hsub.pow 2
    have hdiv := (hsq.add_const (yBar ^ 2)).div_const (2 * (2 * lam + 1))
    rwa [show 2 * (xBar - gam) ^ (2 - 1) * (-1) / (2 * (2 * lam + 1)) =
        (-2 * (xBar - gam)) / (2 * (2 * lam + 1)) by ring] at hdiv
  have hdiff := hlin.sub hquad
  rwa [show -α - (-2 * (xBar - gam)) / (2 * (2 * lam + 1)) =
      (xBar - gam) / (2 * lam + 1) - α by field_simp [hlam]; ring] at hdiff

/-- Dual critical-point equivalence: for `2 * lam + 1 ≠ 0`, `(lam, gam)` is a critical point of
`circleLineDual α xBar yBar` iff the primal equations hold at
`(circleLineDtPX xBar lam gam, circleLineDtPY yBar lam)`. -/
theorem circleLineDual_critical_iff {α xBar yBar lam gam : ℝ} (hlam : 2 * lam + 1 ≠ 0) :
    (deriv (fun l ↦ circleLineDual α xBar yBar l gam) lam = 0 ∧
      deriv (fun g ↦ circleLineDual α xBar yBar lam g) gam = 0) ↔
    ((xBar - gam) ^ 2 / (2 * lam + 1) ^ 2 + yBar ^ 2 / (2 * lam + 1) ^ 2 = 1 ∧
      (xBar - gam) / (2 * lam + 1) = α) := by
  rw [(hasDerivAt_circleLineDual_lam hlam).deriv, (hasDerivAt_circleLineDual_gam hlam).deriv]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Necessary condition for dual critical points:
`(2 * lam + 1) ^ 2 * (1 - α ^ 2) - yBar ^ 2 = 0`. -/
theorem circleLineDual_necessary {α xBar yBar lam gam : ℝ} (hlam : 2 * lam + 1 ≠ 0)
    (hcrit : deriv (fun l ↦ circleLineDual α xBar yBar l gam) lam = 0 ∧
      deriv (fun g ↦ circleLineDual α xBar yBar lam g) gam = 0) :
    (2 * lam + 1) ^ 2 * (1 - α ^ 2) - yBar ^ 2 = 0 := by
  obtain ⟨h1, h2⟩ := (circleLineDual_critical_iff hlam).mp hcrit
  have hsq : (xBar - gam) ^ 2 / (2 * lam + 1) ^ 2 = α ^ 2 := by rw [← div_pow, h2]
  rw [hsq] at h1
  have hmul := congrArg ((2 * lam + 1) ^ 2 * ·) h1
  have hcancel := mul_div_cancel₀ (yBar ^ 2) (pow_ne_zero 2 hlam)
  linarith [hmul, hcancel]

/-- General primal recovery from any regular dual critical point (`2 * lam + 1 ≠ 0`). -/
theorem circleLineDtP_solves_primal_of_critical {α xBar yBar lam gam : ℝ}
    (hlam : 2 * lam + 1 ≠ 0)
    (hcrit : deriv (fun l ↦ circleLineDual α xBar yBar l gam) lam = 0 ∧
      deriv (fun g ↦ circleLineDual α xBar yBar lam g) gam = 0) :
    let x := circleLineDtPX xBar lam gam
    let y := circleLineDtPY yBar lam
    x ^ 2 + y ^ 2 = 1 ∧ x = α ∧
      (y = Real.sqrt (1 - α ^ 2) ∨ y = -Real.sqrt (1 - α ^ 2)) := by
  obtain ⟨h1, h2⟩ := (circleLineDual_critical_iff hlam).mp hcrit
  have hprimal : (circleLineDtPX xBar lam gam) ^ 2 + (circleLineDtPY yBar lam) ^ 2 = 1 ∧
      circleLineDtPX xBar lam gam = α :=
    ⟨by simpa [circleLineDtPX_apply, circleLineDtPY_apply, div_pow] using h1, h2⟩
  obtain ⟨_, _, hy⟩ := (circleLine_primal_iff α _ _).mp hprimal
  exact ⟨hprimal.1, hprimal.2, hy⟩

/-- Case 1 (`|α| > 1`): no regular dual critical point exists. -/
theorem circleLineDual_no_critical_of_one_lt_abs {α xBar yBar lam gam : ℝ}
    (hα : 1 < |α|) (hlam : 2 * lam + 1 ≠ 0) :
    ¬ (deriv (fun l ↦ circleLineDual α xBar yBar l gam) lam = 0 ∧
      deriv (fun g ↦ circleLineDual α xBar yBar lam g) gam = 0) := by
  intro hcrit
  have hnec := circleLineDual_necessary hlam hcrit
  have hα2 : 1 < α ^ 2 := by
    simpa [sq_abs] using (sq_lt_sq.mpr (by rw [abs_one, abs_abs]; exact hα) : (1 : ℝ) ^ 2 < |α| ^ 2)
  nlinarith [sq_pos_of_ne_zero hlam, sq_nonneg yBar]

/-- Case 2 (`|α| = 1 ∧ yBar ≠ 0`): no regular dual critical point exists. -/
theorem circleLineDual_no_critical_of_abs_eq_one_ne_zero {α xBar yBar lam gam : ℝ}
    (hα : |α| = 1) (hy : yBar ≠ 0) (hlam : 2 * lam + 1 ≠ 0) :
    ¬ (deriv (fun l ↦ circleLineDual α xBar yBar l gam) lam = 0 ∧
      deriv (fun g ↦ circleLineDual α xBar yBar lam g) gam = 0) := by
  intro hcrit
  have hnec := circleLineDual_necessary hlam hcrit
  rw [show α ^ 2 = 1 by rw [← sq_abs, hα, one_pow]] at hnec
  exact hy (sq_eq_zero_iff.mp (by linarith : yBar ^ 2 = 0))

private lemma one_sub_sq_pos_of_abs_lt_one {α : ℝ} (hα : |α| < 1) : 0 < 1 - α ^ 2 := by
  have hsq : |α| ^ 2 < (1 : ℝ) ^ 2 := sq_lt_sq.mpr (by rw [abs_one, abs_abs]; exact hα)
  rw [sq_abs, one_pow] at hsq; linarith

/-- Case 3 (`|α| < 1 ∧ yBar ≠ 0`): complete classification of regular dual critical points. -/
theorem circleLineDual_critical_iff_of_abs_lt_one_ne_zero {α xBar yBar lam gam : ℝ}
    (hα : |α| < 1) (hy : yBar ≠ 0) (hlam : 2 * lam + 1 ≠ 0) :
    (deriv (fun l ↦ circleLineDual α xBar yBar l gam) lam = 0 ∧
      deriv (fun g ↦ circleLineDual α xBar yBar lam g) gam = 0) ↔
    ((lam = (1 / 2 : ℝ) * (|yBar| / Real.sqrt (1 - α ^ 2) - 1) ∨
        lam = (1 / 2 : ℝ) * (-|yBar| / Real.sqrt (1 - α ^ 2) - 1)) ∧
      gam = xBar - α * (2 * lam + 1)) := by
  have hα2 := one_sub_sq_pos_of_abs_lt_one hα
  have hsqrt_ne : Real.sqrt (1 - α ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hα2).ne'
  rw [circleLineDual_critical_iff hlam]
  constructor
  · rintro ⟨h1, h2⟩
    have hgam : gam = xBar - α * (2 * lam + 1) := by linarith [(div_eq_iff hlam).mp h2]
    have hsq_eq : (2 * lam + 1) ^ 2 = (|yBar| / Real.sqrt (1 - α ^ 2)) ^ 2 := by
      rw [div_pow, sq_abs, Real.sq_sqrt hα2.le, eq_div_iff hα2.ne']
      have hsub : (xBar - gam) ^ 2 / (2 * lam + 1) ^ 2 = α ^ 2 := by rw [← div_pow, h2]
      rw [hsub] at h1
      have hfrac : yBar ^ 2 / (2 * lam + 1) ^ 2 = 1 - α ^ 2 := by linarith
      linarith [(div_eq_iff (pow_ne_zero 2 hlam)).mp hfrac]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · exact ⟨Or.inl (by linarith), hgam⟩
    · have hneg' : 2 * lam + 1 = -|yBar| / Real.sqrt (1 - α ^ 2) := by simpa [neg_div] using hneg
      exact ⟨Or.inr (by linarith), hgam⟩
  · rintro ⟨hl, hgam⟩
    have hx : (xBar - gam) / (2 * lam + 1) = α := by
      rw [hgam, sub_sub_cancel, mul_div_cancel_right₀ _ hlam]
    refine ⟨?_, hx⟩
    have h2l : (2 * lam + 1) ^ 2 = yBar ^ 2 / (1 - α ^ 2) := by
      rcases hl with hl | hl
      · rw [show 2 * lam + 1 = |yBar| / Real.sqrt (1 - α ^ 2) by linarith,
          div_pow, sq_abs, Real.sq_sqrt hα2.le]
      · rw [show 2 * lam + 1 = -|yBar| / Real.sqrt (1 - α ^ 2) by linarith,
          div_pow, neg_sq, sq_abs, Real.sq_sqrt hα2.le]
    rw [← div_pow, hx, h2l]; field_simp [hα2.ne', pow_ne_zero 2 hy]; ring

/-- Explicit primal recovery for Case 3 (`|α| < 1 ∧ yBar ≠ 0`): the two dual critical points recover
both primal solutions `(α, +√(1 - α^2))` and `(α, -√(1 - α^2))`. -/
theorem circleLineDtP_recovery_of_abs_lt_one_ne_zero {α xBar yBar : ℝ}
    (hα : |α| < 1) (hy : yBar ≠ 0) :
    let lamPlus := (1 / 2 : ℝ) * (|yBar| / Real.sqrt (1 - α ^ 2) - 1)
    let lamMinus := (1 / 2 : ℝ) * (-|yBar| / Real.sqrt (1 - α ^ 2) - 1)
    let gamPlus := xBar - α * (2 * lamPlus + 1)
    let gamMinus := xBar - α * (2 * lamMinus + 1)
    2 * lamPlus + 1 ≠ 0 ∧ 2 * lamMinus + 1 ≠ 0 ∧
      circleLineDtPX xBar lamPlus gamPlus = α ∧
      circleLineDtPX xBar lamMinus gamMinus = α ∧
      ({circleLineDtPY yBar lamPlus, circleLineDtPY yBar lamMinus} : Set ℝ) =
        {Real.sqrt (1 - α ^ 2), -Real.sqrt (1 - α ^ 2)} := by
  have hα2 := one_sub_sq_pos_of_abs_lt_one hα
  have hp_ne : |yBar| / Real.sqrt (1 - α ^ 2) ≠ 0 :=
    (div_pos (abs_pos.mpr hy) (Real.sqrt_pos.mpr hα2)).ne'
  have hm_ne : -(|yBar| / Real.sqrt (1 - α ^ 2)) ≠ 0 := neg_ne_zero.mpr hp_ne
  have h2p : 2 * ((1 / 2 : ℝ) * (|yBar| / Real.sqrt (1 - α ^ 2) - 1)) + 1 =
      |yBar| / Real.sqrt (1 - α ^ 2) := by ring
  have h2m : 2 * ((1 / 2 : ℝ) * (-|yBar| / Real.sqrt (1 - α ^ 2) - 1)) + 1 =
      -(|yBar| / Real.sqrt (1 - α ^ 2)) := by ring
  refine ⟨by rw [h2p]; exact hp_ne, by rw [h2m]; exact hm_ne, ?_, ?_, ?_⟩
  · simp only [circleLineDtPX_apply, sub_sub_cancel]
    exact mul_div_cancel_right₀ α (by rw [h2p]; exact hp_ne)
  · simp only [circleLineDtPX_apply, sub_sub_cancel]
    exact mul_div_cancel_right₀ α (by rw [h2m]; exact hm_ne)
  · simp only [circleLineDtPY_apply, h2p, h2m]
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · rw [abs_of_neg hlt,
        show yBar / (-yBar / Real.sqrt (1 - α ^ 2)) = -Real.sqrt (1 - α ^ 2) by field_simp,
        show yBar / -(-yBar / Real.sqrt (1 - α ^ 2)) = Real.sqrt (1 - α ^ 2) by field_simp,
        Set.pair_comm]
    · rw [abs_of_pos hgt,
        show yBar / (yBar / Real.sqrt (1 - α ^ 2)) = Real.sqrt (1 - α ^ 2) by field_simp,
        show yBar / -(yBar / Real.sqrt (1 - α ^ 2)) = -Real.sqrt (1 - α ^ 2) by field_simp]

/-- Case 4 (`|α| = 1 ∧ yBar = 0`): for any `lam` with `2 * lam + 1 ≠ 0`, `(lam, gam)` is a dual
critical point iff `gam = xBar - α * (2 * lam + 1)`. -/
theorem circleLineDual_critical_iff_of_abs_eq_one_zero {α xBar lam gam : ℝ}
    (hα : |α| = 1) (hlam : 2 * lam + 1 ≠ 0) :
    (deriv (fun l ↦ circleLineDual α xBar 0 l gam) lam = 0 ∧
      deriv (fun g ↦ circleLineDual α xBar 0 lam g) gam = 0) ↔
    gam = xBar - α * (2 * lam + 1) := by
  have hα2 : α ^ 2 = 1 := by rw [← sq_abs, hα, one_pow]
  rw [circleLineDual_critical_iff hlam]
  refine ⟨fun ⟨_, h2⟩ ↦ by linarith [(div_eq_iff hlam).mp h2], fun h ↦ ?_⟩
  subst h
  have hx : (xBar - (xBar - α * (2 * lam + 1))) / (2 * lam + 1) = α := by
    rw [sub_sub_cancel, mul_div_cancel_right₀ _ hlam]
  exact ⟨by rw [← div_pow, hx, hα2]; norm_num, hx⟩

/-- Primal recovery for Case 4 (`|α| = 1 ∧ yBar = 0`): every regular dual critical point recovers
the unique tangent intersection `(α, 0)`. -/
theorem circleLineDtP_recovery_of_abs_eq_one_zero {α xBar lam : ℝ}
    (hα : |α| = 1) (hlam : 2 * lam + 1 ≠ 0) :
    let gam := xBar - α * (2 * lam + 1)
    circleLineDtPX xBar lam gam = α ∧ circleLineDtPY 0 lam = 0 ∧
      (circleLineDtPX xBar lam gam) ^ 2 + (circleLineDtPY 0 lam) ^ 2 = 1 := by
  have hα2 : α ^ 2 = 1 := by rw [← sq_abs, hα, one_pow]
  have hx : circleLineDtPX xBar lam (xBar - α * (2 * lam + 1)) = α := by
    simp only [circleLineDtPX_apply, sub_sub_cancel]; exact mul_div_cancel_right₀ α hlam
  have hy : circleLineDtPY 0 lam = 0 := by simp [circleLineDtPY_apply]
  exact ⟨hx, hy, by rw [hx, hy]; linarith⟩

/-- Degeneracy at `lam = -1 / 2`: when `yBar = 0` and `gam = xBar`, the pre-dual objective is
constant in `(x, y)` and every `(x, y) ∈ ℝ × ℝ` satisfies DtP stationarity. -/
theorem circleLinePreDual_stationary_degenerate (α xBar x y : ℝ) :
    circleLinePreDual α xBar 0 x y (-(1 / 2 : ℝ)) xBar =
      1 / 2 - xBar * α + (1 / 2 : ℝ) * xBar ^ 2 ∧
    deriv (fun x' ↦ circleLinePreDual α xBar 0 x' y (-(1 / 2 : ℝ)) xBar) x = 0 ∧
    deriv (fun y' ↦ circleLinePreDual α xBar 0 x y' (-(1 / 2 : ℝ)) xBar) y = 0 := by
  refine ⟨by simp only [circleLinePreDual_apply]; ring, ?_, ?_⟩
  · rw [(hasDerivAt_circleLinePreDual_x α xBar 0 x y (-(1 / 2 : ℝ)) xBar).deriv]; ring
  · rw [(hasDerivAt_circleLinePreDual_y α xBar 0 x y (-(1 / 2 : ℝ)) xBar).deriv]; ring

/-- Failure of the zero base state `(xBar, yBar) = (0, 0)` when `|α| < 1`: no regular dual
critical point (`2 * lam + 1 ≠ 0`) exists even though primal solutions exist. -/
theorem circleLineDual_no_critical_zero_base_of_abs_lt_one {α lam gam : ℝ}
    (hα : |α| < 1) (hlam : 2 * lam + 1 ≠ 0) :
    ¬ (deriv (fun l ↦ circleLineDual α 0 0 l gam) lam = 0 ∧
      deriv (fun g ↦ circleLineDual α 0 0 lam g) gam = 0) :=
  fun hcrit ↦ by
    nlinarith [circleLineDual_necessary hlam hcrit, one_sub_sq_pos_of_abs_lt_one hα,
      sq_pos_of_ne_zero hlam]

end CircleLineExample

end Papers.arxiv_2401_08814
