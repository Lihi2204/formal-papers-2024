module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, "On saturation of the
   discrepancy principle for nonlinear Tikhonov regularization in Hilbert spaces",
   arXiv:2405.08269, https://arxiv.org/abs/2405.08269. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Papers.arxiv_2405_08269.Defs
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Linearized Tikhonov Regularization, Resolvent Bounds, and Euler Decomposition

This module formalizes the linearized Tikhonov minimization problem, the inverse normal
operator `(alpha * I + A* A)⁻¹` together with its operator norm and intertwining bounds,
the first-order Euler optimality condition for interior nonlinear Tikhonov minimizers, and
the exact discrepancy decomposition between nonlinear and linearized regularized solutions in
`arXiv:2405.08269`.

## Main declarations

* `Papers.arxiv_2405_08269.tikhonovNormalOp` and
  `Papers.arxiv_2405_08269.tikhonovNormalInv`: the regularized normal operator
  `alpha * I + A* A` and its bounded linear inverse for `alpha > 0`.
* `Papers.arxiv_2405_08269.norm_tikhonovNormalInv_le`,
  `Papers.arxiv_2405_08269.norm_tikhonovNormalInv_comp_adjoint_le`, and
  `Papers.arxiv_2405_08269.norm_tikhonovNormalInv_comp_adjoint_comp_le`: the operator norm
  bounds `‖(alpha * I + A* A)⁻¹‖ ≤ alpha⁻¹`, `‖(alpha * I + A* A)⁻¹ A*‖ ≤ 1 / (2 * √alpha)`,
  and `‖(alpha * I + A* A)⁻¹ A* A‖ ≤ 1`.
* `Papers.arxiv_2405_08269.tikhonovNormalInv_comp_adjoint_eq`: the intertwining identity
  `(alpha * I + A* A)⁻¹ A* = A* (alpha * I + A A*)⁻¹`.
* `Papers.arxiv_2405_08269.linearizedMinimizer` and
  `Papers.arxiv_2405_08269.linearizedMinimizer_eq_unique_minimizer`: closed form and unique
  global optimality of the linearized Tikhonov minimizer.
* `Papers.arxiv_2405_08269.unperturbedLinearized`: the noise-free linearized element
  `xDag + alpha • (alpha * I + A* A)⁻¹ (xStar - xDag)`.
* `Papers.arxiv_2405_08269.euler_equation_of_isTikhonovMinimizer`: the first-order Euler
  equation `F'(xAlpha)* (F xAlpha - yDelta) + alpha • (xAlpha - xStar) = 0`.
* `Papers.arxiv_2405_08269.sub_linearizedMinimizer_eq`: the exact decomposition of
  `xAlpha - linearizedMinimizer` into nonlinear Taylor remainder and derivative-perturbation
  terms.

## Source correspondence

* Equations (5)–(6) (Section 2): `linearizedMinimizer`,
  `linearizedMinimizer_eq_unique_minimizer`.
* Euler equation (Section 2, proof of Theorem 2): `euler_equation_of_isTikhonovMinimizer`.
* Equation (9) (Section 2, proof of Theorem 2): `sub_linearizedMinimizer_eq`.
* Noise-free linearized element (Section 2, proof of Theorem 2): `unperturbedLinearized`.
-/

public section

namespace Papers.arxiv_2405_08269

open Filter Topology
open scoped InnerProductSpace

section NormalOperator

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The regularized normal operator `alpha • id + A* ∘L A` on `X`. -/
noncomputable def tikhonovNormalOp (A : X →L[ℝ] Y) (alpha : ℝ) : X →L[ℝ] X :=
  alpha • ContinuousLinearMap.id ℝ X + A.adjoint.comp A

/-- Application formula for `tikhonovNormalOp`. -/
@[simp]
theorem tikhonovNormalOp_apply (A : X →L[ℝ] Y) (alpha : ℝ) (x : X) :
    tikhonovNormalOp A alpha x = alpha • x + A.adjoint (A x) := by
  unfold tikhonovNormalOp
  simp

/-- Inner product identity `⟪tikhonovNormalOp A alpha x, x⟫_ℝ = alpha * ‖x‖ ^ 2 + ‖A x‖ ^ 2`. -/
theorem inner_tikhonovNormalOp_self (A : X →L[ℝ] Y) (alpha : ℝ) (x : X) :
    ⟪tikhonovNormalOp A alpha x, x⟫_ℝ = alpha * ‖x‖ ^ 2 + ‖A x‖ ^ 2 := by
  rw [tikhonovNormalOp_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- For `alpha > 0`, `tikhonovNormalOp A alpha` is a unit in `X →L[ℝ] X`. -/
theorem isUnit_tikhonovNormalOp (A : X →L[ℝ] Y) {alpha : ℝ} (halpha : 0 < alpha) :
    IsUnit (tikhonovNormalOp A alpha) := by
  refine ContinuousLinearMap.isUnit_of_coercive (tikhonovNormalOp A alpha) halpha fun z ↦ ?_
  rw [RCLike.re_to_real, inner_tikhonovNormalOp_self]
  linarith [sq_nonneg ‖A z‖]

/-- Bounded linear inverse `(alpha • id + A* ∘L A)⁻¹` for `alpha > 0` (and `0` otherwise). -/
noncomputable def tikhonovNormalInv (A : X →L[ℝ] Y) (alpha : ℝ) : X →L[ℝ] X :=
  if h : 0 < alpha then ((isUnit_tikhonovNormalOp A h).unit⁻¹ : Units (X →L[ℝ] X)) else 0

/-- Right inverse identity `(alpha • id + A* ∘L A) ((alpha • id + A* ∘L A)⁻¹ x) = x` for
`alpha > 0`. -/
theorem tikhonovNormalOp_tikhonovNormalInv (A : X →L[ℝ] Y) {alpha : ℝ} (halpha : 0 < alpha)
    (x : X) :
    tikhonovNormalOp A alpha (tikhonovNormalInv A alpha x) = x := by
  unfold tikhonovNormalInv
  split_ifs
  exact congrArg (fun T : X →L[ℝ] X ↦ T x) (isUnit_tikhonovNormalOp A halpha).mul_val_inv

/-- Left inverse identity `(alpha • id + A* ∘L A)⁻¹ ((alpha • id + A* ∘L A) x) = x` for
`alpha > 0`. -/
theorem tikhonovNormalInv_tikhonovNormalOp (A : X →L[ℝ] Y) {alpha : ℝ} (halpha : 0 < alpha)
    (x : X) :
    tikhonovNormalInv A alpha (tikhonovNormalOp A alpha x) = x := by
  unfold tikhonovNormalInv
  split_ifs
  exact congrArg (fun T : X →L[ℝ] X ↦ T x) (isUnit_tikhonovNormalOp A halpha).val_inv_mul

/-- Composition form of `tikhonovNormalOp_tikhonovNormalInv`. -/
theorem tikhonovNormalOp_comp_tikhonovNormalInv (A : X →L[ℝ] Y) {alpha : ℝ} (halpha : 0 < alpha) :
    (tikhonovNormalOp A alpha).comp (tikhonovNormalInv A alpha) = ContinuousLinearMap.id ℝ X := by
  ext x
  exact tikhonovNormalOp_tikhonovNormalInv A halpha x

/-- Composition form of `tikhonovNormalInv_tikhonovNormalOp`. -/
theorem tikhonovNormalInv_comp_tikhonovNormalOp (A : X →L[ℝ] Y) {alpha : ℝ} (halpha : 0 < alpha) :
    (tikhonovNormalInv A alpha).comp (tikhonovNormalOp A alpha) = ContinuousLinearMap.id ℝ X := by
  ext x
  exact tikhonovNormalInv_tikhonovNormalOp A halpha x

/-- Symmetry of `tikhonovNormalOp A alpha`. -/
theorem isSymmetric_tikhonovNormalOp (A : X →L[ℝ] Y) (alpha : ℝ) :
    (tikhonovNormalOp A alpha : X →ₗ[ℝ] X).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, tikhonovNormalOp_apply, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]

/-- Self-adjointness of `tikhonovNormalOp A alpha`. -/
theorem isSelfAdjoint_tikhonovNormalOp (A : X →L[ℝ] Y) (alpha : ℝ) :
    IsSelfAdjoint (tikhonovNormalOp A alpha) :=
  (isSymmetric_tikhonovNormalOp A alpha).isSelfAdjoint

/-- Symmetry of `tikhonovNormalInv A alpha` for `alpha > 0`. -/
theorem isSymmetric_tikhonovNormalInv (A : X →L[ℝ] Y) {alpha : ℝ} (halpha : 0 < alpha) :
    (tikhonovNormalInv A alpha : X →ₗ[ℝ] X).IsSymmetric := by
  intro u v
  have hu := tikhonovNormalOp_tikhonovNormalInv A halpha u
  have hv := tikhonovNormalOp_tikhonovNormalInv A halpha v
  calc ⟪(tikhonovNormalInv A alpha : X →ₗ[ℝ] X) u, v⟫_ℝ
      = ⟪tikhonovNormalInv A alpha u,
          tikhonovNormalOp A alpha (tikhonovNormalInv A alpha v)⟫_ℝ := by simp [hv]
    _ = ⟪tikhonovNormalOp A alpha (tikhonovNormalInv A alpha u),
          tikhonovNormalInv A alpha v⟫_ℝ :=
        (isSymmetric_tikhonovNormalOp A alpha _ _).symm
    _ = ⟪u, (tikhonovNormalInv A alpha : X →ₗ[ℝ] X) v⟫_ℝ := by simp [hu]

/-- Self-adjointness of `tikhonovNormalInv A alpha` for `alpha > 0`. -/
theorem isSelfAdjoint_tikhonovNormalInv (A : X →L[ℝ] Y) {alpha : ℝ} (halpha : 0 < alpha) :
    IsSelfAdjoint (tikhonovNormalInv A alpha) :=
  (isSymmetric_tikhonovNormalInv A halpha).isSelfAdjoint

/-- Operator norm bound `‖(alpha • id + A* ∘L A)⁻¹‖ ≤ alpha⁻¹` for `alpha > 0`. -/
theorem norm_tikhonovNormalInv_le (A : X →L[ℝ] Y) {alpha : ℝ} (halpha : 0 < alpha) :
    ‖tikhonovNormalInv A alpha‖ ≤ alpha⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 halpha.le) fun x ↦ ?_
  set v := tikhonovNormalInv A alpha x
  have hv : tikhonovNormalOp A alpha v = x := tikhonovNormalOp_tikhonovNormalInv A halpha x
  have hcoer : alpha * ‖v‖ ^ 2 ≤ ‖x‖ * ‖v‖ := by
    calc alpha * ‖v‖ ^ 2 ≤ alpha * ‖v‖ ^ 2 + ‖A v‖ ^ 2 := by linarith [sq_nonneg ‖A v‖]
      _ = ⟪tikhonovNormalOp A alpha v, v⟫_ℝ := (inner_tikhonovNormalOp_self A alpha v).symm
      _ = ⟪x, v⟫_ℝ := by rw [hv]
      _ ≤ ‖x‖ * ‖v‖ := real_inner_le_norm x v
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0]
    positivity
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hmul : alpha * ‖v‖ ≤ ‖x‖ := by
      nlinarith
    rw [inv_mul_eq_div, le_div_iff₀' halpha]
    exact hmul

/-- Operator norm bound `‖(alpha • id + A* ∘L A)⁻¹ ∘L A*‖ ≤ 1 / (2 * Real.sqrt alpha)` for
`alpha > 0`. -/
theorem norm_tikhonovNormalInv_comp_adjoint_le (A : X →L[ℝ] Y) {alpha : ℝ} (halpha : 0 < alpha) :
    ‖(tikhonovNormalInv A alpha).comp A.adjoint‖ ≤ 1 / (2 * Real.sqrt alpha) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  set v := tikhonovNormalInv A alpha (A.adjoint w)
  have hv : tikhonovNormalOp A alpha v = A.adjoint w :=
    tikhonovNormalOp_tikhonovNormalInv A halpha (A.adjoint w)
  have hid : alpha * ‖v‖ ^ 2 + ‖A v‖ ^ 2 ≤ ‖A v‖ * ‖w‖ := by
    calc alpha * ‖v‖ ^ 2 + ‖A v‖ ^ 2
        = ⟪tikhonovNormalOp A alpha v, v⟫_ℝ := (inner_tikhonovNormalOp_self A alpha v).symm
      _ = ⟪A.adjoint w, v⟫_ℝ := by rw [hv]
      _ = ⟪w, A v⟫_ℝ := ContinuousLinearMap.adjoint_inner_left A v w
      _ = ⟪A v, w⟫_ℝ := real_inner_comm (A v) w
      _ ≤ ‖A v‖ * ‖w‖ := real_inner_le_norm (A v) w
  have hamgm : 2 * Real.sqrt alpha * ‖v‖ * ‖A v‖ ≤ alpha * ‖v‖ ^ 2 + ‖A v‖ ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt alpha * ‖v‖ - ‖A v‖) ^ 2 := sq_nonneg _
    have hsqrt : Real.sqrt alpha ^ 2 = alpha := Real.sq_sqrt halpha.le
    nlinarith
  by_cases hAv : ‖A v‖ = 0
  · have hv0 : ‖v‖ = 0 := by
      have hle0 : alpha * ‖v‖ ^ 2 ≤ 0 := by
        rw [hAv] at hid
        linarith
      have hsq0 : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle0 halpha
      exact sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
    rw [hv0]
    positivity
  · have hAvpos : 0 < ‖A v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAv)
    have h1 : 2 * Real.sqrt alpha * ‖v‖ ≤ ‖w‖ := by
      nlinarith
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' (by positivity)]
    exact h1

/-- Operator norm bound `‖(alpha • id + A* ∘L A)⁻¹ ∘L (A* ∘L A)‖ ≤ 1` for `alpha > 0`. -/
theorem norm_tikhonovNormalInv_comp_adjoint_comp_le (A : X →L[ℝ] Y) {alpha : ℝ}
    (halpha : 0 < alpha) :
    ‖(tikhonovNormalInv A alpha).comp (A.adjoint.comp A)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, one_mul]
  set u := tikhonovNormalInv A alpha x
  have hu : alpha • u + A.adjoint (A u) = x := by
    simpa [tikhonovNormalOp_apply] using tikhonovNormalOp_tikhonovNormalInv A halpha x
  have hact : tikhonovNormalInv A alpha (A.adjoint (A x)) = A.adjoint (A u) := by
    have hcomm :
        tikhonovNormalOp A alpha (A.adjoint (A u)) =
          A.adjoint (A (tikhonovNormalOp A alpha u)) := by
      simp [tikhonovNormalOp_apply, map_add, map_smul]
    calc tikhonovNormalInv A alpha (A.adjoint (A x))
        = tikhonovNormalInv A alpha (A.adjoint (A (tikhonovNormalOp A alpha u))) := by
          rw [tikhonovNormalOp_apply, hu]
      _ = tikhonovNormalInv A alpha (tikhonovNormalOp A alpha (A.adjoint (A u))) := by
          rw [← hcomm]
      _ = A.adjoint (A u) := tikhonovNormalInv_tikhonovNormalOp A halpha _
  rw [hact, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← hu, norm_add_sq_real, norm_smul,
    Real.norm_of_nonneg halpha.le, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg (alpha * ‖u‖), sq_nonneg ‖A u‖]

/-- Intertwining identity `(alpha • id + A* ∘L A)⁻¹ ∘L A* = A* ∘L (alpha • id + A ∘L A*)⁻¹`
for `alpha > 0`. -/
theorem tikhonovNormalInv_comp_adjoint_eq (A : X →L[ℝ] Y) {alpha : ℝ} (halpha : 0 < alpha) :
    (tikhonovNormalInv A alpha).comp A.adjoint =
      A.adjoint.comp (tikhonovNormalInv A.adjoint alpha) := by
  ext w
  simp only [ContinuousLinearMap.comp_apply]
  have hstep :
      tikhonovNormalOp A alpha (A.adjoint (tikhonovNormalInv A.adjoint alpha w)) = A.adjoint w := by
    have h1 :
        tikhonovNormalOp A alpha (A.adjoint (tikhonovNormalInv A.adjoint alpha w)) =
          A.adjoint (tikhonovNormalOp A.adjoint alpha (tikhonovNormalInv A.adjoint alpha w)) := by
      simp [tikhonovNormalOp_apply, map_add, map_smul]
    rw [h1, tikhonovNormalOp_tikhonovNormalInv A.adjoint halpha w]
  calc tikhonovNormalInv A alpha (A.adjoint w)
      = tikhonovNormalInv A alpha
          (tikhonovNormalOp A alpha (A.adjoint (tikhonovNormalInv A.adjoint alpha w))) := by
        rw [hstep]
    _ = A.adjoint (tikhonovNormalInv A.adjoint alpha w) :=
        tikhonovNormalInv_tikhonovNormalOp A halpha _

end NormalOperator

section LinearizedMinimizer

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The linearized Tikhonov minimizer
`xDag + (alpha • id + A* A)⁻¹ (alpha • (xStar - xDag) + A* (yDelta - y))` at `xDag` with
linearization `A = F' xDag`. -/
noncomputable def linearizedMinimizer (A : X →L[ℝ] Y) (xStar xDag : X) (y yDelta : Y)
    (alpha : ℝ) : X :=
  xDag + tikhonovNormalInv A alpha (alpha • (xStar - xDag) + A.adjoint (yDelta - y))

/-- The unperturbed linearized element `xDag + alpha • (alpha • id + A* A)⁻¹ (xStar - xDag)`. -/
noncomputable def unperturbedLinearized (A : X →L[ℝ] Y) (xStar xDag : X) (alpha : ℝ) : X :=
  xDag + alpha • tikhonovNormalInv A alpha (xStar - xDag)

/-- Difference between `unperturbedLinearized` and `xDag`. -/
theorem unperturbedLinearized_sub (A : X →L[ℝ] Y) (xStar xDag : X) (alpha : ℝ) :
    unperturbedLinearized A xStar xDag alpha - xDag =
      alpha • tikhonovNormalInv A alpha (xStar - xDag) := by
  unfold unperturbedLinearized
  abel

/-- Difference identity between noisy and noise-free linearized elements:
`linearizedMinimizer - unperturbedLinearized = (alpha • id + A* A)⁻¹ (A* (yDelta - y))`. -/
theorem linearizedMinimizer_sub_unperturbedLinearized (A : X →L[ℝ] Y) (xStar xDag : X)
    (y yDelta : Y) (alpha : ℝ) :
    linearizedMinimizer A xStar xDag y yDelta alpha -
      unperturbedLinearized A xStar xDag alpha =
      tikhonovNormalInv A alpha (A.adjoint (yDelta - y)) := by
  unfold linearizedMinimizer unperturbedLinearized
  rw [map_add, map_smul]
  abel

/-- First-order optimality equation satisfied by `linearizedMinimizer` for `alpha > 0`:
`A* (A xHat - (A xDag + yDelta - y)) + alpha • (xHat - xStar) = 0`. -/
theorem linearizedMinimizer_normal_eq (A : X →L[ℝ] Y) (xStar xDag : X) (y yDelta : Y)
    {alpha : ℝ} (halpha : 0 < alpha) :
    let xHat := linearizedMinimizer A xStar xDag y yDelta alpha
    A.adjoint (A xHat - (A xDag + yDelta - y)) + alpha • (xHat - xStar) = 0 := by
  dsimp only
  set xHat := linearizedMinimizer A xStar xDag y yDelta alpha
  have hdiff : xHat - xDag =
      tikhonovNormalInv A alpha (alpha • (xStar - xDag) + A.adjoint (yDelta - y)) := by
    unfold xHat linearizedMinimizer
    abel
  have hop :
      tikhonovNormalOp A alpha (xHat - xDag) =
        alpha • (xStar - xDag) + A.adjoint (yDelta - y) := by
    rw [hdiff, tikhonovNormalOp_tikhonovNormalInv A halpha]
  have hsub : A xHat - (A xDag + yDelta - y) = A (xHat - xDag) - (yDelta - y) := by
    rw [map_sub]
    abel
  have hxstar : xHat - xStar = (xHat - xDag) - (xStar - xDag) := by abel
  rw [hsub, hxstar, map_sub, smul_sub]
  have hrew :
      A.adjoint (A (xHat - xDag)) - A.adjoint (yDelta - y) +
        (alpha • (xHat - xDag) - alpha • (xStar - xDag)) =
      tikhonovNormalOp A alpha (xHat - xDag) -
        (alpha • (xStar - xDag) + A.adjoint (yDelta - y)) := by
    rw [tikhonovNormalOp_apply]
    abel
  rw [hrew, hop, sub_self]

/-- For `alpha > 0`, `linearizedMinimizer A xStar xDag y yDelta alpha` is the unique global
minimizer of the linearized Tikhonov functional
`x ↦ ‖A x - (A xDag + yDelta - y)‖ ^ 2 + alpha * ‖x - xStar‖ ^ 2` on `X`. -/
theorem linearizedMinimizer_eq_unique_minimizer (A : X →L[ℝ] Y) (xStar xDag : X) (y yDelta : Y)
    {alpha : ℝ} (halpha : 0 < alpha) :
    let xHat := linearizedMinimizer A xStar xDag y yDelta alpha
    let qDelta := A xDag + yDelta - y
    ∀ x : X,
      tikhonovFunctional A xStar qDelta alpha xHat +
        (‖A (x - xHat)‖ ^ 2 + alpha * ‖x - xHat‖ ^ 2) =
        tikhonovFunctional A xStar qDelta alpha x := by
  intro xHat qDelta x
  set h := x - xHat
  have hnorm1 : ‖A x - qDelta‖ ^ 2 =
      ‖A xHat - qDelta‖ ^ 2 + 2 * ⟪A xHat - qDelta, A h⟫_ℝ + ‖A h‖ ^ 2 := by
    have : A x - qDelta = (A xHat - qDelta) + A h := by
      simp only [h, map_sub]
      abel
    rw [this, norm_add_sq_real]
  have hnorm2 : ‖x - xStar‖ ^ 2 =
      ‖xHat - xStar‖ ^ 2 + 2 * ⟪xHat - xStar, h⟫_ℝ + ‖h‖ ^ 2 := by
    have : x - xStar = (xHat - xStar) + h := by
      simp only [h]
      abel
    rw [this, norm_add_sq_real]
  have horth : ⟪A xHat - qDelta, A h⟫_ℝ + alpha * ⟪xHat - xStar, h⟫_ℝ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← real_inner_smul_left, ← inner_add_left]
    have h0 := linearizedMinimizer_normal_eq A xStar xDag y yDelta halpha
    dsimp only at h0
    change ⟪A.adjoint (A xHat - qDelta) + alpha • (xHat - xStar), h⟫_ℝ = 0
    rw [h0, inner_zero_left]
  simp only [tikhonovFunctional_apply]
  have h2 : 2 * ⟪A xHat - qDelta, A h⟫_ℝ + alpha * (2 * ⟪xHat - xStar, h⟫_ℝ) = 0 := by
    linarith [horth]
  calc ‖A xHat - qDelta‖ ^ 2 + alpha * ‖xHat - xStar‖ ^ 2 +
        (‖A (x - xHat)‖ ^ 2 + alpha * ‖x - xHat‖ ^ 2)
      = (‖A xHat - qDelta‖ ^ 2 + 2 * ⟪A xHat - qDelta, A h⟫_ℝ + ‖A h‖ ^ 2) +
          alpha * (‖xHat - xStar‖ ^ 2 + 2 * ⟪xHat - xStar, h⟫_ℝ + ‖h‖ ^ 2) := by
        change ‖A xHat - qDelta‖ ^ 2 + alpha * ‖xHat - xStar‖ ^ 2 +
          (‖A h‖ ^ 2 + alpha * ‖h‖ ^ 2) = _
        linarith [h2]
    _ = ‖A x - qDelta‖ ^ 2 + alpha * ‖x - xStar‖ ^ 2 := by
        rw [← hnorm1, ← hnorm2]

end LinearizedMinimizer

section EulerEquation

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- First-order Euler optimality condition for an interior Tikhonov minimizer: if
`Metric.ball xDag rho ⊆ domF`, `xAlpha ∈ Metric.ball xDag rho` minimizes
`tikhonovFunctional F xStar yDelta alpha` over `domF`, and `F` has Fréchet derivative `A_x` at
`xAlpha`, then `A_x.adjoint (F xAlpha - yDelta) + alpha • (xAlpha - xStar) = 0`. -/
theorem euler_equation_of_isTikhonovMinimizer {F : X → Y} {domF : Set X} {xStar xDag xAlpha : X}
    {yDelta : Y} {rho alpha : ℝ} {A_x : X →L[ℝ] Y}
    (hball : Metric.ball xDag rho ⊆ domF) (hxAlpha : xAlpha ∈ Metric.ball xDag rho)
    (hmin : IsTikhonovMinimizer F domF xStar yDelta alpha xAlpha)
    (hfderiv : HasFDerivAt F A_x xAlpha) :
    A_x.adjoint (F xAlpha - yDelta) + alpha • (xAlpha - xStar) = 0 := by
  have hloc : IsLocalMin (tikhonovFunctional F xStar yDelta alpha) xAlpha := by
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
    refine ⟨Metric.ball xDag rho, Metric.isOpen_ball.mem_nhds hxAlpha, fun x hx ↦ ?_⟩
    exact ((isTikhonovMinimizer_iff F domF xStar yDelta alpha xAlpha).1 hmin).2 x (hball hx)
  have hd1 : HasFDerivAt (fun x : X ↦ ‖F x - yDelta‖ ^ 2)
      ((fderivInnerCLM ℝ (F xAlpha - yDelta, F xAlpha - yDelta)).comp (A_x.prod A_x)) xAlpha := by
    have hshift : HasFDerivAt (fun x : X ↦ F x - yDelta) A_x xAlpha := hfderiv.sub_const yDelta
    simpa [real_inner_self_eq_norm_sq] using hshift.inner ℝ hshift
  have hd2 : HasFDerivAt (fun x : X ↦ alpha * ‖x - xStar‖ ^ 2)
      (alpha • (fderivInnerCLM ℝ (xAlpha - xStar, xAlpha - xStar)).comp
        ((ContinuousLinearMap.id ℝ X).prod (ContinuousLinearMap.id ℝ X))) xAlpha := by
    have hshift : HasFDerivAt (fun x : X ↦ x - xStar) (ContinuousLinearMap.id ℝ X) xAlpha :=
      (hasFDerivAt_id xAlpha).sub_const xStar
    simpa [real_inner_self_eq_norm_sq] using (hshift.inner ℝ hshift).const_mul alpha
  have hdJ : HasFDerivAt (tikhonovFunctional F xStar yDelta alpha)
      (((fderivInnerCLM ℝ (F xAlpha - yDelta, F xAlpha - yDelta)).comp (A_x.prod A_x)) +
        (alpha • (fderivInnerCLM ℝ (xAlpha - xStar, xAlpha - xStar)).comp
          ((ContinuousLinearMap.id ℝ X).prod (ContinuousLinearMap.id ℝ X)))) xAlpha := by
    have heq : tikhonovFunctional F xStar yDelta alpha =
        fun x : X ↦ ‖F x - yDelta‖ ^ 2 + alpha * ‖x - xStar‖ ^ 2 := by
      ext x
      exact tikhonovFunctional_apply F xStar yDelta alpha x
    rw [heq]
    exact hd1.add hd2
  have hzero := hloc.hasFDerivAt_eq_zero hdJ
  set g : X := A_x.adjoint (F xAlpha - yDelta) + alpha • (xAlpha - xStar)
  have hinner : ⟪g, g⟫_ℝ = 0 := by
    have hg0 := congrArg (fun L : X →L[ℝ] ℝ ↦ L g) hzero
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.id_apply,
      zero_apply, smul_eq_mul] at hg0
    rw [real_inner_comm (F xAlpha - yDelta) (A_x g),
      real_inner_comm (xAlpha - xStar) g] at hg0
    ring_nf at hg0
    have hsum : ⟪F xAlpha - yDelta, A_x g⟫_ℝ + alpha * ⟪xAlpha - xStar, g⟫_ℝ = 0 := by
      linarith [hg0]
    rw [← ContinuousLinearMap.adjoint_inner_left, ← real_inner_smul_left, ← inner_add_left] at hsum
    exact hsum
  exact inner_self_eq_zero.1 hinner

/-- Exact algebraic decomposition of `xAlpha - linearizedMinimizer`:
`xAlpha - xHat = -(alpha • id + A* A)⁻¹ (A* (F xAlpha - y - A (xAlpha - xDag))) +
  (alpha • id + A* A)⁻¹ ((A_x* - A*) (yDelta - F xAlpha))`. -/
theorem sub_linearizedMinimizer_eq {F : X → Y} {xStar xDag xAlpha : X} {y yDelta : Y}
    {alpha : ℝ} {A A_x : X →L[ℝ] Y}
    (halpha : 0 < alpha)
    (heuler : A_x.adjoint (F xAlpha - yDelta) + alpha • (xAlpha - xStar) = 0) :
    xAlpha - linearizedMinimizer A xStar xDag y yDelta alpha =
      -(tikhonovNormalInv A alpha (A.adjoint (F xAlpha - y - A (xAlpha - xDag)))) +
        tikhonovNormalInv A alpha ((A_x.adjoint - A.adjoint) (yDelta - F xAlpha)) := by
  have hop_diff :
      tikhonovNormalOp A alpha (xAlpha - xDag) =
        alpha • (xStar - xDag) + (A_x.adjoint - A.adjoint) (yDelta - F xAlpha) -
          A.adjoint (F xAlpha - yDelta - A (xAlpha - xDag)) := by
    have heuler' : alpha • (xAlpha - xDag) =
        alpha • (xStar - xDag) + A_x.adjoint (yDelta - F xAlpha) := by
      have h1 : A_x.adjoint (yDelta - F xAlpha) = -A_x.adjoint (F xAlpha - yDelta) := by
        rw [← map_neg, neg_sub]
      have h2 : alpha • (xAlpha - xDag) - alpha • (xStar - xDag) = alpha • (xAlpha - xStar) := by
        rw [← smul_sub]
        congr 1
        abel
      have h3 : alpha • (xAlpha - xStar) = A_x.adjoint (yDelta - F xAlpha) := by
        rw [h1]
        exact eq_neg_of_add_eq_zero_right heuler
      calc alpha • (xAlpha - xDag)
          = alpha • (xStar - xDag) + (alpha • (xAlpha - xDag) - alpha • (xStar - xDag)) := by abel
        _ = alpha • (xStar - xDag) + A_x.adjoint (yDelta - F xAlpha) := by rw [h2, h3]
    rw [tikhonovNormalOp_apply, heuler']
    simp only [sub_apply, map_sub]
    abel
  have hsplit :
      F xAlpha - yDelta - A (xAlpha - xDag) =
        (F xAlpha - y - A (xAlpha - xDag)) - (yDelta - y) := by
    abel
  have hfull :
      tikhonovNormalOp A alpha (xAlpha - xDag) =
        (alpha • (xStar - xDag) + A.adjoint (yDelta - y)) +
          (A_x.adjoint - A.adjoint) (yDelta - F xAlpha) -
            A.adjoint (F xAlpha - y - A (xAlpha - xDag)) := by
    rw [hop_diff, hsplit,
      map_sub A.adjoint (F xAlpha - y - A (xAlpha - xDag)) (yDelta - y)]
    abel
  have hinv := congrArg (tikhonovNormalInv A alpha) hfull
  rw [tikhonovNormalInv_tikhonovNormalOp A halpha, map_sub, map_add] at hinv
  unfold linearizedMinimizer
  have hleft :
      xAlpha -
          (xDag + tikhonovNormalInv A alpha (alpha • (xStar - xDag) + A.adjoint (yDelta - y))) =
        (xAlpha - xDag) -
          tikhonovNormalInv A alpha (alpha • (xStar - xDag) + A.adjoint (yDelta - y)) := by
    abel
  conv_lhs => rw [hleft, hinv]
  abel

end EulerEquation

end Papers.arxiv_2405_08269
