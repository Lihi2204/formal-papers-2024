module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongdan Li, Yawen Sun, Huanshui Zhang, "A
   General Method for Optimal Decentralized Control with Current State/Output Feedback
   Strategy", arXiv:2409.04144 (arXiv:2409.04144v1), https://arxiv.org/abs/2409.04144v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2409_04144.ForwardRiccatiAndKronecker

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Least-Squares Subproblem, Algorithm 1, and Numerical Example

This module formalizes the least-squares residual formulation, auxiliary finite-horizon optimal
control subproblem, Algorithm 1 convergence analysis, and the 4D numerical example from Sections 3.2
and 4 of Hongdan Li, Yawen Sun, and Huanshui Zhang, *A General Method for Optimal Decentralized
Control with Current State/Output Feedback Strategy* (`arXiv:2409.04144v1`, CC BY 4.0).

## Main declarations

* `lsResidual`, `lsGrad`, `lsHess`, `hasFDerivAt_lsResidual`, `hasFDerivAt_lsGrad`: quadratic
  least-squares residual `‖A x - b‖²`, exact Taylor expansion, global optimality characterization,
  and Fréchet derivatives.
* `optControlState`, `optControlCost`, `alg1Matrix`, `alg1Inner`, `alg1OuterSeq`, `alg1TimeSeq`,
  `alg1GainMatrix`, `lsResidual_alg1Step_eq`, `alg1OuterSeq_sub_sol_eq`, `tendsto_alg1Inner`,
  `tendsto_alg1OuterSeq`: auxiliary finite-horizon optimal-control subproblem and Algorithm 1
  iteration with positive definiteness of `R̄ + f⁽²⁾`, strict descent, exact error propagation,
  inner geometric convergence to the Newton step, and superlinear outer convergence.
* `exampleA`, `exampleB`, `exampleQ`, `exampleR`, `exampleP₀`, `examplex₀`, `exampleBarA₀`,
  `exampleP₀_posDef`, `exampleX₀_posSemidef`, `exists_ne_zero_exampleBarA₀_mulVec_eq_zero`,
  `exampleAlg1Matrix₀_posDef`, `exampleForwardRiccati_posDef`: verified 4D numerical example
  demonstrating singularity of `\bar{A}(0)` and positive definiteness / invertibility under
  regularization `R̄`.

## Source correspondence

Corresponds to `arXivdecentralized08.tex`, Section 3.2
(`(a1)`–`(a2)`, Algorithm 1) and Section 4 (4D numerical example).

## Formalization Notes

None.
-/

public section

open Filter Matrix
open scoped Topology

namespace Papers.arxiv_2409_04144

/-! ### 1. Least-squares residual, optimal-control subproblem, and Algorithm 1 -/

section Algorithm1

section LeastSquares

variable {ι : Type*} [Fintype ι]

/-- Quadratic least-squares residual `f(x) = (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)`. -/
@[expose] def lsResidual (A : Matrix ι ι ℝ) (b x : ι → ℝ) : ℝ :=
  (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)

/-- Definitional formula for `lsResidual`. -/
theorem lsResidual_def (A : Matrix ι ι ℝ) (b x : ι → ℝ) :
    lsResidual A b x = (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b) := rfl

/-- Gradient `f⁽¹⁾(x) = 2 • Aᵀ *ᵥ (A *ᵥ x - b)` of `lsResidual A b`. -/
@[expose] def lsGrad (A : Matrix ι ι ℝ) (b x : ι → ℝ) : ι → ℝ :=
  (2 : ℝ) • (Aᵀ *ᵥ (A *ᵥ x - b))

/-- Definitional formula for `lsGrad`. -/
theorem lsGrad_def (A : Matrix ι ι ℝ) (b x : ι → ℝ) :
    lsGrad A b x = (2 : ℝ) • (Aᵀ *ᵥ (A *ᵥ x - b)) := rfl

/-- Constant Hessian `f⁽²⁾(x) = 2 • (Aᵀ * A)` of `lsResidual A b`. -/
@[expose] def lsHess (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2 : ℝ) • (Aᵀ * A)

/-- Definitional formula for `lsHess`. -/
theorem lsHess_def (A : Matrix ι ι ℝ) :
    lsHess A = (2 : ℝ) • (Aᵀ * A) := rfl

/-- Nonnegativity of `lsResidual`. -/
theorem lsResidual_nonneg (A : Matrix ι ι ℝ) (b x : ι → ℝ) : 0 ≤ lsResidual A b x :=
  dotProduct_self_star_nonneg (A *ᵥ x - b)

/-- Vanishing characterization `lsResidual A b x = 0 ↔ A *ᵥ x = b`. -/
theorem lsResidual_eq_zero_iff (A : Matrix ι ι ℝ) (b x : ι → ℝ) :
    lsResidual A b x = 0 ↔ A *ᵥ x = b := by
  rw [lsResidual, ← sub_eq_zero (a := A *ᵥ x) (b := b)]
  simpa using dotProduct_star_self_eq_zero (v := A *ᵥ x - b)

/-- Symmetry of `lsHess A`. -/
theorem lsHess_isSymm (A : Matrix ι ι ℝ) : (lsHess A).IsSymm := by
  rw [lsHess, IsSymm, transpose_smul, transpose_mul, transpose_transpose]

/-- Positive semidefiniteness of `lsHess A`. -/
theorem lsHess_posSemidef (A : Matrix ι ι ℝ) : (lsHess A).PosSemidef := by
  rw [lsHess, ← conjTranspose_eq_transpose_of_trivial A]
  exact (Matrix.posSemidef_conjTranspose_mul_self A).smul (by norm_num)

/-- Positive definiteness of `lsHess A` when `A.mulVec` is injective. -/
theorem lsHess_posDef_of_injective {A : Matrix ι ι ℝ} (hA : Function.Injective A.mulVec) :
    (lsHess A).PosDef := by
  rw [lsHess, ← conjTranspose_eq_transpose_of_trivial A]
  exact (Matrix.PosDef.conjTranspose_mul_self A hA).smul (by norm_num)

/-- Exact second-order Taylor expansion of `lsResidual A b`. -/
theorem lsResidual_add (A : Matrix ι ι ℝ) (b x h : ι → ℝ) :
    lsResidual A b (x + h) =
      lsResidual A b x + lsGrad A b x ⬝ᵥ h + (1 / 2 : ℝ) * (h ⬝ᵥ lsHess A *ᵥ h) := by
  have h1 : A *ᵥ (x + h) - b = (A *ᵥ x - b) + A *ᵥ h := by rw [mulVec_add]; abel
  have h2 : (A *ᵥ x - b) ⬝ᵥ (A *ᵥ h) = (Aᵀ *ᵥ (A *ᵥ x - b)) ⬝ᵥ h := by
    rw [dotProduct_mulVec, ← mulVec_transpose]
  have h3 : (A *ᵥ h) ⬝ᵥ (A *ᵥ h) = h ⬝ᵥ (Aᵀ * A) *ᵥ h := by
    calc (A *ᵥ h) ⬝ᵥ (A *ᵥ h) = ((A *ᵥ h) ᵥ* A) ⬝ᵥ h := dotProduct_mulVec _ _ _
      _ = (Aᵀ *ᵥ (A *ᵥ h)) ⬝ᵥ h := by rw [← mulVec_transpose]
      _ = h ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ h)) := dotProduct_comm _ _
      _ = h ⬝ᵥ (Aᵀ * A) *ᵥ h := by rw [mulVec_mulVec]
  rw [lsResidual, h1, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_comm (A *ᵥ h),
    h2, h3, lsResidual, lsGrad, lsHess, smul_dotProduct, smul_mulVec, dotProduct_smul]
  ring

/-- Global optimality characterization
`lsGrad A b x = 0 ↔ ∀ y, lsResidual A b x ≤ lsResidual A b y`. -/
theorem lsGrad_eq_zero_iff_isMin (A : Matrix ι ι ℝ) (b x : ι → ℝ) :
    lsGrad A b x = 0 ↔ ∀ y : ι → ℝ, lsResidual A b x ≤ lsResidual A b y := by
  constructor
  · intro hx y
    have hexp := lsResidual_add A b x (y - x)
    rw [add_sub_cancel x y, hx, zero_dotProduct, add_zero] at hexp
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ((y - x) ⬝ᵥ lsHess A *ᵥ (y - x)) :=
      mul_nonneg (by norm_num) ((lsHess_posSemidef A).dotProduct_mulVec_nonneg (y - x))
    linarith
  · intro hmin; by_contra hne
    let d := lsGrad A b x
    have hdpos : 0 < d ⬝ᵥ d := lt_of_le_of_ne (dotProduct_self_star_nonneg d)
      (Ne.symm fun h0 ↦ hne (dotProduct_star_self_eq_zero.mp (by simpa using h0)))
    have hquad_nonneg : 0 ≤ d ⬝ᵥ lsHess A *ᵥ d := (lsHess_posSemidef A).dotProduct_mulVec_nonneg d
    set t := (d ⬝ᵥ d) / (d ⬝ᵥ lsHess A *ᵥ d + 1)
    have htpos : 0 < t := div_pos hdpos (by linarith)
    have hstep := hmin (x - t • d)
    have hexp := lsResidual_add A b x (-(t • d))
    rw [← sub_eq_add_neg x (t • d)] at hexp
    have hlin : d ⬝ᵥ -(t • d) = -t * (d ⬝ᵥ d) := by
      rw [dotProduct_neg, dotProduct_smul, smul_eq_mul]; ring
    have hquad : -(t • d) ⬝ᵥ lsHess A *ᵥ -(t • d) = t ^ 2 * (d ⬝ᵥ lsHess A *ᵥ d) := by
      rw [mulVec_neg, mulVec_smul, dotProduct_neg, neg_dotProduct, neg_neg, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    rw [show lsGrad A b x = d from rfl, hlin, hquad] at hexp
    have hmul : t * (d ⬝ᵥ lsHess A *ᵥ d) < d ⬝ᵥ d := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    nlinarith

/-- Continuous linear functional `h ↦ v ⬝ᵥ h` on `ι → ℝ`. -/
@[expose] noncomputable def dotProductCLM (v : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h ↦ v ⬝ᵥ h, map_add' := dotProduct_add v
      map_smul' := fun r h ↦ by simp [dotProduct_smul] }

@[simp]
theorem dotProductCLM_apply (v h : ι → ℝ) : dotProductCLM v h = v ⬝ᵥ h := rfl

/-- Exact Fréchet differentiability of `lsResidual A b` with derivative
`dotProductCLM (lsGrad A b x)`. -/
theorem hasFDerivAt_lsResidual (A : Matrix ι ι ℝ) (b x : ι → ℝ) :
    HasFDerivAt (lsResidual A b) (dotProductCLM (lsGrad A b x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set C : ℝ := (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, |lsHess A i j|
  have hC : ∀ h : ι → ℝ, ‖(1 / 2 : ℝ) * (h ⬝ᵥ lsHess A *ᵥ h)‖ ≤ C * ‖h‖ ^ 2 := fun h ↦ by
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (h ⬝ᵥ lsHess A *ᵥ h) :=
      mul_nonneg (by norm_num) ((lsHess_posSemidef A).dotProduct_mulVec_nonneg h)
    rw [Real.norm_of_nonneg hnonneg, dotProduct, Finset.mul_sum]
    have hbound : ∑ i : ι, (1 / 2 : ℝ) * (h i * (lsHess A *ᵥ h) i) ≤
        ∑ i : ι, (1 / 2 : ℝ) * (‖h‖ * ∑ j : ι, |lsHess A i j| * ‖h‖) := by
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc h i * (lsHess A *ᵥ h) i ≤ |h i * (lsHess A *ᵥ h) i| := le_abs_self _
        _ = |h i| * |(lsHess A *ᵥ h) i| := abs_mul _ _
        _ ≤ ‖h‖ * ∑ j : ι, |lsHess A i j * h j| := by
            refine mul_le_mul (norm_le_pi_norm h i) ?_ (abs_nonneg _) (norm_nonneg h)
            simpa [mulVec, dotProduct] using
              Finset.abs_sum_le_sum_abs (fun j ↦ lsHess A i j * h j) Finset.univ
        _ = ‖h‖ * ∑ j : ι, |lsHess A i j| * |h j| := by simp_rw [abs_mul]
        _ ≤ ‖h‖ * ∑ j : ι, |lsHess A i j| * ‖h‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (norm_le_pi_norm h j) (abs_nonneg _)) (norm_nonneg h)
    refine hbound.trans_eq ?_
    have hfact : ∀ x : ι, (1 / 2 : ℝ) * (‖h‖ * ∑ j : ι, |lsHess A x j| * ‖h‖) =
        (1 / 2 : ℝ) * ‖h‖ ^ 2 * ∑ j : ι, |lsHess A x j| := fun x ↦ by
      rw [← Finset.sum_mul]; ring
    simp_rw [hfact, ← Finset.mul_sum]; dsimp [C]; ring
  have heq : (fun h : ι → ℝ ↦ lsResidual A b (x + h) - lsResidual A b x -
      dotProductCLM (lsGrad A b x) h) = fun h ↦ (1 / 2 : ℝ) * (h ⬝ᵥ lsHess A *ᵥ h) := by
    ext h; rw [dotProductCLM_apply, lsResidual_add]; ring
  rw [heq]
  exact (Asymptotics.isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun h ↦ by
    simpa [Real.norm_of_nonneg (sq_nonneg ‖h‖)] using hC h⟩).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)

/-- Continuous linear map `(lsHess A).mulVecLin` on `ι → ℝ`. -/
@[expose] noncomputable def lsHessCLM (A : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap (lsHess A).mulVecLin

@[simp]
theorem lsHessCLM_apply (A : Matrix ι ι ℝ) (h : ι → ℝ) : lsHessCLM A h = lsHess A *ᵥ h := rfl

/-- Exact Fréchet derivative of `lsGrad A b` is `lsHess A`. -/
theorem hasFDerivAt_lsGrad (A : Matrix ι ι ℝ) (b x : ι → ℝ) :
    HasFDerivAt (lsGrad A b) (lsHessCLM A) x := by
  have heq : (fun h : ι → ℝ ↦ lsGrad A b (x + h) - lsGrad A b x - lsHessCLM A h) = 0 := by
    ext h i
    simp only [lsGrad, lsHessCLM, lsHess, LinearMap.coe_toContinuousLinearMap', mulVecLin_apply,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mulVec_add,
      mulVec_sub, smul_mulVec, ← mulVec_mulVec]
    ring
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, heq]
  exact Asymptotics.isLittleO_zero _ _

end LeastSquares

section OptControlSubproblem

/-- State recurrence `x^{i+1} = x^i + v^i` for the auxiliary finite-horizon optimal control
subproblem. -/
@[expose] def optControlState {ι : Type*} (x₀ : ι → ℝ) (v : ℕ → ι → ℝ) : ℕ → ι → ℝ
  | 0 => x₀
  | i + 1 => optControlState x₀ v i + v i

/-- Initial value of `optControlState`. -/
@[simp, grind =]
theorem optControlState_zero {ι : Type*} (x₀ : ι → ℝ) (v : ℕ → ι → ℝ) :
    optControlState x₀ v 0 = x₀ := rfl

/-- Step recurrence of `optControlState`. -/
@[simp, grind =]
theorem optControlState_succ {ι : Type*} (x₀ : ι → ℝ) (v : ℕ → ι → ℝ) (i : ℕ) :
    optControlState x₀ v (i + 1) = optControlState x₀ v i + v i := rfl

/-- Closed-form sum for `optControlState`. -/
theorem optControlState_eq_sum {ι : Type*} (x₀ : ι → ℝ) (v : ℕ → ι → ℝ) (i : ℕ) :
    optControlState x₀ v i = x₀ + ∑ r ∈ Finset.range i, v r := by
  induction i with
  | zero => simp
  | succ i ih => rw [optControlState_succ, ih, Finset.sum_range_succ, add_assoc]

/-- Objective functional of the auxiliary finite-horizon optimal control subproblem. -/
@[expose] noncomputable def optControlCost {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (Rbar : Matrix ι ι ℝ) (I : ℕ) (x₀ : ι → ℝ) (v : ℕ → ι → ℝ) : ℝ :=
  (∑ i ∈ Finset.range (I + 1),
      (lsResidual A b (optControlState x₀ v i) + (1 / 2 : ℝ) * (v i ⬝ᵥ Rbar *ᵥ v i))) +
    lsResidual A b (optControlState x₀ v (I + 1))

/-- Definitional formula for `optControlCost`. -/
theorem optControlCost_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    (Rbar : Matrix ι ι ℝ) (I : ℕ) (x₀ : ι → ℝ) (v : ℕ → ι → ℝ) :
    optControlCost A b Rbar I x₀ v =
      (∑ i ∈ Finset.range (I + 1),
          (lsResidual A b (optControlState x₀ v i) + (1 / 2 : ℝ) * (v i ⬝ᵥ Rbar *ᵥ v i))) +
        lsResidual A b (optControlState x₀ v (I + 1)) := rfl

/-- Nonnegativity of `optControlCost` when `Rbar` is positive semidefinite. -/
theorem optControlCost_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (b : ι → ℝ)
    {Rbar : Matrix ι ι ℝ} (hR : Rbar.PosSemidef) (I : ℕ) (x₀ : ι → ℝ) (v : ℕ → ι → ℝ) :
    0 ≤ optControlCost A b Rbar I x₀ v :=
  add_nonneg (Finset.sum_nonneg fun i _ ↦ add_nonneg (lsResidual_nonneg A b _)
    (mul_nonneg (by norm_num) (hR.dotProduct_mulVec_nonneg (v i)))) (lsResidual_nonneg A b _)

/-- Regularized Hessian matrix `R̄ + f⁽²⁾` used in the least-squares solver. -/
@[expose]
def alg1Matrix {ι : Type*} [Fintype ι] (A Rbar : Matrix ι ι ℝ) : Matrix ι ι ℝ := Rbar + lsHess A

/-- Definitional formula for `alg1Matrix`. -/
theorem alg1Matrix_def {ι : Type*} [Fintype ι] (A Rbar : Matrix ι ι ℝ) :
    alg1Matrix A Rbar = Rbar + lsHess A := rfl

/-- `alg1Matrix A Rbar` is positive definite whenever `Rbar` is positive definite. -/
theorem alg1Matrix_posDef {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) {Rbar : Matrix ι ι ℝ}
    (hR : Rbar.PosDef) : (alg1Matrix A Rbar).PosDef :=
  hR.add_posSemidef (lsHess_posSemidef A)

end OptControlSubproblem

section Alg1Iterates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `alg1Matrix A Rbar` is invertible whenever `Rbar` is positive definite. -/
theorem alg1Matrix_isUnit (A : Matrix ι ι ℝ) {Rbar : Matrix ι ι ℝ} (hR : Rbar.PosDef) :
    IsUnit (alg1Matrix A Rbar) := (alg1Matrix_posDef A hR).isUnit

/-- Inner-loop descent vector `g_j(x)` of the regularized least-squares solver. -/
@[expose] noncomputable def alg1Inner (A : Matrix ι ι ℝ) (b : ι → ℝ) (Rbar : Matrix ι ι ℝ) :
    ℕ → (ι → ℝ) → (ι → ℝ)
  | 0, x => (alg1Matrix A Rbar)⁻¹ *ᵥ lsGrad A b x
  | j + 1, x => (alg1Matrix A Rbar)⁻¹ *ᵥ (lsGrad A b x + Rbar *ᵥ alg1Inner A b Rbar j x)

/-- Base step of `alg1Inner`. -/
@[simp, grind =]
theorem alg1Inner_zero (A : Matrix ι ι ℝ) (b : ι → ℝ) (Rbar : Matrix ι ι ℝ) (x : ι → ℝ) :
    alg1Inner A b Rbar 0 x = (alg1Matrix A Rbar)⁻¹ *ᵥ lsGrad A b x := rfl

/-- Recursive step of `alg1Inner`. -/
@[simp, grind =]
theorem alg1Inner_succ (A : Matrix ι ι ℝ) (b : ι → ℝ) (Rbar : Matrix ι ι ℝ) (j : ℕ) (x : ι → ℝ) :
    alg1Inner A b Rbar (j + 1) x =
      (alg1Matrix A Rbar)⁻¹ *ᵥ (lsGrad A b x + Rbar *ᵥ alg1Inner A b Rbar j x) := rfl

/-- Outer-loop iterate `x̄^i` of the regularized least-squares solver:
`x̄^{i+1} = x̄^i - g_i(x̄^i)`. -/
@[expose] noncomputable def alg1OuterSeq (A : Matrix ι ι ℝ) (b : ι → ℝ) (Rbar : Matrix ι ι ℝ)
    (x₀ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => x₀
  | i + 1 => alg1OuterSeq A b Rbar x₀ i - alg1Inner A b Rbar i (alg1OuterSeq A b Rbar x₀ i)

/-- Initial iterate of `alg1OuterSeq`. -/
@[simp, grind =]
theorem alg1OuterSeq_zero (A : Matrix ι ι ℝ) (b : ι → ℝ) (Rbar : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    alg1OuterSeq A b Rbar x₀ 0 = x₀ := rfl

/-- Outer-loop step of `alg1OuterSeq`. -/
@[simp, grind =]
theorem alg1OuterSeq_succ (A : Matrix ι ι ℝ) (b : ι → ℝ) (Rbar : Matrix ι ι ℝ) (x₀ : ι → ℝ)
    (i : ℕ) :
    alg1OuterSeq A b Rbar x₀ (i + 1) =
      alg1OuterSeq A b Rbar x₀ i - alg1Inner A b Rbar i (alg1OuterSeq A b Rbar x₀ i) := rfl

/-- Time-step sequence `\bar{x}(k)` across discrete times `k = 0, 1, ..., N`. -/
@[expose]
noncomputable def alg1TimeSeq (As : ℕ → Matrix ι ι ℝ) (bs : ℕ → ι → ℝ) (Rbar : Matrix ι ι ℝ)
    (I : ℕ) (x₀₀ : ι → ℝ) : ℕ → (ι → ℝ)
  | 0 => alg1OuterSeq (As 0) (bs 0) Rbar x₀₀ I
  | k + 1 => alg1OuterSeq (As (k + 1)) (bs (k + 1)) Rbar (alg1TimeSeq As bs Rbar I x₀₀ k) I

/-- Initial iterate of `alg1TimeSeq`. -/
@[simp, grind =]
theorem alg1TimeSeq_zero (As : ℕ → Matrix ι ι ℝ) (bs : ℕ → ι → ℝ) (Rbar : Matrix ι ι ℝ)
    (I : ℕ) (x₀₀ : ι → ℝ) :
    alg1TimeSeq As bs Rbar I x₀₀ 0 = alg1OuterSeq (As 0) (bs 0) Rbar x₀₀ I := rfl

/-- Step recurrence of `alg1TimeSeq`. -/
@[simp, grind =]
theorem alg1TimeSeq_succ (As : ℕ → Matrix ι ι ℝ) (bs : ℕ → ι → ℝ) (Rbar : Matrix ι ι ℝ)
    (I : ℕ) (x₀₀ : ι → ℝ) (k : ℕ) :
    alg1TimeSeq As bs Rbar I x₀₀ (k + 1) =
      alg1OuterSeq (As (k + 1)) (bs (k + 1)) Rbar (alg1TimeSeq As bs Rbar I x₀₀ k) I := rfl

/-- For horizon `I = 0`, `v 0 = -alg1Inner A b Rbar 0 x₀` is the unique minimizer of
`optControlCost A b Rbar 0 x₀` (up to future controls `v i`, `i ≥ 1`). -/
theorem isMin_optControlCost_zero (A : Matrix ι ι ℝ) (b : ι → ℝ) {Rbar : Matrix ι ι ℝ}
    (hR : Rbar.PosDef) (x₀ : ι → ℝ) (v : ℕ → ι → ℝ) :
    let v0Star := -alg1Inner A b Rbar 0 x₀
    optControlCost A b Rbar 0 x₀ v - optControlCost A b Rbar 0 x₀ (fun _ ↦ v0Star) =
      (1 / 2 : ℝ) * ((v 0 - v0Star) ⬝ᵥ alg1Matrix A Rbar *ᵥ (v 0 - v0Star)) ∧
      optControlCost A b Rbar 0 x₀ (fun _ ↦ v0Star) ≤ optControlCost A b Rbar 0 x₀ v := by
  set M := alg1Matrix A Rbar
  have hM : M.PosDef := alg1Matrix_posDef A hR
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  set v0Star := -alg1Inner A b Rbar 0 x₀
  have hMv0 : M *ᵥ v0Star = -lsGrad A b x₀ := by
    simp only [v0Star, alg1Inner_zero, M, mulVec_neg, mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv _ hMdet, one_mulVec]
  have hcost : ∀ w : ι → ℝ, optControlCost A b Rbar 0 x₀ (fun _ ↦ w) =
      (2 : ℝ) * lsResidual A b x₀ + lsGrad A b x₀ ⬝ᵥ w + (1 / 2 : ℝ) * (w ⬝ᵥ M *ᵥ w) := fun w ↦ by
    simp only [optControlCost, Finset.sum_range_one, optControlState_zero, optControlState_succ,
      zero_add, lsResidual_add]
    rw [show M = Rbar + lsHess A from rfl, add_mulVec, dotProduct_add]; ring
  have hdiff : optControlCost A b Rbar 0 x₀ v - optControlCost A b Rbar 0 x₀ (fun _ ↦ v0Star) =
      (1 / 2 : ℝ) * ((v 0 - v0Star) ⬝ᵥ M *ᵥ (v 0 - v0Star)) := by
    rw [show optControlCost A b Rbar 0 x₀ v = optControlCost A b Rbar 0 x₀ (fun _ ↦ v 0) by
      simp [optControlCost, optControlState], hcost (v 0), hcost v0Star]
    have hsymm : v0Star ⬝ᵥ M *ᵥ v 0 = v 0 ⬝ᵥ M *ᵥ v0Star := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hM.isHermitian.isSymm.eq, dotProduct_comm]
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hsymm, hMv0]
    simp only [dotProduct_neg, dotProduct_comm v0Star (lsGrad A b x₀),
      dotProduct_comm (v 0) (lsGrad A b x₀)]; ring
  exact ⟨hdiff, by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ((v 0 - v0Star) ⬝ᵥ M *ᵥ (v 0 - v0Star)) :=
      mul_nonneg (by norm_num) (hM.posSemidef.dotProduct_mulVec_nonneg (v 0 - v0Star))
    linarith⟩

/-- Closed-form preconditioner matrix `∑ r ∈ range (j + 1), (M⁻¹ * R̄) ^ r * M⁻¹` for `alg1Inner`.
-/
@[expose] noncomputable def alg1GainMatrix (A Rbar : Matrix ι ι ℝ) (j : ℕ) : Matrix ι ι ℝ :=
  ∑ r ∈ Finset.range (j + 1), ((alg1Matrix A Rbar)⁻¹ * Rbar) ^ r * (alg1Matrix A Rbar)⁻¹

/-- Definitional formula for `alg1GainMatrix`. -/
theorem alg1GainMatrix_def (A Rbar : Matrix ι ι ℝ) (j : ℕ) :
    alg1GainMatrix A Rbar j =
      ∑ r ∈ Finset.range (j + 1), ((alg1Matrix A Rbar)⁻¹ * Rbar) ^ r * (alg1Matrix A Rbar)⁻¹ :=
  rfl

/-- Closed-form representation `alg1Inner A b Rbar j x = alg1GainMatrix A Rbar j *ᵥ lsGrad A b x`.
-/
theorem alg1Inner_eq_mulVec (A : Matrix ι ι ℝ) (b : ι → ℝ) (Rbar : Matrix ι ι ℝ) (j : ℕ)
    (x : ι → ℝ) :
    alg1Inner A b Rbar j x = alg1GainMatrix A Rbar j *ᵥ lsGrad A b x := by
  set M := alg1Matrix A Rbar; set T := M⁻¹ * Rbar
  induction j with
  | zero => simp [alg1Inner, alg1GainMatrix]
  | succ j ih =>
    rw [alg1Inner_succ, ih]
    conv_rhs => rw [alg1GainMatrix, Finset.sum_range_succ']
    have hterm : ∑ r ∈ Finset.range (j + 1), T ^ (r + 1) * M⁻¹ = T * alg1GainMatrix A Rbar j := by
      rw [alg1GainMatrix, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_succ', Matrix.mul_assoc]
    rw [show ∑ r ∈ Finset.range (j + 1), T ^ (r + 1) * M⁻¹ + T ^ 0 * M⁻¹ =
      T * alg1GainMatrix A Rbar j + M⁻¹ from by rw [hterm, pow_zero, Matrix.one_mul],
      Matrix.add_mulVec, mulVec_add, add_comm]
    dsimp [T, M]; rw [mulVec_mulVec, mulVec_mulVec]

private theorem pow_mul_alg1Matrix_inv_posSemidef (A : Matrix ι ι ℝ) {Rbar : Matrix ι ι ℝ}
    (hR : Rbar.PosDef) (r : ℕ) :
    (((alg1Matrix A Rbar)⁻¹ * Rbar) ^ r * (alg1Matrix A Rbar)⁻¹).PosSemidef := by
  set M := alg1Matrix A Rbar; set T := M⁻¹ * Rbar
  have hM : M.PosDef := alg1Matrix_posDef A hR
  have hMinv : M⁻¹.PosDef := hM.inv
  have hTconj : Tᵀ = Rbar * M⁻¹ := by
    rw [Matrix.transpose_mul, hR.isHermitian.isSymm.eq, hMinv.isHermitian.isSymm.eq]
  have hcomm : ∀ m : ℕ, (T ^ m * M⁻¹) * Tᵀ = T * (T ^ m * M⁻¹) := fun m ↦ by
    induction m with
    | zero => simp only [pow_zero, Matrix.one_mul, hTconj, T, Matrix.mul_assoc]
    | succ m ihm =>
      calc (T ^ (m + 1) * M⁻¹) * Tᵀ = (T * T ^ m * M⁻¹) * Tᵀ := by rw [pow_succ']
        _ = T * ((T ^ m * M⁻¹) * Tᵀ) := by simp only [Matrix.mul_assoc]
        _ = T * (T * (T ^ m * M⁻¹)) := by rw [ihm]
        _ = T * ((T * T ^ m) * M⁻¹) := by
            rw [← Matrix.mul_assoc T T (T ^ m * M⁻¹), Matrix.mul_assoc T T (T ^ m * M⁻¹),
              Matrix.mul_assoc T (T ^ m) M⁻¹]
        _ = T * (T ^ (m + 1) * M⁻¹) := by rw [← pow_succ']
  suffices ∀ k : ℕ, k ≤ r → (T ^ k * M⁻¹).PosSemidef from this r le_rfl
  intro k _; induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simpa using hMinv.posSemidef
    | 1 =>
      rw [show T ^ 1 * M⁻¹ = (M⁻¹)ᴴ * Rbar * M⁻¹ by
        simp [T, conjTranspose_eq_transpose_of_trivial, hMinv.isHermitian.isSymm.eq,
          Matrix.mul_assoc]]
      exact hR.posSemidef.conjTranspose_mul_mul_same M⁻¹
    | k + 2 =>
      rw [show T ^ (k + 2) * M⁻¹ = T * (T ^ k * M⁻¹) * Tᴴ by
        rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, hcomm k, ← Matrix.mul_assoc,
          pow_succ' T (k + 1), pow_succ' T k]; simp only [Matrix.mul_assoc]]
      exact (ih k (by omega) (by omega)).mul_mul_conjTranspose_same T

/-- Every preconditioner matrix `alg1GainMatrix A Rbar j` is symmetric positive definite when
`Rbar.PosDef`. -/
theorem alg1GainMatrix_posDef (A : Matrix ι ι ℝ) {Rbar : Matrix ι ι ℝ} (hR : Rbar.PosDef) (j : ℕ) :
    (alg1GainMatrix A Rbar j).PosDef := by
  set M := alg1Matrix A Rbar
  rw [alg1GainMatrix, Finset.sum_range_succ', pow_zero, Matrix.one_mul]
  exact (alg1Matrix_posDef A hR).inv.posSemidef_add
    (Matrix.posSemidef_sum _ fun r _ ↦ pow_mul_alg1Matrix_inv_posSemidef A hR (r + 1))

/-- `alg1Inner A b Rbar j x = 0` if and only if `lsGrad A b x = 0` when `Rbar.PosDef`. -/
theorem alg1Inner_eq_zero_iff (A : Matrix ι ι ℝ) (b : ι → ℝ) {Rbar : Matrix ι ι ℝ}
    (hR : Rbar.PosDef) (j : ℕ) (x : ι → ℝ) :
    alg1Inner A b Rbar j x = 0 ↔ lsGrad A b x = 0 := by
  rw [alg1Inner_eq_mulVec]
  exact (alg1GainMatrix_posDef A hR j).mulVec_injective.eq_iff' (mulVec_zero _)

private theorem alg1Matrix_mul_pow_mul_inv (A : Matrix ι ι ℝ) {Rbar : Matrix ι ι ℝ}
    (hR : Rbar.PosDef) (r : ℕ) :
    alg1Matrix A Rbar * (((alg1Matrix A Rbar)⁻¹ * Rbar) ^ r * (alg1Matrix A Rbar)⁻¹) =
      (Rbar * (alg1Matrix A Rbar)⁻¹) ^ r := by
  set M := alg1Matrix A Rbar
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (alg1Matrix_isUnit A hR)
  induction r with
  | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_nonsing_inv _ hMdet]
  | succ r ih =>
    calc M * ((M⁻¹ * Rbar) ^ (r + 1) * M⁻¹)
        = (M * M⁻¹) * Rbar * ((M⁻¹ * Rbar) ^ r * M⁻¹) := by
          rw [pow_succ']; simp only [Matrix.mul_assoc]
      _ = Rbar * M⁻¹ * (M * ((M⁻¹ * Rbar) ^ r * M⁻¹)) := by
          rw [Matrix.mul_nonsing_inv _ hMdet, Matrix.one_mul,
            show Rbar * ((M⁻¹ * Rbar) ^ r * M⁻¹) =
              Rbar * (M⁻¹ * M) * ((M⁻¹ * Rbar) ^ r * M⁻¹) by
              rw [Matrix.nonsing_inv_mul _ hMdet, Matrix.mul_one]]
          simp only [Matrix.mul_assoc]
      _ = (Rbar * M⁻¹) ^ (r + 1) := by rw [ih, pow_succ']

private theorem lsHess_mul_alg1GainMatrix (A : Matrix ι ι ℝ) {Rbar : Matrix ι ι ℝ}
    (hR : Rbar.PosDef) (j : ℕ) :
    lsHess A * alg1GainMatrix A Rbar j = 1 - (Rbar * (alg1Matrix A Rbar)⁻¹) ^ (j + 1) := by
  set M := alg1Matrix A Rbar
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (alg1Matrix_isUnit A hR)
  rw [show lsHess A = M - Rbar by simp [M, alg1Matrix], Matrix.sub_mul, alg1GainMatrix,
    Finset.mul_sum, Finset.mul_sum]
  have hL : ∑ r ∈ Finset.range (j + 1), M * ((M⁻¹ * Rbar) ^ r * M⁻¹) =
      ∑ r ∈ Finset.range (j + 1), (Rbar * M⁻¹) ^ r :=
    Finset.sum_congr rfl fun r _ ↦ alg1Matrix_mul_pow_mul_inv A hR r
  have hRsum : ∑ r ∈ Finset.range (j + 1), Rbar * ((M⁻¹ * Rbar) ^ r * M⁻¹) =
      ∑ r ∈ Finset.range (j + 1), (Rbar * M⁻¹) ^ (r + 1) :=
    Finset.sum_congr rfl fun r _ ↦ by
      calc Rbar * ((M⁻¹ * Rbar) ^ r * M⁻¹)
          = Rbar * (M⁻¹ * M) * ((M⁻¹ * Rbar) ^ r * M⁻¹) := by
            rw [Matrix.nonsing_inv_mul _ hMdet, Matrix.mul_one]
        _ = Rbar * M⁻¹ * (M * ((M⁻¹ * Rbar) ^ r * M⁻¹)) := by simp only [Matrix.mul_assoc]
        _ = (Rbar * M⁻¹) ^ (r + 1) := by rw [alg1Matrix_mul_pow_mul_inv A hR r, pow_succ']
  rw [hL, hRsum, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun r ↦ (Rbar * M⁻¹) ^ r) (j + 1), pow_zero]

/-- Exact single-step decrease identity for `alg1Inner`:
`f(x - g_j(x)) = f(x) - (1 / 2) * (f⁽¹⁾(x) ⬝ᵥ S_{2j+1} *ᵥ f⁽¹⁾(x))`. -/
theorem lsResidual_alg1Step_eq (A : Matrix ι ι ℝ) (b : ι → ℝ) {Rbar : Matrix ι ι ℝ}
    (hR : Rbar.PosDef) (j : ℕ) (x : ι → ℝ) :
    lsResidual A b (x - alg1Inner A b Rbar j x) =
      lsResidual A b x -
        (1 / 2 : ℝ) * (lsGrad A b x ⬝ᵥ (alg1GainMatrix A Rbar (2 * j + 1) *ᵥ lsGrad A b x)) := by
  set M := alg1Matrix A Rbar; set T := M⁻¹ * Rbar; set d := lsGrad A b x
  set G := alg1GainMatrix A Rbar j; set g := alg1Inner A b Rbar j x
  have hg : g = G *ᵥ d := alg1Inner_eq_mulVec A b Rbar j x
  have hM : M.PosDef := alg1Matrix_posDef A hR
  have hTtr : ((Rbar * M⁻¹) ^ (j + 1))ᵀ = T ^ (j + 1) := by
    rw [transpose_pow, transpose_mul, hR.isHermitian.isSymm.eq, hM.inv.isHermitian.isSymm.eq]
  have hquad : g ⬝ᵥ lsHess A *ᵥ g = d ⬝ᵥ G *ᵥ d - d ⬝ᵥ (T ^ (j + 1) * G) *ᵥ d := by
    calc g ⬝ᵥ lsHess A *ᵥ g = g ⬝ᵥ (lsHess A * G) *ᵥ d := by rw [hg, mulVec_mulVec]
      _ = g ⬝ᵥ (1 - (Rbar * M⁻¹) ^ (j + 1)) *ᵥ d := by rw [lsHess_mul_alg1GainMatrix A hR j]
      _ = g ⬝ᵥ d - g ⬝ᵥ ((Rbar * M⁻¹) ^ (j + 1)) *ᵥ d := by
          rw [sub_mulVec, one_mulVec, dotProduct_sub]
      _ = (G *ᵥ d) ⬝ᵥ d - ((Rbar * M⁻¹) ^ (j + 1))ᵀ *ᵥ (G *ᵥ d) ⬝ᵥ d := by
          rw [hg, dotProduct_mulVec, ← mulVec_transpose]
      _ = d ⬝ᵥ G *ᵥ d - d ⬝ᵥ (T ^ (j + 1) * G) *ᵥ d := by
          rw [dotProduct_comm (G *ᵥ d) d, hTtr, mulVec_mulVec,
            dotProduct_comm ((T ^ (j + 1) * G) *ᵥ d) d]
  have hsplit : G + T ^ (j + 1) * G = alg1GainMatrix A Rbar (2 * j + 1) := by
    have hidx : 2 * j + 1 + 1 = (j + 1) + (j + 1) := by omega
    have hsum : ∑ r ∈ Finset.range (j + 1), T ^ (j + 1) * (T ^ r * M⁻¹) =
        ∑ r ∈ Finset.range (j + 1), T ^ (j + 1 + r) * M⁻¹ :=
      Finset.sum_congr rfl fun r _ ↦ by rw [← Matrix.mul_assoc, ← pow_add]
    calc G + T ^ (j + 1) * G
        = (∑ r ∈ Finset.range (j + 1), T ^ r * M⁻¹) +
            (∑ r ∈ Finset.range (j + 1), T ^ (j + 1) * (T ^ r * M⁻¹)) := by
          simp only [G, alg1GainMatrix, Finset.mul_sum]; rfl
      _ = (∑ r ∈ Finset.range (j + 1), T ^ r * M⁻¹) +
            (∑ r ∈ Finset.range (j + 1), T ^ (j + 1 + r) * M⁻¹) := by rw [hsum]
      _ = ∑ r ∈ Finset.range ((j + 1) + (j + 1)), T ^ r * M⁻¹ :=
          (Finset.sum_range_add (fun r ↦ T ^ r * M⁻¹) (j + 1) (j + 1)).symm
      _ = alg1GainMatrix A Rbar (2 * j + 1) := by rw [alg1GainMatrix, hidx]
  have hexp := lsResidual_add A b x (-g)
  rw [← sub_eq_add_neg, dotProduct_neg, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
    hquad] at hexp
  have hcomb : -(d ⬝ᵥ G *ᵥ d) + (1 / 2 : ℝ) * (d ⬝ᵥ G *ᵥ d - d ⬝ᵥ (T ^ (j + 1) * G) *ᵥ d) =
      -(1 / 2 : ℝ) * (d ⬝ᵥ alg1GainMatrix A Rbar (2 * j + 1) *ᵥ d) := by
    rw [← hsplit, Matrix.add_mulVec, dotProduct_add]; ring
  have hgd : lsGrad A b x ⬝ᵥ g = d ⬝ᵥ G *ᵥ d := by rw [hg]
  rw [hgd] at hexp
  linarith

/-- Monotonic nonincrease of `lsResidual` under a single `alg1Inner` step. -/
theorem lsResidual_alg1Step_le (A : Matrix ι ι ℝ) (b : ι → ℝ) {Rbar : Matrix ι ι ℝ}
    (hR : Rbar.PosDef) (j : ℕ) (x : ι → ℝ) :
    lsResidual A b (x - alg1Inner A b Rbar j x) ≤ lsResidual A b x := by
  rw [lsResidual_alg1Step_eq A b hR j x]
  have hnn : 0 ≤ (1 / 2 : ℝ) *
      (lsGrad A b x ⬝ᵥ (alg1GainMatrix A Rbar (2 * j + 1) *ᵥ lsGrad A b x)) :=
    mul_nonneg (by norm_num)
      ((alg1GainMatrix_posDef A hR (2 * j + 1)).posSemidef.dotProduct_mulVec_nonneg _)
  linarith

/-- Strict decrease of `lsResidual` under a single `alg1Inner` step when `lsGrad A b x ≠ 0`. -/
theorem lsResidual_alg1Step_lt (A : Matrix ι ι ℝ) (b : ι → ℝ) {Rbar : Matrix ι ι ℝ}
    (hR : Rbar.PosDef) (j : ℕ) {x : ι → ℝ} (hx : lsGrad A b x ≠ 0) :
    lsResidual A b (x - alg1Inner A b Rbar j x) < lsResidual A b x := by
  rw [lsResidual_alg1Step_eq A b hR j x]
  have hpos : 0 < (1 / 2 : ℝ) *
      (lsGrad A b x ⬝ᵥ (alg1GainMatrix A Rbar (2 * j + 1) *ᵥ lsGrad A b x)) :=
    mul_pos (by norm_num) ((alg1GainMatrix_posDef A hR (2 * j + 1)).dotProduct_mulVec_pos hx)
  linarith

/-- The outer sequence `alg1OuterSeq` produces nonincreasing residuals. -/
theorem lsResidual_alg1OuterSeq_antitone (A : Matrix ι ι ℝ) (b : ι → ℝ) {Rbar : Matrix ι ι ℝ}
    (hR : Rbar.PosDef) (x₀ : ι → ℝ) :
    Antitone (fun i ↦ lsResidual A b (alg1OuterSeq A b Rbar x₀ i)) :=
  antitone_nat_of_succ_le fun i ↦ lsResidual_alg1Step_le A b hR i (alg1OuterSeq A b Rbar x₀ i)

/-- Fixed-point property of `alg1OuterSeq` at any solution of `A *ᵥ x = b`. -/
theorem alg1OuterSeq_of_mulVec_eq (A : Matrix ι ι ℝ) {b x₀ : ι → ℝ} (hx : A *ᵥ x₀ = b)
    (Rbar : Matrix ι ι ℝ) (i : ℕ) : alg1OuterSeq A b Rbar x₀ i = x₀ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hgrad : lsGrad A b x₀ = 0 := by simp [lsGrad, hx]
    rw [alg1OuterSeq_succ, ih, alg1Inner_eq_mulVec, hgrad, mulVec_zero, sub_zero]

/-- Exact one-step error propagation relative to any solution `A *ᵥ xStar = b`:
`x - g_j(x) - xStar = (M⁻¹ * R̄) ^ (j + 1) *ᵥ (x - xStar)`. -/
theorem alg1Step_sub_sol_eq (A : Matrix ι ι ℝ) {b xStar : ι → ℝ} (hxStar : A *ᵥ xStar = b)
    {Rbar : Matrix ι ι ℝ} (hR : Rbar.PosDef) (j : ℕ) (x : ι → ℝ) :
    x - alg1Inner A b Rbar j x - xStar =
      ((alg1Matrix A Rbar)⁻¹ * Rbar) ^ (j + 1) *ᵥ (x - xStar) := by
  set M := alg1Matrix A Rbar; set T := M⁻¹ * Rbar
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (alg1Matrix_isUnit A hR)
  have hgrad : lsGrad A b x = lsHess A *ᵥ (x - xStar) := by
    rw [lsGrad, lsHess, smul_mulVec, ← mulVec_mulVec]; conv_rhs => rw [mulVec_sub, hxStar]
  have hHM : M⁻¹ * lsHess A = 1 - T := by
    rw [show lsHess A = M - Rbar by simp [M, alg1Matrix], Matrix.mul_sub,
      Matrix.nonsing_inv_mul _ hMdet]
  have h0 : x - alg1Inner A b Rbar 0 x - xStar = T ^ 1 *ᵥ (x - xStar) := by
    calc x - alg1Inner A b Rbar 0 x - xStar
        = (x - xStar) - M⁻¹ *ᵥ (lsHess A *ᵥ (x - xStar)) := by rw [alg1Inner_zero, hgrad]; abel
      _ = (1 - M⁻¹ * lsHess A) *ᵥ (x - xStar) := by rw [sub_mulVec, one_mulVec, mulVec_mulVec]
      _ = T ^ 1 *ᵥ (x - xStar) := by rw [hHM, sub_sub_cancel, pow_one]
  induction j with
  | zero => exact h0
  | succ j ih =>
    have hstep : alg1Inner A b Rbar (j + 1) x =
        alg1Inner A b Rbar 0 x + T *ᵥ alg1Inner A b Rbar j x := by
      change M⁻¹ *ᵥ (lsGrad A b x + Rbar *ᵥ alg1Inner A b Rbar j x) =
        M⁻¹ *ᵥ lsGrad A b x + (M⁻¹ * Rbar) *ᵥ alg1Inner A b Rbar j x
      rw [mulVec_add, mulVec_mulVec]
    have hx0 : alg1Inner A b Rbar 0 x = (1 - T) *ᵥ (x - xStar) := by
      rw [sub_mulVec, one_mulVec]
      calc alg1Inner A b Rbar 0 x = (x - xStar) - (x - alg1Inner A b Rbar 0 x - xStar) := by abel
        _ = (x - xStar) - T *ᵥ (x - xStar) := by rw [h0, pow_one]
    have hg_j : alg1Inner A b Rbar j x = (x - xStar) - T ^ (j + 1) *ᵥ (x - xStar) := by
      calc alg1Inner A b Rbar j x = (x - xStar) - (x - alg1Inner A b Rbar j x - xStar) := by abel
        _ = (x - xStar) - T ^ (j + 1) *ᵥ (x - xStar) := by rw [ih]
    have hlin : T *ᵥ ((x - xStar) - T ^ (j + 1) *ᵥ (x - xStar)) =
        T *ᵥ (x - xStar) - T *ᵥ (T ^ (j + 1) *ᵥ (x - xStar)) := mulVec_sub _ _ _
    calc x - alg1Inner A b Rbar (j + 1) x - xStar
        = (x - xStar) - alg1Inner A b Rbar 0 x - T *ᵥ alg1Inner A b Rbar j x := by
          rw [hstep]; abel
      _ = (x - xStar) - ((x - xStar) - T *ᵥ (x - xStar)) -
            T *ᵥ ((x - xStar) - T ^ (j + 1) *ᵥ (x - xStar)) := by
          rw [hx0, sub_mulVec, one_mulVec, hg_j]
      _ = T *ᵥ (T ^ (j + 1) *ᵥ (x - xStar)) := by rw [hlin]; abel
      _ = T ^ (j + 2) *ᵥ (x - xStar) := by rw [mulVec_mulVec, ← pow_succ']

/-- Superlinear error propagation for `alg1OuterSeq`:
`x̄^i - xStar = (M⁻¹ * R̄) ^ (i * (i + 1) / 2) *ᵥ (x₀ - xStar)`. -/
theorem alg1OuterSeq_sub_sol_eq (A : Matrix ι ι ℝ) {b xStar : ι → ℝ} (hxStar : A *ᵥ xStar = b)
    {Rbar : Matrix ι ι ℝ} (hR : Rbar.PosDef) (x₀ : ι → ℝ) (i : ℕ) :
    alg1OuterSeq A b Rbar x₀ i - xStar =
      ((alg1Matrix A Rbar)⁻¹ * Rbar) ^ (i * (i + 1) / 2) *ᵥ (x₀ - xStar) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [alg1OuterSeq_succ, alg1Step_sub_sol_eq A hxStar hR i, ih, mulVec_mulVec, ← pow_add]
    congr 2
    have hdvd : 2 ∣ i * (i + 1) := by
      rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k + 1), by ring⟩
      · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    rcases hdvd with ⟨q, hq⟩
    have hq2 : (i + 1) * (i + 2) = 2 * (q + (i + 1)) := by
      calc (i + 1) * (i + 2) = i * (i + 1) + 2 * (i + 1) := by ring
        _ = 2 * q + 2 * (i + 1) := by rw [hq]
        _ = 2 * (q + (i + 1)) := by ring
    rw [hq, hq2]; omega

private theorem spectral_dotProduct_bounds_aux [Nonempty ι] (M U : Matrix ι ι ℝ) (d : ι → ℝ)
    (hspec : M = U * diagonal d * Uᴴ) (hUU : U * Uᴴ = 1) (v : ι → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty d) * (v ⬝ᵥ v) ≤ v ⬝ᵥ M *ᵥ v ∧
      v ⬝ᵥ M *ᵥ v ≤ (Finset.univ.sup' Finset.univ_nonempty d) * (v ⬝ᵥ v) := by
  let y : ι → ℝ := Uᴴ *ᵥ v
  have hyy : y ⬝ᵥ y = v ⬝ᵥ v := by
    calc y ⬝ᵥ y = ((Uᴴ *ᵥ v) ᵥ* Uᴴ) ⬝ᵥ v := dotProduct_mulVec _ _ _
      _ = ((Uᴴ)ᵀ *ᵥ (Uᴴ *ᵥ v)) ⬝ᵥ v := by rw [← mulVec_transpose]
      _ = ((U * Uᴴ) *ᵥ v) ⬝ᵥ v := by
          rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, mulVec_mulVec]
      _ = v ⬝ᵥ v := by rw [hUU, one_mulVec]
  have hMv : M *ᵥ v = U *ᵥ (diagonal d *ᵥ y) := by
    calc M *ᵥ v = (U * (diagonal d * Uᴴ)) *ᵥ v := by rw [hspec, Matrix.mul_assoc]
      _ = U *ᵥ ((diagonal d * Uᴴ) *ᵥ v) := (mulVec_mulVec v U (diagonal d * Uᴴ)).symm
      _ = U *ᵥ (diagonal d *ᵥ y) := by rw [← mulVec_mulVec v (diagonal d) Uᴴ]
  have hquad : v ⬝ᵥ M *ᵥ v = ∑ i : ι, d i * (y i * y i) := by
    calc v ⬝ᵥ M *ᵥ v = (v ᵥ* U) ⬝ᵥ (diagonal d *ᵥ y) := by rw [hMv, dotProduct_mulVec]
      _ = y ⬝ᵥ diagonal d *ᵥ y := by
          rw [← mulVec_transpose, ← conjTranspose_eq_transpose_of_trivial]
      _ = ∑ i : ι, d i * (y i * y i) := by
          simp only [dotProduct, mulVec_diagonal]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← hyy, hquad, dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le d (Finset.mem_univ i)) (mul_self_nonneg _),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.le_sup' d (Finset.mem_univ i)) (mul_self_nonneg _)⟩

private theorem spectral_dotProduct_bounds [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (v : ι → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues) * (v ⬝ᵥ v) ≤ v ⬝ᵥ M *ᵥ v ∧
      v ⬝ᵥ M *ᵥ v ≤ (Finset.univ.sup' Finset.univ_nonempty hM.eigenvalues) * (v ⬝ᵥ v) :=
  spectral_dotProduct_bounds_aux M (hM.eigenvectorUnitary : _) hM.eigenvalues
    (by simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hM.spectral_theorem)
    (by simpa [star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.prop) v

/-- Strict `R̄`-norm contraction of `T = (R̄ + f⁽²⁾)⁻¹ * R̄` whenever `R̄.PosDef` and `A.mulVec` is
injective. -/
theorem exists_alg1_contraction_factor {A Rbar : Matrix ι ι ℝ}
    (hA : Function.Injective A.mulVec) (hR : Rbar.PosDef) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ v : ι → ℝ,
        (((alg1Matrix A Rbar)⁻¹ * Rbar) *ᵥ v) ⬝ᵥ
            (Rbar *ᵥ (((alg1Matrix A Rbar)⁻¹ * Rbar) *ᵥ v)) ≤
          ρ ^ 2 * (v ⬝ᵥ (Rbar *ᵥ v)) := by
  by_cases hne : IsEmpty ι
  · exact ⟨0, le_rfl, zero_lt_one, fun v ↦ by
      have hv : v = 0 := funext fun i ↦ (IsEmpty.false i).elim
      simp [hv]⟩
  · rw [not_isEmpty_iff] at hne
    have hH : (lsHess A).PosDef := lsHess_posDef_of_injective hA
    let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.isHermitian.eigenvalues
    let lamMax : ℝ := Finset.univ.sup' Finset.univ_nonempty hR.isHermitian.eigenvalues
    have hlamMin_pos : 0 < lamMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hH.eigenvalues_pos i
    have hlamMax_pos : 0 < lamMax := by
      obtain ⟨i⟩ := hne
      exact lt_of_lt_of_le (hR.eigenvalues_pos i) (Finset.le_sup' _ (Finset.mem_univ i))
    let c : ℝ := lamMin / lamMax
    have hc_pos : 0 < c := div_pos hlamMin_pos hlamMax_pos
    let ρ : ℝ := 1 / (1 + c)
    refine ⟨ρ, by positivity, by rw [div_lt_one (by linarith)]; linarith, fun v ↦ ?_⟩
    let M := alg1Matrix A Rbar; let T := M⁻¹ * Rbar; let w := T *ᵥ v
    have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (alg1Matrix_isUnit A hR)
    have hMw : M *ᵥ w = Rbar *ᵥ v := by
      calc M *ᵥ w = (M * T) *ᵥ v := mulVec_mulVec v M T
        _ = Rbar *ᵥ v := by
            dsimp [T]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMdet, Matrix.one_mul]
    have hc_bound : c * (w ⬝ᵥ Rbar *ᵥ w) ≤ w ⬝ᵥ lsHess A *ᵥ w := by
      calc c * (w ⬝ᵥ Rbar *ᵥ w) ≤ c * (lamMax * (w ⬝ᵥ w)) :=
            mul_le_mul_of_nonneg_left (spectral_dotProduct_bounds hR.isHermitian w).2 hc_pos.le
        _ = lamMin * (w ⬝ᵥ w) := by simp only [c]; field_simp [hlamMax_pos.ne']
        _ ≤ w ⬝ᵥ lsHess A *ᵥ w := (spectral_dotProduct_bounds hH.isHermitian w).1
    have h1c : (1 + c) * (w ⬝ᵥ Rbar *ᵥ w) ≤ w ⬝ᵥ Rbar *ᵥ v := by
      calc (1 + c) * (w ⬝ᵥ Rbar *ᵥ w) = w ⬝ᵥ Rbar *ᵥ w + c * (w ⬝ᵥ Rbar *ᵥ w) := by ring
        _ ≤ w ⬝ᵥ Rbar *ᵥ w + w ⬝ᵥ lsHess A *ᵥ w := add_le_add_right hc_bound _
        _ = w ⬝ᵥ (M *ᵥ w) := by simp [M, alg1Matrix, add_mulVec, dotProduct_add]
        _ = w ⬝ᵥ Rbar *ᵥ v := by rw [hMw]
    by_cases hw : w = 0
    · simp only [w] at hw; rw [hw, zero_dotProduct]
      exact mul_nonneg (sq_nonneg ρ) (hR.posSemidef.dotProduct_mulVec_nonneg v)
    · have hwpos : 0 < w ⬝ᵥ Rbar *ᵥ w := hR.dotProduct_mulVec_pos hw
      have hsq : ((1 + c) * (w ⬝ᵥ Rbar *ᵥ w)) ^ 2 ≤ (w ⬝ᵥ Rbar *ᵥ v) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith) hwpos.le) h1c 2
      have hcs : (w ⬝ᵥ Rbar *ᵥ v) ^ 2 ≤ (w ⬝ᵥ Rbar *ᵥ w) * (v ⬝ᵥ Rbar *ᵥ v) := by
        simpa [pow_two] using hR.star_dotProduct_mulVec_mul_le w v
      have hheq : ((1 + c) * (w ⬝ᵥ Rbar *ᵥ w)) ^ 2 = (1 + c) ^ 2 * (w ⬝ᵥ Rbar *ᵥ w) ^ 2 := by
        ring
      have hdiv : (1 + c) ^ 2 * (w ⬝ᵥ Rbar *ᵥ w) ≤ v ⬝ᵥ Rbar *ᵥ v :=
        le_of_mul_le_mul_right (by linarith) hwpos
      calc w ⬝ᵥ Rbar *ᵥ w ≤ ((1 + c) ^ 2)⁻¹ * (v ⬝ᵥ Rbar *ᵥ v) := by
            rw [inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]; exact hdiv
        _ = ρ ^ 2 * (v ⬝ᵥ Rbar *ᵥ v) := by simp [ρ, one_div, inv_pow]

private theorem tendsto_pow_mulVec_zero_of_contraction {T Rbar : Matrix ι ι ℝ}
    (hR : Rbar.PosDef) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hcontract : ∀ v : ι → ℝ, (T *ᵥ v) ⬝ᵥ (Rbar *ᵥ (T *ᵥ v)) ≤ ρ ^ 2 * (v ⬝ᵥ (Rbar *ᵥ v)))
    (v : ι → ℝ) :
    Filter.Tendsto (fun k ↦ T ^ k *ᵥ v) Filter.atTop (nhds 0) := by
  by_cases hne : IsEmpty ι
  · simp_rw [show ∀ k, T ^ k *ᵥ v = 0 from fun k ↦ funext fun i ↦ (IsEmpty.false i).elim]
    exact tendsto_const_nhds
  · rw [not_isEmpty_iff] at hne
    have hpow : ∀ k : ℕ, (T ^ k *ᵥ v) ⬝ᵥ (Rbar *ᵥ (T ^ k *ᵥ v)) ≤
        (ρ ^ 2) ^ k * (v ⬝ᵥ (Rbar *ᵥ v)) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show T ^ (k + 1) *ᵥ v = T *ᵥ (T ^ k *ᵥ v) by rw [pow_succ', mulVec_mulVec],
          pow_succ' (ρ ^ 2) k, mul_assoc]
        exact (hcontract (T ^ k *ᵥ v)).trans (mul_le_mul_of_nonneg_left ih (sq_nonneg ρ))
    let rmin : ℝ := Finset.univ.inf' Finset.univ_nonempty hR.isHermitian.eigenvalues
    have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hR.eigenvalues_pos i
    have hnorm_sq : ∀ k : ℕ, ‖T ^ k *ᵥ v‖ ^ 2 ≤
        (rmin⁻¹ * (v ⬝ᵥ (Rbar *ᵥ v))) * (ρ ^ 2) ^ k := fun k ↦ by
      let u := T ^ k *ᵥ v
      have hu_norm : ‖u‖ ^ 2 ≤ u ⬝ᵥ u := by
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : ι ↦ ‖u i‖)
        rw [show ‖u‖ = ‖u i‖ from le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
            fun j ↦ hi ▸ Finset.le_sup' (fun j ↦ ‖u j‖) (Finset.mem_univ j)) (norm_le_pi_norm u i),
          Real.norm_eq_abs, sq_abs]
        simpa [dotProduct, pow_two] using
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)
      calc ‖u‖ ^ 2 ≤ u ⬝ᵥ u := hu_norm
        _ ≤ rmin⁻¹ * (u ⬝ᵥ Rbar *ᵥ u) := by
            rw [inv_mul_eq_div, le_div_iff₀ hrmin_pos, mul_comm]
            exact (spectral_dotProduct_bounds hR.isHermitian u).1
        _ ≤ rmin⁻¹ * ((ρ ^ 2) ^ k * (v ⬝ᵥ Rbar *ᵥ v)) :=
            mul_le_mul_of_nonneg_left (hpow k) (inv_nonneg.mpr hrmin_pos.le)
        _ = (rmin⁻¹ * (v ⬝ᵥ Rbar *ᵥ v)) * (ρ ^ 2) ^ k := by ring
    have hlim_sq : Filter.Tendsto (fun k ↦ (rmin⁻¹ * (v ⬝ᵥ (Rbar *ᵥ v))) * (ρ ^ 2) ^ k)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg ρ)
        (by nlinarith : ρ ^ 2 < 1)).const_mul (rmin⁻¹ * (v ⬝ᵥ (Rbar *ᵥ v)))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim_sq.sqrt) (fun _ ↦ norm_nonneg _)
      (fun k ↦ Real.le_sqrt_of_sq_le (hnorm_sq k))

/-- Geometric convergence of the inner loop `alg1Inner A b Rbar j x` to the exact Newton step
`(f⁽²⁾)⁻¹ *ᵥ f⁽¹⁾(x)` when `A.mulVec` is injective and `Rbar.PosDef`. -/
theorem tendsto_alg1Inner {A : Matrix ι ι ℝ} (b : ι → ℝ) {Rbar : Matrix ι ι ℝ}
    (hA : Function.Injective A.mulVec) (hR : Rbar.PosDef) (x : ι → ℝ) :
    Filter.Tendsto (fun j ↦ alg1Inner A b Rbar j x) Filter.atTop
      (nhds ((lsHess A)⁻¹ *ᵥ lsGrad A b x)) := by
  have hAdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_injective_iff_isUnit.mp hA)
  let xStar : ι → ℝ := A⁻¹ *ᵥ b
  have hxStar : A *ᵥ xStar = b := by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hAdet, one_mulVec]
  have hH : (lsHess A).PosDef := lsHess_posDef_of_injective hA
  have hHdet : IsUnit (lsHess A).det := (Matrix.isUnit_iff_isUnit_det (lsHess A)).mp hH.isUnit
  have hgrad : lsGrad A b x = lsHess A *ᵥ (x - xStar) := by
    rw [lsGrad, lsHess, smul_mulVec, ← mulVec_mulVec]; conv_rhs => rw [mulVec_sub, hxStar]
  have hnewton : (lsHess A)⁻¹ *ᵥ lsGrad A b x = x - xStar := by
    rw [hgrad, mulVec_mulVec, Matrix.nonsing_inv_mul _ hHdet, one_mulVec]
  have herr : ∀ j, alg1Inner A b Rbar j x - (lsHess A)⁻¹ *ᵥ lsGrad A b x =
      -((alg1Matrix A Rbar)⁻¹ * Rbar) ^ (j + 1) *ᵥ (x - xStar) := fun j ↦ by
    rw [hnewton]
    calc alg1Inner A b Rbar j x - (x - xStar) = -(x - alg1Inner A b Rbar j x - xStar) := by abel
      _ = -(((alg1Matrix A Rbar)⁻¹ * Rbar) ^ (j + 1) *ᵥ (x - xStar)) := by
          rw [alg1Step_sub_sol_eq A hxStar hR j x]
      _ = -((alg1Matrix A Rbar)⁻¹ * Rbar) ^ (j + 1) *ᵥ (x - xStar) := by rw [neg_mulVec]
  obtain ⟨ρ, hρ0, hρ1, hcontract⟩ := exists_alg1_contraction_factor hA hR
  have ht0 := tendsto_pow_mulVec_zero_of_contraction hR hρ0 hρ1 hcontract (x - xStar)
  have ht0_shift : Filter.Tendsto
      (fun j ↦ -(((alg1Matrix A Rbar)⁻¹ * Rbar) ^ (j + 1) *ᵥ (x - xStar)))
      Filter.atTop (nhds 0) :=
    (ht0.comp (tendsto_add_atTop_nat 1)).neg.trans (by simp)
  have hdiff : Filter.Tendsto (fun j ↦ alg1Inner A b Rbar j x - (lsHess A)⁻¹ *ᵥ lsGrad A b x)
      Filter.atTop (nhds 0) :=
    ht0_shift.congr fun j ↦ by rw [herr j, neg_mulVec]
  simpa using hdiff.add (tendsto_const_nhds (x := (lsHess A)⁻¹ *ᵥ lsGrad A b x))

/-- Superlinear convergence of `alg1OuterSeq` to the unique solution `xStar` of `A *ᵥ x = b` when
`A.mulVec` is injective and `Rbar.PosDef`. -/
theorem tendsto_alg1OuterSeq {A : Matrix ι ι ℝ} {b xStar : ι → ℝ} (hxStar : A *ᵥ xStar = b)
    {Rbar : Matrix ι ι ℝ} (hA : Function.Injective A.mulVec) (hR : Rbar.PosDef) (x₀ : ι → ℝ) :
    Filter.Tendsto (fun i ↦ alg1OuterSeq A b Rbar x₀ i) Filter.atTop (nhds xStar) := by
  obtain ⟨ρ, hρ0, hρ1, hcontract⟩ := exists_alg1_contraction_factor hA hR
  have ht0 := tendsto_pow_mulVec_zero_of_contraction hR hρ0 hρ1 hcontract (x₀ - xStar)
  have hmono : Filter.Tendsto (fun i : ℕ ↦ i * (i + 1) / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun i hi ↦ by
      have h2i : 2 * i ≤ i * (i + 1) := by cases i with | zero => simp | succ n => nlinarith
      omega⟩
  simpa using ((ht0.comp hmono).congr fun i ↦
    (alg1OuterSeq_sub_sol_eq A hxStar hR x₀ i).symm).add (tendsto_const_nhds (x := xStar))

end Alg1Iterates

end Algorithm1

/-! ### 2. Four-dimensional numerical example -/

section NumericalExample

/-- State matrix `A` for the 4D benchmark example. -/
@[expose] def exampleA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1.1, 0, 0.1, 0; 0.1, 1.1, 0, 1; 0, 0, 1, 0.1; 0, 0.3, 0, 1.2]

/-- Definitional formula for `exampleA`. -/
theorem exampleA_def :
    exampleA = !![1.1, 0, 0.1, 0; 0.1, 1.1, 0, 1; 0, 0, 1, 0.1; 0, 0.3, 0, 1.2] := rfl

/-- Input matrix `B` for the 4D benchmark example. -/
@[expose] def exampleB : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 2; 0, 1, 0, 0; 0, 0, 2, 0; 0, 1, 0, 1]

/-- Definitional formula for `exampleB`. -/
theorem exampleB_def :
    exampleB = !![1, 1, 0, 2; 0, 1, 0, 0; 0, 0, 2, 0; 0, 1, 0, 1] := rfl

/-- Explicit inverse of `exampleB`. -/
@[expose] def exampleBInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, -2; 0, 1, 0, 0; 0, 0, 0.5, 0; 0, -1, 0, 1]

/-- Definitional formula for `exampleBInv`. -/
theorem exampleBInv_def :
    exampleBInv = !![1, 1, 0, -2; 0, 1, 0, 0; 0, 0, 0.5, 0; 0, -1, 0, 1] := rfl

/-- State weighting matrix `Q = I₄`. -/
@[expose] def exampleQ : Matrix (Fin 4) (Fin 4) ℝ := 1

/-- Definitional formula for `exampleQ`. -/
theorem exampleQ_def : exampleQ = 1 := rfl

/-- Control weighting matrix `R = 0.5 I₄`. -/
@[expose] def exampleR : Matrix (Fin 4) (Fin 4) ℝ := (0.5 : ℝ) • 1

/-- Definitional formula for `exampleR`. -/
theorem exampleR_def : exampleR = (0.5 : ℝ) • 1 := rfl

/-- Initial Riccati scalar `δ = 2` so `P(0) = 2 I₄`. -/
@[expose] def exampleDelta : ℝ := 2

/-- Definitional formula for `exampleDelta`. -/
theorem exampleDelta_def : exampleDelta = 2 := rfl

/-- Initial Riccati matrix `P(0) = 2 I₄`. -/
@[expose] def exampleP₀ : Matrix (Fin 4) (Fin 4) ℝ := exampleDelta • 1

/-- Definitional formula for `exampleP₀`. -/
theorem exampleP₀_def : exampleP₀ = exampleDelta • 1 := rfl

/-- Initial state vector `x(0) = [5, 3, 2, 3]ᵀ`. -/
@[expose] def examplex₀ : Fin 4 → ℝ := ![5, 3, 2, 3]

/-- Definitional formula for `examplex₀`. -/
@[simp] theorem examplex₀_def : examplex₀ = ![5, 3, 2, 3] := rfl

/-- Inner/outer experiment horizon `I = 90`. -/
@[expose] def exampleI : ℕ := 90

/-- Definitional formula for `exampleI`. -/
theorem exampleI_def : exampleI = 90 := rfl

/-- Control time horizon `N = 50`. -/
@[expose] def exampleN : ℕ := 50

/-- Definitional formula for `exampleN`. -/
theorem exampleN_def : exampleN = 50 := rfl

/-- Explicit matrix verification for `exampleQ = I₄`. -/
theorem exampleQ_eq_matrix :
    exampleQ = !![(1 : ℝ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleQ]

/-- Explicit matrix verification for `exampleR = 0.5 I₄`. -/
theorem exampleR_eq_matrix :
    exampleR = !![(0.5 : ℝ), 0, 0, 0; 0, 0.5, 0, 0; 0, 0, 0.5, 0; 0, 0, 0, 0.5] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleR]

/-- Explicit matrix verification for `exampleP₀ = 2 I₄`. -/
theorem exampleP₀_eq_matrix :
    exampleP₀ = !![(2 : ℝ), 0, 0, 0; 0, 2, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [exampleP₀, exampleDelta]

/-- `exampleQ` is positive definite. -/
theorem exampleQ_posDef : exampleQ.PosDef := Matrix.PosDef.one
/-- `exampleQ` is positive semidefinite. -/
theorem exampleQ_posSemidef : exampleQ.PosSemidef := Matrix.PosSemidef.one
/-- `exampleR` is positive definite. -/
theorem exampleR_posDef : exampleR.PosDef := Matrix.PosDef.one.smul (by norm_num)
/-- `exampleR` is positive semidefinite. -/
theorem exampleR_posSemidef : exampleR.PosSemidef := exampleR_posDef.posSemidef
/-- `0 < exampleDelta`. -/
theorem exampleDelta_pos : 0 < exampleDelta := by norm_num [exampleDelta]
/-- `exampleP₀` is positive definite. -/
theorem exampleP₀_posDef : exampleP₀.PosDef := Matrix.PosDef.one.smul exampleDelta_pos
/-- `exampleP₀` is positive semidefinite. -/
theorem exampleP₀_posSemidef : exampleP₀.PosSemidef := exampleP₀_posDef.posSemidef
/-- `examplex₀` is nonzero. -/
theorem examplex₀_ne_zero : examplex₀ ≠ 0 := fun h ↦ by
  have h0 := congr_fun h 0; norm_num [examplex₀] at h0

/-- Right inverse verification `exampleB * exampleBInv = 1`. -/
theorem exampleB_mul_exampleBInv : exampleB * exampleBInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleB, exampleBInv, Matrix.mul_apply, Fin.sum_univ_four]

/-- Left inverse verification `exampleBInv * exampleB = 1`. -/
theorem exampleBInv_mul_exampleB : exampleBInv * exampleB = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exampleB, exampleBInv, Matrix.mul_apply, Fin.sum_univ_four]

/-- `exampleB` has determinant `2`. -/
theorem exampleB_det : exampleB.det = 2 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]; simp only [det_fin_three, submatrix_apply]
  norm_num [exampleB, Fin.succAbove]

/-- `exampleB` is invertible (`IsUnit exampleB`). -/
theorem exampleB_isUnit : IsUnit exampleB := by
  rw [Matrix.isUnit_iff_isUnit_det, exampleB_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- `exampleB⁻¹ = exampleBInv`. -/
theorem exampleB_inv : exampleB⁻¹ = exampleBInv :=
  Matrix.inv_eq_right_inv exampleB_mul_exampleBInv

/-- Exact determinant of `exampleA`. -/
theorem exampleA_det : exampleA.det = 1.1217 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]; simp only [det_fin_three, submatrix_apply]
  norm_num [exampleA, Fin.succAbove]

/-- `exampleA` is invertible (`IsUnit exampleA`). -/
theorem exampleA_isUnit : IsUnit exampleA := by
  rw [Matrix.isUnit_iff_isUnit_det, exampleA_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Partitioned `Fin 2 ⊕ Fin 2` state matrix `A` for the 4D benchmark example. -/
@[expose] def exampleABlock : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  exampleA.submatrix finSumFinEquiv finSumFinEquiv
/-- Definitional formula for `exampleABlock`. -/
theorem exampleABlock_def :
    exampleABlock = exampleA.submatrix finSumFinEquiv finSumFinEquiv := rfl
/-- Partitioned `Fin 2 ⊕ Fin 2` input matrix `B` for the 4D benchmark example. -/
@[expose] def exampleBBlock : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  exampleB.submatrix finSumFinEquiv finSumFinEquiv
/-- Definitional formula for `exampleBBlock`. -/
theorem exampleBBlock_def :
    exampleBBlock = exampleB.submatrix finSumFinEquiv finSumFinEquiv := rfl
/-- Partitioned `Fin 2 ⊕ Fin 2` state weight `Q = I` for the 4D benchmark example. -/
@[expose] def exampleQBlock : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  exampleQ.submatrix finSumFinEquiv finSumFinEquiv
/-- Definitional formula for `exampleQBlock`. -/
theorem exampleQBlock_def :
    exampleQBlock = exampleQ.submatrix finSumFinEquiv finSumFinEquiv := rfl
/-- Partitioned `Fin 2 ⊕ Fin 2` control weight `R = 0.5 I` for the 4D benchmark example. -/
@[expose] def exampleRBlock : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  exampleR.submatrix finSumFinEquiv finSumFinEquiv
/-- Definitional formula for `exampleRBlock`. -/
theorem exampleRBlock_def :
    exampleRBlock = exampleR.submatrix finSumFinEquiv finSumFinEquiv := rfl
/-- Partitioned `Fin 2 ⊕ Fin 2` initial Riccati matrix `P(0) = 2 I` for the 4D benchmark example.
-/
@[expose] def exampleP₀Block : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  exampleP₀.submatrix finSumFinEquiv finSumFinEquiv
/-- Definitional formula for `exampleP₀Block`. -/
@[simp] theorem exampleP₀Block_def :
    exampleP₀Block = exampleP₀.submatrix finSumFinEquiv finSumFinEquiv := rfl
/-- Partitioned `Fin 2 ⊕ Fin 2` initial state vector `x(0)` for the 4D benchmark example. -/
@[expose] def examplex₀Block : Fin 2 ⊕ Fin 2 → ℝ := examplex₀ ∘ finSumFinEquiv
/-- Definitional formula for `examplex₀Block`. -/
@[simp] theorem examplex₀Block_def : examplex₀Block = examplex₀ ∘ finSumFinEquiv := rfl
/-- Initial state outer product `X(0) = x(0) x(0)ᵀ` for the 4D benchmark example. -/
@[expose] def exampleX₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  vecMulVec examplex₀Block examplex₀Block
/-- Definitional formula for `exampleX₀`. -/
@[simp] theorem exampleX₀_def : exampleX₀ = vecMulVec examplex₀Block examplex₀Block := rfl
/-- Initial matrix `Υ(0) = R + Bᵀ P(0) B` (in `Fin 2 ⊕ Fin 2` blocks). -/
@[expose] def exampleΥ₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  exampleRBlock + exampleBBlockᵀ * exampleP₀Block * exampleBBlock
/-- Definitional formula for `exampleΥ₀`. -/
theorem exampleΥ₀_def :
    exampleΥ₀ = exampleRBlock + exampleBBlockᵀ * exampleP₀Block * exampleBBlock := rfl
/-- Initial Kronecker coefficient matrix `\bar{A}(0)` for the 4D benchmark example. -/
@[expose] def exampleBarA₀ :
    Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℝ :=
  kroneckerSysMatOfBlocks exampleX₀ exampleΥ₀
/-- Definitional formula for `exampleBarA₀`. -/
theorem exampleBarA₀_def : exampleBarA₀ = kroneckerSysMatOfBlocks exampleX₀ exampleΥ₀ := rfl
/-- Initial Kronecker right-hand side `\bar{b}(0)` for the 4D benchmark example. -/
@[expose] def exampleBarb₀ : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℝ :=
  kroneckerSysRhsOfBlocks exampleX₀ (exampleBBlockᵀ * exampleP₀Block * exampleABlock)
/-- Definitional formula for `exampleBarb₀`. -/
theorem exampleBarb₀_def :
    exampleBarb₀ =
      kroneckerSysRhsOfBlocks exampleX₀ (exampleBBlockᵀ * exampleP₀Block * exampleABlock) := rfl

/-- `exampleΥ₀` is positive definite. -/
theorem exampleΥ₀_posDef : exampleΥ₀.PosDef := by
  have hR : exampleRBlock.PosDef := exampleR_posDef.submatrix finSumFinEquiv.injective
  have hP : exampleP₀Block.PosDef := exampleP₀_posDef.submatrix finSumFinEquiv.injective
  rw [exampleΥ₀, ← conjTranspose_eq_transpose_of_trivial exampleBBlock]
  exact hR.add_posSemidef (hP.posSemidef.conjTranspose_mul_mul_same exampleBBlock)

/-- `exampleX₀` is positive semidefinite. -/
theorem exampleX₀_posSemidef : exampleX₀.PosSemidef := by
  simpa [exampleX₀] using Matrix.posSemidef_vecMulVec_self_star examplex₀Block

/-- `exampleBarA₀` is positive semidefinite. -/
theorem exampleBarA₀_posSemidef : exampleBarA₀.PosSemidef :=
  kroneckerSysMatOfBlocks_posSemidef exampleX₀_posSemidef exampleΥ₀_posDef.posSemidef

/-- Singularity witness for `exampleBarA₀`: the nonzero block gain vector corresponding to
`K₁ = !![3, -5; 0, 0]`, `K₂ = 0` annihilates `x₁(0) = [5, 3]ᵀ` and hence lies in `ker exampleBarA₀`,
demonstrating why positive-definite regularization `R̄` in `alg1Matrix` is necessary. -/
theorem exists_ne_zero_exampleBarA₀_mulVec_eq_zero :
    ∃ w : (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2) → ℝ, w ≠ 0 ∧ exampleBarA₀ *ᵥ w = 0 := by
  let K₁ : Matrix (Fin 2) (Fin 2) ℝ := !![3, -5; 0, 0]; let K₂ : Matrix (Fin 2) (Fin 2) ℝ := 0
  refine ⟨gainStack K₁ K₂, ?_, ?_⟩
  · intro hw
    have h0 : gainStack K₁ K₂ (Sum.inl (0, 0)) = 0 := congr_fun hw (Sum.inl (0, 0))
    have hval : gainStack K₁ K₂ (Sum.inl (0, 0)) = 3 := by change K₁ 0 0 = 3; norm_num [K₁]
    linarith
  · have hdot : gainStack K₁ K₂ ⬝ᵥ exampleBarA₀ *ᵥ gainStack K₁ K₂ = 0 := by
      have hkx : fromBlocks K₁ (0 : Matrix (Fin 2) (Fin 2) ℝ) (0 : Matrix (Fin 2) (Fin 2) ℝ) K₂ *ᵥ
          examplex₀Block = 0 := by
        ext (i | i) <;> fin_cases i <;>
          norm_num [K₁, K₂, examplex₀Block, examplex₀, fromBlocks_mulVec, mulVec, dotProduct]
      rw [exampleBarA₀, exampleX₀,
        gainStack_dotProduct_kroneckerSysMatOfBlocks_vecMulVec examplex₀Block
          exampleΥ₀_posDef.isHermitian.isSymm K₁ K₂, hkx]
      simp
    exact exampleBarA₀_posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using hdot)

/-- Regularization restores invertibility: for every `Rbar.PosDef`, `alg1Matrix exampleBarA₀ Rbar`
is positive definite and invertible. -/
theorem exampleAlg1Matrix₀_posDef {Rbar : Matrix ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2))
    ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℝ} (hR : Rbar.PosDef) :
    (alg1Matrix exampleBarA₀ Rbar).PosDef ∧ IsUnit (alg1Matrix exampleBarA₀ Rbar) :=
  ⟨alg1Matrix_posDef exampleBarA₀ hR, alg1Matrix_isUnit exampleBarA₀ hR⟩

/-- Every forward Riccati iterate of the 4D benchmark system is positive definite for any feedback
gain sequence `K`. -/
theorem exampleForwardRiccati_posDef (K : ℕ → Matrix (Fin 4) (Fin 4) ℝ) (k : ℕ) :
    (forwardRiccatiFromScalar exampleA exampleB exampleQ exampleR K exampleDelta k).PosDef :=
  forwardRiccatiFromScalar_posDef K exampleDelta_pos exampleQ_posDef exampleR_posSemidef k

/-- Closed-form check at step `k = 1` with zero feedback `K = 0`:
`forwardRiccatiFromScalar ... 1 = 1 + 2 • (exampleAᵀ * exampleA)`. -/
theorem exampleForwardRiccati_one_zeroGain :
    forwardRiccatiFromScalar exampleA exampleB exampleQ exampleR (fun _ ↦ 0) exampleDelta 1 =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) + (2 : ℝ) • (exampleAᵀ * exampleA) := by
  rw [forwardRiccatiFromScalar_def, forwardRiccati_succ, forwardRiccati_zero, riccatiStep_def]
  simp [exampleQ, exampleR, exampleDelta]

end NumericalExample

end Papers.arxiv_2409_04144
