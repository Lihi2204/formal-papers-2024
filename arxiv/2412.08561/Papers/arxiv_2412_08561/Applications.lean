module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chengchang Liu, Luo Luo, John C. S. Lui, "An Enhanced Levenberg--Marquardt Method via Gram
Reduction", arXiv:2412.08561 (v1), https://arxiv.org/abs/2412.08561. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2412_08561.Complexity
public import Papers.arxiv_2412_08561.LocalConvergence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5 Applications and Joint Intended-Domain Instantiations

This module formalizes the mathematical models from Section 5 (`\label{sec:exp}`) of
`main.tex` (`arXiv:2412.08561v1`) together with a genuine nonlinear
intended-domain witness jointly satisfying all global, complexity, and local convergence hypotheses:

1. **Chandrasekhar H-equation** (`Section \ref{sec:H-eq}`): `chandrasekharDenom`, `chandrasekharH`,
   positivity of denominators on the unit cube for `0 ≤ c < 2` and positive quadrature weights,
   Fréchet differentiability, and a concrete `N = 2`, `c = 1 - 10⁻¹⁰` benchmark evaluation.
2. **Non-convex regularized logistic regression** (`Section \ref{sec:nc-logit}`):
   `nonconvexLogitObj`, `nonconvexLogitMap`, exact gradient equality `∇ f = F`, and bounded
   Lipschitz Jacobian `HasBoundedLipJacobian` for arbitrary sample data `(a_i, b_i)` and
   regularization `λ`.
3. **Nonlinear joint intended-domain witness**: `arctanMap`, proving `HasBoundedLipJacobian` with
   `(L₁, L₂) = (1, 1)`, `HasCubicGrowth` with `M = 1`, `IsNonDegenerateSolution` at `x* = 0` with
   `μ = 1`, and jointly instantiating the global iteration bound, optimal-period flop complexity,
   and local superlinear convergence theorem on `arctanMap 2`.

## Main declarations

- **Chandrasekhar H-equation**: `Papers.arxiv_2412_08561.chandrasekharDenom`,
  `chandrasekharDenom_def`, `Papers.arxiv_2412_08561.chandrasekharH`, `chandrasekharH_def`,
  `chandrasekharH_apply`, `chandrasekharH_eq_zero_iff`,
  `chandrasekharDenom_ge_of_mem_unitCube`, `chandrasekharDenom_pos_of_mem_unitCube`,
  `differentiableAt_chandrasekharH`, `differentiableAt_chandrasekharH_of_mem_unitCube`,
  `chandrasekharH_benchmark`.
- **Non-convex regularized logistic regression**:
  `Papers.arxiv_2412_08561.nonconvexLogitObj`, `nonconvexLogitObj_def`,
  `Papers.arxiv_2412_08561.nonconvexLogitMap`, `nonconvexLogitMap_def`,
  `hasGradientAt_nonconvexLogitObj`, `gradient_nonconvexLogitObj_eq`,
  `hasBoundedLipJacobian_nonconvexLogitMap`.
- **Joint intended-domain witness**: `Papers.arxiv_2412_08561.arctanMap`, `arctanMap_def`,
  `arctanMap_apply`, `arctanMap_zero`, `jacobian_arctanMap`,
  `hasBoundedLipJacobian_arctanMap`, `hasCubicGrowth_arctanMap`,
  `isNonDegenerateSolution_arctanMap_zero`, `arctanMap_uniform_optimal_complexity`,
  `arctanMap2_joint_convergence`.

## Source correspondence

- `main.tex:635-659` (Section 5.1):
  `chandrasekharDenom`, `chandrasekharH`, `chandrasekharDenom_pos_of_mem_unitCube`,
  `differentiableAt_chandrasekharH_of_mem_unitCube`, `chandrasekharH_benchmark`.
- `main.tex:662-676` (Section 5.2):
  `nonconvexLogitObj`, `nonconvexLogitMap`, `hasGradientAt_nonconvexLogitObj`,
  `gradient_nonconvexLogitObj_eq`, `hasBoundedLipJacobian_nonconvexLogitMap`.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2412_08561

private lemma toLp_eq_sum_basisFun {d : ℕ} (w : Fin d → ℝ) :
    (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)) =
      ∑ i : Fin d, w i • EuclideanSpace.basisFun (Fin d) ℝ i :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (WithLp.toLp 2 w)).symm

/-! ### Section 5.1: Chandrasekhar H-Equation -/

section Chandrasekhar

variable {N : ℕ}

/-- Integral-discretization denominator in the Chandrasekhar H-equation:
`1 - (c / (2 * N)) * ∑ j, μ_i * x_j / (μ_i + μ_j)`. -/
@[expose] noncomputable def chandrasekharDenom
    (c : ℝ) (μ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) : ℝ :=
  1 - (c / (2 * (N : ℝ))) * ∑ j : Fin N, (μ i * x.ofLp j) / (μ i + μ j)

/-- Definitional unfolding of `chandrasekharDenom`. -/
lemma chandrasekharDenom_def
    (c : ℝ) (μ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    chandrasekharDenom c μ x i =
      1 - (c / (2 * (N : ℝ))) * ∑ j : Fin N, (μ i * x.ofLp j) / (μ i + μ j) := rfl

/-- Discrete Chandrasekhar H-equation residual map `F : ℝ^N → ℝ^N` with
`F_i(x) = x_i - (1 - (c / (2 * N)) * ∑ j, μ_i * x_j / (μ_i + μ_j))⁻¹`. -/
@[expose] noncomputable def chandrasekharH
    (c : ℝ) (μ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ x.ofLp i - (chandrasekharDenom c μ x i)⁻¹)

/-- Definitional unfolding of `chandrasekharH`. -/
lemma chandrasekharH_def
    (c : ℝ) (μ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    chandrasekharH c μ x =
      WithLp.toLp 2 (fun i ↦ x.ofLp i - (chandrasekharDenom c μ x i)⁻¹) := rfl

@[simp]
lemma chandrasekharH_apply
    (c : ℝ) (μ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (chandrasekharH c μ x).ofLp i = x.ofLp i - (chandrasekharDenom c μ x i)⁻¹ := rfl

/-- Fixed-point characterization of roots of the Chandrasekhar H-equation. -/
theorem chandrasekharH_eq_zero_iff
    {c : ℝ} {μ : Fin N → ℝ} {x : EuclideanSpace ℝ (Fin N)} :
    chandrasekharH c μ x = 0 ↔ ∀ i : Fin N, x.ofLp i = (chandrasekharDenom c μ x i)⁻¹ := by
  constructor
  · intro h i
    have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin N) ↦ v.ofLp i) h
    rw [chandrasekharH_apply] at hi
    exact sub_eq_zero.mp hi
  · intro h
    ext i
    rw [chandrasekharH_apply, h i, sub_self]
    rfl

/-- Lower bound `1 - c / 2 ≤ chandrasekharDenom c μ x i` on `[0, 1]^N` whenever `0 ≤ c` and
every weight `μ j` is positive. -/
theorem chandrasekharDenom_ge_of_mem_unitCube
    {c : ℝ} (hc : 0 ≤ c) {μ : Fin N → ℝ} (hμ : ∀ j, 0 < μ j)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ j, x.ofLp j ∈ Set.Icc (0 : ℝ) 1) (i : Fin N) :
    1 - c / 2 ≤ chandrasekharDenom c μ x i := by
  rw [chandrasekharDenom_def]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
    linarith
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hterm : ∀ j : Fin N, (μ i * x.ofLp j) / (μ i + μ j) ≤ 1 := by
      intro j
      have hμi : 0 < μ i := hμ i
      have hμj : 0 < μ j := hμ j
      have hden : 0 < μ i + μ j := by linarith
      rw [div_le_one hden]
      have hx_le : x.ofLp j ≤ 1 := (hx j).2
      have hmul : μ i * x.ofLp j ≤ μ i * 1 := mul_le_mul_of_nonneg_left hx_le hμi.le
      linarith
    have hsum : ∑ j : Fin N, (μ i * x.ofLp j) / (μ i + μ j) ≤ (N : ℝ) := by
      calc
        ∑ j : Fin N, (μ i * x.ofLp j) / (μ i + μ j)
          ≤ ∑ _j : Fin N, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (N : ℝ) := by simp
    have hprod : (c / (2 * (N : ℝ))) * ∑ j : Fin N, (μ i * x.ofLp j) / (μ i + μ j) ≤ c / 2 := by
      calc
        (c / (2 * (N : ℝ))) * ∑ j : Fin N, (μ i * x.ofLp j) / (μ i + μ j)
          ≤ (c / (2 * (N : ℝ))) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = c / 2 := by field_simp [hN_pos.ne']
    linarith

/-- Strict positivity of every Chandrasekhar H-equation denominator on `[0, 1]^N` whenever
`0 ≤ c < 2` and all weights `μ j` are positive. -/
theorem chandrasekharDenom_pos_of_mem_unitCube
    {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c < 2) {μ : Fin N → ℝ} (hμ : ∀ j, 0 < μ j)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ j, x.ofLp j ∈ Set.Icc (0 : ℝ) 1) (i : Fin N) :
    0 < chandrasekharDenom c μ x i := by
  have hge := chandrasekharDenom_ge_of_mem_unitCube hc0 hμ hx i
  linarith

/-- The Chandrasekhar H-equation residual map is Fréchet-differentiable at every point `x` where
all denominators `chandrasekharDenom c μ x i` are nonzero. -/
theorem differentiableAt_chandrasekharH
    (c : ℝ) (μ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin N))
    (hden : ∀ i : Fin N, chandrasekharDenom c μ x i ≠ 0) :
    DifferentiableAt ℝ (chandrasekharH c μ) x := by
  let proj : Fin N → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) := fun j ↦ EuclideanSpace.proj j
  have hcoord : ∀ i : Fin N,
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦
        y.ofLp i - (chandrasekharDenom c μ y i)⁻¹) x := by
    intro i
    have hproj : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin N) ↦ y.ofLp i) x :=
      (proj i).differentiableAt
    have hsum : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin N) ↦
          ∑ j : Fin N, (μ i / (μ i + μ j)) * y.ofLp j) x := by
      refine DifferentiableAt.fun_sum fun j _ ↦ ?_
      exact ((proj j).differentiableAt).const_mul _
    have hdenom_eq : (fun y : EuclideanSpace ℝ (Fin N) ↦ chandrasekharDenom c μ y i) =
        fun y ↦ 1 - (c / (2 * (N : ℝ))) * ∑ j : Fin N, (μ i / (μ i + μ j)) * y.ofLp j := by
      funext y
      rw [chandrasekharDenom_def]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hdenom_diff : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin N) ↦ chandrasekharDenom c μ y i) x := by
      rw [hdenom_eq]
      exact (differentiableAt_const _).sub (hsum.const_mul _)
    exact hproj.sub (hdenom_diff.inv (hden i))
  have hsum_eq : chandrasekharH c μ = fun y ↦
      ∑ i : Fin N, (y.ofLp i - (chandrasekharDenom c μ y i)⁻¹) •
        EuclideanSpace.basisFun (Fin N) ℝ i := by
    funext y
    exact toLp_eq_sum_basisFun (fun i ↦ y.ofLp i - (chandrasekharDenom c μ y i)⁻¹)
  rw [hsum_eq]
  exact DifferentiableAt.fun_sum fun i _ ↦ (hcoord i).smul_const _

/-- On `[0, 1]^N`, the Chandrasekhar H-equation map is Fréchet-differentiable whenever `0 ≤ c < 2`
and all weights `μ j` are positive. -/
theorem differentiableAt_chandrasekharH_of_mem_unitCube
    {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c < 2) {μ : Fin N → ℝ} (hμ : ∀ j, 0 < μ j)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ j, x.ofLp j ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableAt ℝ (chandrasekharH c μ) x :=
  differentiableAt_chandrasekharH c μ x fun i ↦
    (chandrasekharDenom_pos_of_mem_unitCube hc0 hc2 hμ hx i).ne'

/-- Concrete non-degenerate benchmark for the Chandrasekhar H-equation (`N = 2`,
`c = 1 - 10⁻¹⁰`, `μ = ![1/4, 3/4]`): `chandrasekharH` is differentiable at `x = 0` with nonzero
residual `‖chandrasekharH c μ 0‖² = 2`. -/
theorem chandrasekharH_benchmark :
    let c : ℝ := 1 - 1 / 10 ^ 10
    let μ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    DifferentiableAt ℝ (chandrasekharH c μ) 0 ∧
      ‖chandrasekharH c μ 0‖ ^ 2 = 2 := by
  dsimp only
  set c : ℝ := 1 - 1 / 10 ^ 10
  set μ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  have hμ : ∀ j : Fin 2, 0 < μ j := by
    intro j
    fin_cases j
    · dsimp [μ]; norm_num
    · dsimp [μ]; norm_num
  have hx0 : ∀ j : Fin 2, (0 : EuclideanSpace ℝ (Fin 2)).ofLp j ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦
    ⟨le_rfl, zero_le_one⟩
  have hdiff : DifferentiableAt ℝ (chandrasekharH c μ) 0 :=
    differentiableAt_chandrasekharH_of_mem_unitCube
      (by norm_num [c]) (by norm_num [c]) hμ hx0
  have hval : chandrasekharH c μ 0 = WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 : ℝ)) := by
    ext i
    rw [chandrasekharH_apply, chandrasekharDenom_def]
    simp
  refine ⟨hdiff, ?_⟩
  rw [hval, EuclideanSpace.real_norm_sq_eq]
  simp

end Chandrasekhar

/-! ### Section 5.2: Non-Convex Regularized Logistic Regression -/

section NonconvexLogistic

/-- Non-convex regularized logistic regression objective:
`f(x) = (1/n) ∑_{i=1}^n ln(1 + exp(-b_i ⟨a_i, x⟩)) + λ ∑_{p=1}^d x_p^2 / (1 + x_p^2)`. -/
@[expose] noncomputable def nonconvexLogitObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + Real.exp (-(b i * ⟪a i, x⟫_ℝ))) +
    lam * ∑ p : Fin d, (x.ofLp p) ^ 2 / (1 + (x.ofLp p) ^ 2)

/-- Definitional unfolding of `nonconvexLogitObj`. -/
lemma nonconvexLogitObj_def {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonconvexLogitObj a b lam x =
      (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + Real.exp (-(b i * ⟪a i, x⟫_ℝ))) +
        lam * ∑ p : Fin d, (x.ofLp p) ^ 2 / (1 + (x.ofLp p) ^ 2) := rfl

/-- Gradient map `F(x) = ∇ f(x)` for non-convex regularized logistic regression:
`F(x) = (1/n) ∑_i (-b_i / (1 + exp(b_i ⟨a_i, x⟩))) • a_i + λ ∑_p (2 x_p / (1 + x_p²)²) e_p`. -/
@[expose] noncomputable def nonconvexLogitMap {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / (n : ℝ)) • ∑ i : Fin n, (-b i / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i +
    lam • ∑ p : Fin d,
      (2 * x.ofLp p / (1 + (x.ofLp p) ^ 2) ^ 2) • EuclideanSpace.basisFun (Fin d) ℝ p

/-- Definitional unfolding of `nonconvexLogitMap`. -/
lemma nonconvexLogitMap_def {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonconvexLogitMap a b lam x =
      (1 / (n : ℝ)) • ∑ i : Fin n, (-b i / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • a i +
        lam • ∑ p : Fin d,
          (2 * x.ofLp p / (1 + (x.ofLp p) ^ 2) ^ 2) • EuclideanSpace.basisFun (Fin d) ℝ p :=
  rfl

private lemma hasDerivAt_log_one_add_exp_neg (c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-(c * t))))
      (-c / (1 + Real.exp (c * s))) s := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have hmul : HasDerivAt (fun t : ℝ ↦ c * t) (c * 1) s := HasDerivAt.const_mul c hid
  have hneg : HasDerivAt (fun t : ℝ ↦ -(c * t)) (-(c * 1)) s := HasDerivAt.neg hmul
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(c * t)))
      (Real.exp (-(c * s)) * -(c * 1)) s := HasDerivAt.exp hneg
  have h1p : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-(c * t)))
      (Real.exp (-(c * s)) * -(c * 1)) s := HasDerivAt.const_add (1 : ℝ) hexp
  have hpos : 0 < 1 + Real.exp (-(c * s)) := by positivity
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-(c * t))))
      ((Real.exp (-(c * s)) * -(c * 1)) / (1 + Real.exp (-(c * s)))) s :=
    HasDerivAt.log h1p hpos.ne'
  refine hlog.congr_deriv ?_
  have hmul_exp : Real.exp (c * s) * Real.exp (-(c * s)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hden1 : 1 + Real.exp (-(c * s)) ≠ 0 := hpos.ne'
  have hden2 : 1 + Real.exp (c * s) ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2]
  calc
    Real.exp (-(c * s)) * -(c * 1) * (1 + Real.exp (c * s))
      = (-c) * (Real.exp (-(c * s)) + Real.exp (c * s) * Real.exp (-(c * s))) := by ring
    _ = (-c) * (Real.exp (-(c * s)) + 1) := by rw [hmul_exp]
    _ = -c * (1 + Real.exp (-(c * s))) := by ring

private lemma hasDerivAt_sq_div_one_add_sq (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ u ^ 2 / (1 + u ^ 2)) (2 * t / (1 + t ^ 2) ^ 2) t := by
  have hnum : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
    have h := hasDerivAt_pow 2 t
    simpa using h
  have hden : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := HasDerivAt.const_add (1 : ℝ) hnum
  have hne : 1 + t ^ 2 ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun u : ℝ ↦ u ^ 2 / (1 + u ^ 2))
      ((2 * t * (1 + t ^ 2) - t ^ 2 * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
    hnum.div hden hne
  refine hdiv.congr_deriv ?_
  ring

/-- The non-convex regularized logistic regression objective has gradient equal to
`nonconvexLogitMap a b lam x` at every `x`. -/
theorem hasGradientAt_nonconvexLogitObj {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (nonconvexLogitObj a b lam) (nonconvexLogitMap a b lam x) x := by
  let proj : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun p ↦ EuclideanSpace.proj p
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm1 : ∀ i : Fin n,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log (1 + Real.exp (-(b i * ⟪a i, y⟫_ℝ))))
        ((-b i / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • innerSL ℝ (a i)) x := by
    intro i
    have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, y⟫_ℝ) (innerSL ℝ (a i)) x :=
      (innerSL ℝ (a i)).hasFDerivAt
    exact (hasDerivAt_log_one_add_exp_neg (b i) ⟪a i, x⟫_ℝ).comp_hasFDerivAt x hinner
  have hsum1 :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          (1 / (n : ℝ)) * ∑ i : Fin n, Real.log (1 + Real.exp (-(b i * ⟪a i, y⟫_ℝ))))
        ((1 / (n : ℝ)) • ∑ i : Fin n,
          (-b i / (1 + Real.exp (b i * ⟪a i, x⟫_ℝ))) • innerSL ℝ (a i)) x := by
    exact (HasFDerivAt.fun_sum fun i _ ↦ hterm1 i).const_mul (1 / (n : ℝ))
  have hterm2 : ∀ p : Fin d,
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (y.ofLp p) ^ 2 / (1 + (y.ofLp p) ^ 2))
        ((2 * x.ofLp p / (1 + (x.ofLp p) ^ 2) ^ 2) • proj p) x := by
    intro p
    exact (hasDerivAt_sq_div_one_add_sq (x.ofLp p)).comp_hasFDerivAt x (proj p).hasFDerivAt
  have hsum2 :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          lam * ∑ p : Fin d, (y.ofLp p) ^ 2 / (1 + (y.ofLp p) ^ 2))
        (lam • ∑ p : Fin d, (2 * x.ofLp p / (1 + (x.ofLp p) ^ 2) ^ 2) • proj p) x := by
    exact (HasFDerivAt.fun_sum fun p _ ↦ hterm2 p).const_mul lam
  have hadd := hsum1.add hsum2
  refine hadd.congr_fderiv ?_
  ext1 v
  rw [nonconvexLogitMap_def]
  simp only [add_apply, smul_apply, sum_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real]
  congr 1
  · congr 1
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real]
  · congr 1
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.basisFun_inner]
    rfl

/-- Exact gradient identity `gradient (nonconvexLogitObj a b lam) x = nonconvexLogitMap a b lam x`
for the non-convex regularized logistic regression objective. -/
theorem gradient_nonconvexLogitObj_eq {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (nonconvexLogitObj a b lam) x = nonconvexLogitMap a b lam x :=
  (hasGradientAt_nonconvexLogitObj a b lam x).gradient

private noncomputable def logitSig (b s : ℝ) : ℝ :=
  -b / (1 + Real.exp (b * s))

private noncomputable def logitSigDeriv (b s : ℝ) : ℝ :=
  b ^ 2 * Real.exp (b * s) / (1 + Real.exp (b * s)) ^ 2

private lemma hasDerivAt_logitSig (b s : ℝ) :
    HasDerivAt (logitSig b) (logitSigDeriv b s) s := by
  have hid : HasDerivAt (fun t : ℝ ↦ t) 1 s := hasDerivAt_id s
  have hmul : HasDerivAt (fun t : ℝ ↦ b * t) (b * 1) s := HasDerivAt.const_mul b hid
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (b * t)) (Real.exp (b * s) * (b * 1)) s :=
    HasDerivAt.exp hmul
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (b * t)) (Real.exp (b * s) * (b * 1)) s :=
    HasDerivAt.const_add (1 : ℝ) hexp
  have hne : 1 + Real.exp (b * s) ≠ 0 := by positivity
  have hdiv : HasDerivAt (fun t : ℝ ↦ -b / (1 + Real.exp (b * t)))
      ((0 * (1 + Real.exp (b * s)) - (-b) * (Real.exp (b * s) * (b * 1))) /
        (1 + Real.exp (b * s)) ^ 2) s :=
    (hasDerivAt_const s (-b)).div hden hne
  refine hdiv.congr_deriv ?_
  dsimp [logitSigDeriv]
  ring

private lemma abs_logitSigDeriv_le (b s : ℝ) : |logitSigDeriv b s| ≤ b ^ 2 / 4 := by
  have hnn : 0 ≤ logitSigDeriv b s := by
    dsimp [logitSigDeriv]
    positivity
  rw [abs_of_nonneg hnn]
  have h4 : 4 * Real.exp (b * s) ≤ (1 + Real.exp (b * s)) ^ 2 := by
    nlinarith [sq_nonneg (1 - Real.exp (b * s))]
  have hden : 0 < (1 + Real.exp (b * s)) ^ 2 := by positivity
  rw [logitSigDeriv, div_le_div_iff₀ hden (by norm_num)]
  nlinarith [sq_nonneg b]

private lemma abs_logitSigDeriv_sub_le (b s t : ℝ) :
    |logitSigDeriv b s - logitSigDeriv b t| ≤ (|b| ^ 3 / 4) * |s - t| := by
  let q : ℝ → ℝ := fun u ↦ Real.exp u / (1 + Real.exp u) ^ 2
  let q' : ℝ → ℝ := fun u ↦ Real.exp u * (1 - Real.exp u) / (1 + Real.exp u) ^ 3
  have hq : ∀ u : ℝ, HasDerivAt q (q' u) u := by
    intro u
    have hnum : HasDerivAt Real.exp (Real.exp u) u := Real.hasDerivAt_exp u
    have h1p : HasDerivAt (fun z : ℝ ↦ 1 + Real.exp z) (Real.exp u) u :=
      HasDerivAt.const_add (1 : ℝ) hnum
    have hden : HasDerivAt (fun z : ℝ ↦ (1 + Real.exp z) ^ 2)
        (2 * (1 + Real.exp u) ^ 1 * Real.exp u) u :=
      HasDerivAt.pow h1p 2
    have hne : (1 + Real.exp u) ^ 2 ≠ 0 := by positivity
    have hdiv := hnum.div hden hne
    refine hdiv.congr_deriv ?_
    have h1 : 1 + Real.exp u ≠ 0 := by positivity
    dsimp [q']
    field_simp [h1]
    ring
  have hq'_bound : ∀ u : ℝ, ‖q' u‖ ≤ (1 / 4 : ℝ) := by
    intro u
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (1 + Real.exp u) ^ 3),
      div_le_iff₀ (by positivity : 0 < (1 + Real.exp u) ^ 3)]
    have h4 : 4 * Real.exp u ≤ (1 + Real.exp u) ^ 2 := by
      nlinarith [sq_nonneg (1 - Real.exp u)]
    have habs : |1 - Real.exp u| ≤ 1 + Real.exp u := by
      rw [abs_le]
      constructor <;> linarith [Real.exp_pos u]
    have hexp_nn : 0 ≤ Real.exp u := (Real.exp_pos u).le
    rw [abs_mul, abs_of_nonneg hexp_nn]
    calc
      Real.exp u * |1 - Real.exp u| = (4 * Real.exp u) * |1 - Real.exp u| * (1 / 4) := by ring
      _ ≤ (1 + Real.exp u) ^ 2 * (1 + Real.exp u) * (1 / 4) := by gcongr
      _ = (1 / 4) * (1 + Real.exp u) ^ 3 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (hq u).differentiableAt) (fun u _ ↦ by rw [(hq u).deriv]; exact hq'_bound u)
    convex_univ (Set.mem_univ (b * t)) (Set.mem_univ (b * s))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hdiff : logitSigDeriv b s - logitSigDeriv b t = b ^ 2 * (q (b * s) - q (b * t)) := by
    simp [logitSigDeriv, q]
    ring
  rw [hdiff, abs_mul, abs_sq, ← sq_abs b]
  calc
    |b| ^ 2 * |q (b * s) - q (b * t)| ≤ |b| ^ 2 * ((1 / 4) * |b * s - b * t|) :=
      mul_le_mul_of_nonneg_left hmvt (sq_nonneg _)
    _ = |b| ^ 2 * ((1 / 4) * (|b| * |s - t|)) := by rw [← mul_sub, abs_mul]
    _ = (|b| ^ 3 / 4) * |s - t| := by ring

private noncomputable def ncRegDeriv (t : ℝ) : ℝ :=
  2 * t / (1 + t ^ 2) ^ 2

private noncomputable def ncRegSecond (t : ℝ) : ℝ :=
  2 * (1 - 3 * t ^ 2) / (1 + t ^ 2) ^ 3

private noncomputable def ncRegThird (t : ℝ) : ℝ :=
  24 * t * (t ^ 2 - 1) / (1 + t ^ 2) ^ 4

private lemma hasDerivAt_ncRegDeriv (t : ℝ) :
    HasDerivAt ncRegDeriv (ncRegSecond t) t := by
  have hid : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
  have hnum : HasDerivAt (fun u : ℝ ↦ 2 * u) (2 * 1) t := HasDerivAt.const_mul 2 hid
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
    have h : HasDerivAt (fun u : ℝ ↦ u ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    simpa using h
  have h1p : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := HasDerivAt.const_add (1 : ℝ) hsq
  have hden : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2) ^ 2)
      (2 * (1 + t ^ 2) ^ 1 * (2 * t)) t :=
    HasDerivAt.pow h1p 2
  have hne : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
  have hdiv := hnum.div hden hne
  refine hdiv.congr_deriv ?_
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  dsimp [ncRegSecond]
  field_simp [h1]
  ring

private lemma hasDerivAt_ncRegSecond (t : ℝ) :
    HasDerivAt ncRegSecond (ncRegThird t) t := by
  have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
    have h : HasDerivAt (fun u : ℝ ↦ u ^ 2) ((2 : ℕ) * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    simpa using h
  have h3sq : HasDerivAt (fun u : ℝ ↦ 3 * u ^ 2) (3 * (2 * t)) t := HasDerivAt.const_mul 3 hsq
  have h1m : HasDerivAt (fun u : ℝ ↦ 1 - 3 * u ^ 2) (-(3 * (2 * t))) t :=
    HasDerivAt.const_sub 1 h3sq
  have hnum : HasDerivAt (fun u : ℝ ↦ 2 * (1 - 3 * u ^ 2)) (2 * -(3 * (2 * t))) t :=
    HasDerivAt.const_mul 2 h1m
  have h1p : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := HasDerivAt.const_add (1 : ℝ) hsq
  have hden : HasDerivAt (fun u : ℝ ↦ (1 + u ^ 2) ^ 3)
      (3 * (1 + t ^ 2) ^ 2 * (2 * t)) t :=
    HasDerivAt.pow h1p 3
  have hne : (1 + t ^ 2) ^ 3 ≠ 0 := by positivity
  have hdiv := hnum.div hden hne
  refine hdiv.congr_deriv ?_
  have h1 : 1 + t ^ 2 ≠ 0 := by positivity
  dsimp [ncRegThird]
  field_simp [h1]
  ring

private lemma abs_ncRegSecond_le (t : ℝ) : |ncRegSecond t| ≤ 2 := by
  rw [ncRegSecond, abs_div, abs_of_pos (by positivity : 0 < (1 + t ^ 2) ^ 3),
    div_le_iff₀ (by positivity : 0 < (1 + t ^ 2) ^ 3)]
  have habs : |2 * (1 - 3 * t ^ 2)| ≤ 2 * (1 + t ^ 2) ^ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  exact habs

private lemma abs_ncRegSecond_sub_le (s t : ℝ) :
    |ncRegSecond s - ncRegSecond t| ≤ 12 * |s - t| := by
  have hbound : ∀ u : ℝ, ‖ncRegThird u‖ ≤ (12 : ℝ) := by
    intro u
    rw [Real.norm_eq_abs, ncRegThird, abs_div,
      abs_of_pos (by positivity : 0 < (1 + u ^ 2) ^ 4),
      div_le_iff₀ (by positivity : 0 < (1 + u ^ 2) ^ 4)]
    have h2u : 2 * |u| ≤ 1 + u ^ 2 := by
      nlinarith [sq_nonneg (|u| - 1), sq_abs u]
    have hu2 : |u ^ 2 - 1| ≤ 1 + u ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg u]
    have hge1 : 1 ≤ (1 + u ^ 2) ^ 2 := by
      nlinarith [sq_nonneg u]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 24)]
    calc
      24 * |u| * |u ^ 2 - 1| = 12 * (2 * |u|) * |u ^ 2 - 1| := by ring
      _ ≤ 12 * (1 + u ^ 2) * (1 + u ^ 2) := by gcongr
      _ = 12 * (1 + u ^ 2) ^ 2 * 1 := by ring
      _ ≤ 12 * (1 + u ^ 2) ^ 2 * (1 + u ^ 2) ^ 2 := by gcongr
      _ = 12 * (1 + u ^ 2) ^ 4 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ (hasDerivAt_ncRegSecond u).differentiableAt)
    (fun u _ ↦ by rw [(hasDerivAt_ncRegSecond u).deriv]; exact hbound u)
    convex_univ (Set.mem_univ t) (Set.mem_univ s)
  simpa only [Real.norm_eq_abs] using hmvt

/-- The non-convex regularized logistic regression gradient map `F = ∇ f` has a bounded
Lipschitz Jacobian on all of `ℝ^d`, with explicit constants
`L₁ = (1/n) ∑_i (b_i² / 4) ‖a_i‖² + 2 |λ|` and `L₂ = (1/n) ∑_i (|b_i|³ / 4) ‖a_i‖³ + 12 |λ|`. -/
theorem hasBoundedLipJacobian_nonconvexLogitMap {n d : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) (lam : ℝ) :
    HasBoundedLipJacobian (nonconvexLogitMap a b lam)
      ((1 / (n : ℝ)) * ∑ i : Fin n, (b i ^ 2 / 4) * ‖a i‖ ^ 2 + |lam| * 2)
      ((1 / (n : ℝ)) * ∑ i : Fin n, (|b i| ^ 3 / 4) * ‖a i‖ ^ 3 + |lam| * 12) := by
  let proj : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun p ↦ EuclideanSpace.proj p
  let rank1 : Fin n → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun i ↦ (innerSL ℝ (a i)).smulRight (a i)
  have hrank1_norm : ∀ i, ‖rank1 i‖ ≤ ‖a i‖ ^ 2 := by
    intro i
    refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ ?_
    simp only [rank1, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
      Real.norm_eq_abs]
    calc
      |⟪a i, v⟫_ℝ| * ‖a i‖ ≤ (‖a i‖ * ‖v‖) * ‖a i‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm (a i) v) (norm_nonneg _)
      _ = ‖a i‖ ^ 2 * ‖v‖ := by ring
  let jacMap : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun x ↦
      (1 / (n : ℝ)) • ∑ i : Fin n, logitSigDeriv (b i) ⟪a i, x⟫_ℝ • rank1 i +
        lam • Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.diagonal (fun p : Fin d ↦ ncRegSecond (x.ofLp p)))
  have hfderiv : ∀ x, HasFDerivAt (nonconvexLogitMap a b lam) (jacMap x) x := by
    intro x
    have hlog_i : ∀ i : Fin n,
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin d) ↦ (-b i / (1 + Real.exp (b i * ⟪a i, y⟫_ℝ))) • a i)
          (logitSigDeriv (b i) ⟪a i, x⟫_ℝ • rank1 i) x := by
      intro i
      have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪a i, y⟫_ℝ)
          (innerSL ℝ (a i)) x := (innerSL ℝ (a i)).hasFDerivAt
      have hcomp := (hasDerivAt_logitSig (b i) ⟪a i, x⟫_ℝ).comp_hasFDerivAt x hinner
      have hsmul := hcomp.smul_const (a i)
      refine hsmul.congr_fderiv ?_
      ext1 v
      simp [rank1, logitSigDeriv, mul_smul]
    have hsum1 :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            (1 / (n : ℝ)) • ∑ i : Fin n, (-b i / (1 + Real.exp (b i * ⟪a i, y⟫_ℝ))) • a i)
          ((1 / (n : ℝ)) • ∑ i : Fin n, logitSigDeriv (b i) ⟪a i, x⟫_ℝ • rank1 i) x :=
      (HasFDerivAt.fun_sum fun i _ ↦ hlog_i i).const_smul (1 / (n : ℝ))
    have hreg_p : ∀ p : Fin d,
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            (2 * y.ofLp p / (1 + (y.ofLp p) ^ 2) ^ 2) •
              EuclideanSpace.basisFun (Fin d) ℝ p)
          ((ncRegSecond (x.ofLp p) • proj p).smulRight
            (EuclideanSpace.basisFun (Fin d) ℝ p)) x := by
      intro p
      have hcomp := (hasDerivAt_ncRegDeriv (x.ofLp p)).comp_hasFDerivAt x (proj p).hasFDerivAt
      exact hcomp.smul_const _
    have hsum2 :
        HasFDerivAt
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            lam • ∑ p : Fin d,
              (2 * y.ofLp p / (1 + (y.ofLp p) ^ 2) ^ 2) •
                EuclideanSpace.basisFun (Fin d) ℝ p)
          (lam • Matrix.toEuclideanCLM (𝕜 := ℝ)
            (Matrix.diagonal (fun p : Fin d ↦ ncRegSecond (x.ofLp p)))) x := by
      have hraw :
          HasFDerivAt
            (fun y : EuclideanSpace ℝ (Fin d) ↦
              lam • ∑ p : Fin d,
                (2 * y.ofLp p / (1 + (y.ofLp p) ^ 2) ^ 2) •
                  EuclideanSpace.basisFun (Fin d) ℝ p)
            (lam • ∑ p : Fin d,
              (ncRegSecond (x.ofLp p) • proj p).smulRight
                (EuclideanSpace.basisFun (Fin d) ℝ p)) x :=
        (HasFDerivAt.fun_sum fun p _ ↦ hreg_p p).const_smul lam
      refine hraw.congr_fderiv ?_
      congr 1
      ext1 v
      ext p
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, smul_eq_mul, proj,
        EuclideanSpace.proj, PiLp.proj_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
      have hsum_comp :
          (∑ q : Fin d, (ncRegSecond (x.ofLp q) * v.ofLp q) •
            EuclideanSpace.basisFun (Fin d) ℝ q).ofLp p =
          ncRegSecond (x.ofLp p) * v.ofLp p := by
        rw [← toLp_eq_sum_basisFun (fun q ↦ ncRegSecond (x.ofLp q) * v.ofLp q)]
      simpa only [mul_comm] using hsum_comp
    have hadd : HasFDerivAt (nonconvexLogitMap a b lam) (jacMap x) x := by
      convert hsum1.add hsum2
      ext y i
      rfl
    exact hadd
  refine ⟨fun x ↦ (hfderiv x).differentiableAt, ?_, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · intro x
    rw [norm_jacobian, (hfderiv x).fderiv]
    have h1 : ‖(1 / (n : ℝ)) • ∑ i : Fin n, logitSigDeriv (b i) ⟪a i, x⟫_ℝ • rank1 i‖ ≤
        (1 / (n : ℝ)) * ∑ i : Fin n, (b i ^ 2 / 4) * ‖a i‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (abs_logitSigDeriv_le (b i) _) (hrank1_norm i) (norm_nonneg _)
        (by positivity)
    have h2 : ‖lam • Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.diagonal (fun p : Fin d ↦ ncRegSecond (x.ofLp p)))‖ ≤
        |lam| * 2 := by
      rw [norm_smul, Real.norm_eq_abs, Matrix.l2_opNorm_toEuclideanCLM,
        Matrix.l2_opNorm_diagonal]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro p
      exact abs_ncRegSecond_le (x.ofLp p)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  · intro x y
    rw [norm_jacobian_sub, (hfderiv x).fderiv, (hfderiv y).fderiv]
    have hdiag_sub :
        Matrix.diagonal (fun p : Fin d ↦ ncRegSecond (x.ofLp p)) -
          Matrix.diagonal (fun p : Fin d ↦ ncRegSecond (y.ofLp p)) =
          Matrix.diagonal (fun p : Fin d ↦ ncRegSecond (x.ofLp p) - ncRegSecond (y.ofLp p)) := by
      ext p q
      by_cases h : p = q <;> simp [h]
    have hsplit : jacMap x - jacMap y =
        (1 / (n : ℝ)) • ∑ i : Fin n,
            (logitSigDeriv (b i) ⟪a i, x⟫_ℝ - logitSigDeriv (b i) ⟪a i, y⟫_ℝ) • rank1 i +
          lam • Matrix.toEuclideanCLM (𝕜 := ℝ)
            (Matrix.diagonal (fun p : Fin d ↦
              ncRegSecond (x.ofLp p) - ncRegSecond (y.ofLp p))) := by
      ext1 v
      simp only [jacMap, sub_apply, add_apply,
        smul_apply, sum_apply, ← hdiag_sub, map_sub]
      simp only [Finset.sum_sub_distrib, smul_sub, sub_smul]
      abel
    have h1 : ‖(1 / (n : ℝ)) • ∑ i : Fin n,
          (logitSigDeriv (b i) ⟪a i, x⟫_ℝ - logitSigDeriv (b i) ⟪a i, y⟫_ℝ) • rank1 i‖ ≤
        ((1 / (n : ℝ)) * ∑ i : Fin n, (|b i| ^ 3 / 4) * ‖a i‖ ^ 3) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have hlip_i : |logitSigDeriv (b i) ⟪a i, x⟫_ℝ - logitSigDeriv (b i) ⟪a i, y⟫_ℝ| ≤
          (|b i| ^ 3 / 4) * (‖a i‖ * ‖x - y‖) := by
        calc
          |logitSigDeriv (b i) ⟪a i, x⟫_ℝ - logitSigDeriv (b i) ⟪a i, y⟫_ℝ|
            ≤ (|b i| ^ 3 / 4) * |⟪a i, x⟫_ℝ - ⟪a i, y⟫_ℝ| := abs_logitSigDeriv_sub_le _ _ _
          _ = (|b i| ^ 3 / 4) * |⟪a i, x - y⟫_ℝ| := by rw [← inner_sub_right]
          _ ≤ (|b i| ^ 3 / 4) * (‖a i‖ * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (a i) (x - y)) (by positivity)
      calc
        |logitSigDeriv (b i) ⟪a i, x⟫_ℝ - logitSigDeriv (b i) ⟪a i, y⟫_ℝ| * ‖rank1 i‖
          ≤ ((|b i| ^ 3 / 4) * (‖a i‖ * ‖x - y‖)) * ‖a i‖ ^ 2 :=
            mul_le_mul hlip_i (hrank1_norm i) (norm_nonneg _) (by positivity)
        _ = (|b i| ^ 3 / 4) * ‖a i‖ ^ 3 * ‖x - y‖ := by ring
    have h2 : ‖lam • Matrix.toEuclideanCLM (𝕜 := ℝ)
          (Matrix.diagonal (fun p : Fin d ↦
            ncRegSecond (x.ofLp p) - ncRegSecond (y.ofLp p)))‖ ≤
        (|lam| * 12) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, Matrix.l2_opNorm_toEuclideanCLM,
        Matrix.l2_opNorm_diagonal]
      have hpi : ‖fun p : Fin d ↦ ncRegSecond (x.ofLp p) - ncRegSecond (y.ofLp p)‖ ≤
          12 * ‖x - y‖ := by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro p
        have hcoord : |x.ofLp p - y.ofLp p| ≤ ‖x - y‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
            PiLp.norm_apply_le (x - y) p
        exact (abs_ncRegSecond_sub_le (x.ofLp p) (y.ofLp p)).trans
          (mul_le_mul_of_nonneg_left hcoord (by norm_num))
      calc
        |lam| * ‖fun p : Fin d ↦ ncRegSecond (x.ofLp p) - ncRegSecond (y.ofLp p)‖
          ≤ |lam| * (12 * ‖x - y‖) := mul_le_mul_of_nonneg_left hpi (abs_nonneg _)
        _ = (|lam| * 12) * ‖x - y‖ := by ring
    rw [hsplit, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

end NonconvexLogistic

/-! ### Section 5.3: Nonlinear Joint Intended-Domain Witness (`arctanMap`) -/

section ArctanWitness

/-- Nonlinear coordinatewise arctangent map `F(x)_i = arctan(x_i)` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def arctanMap (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ Real.arctan (x.ofLp i))

/-- Definitional unfolding of `arctanMap`. -/
lemma arctanMap_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    arctanMap d x = WithLp.toLp 2 (fun i ↦ Real.arctan (x.ofLp i)) := rfl

@[simp]
lemma arctanMap_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (arctanMap d x).ofLp i = Real.arctan (x.ofLp i) := rfl

@[simp]
lemma arctanMap_zero (d : ℕ) : arctanMap d 0 = 0 := by
  ext i
  simp [arctanMap_apply]

/-- Fréchet derivative of `arctanMap d` at `x`: the diagonal continuous linear map
`diag (1 / (1 + x_i²))`. -/
theorem hasFDerivAt_arctanMap (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (arctanMap d)
      (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.diagonal (fun i : Fin d ↦ (1 + x.ofLp i ^ 2)⁻¹))) x := by
  let proj : Fin d → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  have hsum_eq : arctanMap d = fun y ↦
      ∑ i : Fin d, Real.arctan (y.ofLp i) • EuclideanSpace.basisFun (Fin d) ℝ i := by
    funext y
    exact toLp_eq_sum_basisFun (fun i ↦ Real.arctan (y.ofLp i))
  have hcoord : ∀ i : Fin d,
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          Real.arctan (y.ofLp i) • EuclideanSpace.basisFun (Fin d) ℝ i)
        (((1 + x.ofLp i ^ 2)⁻¹ • proj i).smulRight
          (EuclideanSpace.basisFun (Fin d) ℝ i)) x := by
    intro i
    have hcomp := (Real.hasDerivAt_arctan' (x.ofLp i)).comp_hasFDerivAt x (proj i).hasFDerivAt
    exact hcomp.smul_const _
  have hraw :
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          ∑ i : Fin d, Real.arctan (y.ofLp i) • EuclideanSpace.basisFun (Fin d) ℝ i)
        (∑ i : Fin d, ((1 + x.ofLp i ^ 2)⁻¹ • proj i).smulRight
          (EuclideanSpace.basisFun (Fin d) ℝ i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hcoord i
  rw [← hsum_eq] at hraw
  refine hraw.congr_fderiv ?_
  ext1 v
  ext i
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, proj,
    EuclideanSpace.proj, PiLp.proj_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  have hsum_comp :
      (∑ j : Fin d, ((1 + x.ofLp j ^ 2)⁻¹ * v.ofLp j) •
        EuclideanSpace.basisFun (Fin d) ℝ j).ofLp i =
      (1 + x.ofLp i ^ 2)⁻¹ * v.ofLp i := by
    rw [← toLp_eq_sum_basisFun (fun j ↦ (1 + x.ofLp j ^ 2)⁻¹ * v.ofLp j)]
  simpa only [mul_comm] using hsum_comp

/-- Jacobian matrix of `arctanMap d` at `x`: `diag (fun i ↦ (1 + x_i²)⁻¹)`. -/
@[simp]
theorem jacobian_arctanMap (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    jacobian (arctanMap d) x = Matrix.diagonal (fun i : Fin d ↦ (1 + x.ofLp i ^ 2)⁻¹) :=
  jacobian_eq_of_hasFDerivAt (hasFDerivAt_arctanMap d x)
    (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin _)

/-- `arctanMap d` satisfies `HasBoundedLipJacobian` with `L₁ = 1` and `L₂ = 1` for every `d`. -/
theorem hasBoundedLipJacobian_arctanMap (d : ℕ) :
    HasBoundedLipJacobian (arctanMap d) 1 1 := by
  refine ⟨fun x ↦ (hasFDerivAt_arctanMap d x).differentiableAt, zero_le_one, zero_le_one, ?_, ?_⟩
  · intro x
    rw [jacobian_arctanMap, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (x.ofLp i)])
  · intro x y
    have hdiag_sub :
        Matrix.diagonal (fun i : Fin d ↦ (1 + x.ofLp i ^ 2)⁻¹) -
          Matrix.diagonal (fun i : Fin d ↦ (1 + y.ofLp i ^ 2)⁻¹) =
          Matrix.diagonal (fun i : Fin d ↦ (1 + x.ofLp i ^ 2)⁻¹ - (1 + y.ofLp i ^ 2)⁻¹) := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [jacobian_arctanMap, jacobian_arctanMap, hdiag_sub,
      Matrix.l2_opNorm_diagonal, one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    set a := x.ofLp i
    set b := y.ofLp i
    have ha : 0 < 1 + a ^ 2 := by positivity
    have hb : 0 < 1 + b ^ 2 := by positivity
    have hdiff :
        (1 + a ^ 2)⁻¹ - (1 + b ^ 2)⁻¹ = (b - a) * (a + b) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
      field_simp [ha.ne', hb.ne']
      ring
    have hab : |a + b| ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
      have ha2 : 2 * |a| ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (|a| - 1), sq_abs a]
      have hb2 : 2 * |b| ≤ 1 + b ^ 2 := by nlinarith [sq_nonneg (|b| - 1), sq_abs b]
      have h1 : |a + b| ≤ (1 + a ^ 2) / 2 + (1 + b ^ 2) / 2 :=
        (abs_add_le a b).trans (by linarith)
      have h2 : (1 + a ^ 2) / 2 + (1 + b ^ 2) / 2 ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
        nlinarith [sq_nonneg a, sq_nonneg b]
      exact h1.trans h2
    have hfrac : |a + b| / ((1 + a ^ 2) * (1 + b ^ 2)) ≤ 1 :=
      (div_le_one (mul_pos ha hb)).mpr hab
    have hcoord : |a - b| ≤ ‖x - y‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
    rw [hdiff, abs_div, abs_of_pos (mul_pos ha hb), abs_mul,
      show |b - a| = |a - b| by rw [abs_sub_comm]]
    calc
      |a - b| * |a + b| / ((1 + a ^ 2) * (1 + b ^ 2))
        = |a - b| * (|a + b| / ((1 + a ^ 2) * (1 + b ^ 2))) := by ring
      _ ≤ |a - b| * 1 := mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)
      _ ≤ ‖x - y‖ := by linarith

private lemma scalar_arctan_cubic_nonneg (a : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Real.arctan (a + h) ^ 2 ≤ (Real.arctan a + h / (1 + a ^ 2)) ^ 2 + h ^ 3 := by
  let g : ℝ → ℝ := fun s ↦ Real.arctan (a + s) ^ 2 - (Real.arctan a + s / (1 + a ^ 2)) ^ 2
  let g' : ℝ → ℝ := fun s ↦
    2 * Real.arctan (a + s) / (1 + (a + s) ^ 2) -
      2 * (Real.arctan a + s / (1 + a ^ 2)) / (1 + a ^ 2)
  let g'' : ℝ → ℝ := fun s ↦
    2 * (1 - 2 * (a + s) * Real.arctan (a + s)) / (1 + (a + s) ^ 2) ^ 2 - 2 / (1 + a ^ 2) ^ 2
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ ↦ a + u) 1 s := HasDerivAt.const_add a (hasDerivAt_id s)
    have harct : HasDerivAt (fun u : ℝ ↦ Real.arctan (a + u)) (1 / (1 + (a + s) ^ 2)) s := by
      have h1 := HasDerivAt.arctan hlin
      simpa only [one_div, mul_one] using h1
    have hsq1 : HasDerivAt (fun u : ℝ ↦ Real.arctan (a + u) ^ 2)
        (2 * Real.arctan (a + s) / (1 + (a + s) ^ 2)) s := by
      have h2 := HasDerivAt.pow harct 2
      refine h2.congr_deriv ?_
      ring
    have haff : HasDerivAt (fun u : ℝ ↦ Real.arctan a + u / (1 + a ^ 2)) (1 / (1 + a ^ 2)) s := by
      have hid := HasDerivAt.div_const (hasDerivAt_id s) (1 + a ^ 2)
      exact HasDerivAt.const_add (Real.arctan a) hid
    have hsq2 : HasDerivAt (fun u : ℝ ↦ (Real.arctan a + u / (1 + a ^ 2)) ^ 2)
        (2 * (Real.arctan a + s / (1 + a ^ 2)) / (1 + a ^ 2)) s := by
      have h2 := HasDerivAt.pow haff 2
      refine h2.congr_deriv ?_
      ring
    exact hsq1.sub hsq2
  have hg'_deriv : ∀ s : ℝ, HasDerivAt g' (g'' s) s := by
    intro s
    have hlin : HasDerivAt (fun u : ℝ ↦ a + u) 1 s := HasDerivAt.const_add a (hasDerivAt_id s)
    have harct : HasDerivAt (fun u : ℝ ↦ Real.arctan (a + u)) (1 / (1 + (a + s) ^ 2)) s := by
      have h1 := HasDerivAt.arctan hlin
      simpa only [one_div, mul_one] using h1
    have hnum : HasDerivAt (fun u : ℝ ↦ 2 * Real.arctan (a + u))
        (2 / (1 + (a + s) ^ 2)) s := by
      have h := HasDerivAt.const_mul 2 harct
      refine h.congr_deriv ?_
      ring
    have hden : HasDerivAt (fun u : ℝ ↦ 1 + (a + u) ^ 2) (2 * (a + s)) s := by
      have hsq : HasDerivAt (fun u : ℝ ↦ (a + u) ^ 2) (2 * (a + s)) s := by
        have h := HasDerivAt.pow hlin 2
        refine h.congr_deriv ?_
        ring
      exact HasDerivAt.const_add (1 : ℝ) hsq
    have hne : 1 + (a + s) ^ 2 ≠ 0 := by positivity
    have hterm1 := hnum.div hden hne
    have haff : HasDerivAt (fun u : ℝ ↦ Real.arctan a + u / (1 + a ^ 2)) (1 / (1 + a ^ 2)) s := by
      have hid := HasDerivAt.div_const (hasDerivAt_id s) (1 + a ^ 2)
      exact HasDerivAt.const_add (Real.arctan a) hid
    have hterm2 : HasDerivAt (fun u : ℝ ↦ 2 * (Real.arctan a + u / (1 + a ^ 2)) / (1 + a ^ 2))
        (2 / (1 + a ^ 2) ^ 2) s := by
      have h := HasDerivAt.div_const (HasDerivAt.const_mul 2 haff) (1 + a ^ 2)
      refine h.congr_deriv ?_
      have h1a : 1 + a ^ 2 ≠ 0 := by positivity
      field_simp [h1a]
    have hsub := hterm1.sub hterm2
    refine hsub.congr_deriv ?_
    dsimp [g'']
    field_simp [hne]
  have hg''_bound : ∀ t : ℝ, 0 ≤ t → g'' t ≤ 4 * t := by
    intro t ht
    set b := a + t
    have hbt_nonneg : 0 ≤ b * Real.arctan b := by
      rcases le_total 0 b with hb | hb
      · exact mul_nonneg hb (Real.arctan_nonneg.mpr hb)
      · have harct_le : Real.arctan b ≤ 0 := by
          rw [← neg_neg b, Real.arctan_neg, neg_nonpos]
          exact Real.arctan_nonneg.mpr (neg_nonneg.mpr hb)
        exact mul_nonneg_of_nonpos_of_nonpos hb harct_le
    have hdrop : g'' t ≤ 2 * (1 / (1 + b ^ 2) ^ 2 - 1 / (1 + a ^ 2) ^ 2) := by
      have hg''_eq : g'' t =
          2 * (1 / (1 + b ^ 2) ^ 2 - 1 / (1 + a ^ 2) ^ 2) -
            4 * (b * Real.arctan b) / (1 + b ^ 2) ^ 2 := by
        dsimp [g'', b]
        ring
      have hneg : 0 ≤ 4 * (b * Real.arctan b) / (1 + b ^ 2) ^ 2 := by positivity
      linarith
    have ha2 : 0 < 1 + a ^ 2 := by positivity
    have hb2 : 0 < 1 + b ^ 2 := by positivity
    have hident : 1 / (1 + b ^ 2) ^ 2 - 1 / (1 + a ^ 2) ^ 2 =
        t * (-(a + b) * ((1 + a ^ 2) + (1 + b ^ 2))) / ((1 + a ^ 2) ^ 2 * (1 + b ^ 2) ^ 2) := by
      have hba : a - b = -t := by dsimp [b]; ring
      field_simp [ha2.ne', hb2.ne']
      rw [show (1 + a ^ 2) ^ 2 - (1 + b ^ 2) ^ 2 = (a - b) * (a + b) * (1 + a ^ 2 + (1 + b ^ 2))
        by ring, hba]
      ring
    have hnum_le :
        |-(a + b) * ((1 + a ^ 2) + (1 + b ^ 2))| ≤ 2 * ((1 + a ^ 2) ^ 2 * (1 + b ^ 2) ^ 2) := by
      have hab : |a + b| ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
        have h1 : 2 * |a| ≤ 1 + a ^ 2 := by nlinarith [sq_nonneg (|a| - 1), sq_abs a]
        have h2 : 2 * |b| ≤ 1 + b ^ 2 := by nlinarith [sq_nonneg (|b| - 1), sq_abs b]
        have h3 : |a + b| ≤ (1 + a ^ 2) / 2 + (1 + b ^ 2) / 2 :=
          (abs_add_le a b).trans (by linarith)
        have h4 : (1 + a ^ 2) / 2 + (1 + b ^ 2) / 2 ≤ (1 + a ^ 2) * (1 + b ^ 2) := by
          nlinarith [sq_nonneg a, sq_nonneg b]
        exact h3.trans h4
      have hsum_le : (1 + a ^ 2) + (1 + b ^ 2) ≤ 2 * ((1 + a ^ 2) * (1 + b ^ 2)) := by
        nlinarith [sq_nonneg a, sq_nonneg b]
      have hsum_pos : 0 < (1 + a ^ 2) + (1 + b ^ 2) := by positivity
      rw [abs_mul, abs_neg, abs_of_pos hsum_pos]
      calc
        |a + b| * ((1 + a ^ 2) + (1 + b ^ 2))
          ≤ ((1 + a ^ 2) * (1 + b ^ 2)) * (2 * ((1 + a ^ 2) * (1 + b ^ 2))) :=
          mul_le_mul hab hsum_le (by linarith) (by positivity)
        _ = 2 * ((1 + a ^ 2) ^ 2 * (1 + b ^ 2) ^ 2) := by ring
    have hfrac_le : (-(a + b) * ((1 + a ^ 2) + (1 + b ^ 2))) /
        ((1 + a ^ 2) ^ 2 * (1 + b ^ 2) ^ 2) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      exact (le_abs_self _).trans hnum_le
    calc
      g'' t ≤ 2 * (1 / (1 + b ^ 2) ^ 2 - 1 / (1 + a ^ 2) ^ 2) := hdrop
      _ = 2 * (t * ((-(a + b) * ((1 + a ^ 2) + (1 + b ^ 2))) /
            ((1 + a ^ 2) ^ 2 * (1 + b ^ 2) ^ 2))) := by
        rw [hident]
        ring
      _ ≤ 2 * (t * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac_le ht) (by norm_num)
      _ = 4 * t := by ring
  have hg'_cont : Continuous g' := by
    have h1 : Continuous (fun s : ℝ ↦ 2 * Real.arctan (a + s) / (1 + (a + s) ^ 2)) :=
      (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.add continuous_id))).div
        (continuous_const.add ((continuous_const.add continuous_id).pow 2))
        fun s ↦ by positivity
    have h2 : Continuous (fun s : ℝ ↦ 2 * (Real.arctan a + s / (1 + a ^ 2)) / (1 + a ^ 2)) :=
      (continuous_const.mul (continuous_const.add (continuous_id.div_const _))).div_const _
    exact h1.sub h2
  have hg''_cont : Continuous g'' := by
    have h1 : Continuous (fun s : ℝ ↦
        2 * (1 - 2 * (a + s) * Real.arctan (a + s)) / (1 + (a + s) ^ 2) ^ 2) := by
      have ha_cont : Continuous (fun s : ℝ ↦ a + s) := continuous_const.add continuous_id
      exact (continuous_const.mul (continuous_const.sub ((continuous_const.mul ha_cont).mul
        (Real.continuous_arctan.comp ha_cont)))).div ((continuous_const.add (ha_cont.pow 2)).pow 2)
        fun s ↦ by positivity
    exact h1.sub continuous_const
  have hg'_bound : ∀ s : ℝ, 0 ≤ s → g' s ≤ 2 * s ^ 2 := by
    intro s hs
    have hint1 : IntervalIntegrable g'' MeasureTheory.volume 0 s := hg''_cont.intervalIntegrable 0 s
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ 4 * t) MeasureTheory.volume 0 s :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 s
    have hftc : ∫ t in (0 : ℝ)..s, g'' t = g' s - g' 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg'_deriv t) hint1
    have hg'0 : g' 0 = 0 := by simp [g']
    have hmono := intervalIntegral.integral_mono_on hs hint1 hint2 fun t ht ↦ hg''_bound t ht.1
    have heval : ∫ t in (0 : ℝ)..s, 4 * t = 2 * s ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    linarith
  have hg_bound : g h ≤ (2 / 3 : ℝ) * h ^ 3 := by
    have hint1 : IntervalIntegrable g' MeasureTheory.volume 0 h := hg'_cont.intervalIntegrable 0 h
    have hint2 : IntervalIntegrable (fun s : ℝ ↦ 2 * s ^ 2) MeasureTheory.volume 0 h :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 h
    have hftc : ∫ s in (0 : ℝ)..h, g' s = g h - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hg_deriv s) hint1
    have hg0 : g 0 = 0 := by simp [g]
    have hmono := intervalIntegral.integral_mono_on hh hint1 hint2 fun s hs ↦ hg'_bound s hs.1
    have heval : ∫ s in (0 : ℝ)..h, 2 * s ^ 2 = (2 / 3 : ℝ) * h ^ 3 := by
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt (fun u : ℝ ↦ (2 / 3 : ℝ) * u ^ 3) (2 * s ^ 2) s := by
        intro s _
        have h3 := HasDerivAt.const_mul (2 / 3 : ℝ) (hasDerivAt_pow 3 s)
        refine h3.congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2]
      ring
    linarith
  have hcubic : (2 / 3 : ℝ) * h ^ 3 ≤ h ^ 3 := by nlinarith [pow_nonneg hh 3]
  have hle : g h ≤ h ^ 3 := hg_bound.trans hcubic
  dsimp [g] at hle
  linarith

private lemma scalar_arctan_cubic (a b : ℝ) :
    Real.arctan b ^ 2 ≤ (Real.arctan a + (b - a) / (1 + a ^ 2)) ^ 2 + |b - a| ^ 3 := by
  rcases le_total a b with hab | hba
  · have hh : 0 ≤ b - a := sub_nonneg.mpr hab
    have h1 := scalar_arctan_cubic_nonneg a hh
    have heq : a + (b - a) = b := by ring
    rw [heq] at h1
    rwa [abs_of_nonneg hh]
  · have hh : 0 ≤ a - b := sub_nonneg.mpr hba
    have h1 := scalar_arctan_cubic_nonneg (-a) hh
    have heq : -a + (a - b) = -b := by ring
    rw [heq, Real.arctan_neg, Real.arctan_neg, neg_sq,
      show ((-a) ^ 2) = a ^ 2 by ring] at h1
    have hsq : (-Real.arctan a + (a - b) / (1 + a ^ 2)) ^ 2 =
        (Real.arctan a + (b - a) / (1 + a ^ 2)) ^ 2 := by ring
    have habs : |b - a| = a - b := by
      rw [abs_of_nonpos (sub_nonpos.mpr hba)]
      ring
    rw [hsq, ← habs] at h1
    exact h1

/-- `arctanMap d` satisfies the cubic growth condition with constant `M = 1` globally on `ℝ^d`. -/
theorem hasCubicGrowth_arctanMap (d : ℕ) : HasCubicGrowth (arctanMap d) 1 := by
  refine ⟨zero_lt_one, fun x y ↦ ?_⟩
  rw [one_mul, jacobian_arctanMap, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hcoord : ∀ i : Fin d,
      ((arctanMap d y).ofLp i) ^ 2 ≤
        ((arctanMap d x + (Matrix.diagonal (fun j ↦ (1 + x.ofLp j ^ 2)⁻¹)).toEuclideanLin
          (y - x)).ofLp i) ^ 2 + |y.ofLp i - x.ofLp i| ^ 3 := by
    intro i
    have hlhs : (arctanMap d y).ofLp i = Real.arctan (y.ofLp i) := arctanMap_apply d y i
    have hrhs :
        (arctanMap d x + (Matrix.diagonal (fun j ↦ (1 + x.ofLp j ^ 2)⁻¹)).toEuclideanLin
          (y - x)).ofLp i =
          Real.arctan (x.ofLp i) + (y.ofLp i - x.ofLp i) / (1 + x.ofLp i ^ 2) := by
      simp [arctanMap_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        div_eq_mul_inv, mul_comm]
    rw [hlhs, hrhs]
    exact scalar_arctan_cubic (x.ofLp i) (y.ofLp i)
  have hsum : ∑ i : Fin d, ((arctanMap d y).ofLp i) ^ 2 ≤
      ∑ i : Fin d,
        ((arctanMap d x + (Matrix.diagonal (fun j ↦ (1 + x.ofLp j ^ 2)⁻¹)).toEuclideanLin
          (y - x)).ofLp i) ^ 2 +
      ∑ i : Fin d, |y.ofLp i - x.ofLp i| ^ 3 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  have hcube : ∑ i : Fin d, |y.ofLp i - x.ofLp i| ^ 3 ≤ ‖y - x‖ ^ 3 := by
    have hterm : ∀ i : Fin d,
        |y.ofLp i - x.ofLp i| ^ 3 ≤ (y.ofLp i - x.ofLp i) ^ 2 * ‖y - x‖ := by
      intro i
      have hcoord_le : |y.ofLp i - x.ofLp i| ≤ ‖y - x‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - x) i
      calc
        |y.ofLp i - x.ofLp i| ^ 3 = |y.ofLp i - x.ofLp i| ^ 2 * |y.ofLp i - x.ofLp i| := by ring
        _ = (y.ofLp i - x.ofLp i) ^ 2 * |y.ofLp i - x.ofLp i| := by rw [sq_abs]
        _ ≤ (y.ofLp i - x.ofLp i) ^ 2 * ‖y - x‖ :=
          mul_le_mul_of_nonneg_left hcoord_le (sq_nonneg _)
    calc
      ∑ i : Fin d, |y.ofLp i - x.ofLp i| ^ 3
        ≤ ∑ i : Fin d, (y.ofLp i - x.ofLp i) ^ 2 * ‖y - x‖ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin d, (y.ofLp i - x.ofLp i) ^ 2) * ‖y - x‖ := by rw [← Finset.sum_mul]
      _ = ‖y - x‖ ^ 2 * ‖y - x‖ := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [PiLp.sub_apply]
      _ = ‖y - x‖ ^ 3 := by ring
  simpa only [Real.norm_eq_abs] using hsum
    |>.trans (add_le_add_right hcube _ |> fun h ↦ by linarith only [h])

/-- For `0 < d`, `x* = 0` is a non-degenerate solution of `arctanMap d` with `μ = 1`. -/
theorem isNonDegenerateSolution_arctanMap_zero (d : ℕ) [NeZero d] :
    IsNonDegenerateSolution (arctanMap d) 0 1 := by
  rw [isNonDegenerateSolution_iff]
  have hJ0 : jacobian (arctanMap d) 0 = 1 := by
    rw [jacobian_arctanMap]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  exact ⟨arctanMap_zero d, one_pos, by rw [hJ0, minSingularValue_one]⟩

/-- Dimension-uniform nonlinear witness for optimal-period flop complexity: there exists a single
constant `C > 0` independent of `d`, `x₀` (with `‖x₀‖ ≤ 1`), `m`, and `ε` such that GRLM on
`arctanMap d` with `ε⁻¹ ≤ m ≤ 2 ε⁻¹` finds an `ε`-stationary point in at most
`C * (d³ ε⁻¹ + d² ε⁻²)` flops. -/
theorem arctanMap_uniform_optimal_complexity :
    ∃ C > 0, ∀ (d : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)), ‖x₀‖ ≤ 1 →
      ∀ (m : ℕ) (ε : ℝ), 0 < m → 0 < ε →
        1 * ε⁻¹ ≤ (m : ℝ) → (m : ℝ) ≤ 2 * ε⁻¹ →
        let c := max (4 * (1 : ℝ) * 1 * m) 1
        ∃ T : ℕ, 0 < T ∧
          grlmFlops d m T ≤ C * ((d : ℝ) ^ 3 * ε⁻¹ + (d : ℝ) ^ 2 * ε ^ (-2 : ℝ)) ∧
          ∃ t < T, IsEpsStationary (arctanMap d) ε (grlmSeq (arctanMap d) x₀ c m t) := by
  obtain ⟨C, hC_pos, hopt⟩ :=
    grlm_optimal_period_complexity (L₁ := 1) (L₂ := 1) (M := 1) (Δ₀ := 1) (c₁ := 1) (c₂ := 2)
      zero_le_one zero_le_one zero_lt_one zero_le_one one_pos (by norm_num)
  refine ⟨C, hC_pos, fun d x₀ hx₀ ↦ ?_⟩
  have hLip := hasBoundedLipJacobian_arctanMap d
  have hCub := hasCubicGrowth_arctanMap d
  have hFnorm : ‖arctanMap d x₀‖ ≤ 1 := by
    have h1 := hLip.norm_sub_le x₀ 0
    rw [arctanMap_zero, sub_zero, sub_zero, one_mul] at h1
    exact h1.trans hx₀
  have hFsq : ‖arctanMap d x₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (arctanMap d x₀)]
  exact hopt d x₀ hLip hCub hFsq

/-- Joint intended-domain witness: the genuine nonlinear 2D map `arctanMap 2` simultaneously
satisfies `HasBoundedLipJacobian`, `HasCubicGrowth`, and `IsNonDegenerateSolution`, and
jointly realizes the global iteration bound, optimal-period flop complexity, and local superlinear
convergence at `x₀ = (1 / 1100) e₀` inside the `1 / (32 * (α₁ + α₂²))` basin. -/
theorem arctanMap2_joint_convergence :
    let F := arctanMap 2
    let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 1100 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0
    HasBoundedLipJacobian F 1 1 ∧
    HasCubicGrowth F 1 ∧
    IsNonDegenerateSolution F 0 1 ∧
    (∃ C > 0, ∀ (m : ℕ) (ε : ℝ), 0 < m → 0 < ε →
      let c := max (4 * (1 : ℝ) * 1 * m) 1
      ∃ T : ℕ, 0 < T ∧
        (T : ℝ) ≤ C * ((m : ℝ) ^ 2 + (m : ℝ) ^ (-1 / 2 : ℝ) * ε ^ (-5 / 2 : ℝ)) ∧
        ∃ t < T, IsEpsStationary F ε (grlmSeq F x₀ c m t)) ∧
    (∃ C > 0, ∀ (m : ℕ) (ε : ℝ), 0 < m → 0 < ε →
      1 * ε⁻¹ ≤ (m : ℝ) → (m : ℝ) ≤ 2 * ε⁻¹ →
      let c := max (4 * (1 : ℝ) * 1 * m) 1
      ∃ T : ℕ, 0 < T ∧
        grlmFlops 2 m T ≤ C * ((2 : ℝ) ^ 3 * ε⁻¹ + (2 : ℝ) ^ 2 * ε ^ (-2 : ℝ)) ∧
        ∃ t < T, IsEpsStationary F ε (grlmSeq F x₀ c m t)) ∧
    (let m : ℕ := 2
      let c := max (4 * (1 : ℝ) * 1 * m) 1
      let α₁ := localAlpha₁ 1 1 1
      let α₂ := localAlpha₂ 1 c 1
      ∀ t : ℕ,
        ‖grlmSeq F x₀ c m t - 0‖ ≤
          (1 / (2 * (α₁ + α₂ ^ 2))) *
            (1 / 2 : ℝ) ^ (2 * (1 + (1 + (m : ℝ) / 2) ^ (t / m)) *
              (1 + ((t % m : ℕ) : ℝ) / 2))) := by
  dsimp only
  set F := arctanMap 2
  set x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 1100 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he₀_norm : ‖EuclideanSpace.basisFun (Fin 2) ℝ 0‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  have hx₀_norm : ‖x₀‖ = 1 / 1100 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  have hLip := hasBoundedLipJacobian_arctanMap 2
  have hCub := hasCubicGrowth_arctanMap 2
  have hSol := isNonDegenerateSolution_arctanMap_zero 2
  have hglob := grlmSeq_global_convergence hLip hCub x₀
  have hopt : ∃ C > 0, ∀ (m : ℕ) (ε : ℝ), 0 < m → 0 < ε →
      1 * ε⁻¹ ≤ (m : ℝ) → (m : ℝ) ≤ 2 * ε⁻¹ →
      let c := max (4 * (1 : ℝ) * 1 * m) 1
      ∃ T : ℕ, 0 < T ∧
        grlmFlops 2 m T ≤ C * ((2 : ℝ) ^ 3 * ε⁻¹ + (2 : ℝ) ^ 2 * ε ^ (-2 : ℝ)) ∧
        ∃ t < T, IsEpsStationary F ε (grlmSeq F x₀ c m t) := by
    obtain ⟨C, hC_pos, hu⟩ := arctanMap_uniform_optimal_complexity
    exact ⟨C, hC_pos, hu 2 x₀ (by linarith)⟩
  set c2 : ℝ := max (4 * (1 : ℝ) * 1 * ((2 : ℕ) : ℝ)) 1
  have hc2_eq : c2 = 8 := by
    dsimp [c2]
    norm_num
  have hc2_pos : 0 < c2 := by rw [hc2_eq]; norm_num
  have hx₀_cond : ‖x₀ - 0‖ ≤
      1 / (32 * (localAlpha₁ 1 1 1 + localAlpha₂ 1 c2 1 ^ 2)) := by
    have hnorm : ‖x₀ - 0‖ = 1 / 1100 := by rw [sub_zero, hx₀_norm]
    have hα₁ : localAlpha₁ 1 1 1 = 1 := by simp [localAlpha₁_def]
    have hα₂_sq : localAlpha₂ 1 c2 1 ^ 2 = 32 := by
      rw [localAlpha₂_def, one_pow, div_one, mul_pow, mul_pow, one_pow, mul_one,
        Real.sq_sqrt hc2_pos.le, hc2_eq]
      norm_num
    rw [hnorm, hα₁, hα₂_sq]
    norm_num
  exact ⟨hLip, hCub, hSol, hglob, hopt,
    grlmSeq_local_superlinear hLip hSol (by norm_num : 0 < 2) hc2_pos hx₀_cond⟩

end ArctanWitness

end Papers.arxiv_2412_08561
