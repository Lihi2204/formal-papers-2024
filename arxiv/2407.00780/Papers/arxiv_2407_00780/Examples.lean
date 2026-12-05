module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Revati Gunjal, Syed Shadab Nayyer, Sushama
   Wagh, Navdeep Singh, "Unified Control Framework: A Novel Perspective on Constrained
   Optimization, Optimization-based Control, and Parameter Estimation", arXiv:2407.00780,
   https://arxiv.org/abs/2407.00780. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2407_00780.CBFControlledPDGD
public import Papers.arxiv_2407_00780.ControlledGradientEstimator
public import Papers.arxiv_2407_00780.ControlledPDGD
public import Papers.arxiv_2407_00780.PassivityImmersion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Numerical Examples and Counterexamples (`arXiv:2407.00780`)

Instantiations of the Controlled PDGD, CBF-Controlled PDGD, and Controlled Gradient Estimator
theorems on every concrete numerical example in Gunjal, Nayyer, Wagh, and Singh
(`arXiv:2407.00780`, `2024-06-30`) under standard Lean axioms, together with verified errata
witnesses:

1. **Quadratic program with affine constraints** (`ex1Cost`, `ex1HalfCost`, `ex1Constr`):
   exact gradients, primal/control field matching, manifold attractivity and invariance,
   plus errata witnesses for the missing factor of `2` in the gradient of `xᵀ W x` and the
   wrong `-b` sign in `ex1LiteralControl`.
2. **Convex QP with linear constraints and penalty regularization** (`ex2W`, `ex2F`, `ex2A`,
   `ex2Cost`, `ex2Constr`, `ex2Opt`): strong convexity (`μ = 1 / 2`), `Aᵀ A ≤ 3 I`, direct
   instantiation of `target_exp_stable_matrix` at `k = 1 / 100`, PDGD attractivity, and exact
   unique constrained optimality at `(1 / 4, 1 / 4)`.
3. **Rosenbrock objective with disk constraint and Hessian condition number** (`rosenbrock`,
   `rosenbrockMin`, `ex3Constr`, `lamMax`, `lamMin`): global optimality at `(1, 1)`, PDGD
   closed-loop matching at `k = 1 / 1000`, `α = 5`, exact Hessian `[[802, -400], [-400, 200]]`,
   eigenvalues `501 ± √250601` with eigenvectors, and condition number `2508 < κ < 2508.01`.
4. **Rosenbrock objective with nonconvex constraints** (`ex4Constr`, `ex4LiteralU1`): constrained
   optimality at `(1, 1)`, repaired PDGD control matching, and an explicit counterexample showing
   storage increase (`S' = 391 > 0 > -α S`) under the literal wrong sign in `u₁`.
5. **CBF-inspired controlled PDGD example** on `ex2Cost`, `ex2Constr` with `k = 1 / 5`, `α = 10`:
   control-law matching, storage dissipation, primal feasibility invariance, and an active
   positive-multiplier manifold point.
6. **Two- and three-parameter non-PE CGE examples** (`ex2Regressor`, `ex3Regressor`, `ex2Theta`,
   `ex3Theta`): uniform boundedness on `[0, ∞)`, `O(T / (1 + t)) → 0` integral decay proving
   failure of `IsPersistentlyExciting`, and instantiations of `cgeScalingMatrix_symmPart_posDef`
   and `cgePEE_posDef_exp_decay` at `(q = 2, β = 3 / 4, γ = 10)` and
   `(q = 3, β = 19 / 20, γ = 100)` (for constant `Ω.PosDef`).

## Main declarations

* Example 1: `ex1Cost`, `ex1HalfCost`, `ex1Constr`, `hasGradientAt_ex1Cost`,
  `gradient_ex1Cost_of_isSymm`, `ex1_pdgdPrimalField`, `ex1_pdgdControl`,
  `ex1_pdgdStorage_le_exp`, `ex1_mem_pdgdManifold_of_mem`, `ex1Cost_one_gradient_ne`,
  `ex1LiteralControl`, `ex1LiteralControl_storage_erratum`.
* Example 2: `ex2W`, `ex2F`, `ex2A`, `ex2Cost`, `ex2Constr`, `ex2Opt`,
  `hasStrongConvexHessian_ex2Cost`, `strongConvexOn_ex2Cost`, `ex2A_transpose_mul_self_le`,
  `ex2_target_exp_stable`, `ex2_pdgdPrimalField`, `ex2_pdgdControl`, `ex2_pdgdStorage_le_exp`,
  `ex2Opt_unique_isMinOn`, `ex2UnconstrainedMin_not_mem_feasibleSet`.
* Example 3 & Remark 4: `rosenbrock`, `rosenbrockMin`, `ex3Constr`, `rosenbrock_min_props`,
  `ex3_pdgdPrimalField`, `ex3_pdgdControl`, `ex3_pdgdStorage_le_exp`,
  `hessianMatrix_rosenbrock_at_min`, `lamMax`, `lamMin`,
  `rosenbrock_eigenvalues_pos_lt_sum_mul`, `rosenbrock_hessian_eigenvectors`,
  `rosenbrock_condition_number_bounds`.
* Example 4: `ex4Constr`, `rosenbrockMin_mem_feasibleSet_ex4`, `ex4_pdgdPrimalField`,
  `ex4_pdgdControl_zero`, `ex4_pdgdControl_one`, `ex4_pdgdStorage_le_exp`, `ex4LiteralU1`,
  `ex4_literal_control_erratum`.
* CBF Example: `ex2_cbfControl_apply`, `ex2_cbf_instantiation`, `ex2_cbfManifold_witness`.
* CGE Examples: `ex2Regressor`, `ex3Regressor`, `ex2Theta`, `ex3Theta`,
  `ex2Regressor_coord_one_abs_le`, `ex2Regressor_bounded`, `ex3Regressor_bounded`,
  `ex2Regressor_not_pe`, `ex3Regressor_not_pe`, `ex2_cge_stability`, `ex3_cge_stability`.

## Source correspondence

* `main.tex`:
  - Section 2.4 (`lines 347–580`): Example 1 (`(\ref{CPDGD1})`–`(\ref{Control1})`), Example 2
    (`(\ref{example2})`–`(\ref{Control2})`), Remark 4, Example 3
    (`(\ref{example3})`–`(\ref{Control3})`), and Example 4
    (`(\ref{example4})`–`(\ref{Control4II})`).
  - Section 3.3 (`lines 615–661`): CBF example (`(\ref{examplecbf})`–`(\ref{CBF_control_law})`).
  - Section 4.2 (`lines 945–983`): Two-parameter and three-parameter CGE examples.

## Formalization Notes

* Example 1 (`(\ref{CPDGD1})` and `(\ref{Control1})`, lines 362 and 386): for `f(x) = xᵀ W x`
  with symmetric `W`, `∇f(x) = 2 W x` (not `W x`); moreover `(\ref{Control1})` writes `-Ax - b`
  instead of `-(Ax - b) = -Ax + b`, yielding `S' = 1 / 5 > 0 > -α S` at
  `(x, λ) = (0, (4/5, 0))` for `W = I₃`, `A = [I₂ 0]`, `b = (1, 0)`, `k = 1`, `α = 10`
  (`ex1Cost_one_gradient_ne`, `ex1LiteralControl_storage_erratum`).
* Example 4 (`(\ref{Control4I})`, lines 555 and 561): line 555 writes `(x₁ - 1)³ - x₂ - 1`
  instead of `(x₁ - 1)³ - x₂ + 1`, and `(\ref{Control4I})` writes `-k(200 x₁² - 200 x₂ + λ₁ - λ₂)`
  instead of `+k(200 x₁² - 200 x₂ + λ₁ - λ₂)`, giving `S' = 391 > 0 > -5 = -α S` at
  `x = (0, 1)`, `λ = (2, 0)`, `k = 1`, `α = 5` (`ex4_literal_control_erratum`).
-/

@[expose] public section

open Filter MeasureTheory PaperLib.Optimization.FirstOrder Set Topology
open scoped InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_00780

/-! ### Helper Lemmas -/

private lemma toEuclideanCLM_add {n m : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    toEuclideanCLM (A + B) x = toEuclideanCLM A x + toEuclideanCLM B x := by
  ext i
  simp [toEuclideanCLM_apply, Matrix.toLpLin_apply]

private lemma toEuclideanCLM_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    toEuclideanCLM (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  ext i
  simp [toEuclideanCLM_apply]

private lemma toEuclideanCLM_apply_coord {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    toEuclideanCLM A x i = ∑ j : Fin n, A i j * x j := by
  rw [toEuclideanCLM_apply, Matrix.toLpLin_apply]
  rfl

private lemma toEuclideanCLM_transpose_apply_coord {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    toEuclideanCLM Aᵀ x i = ∑ j : Fin m, A j i * x j := by
  rw [toEuclideanCLM_apply, Matrix.toLpLin_apply]
  rfl

private lemma hasFDerivAt_fin1_euc {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hg : HasFDerivAt g L x) (hLM : ∀ v, L v = M v 0) :
    HasFDerivAt (fun z ↦ !₂[g z]) M x := by
  have hpi : HasFDerivAt (fun z (_ : Fin 1) ↦ g z) (ContinuousLinearMap.pi fun _ ↦ L) x :=
    hasFDerivAt_pi.mpr fun _ ↦ hg
  have hcomp := (EuclideanSpace.equiv (Fin 1) ℝ).symm.hasFDerivAt.comp x hpi
  have heq : (⇑(EuclideanSpace.equiv (Fin 1) ℝ).symm ∘ fun z (_ : Fin 1) ↦ g z) =
      fun z ↦ !₂[g z] := by
    funext z; ext i; fin_cases i; rfl
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v i
  fin_cases i
  change L v = M v 0
  exact hLM v

private lemma hasFDerivAt_fin2_euc {n : ℕ} {g₀ g₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    {L₀ L₁ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hg₀ : HasFDerivAt g₀ L₀ x) (hg₁ : HasFDerivAt g₁ L₁ x)
    (hLM0 : ∀ v, L₀ v = M v 0) (hLM1 : ∀ v, L₁ v = M v 1) :
    HasFDerivAt (fun z ↦ !₂[g₀ z, g₁ z]) M x := by
  have hpi : HasFDerivAt (fun z i ↦ ![g₀ z, g₁ z] i) (ContinuousLinearMap.pi ![L₀, L₁]) x :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption
  have hcomp := (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp x hpi
  have heq : (⇑(EuclideanSpace.equiv (Fin 2) ℝ).symm ∘ fun z i ↦ ![g₀ z, g₁ z] i) =
      fun z ↦ !₂[g₀ z, g₁ z] := by
    funext z; ext i; fin_cases i <;> rfl
  rw [heq] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v i
  fin_cases i
  · change L₀ v = M v 0; exact hLM0 v
  · change L₁ v = M v 1; exact hLM1 v

/-! ### Section 2.4, Example 1: Quadratic Cost with Affine Inequality Constraints -/

section Example1

/-- Quadratic objective `f(x) = xᵀ W x` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def ex1Cost {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, toEuclideanCLM W x⟫_ℝ

/-- Definitional unfolding of `ex1Cost`. -/
theorem ex1Cost_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ex1Cost W x = ⟪x, toEuclideanCLM W x⟫_ℝ := rfl

/-- Normalized quadratic objective `f(x) = (1 / 2) xᵀ W x` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def ex1HalfCost {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, toEuclideanCLM W x⟫_ℝ

/-- Definitional unfolding of `ex1HalfCost`. -/
theorem ex1HalfCost_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ex1HalfCost W x = (1 / 2 : ℝ) * ⟪x, toEuclideanCLM W x⟫_ℝ := rfl

/-- Affine inequality constraint map `g(x) = A x - b` from `EuclideanSpace ℝ (Fin n)` to
`EuclideanSpace ℝ (Fin m)`. -/
noncomputable def ex1Constr {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  toEuclideanCLM A x - b

/-- Definitional unfolding of `ex1Constr`. -/
theorem ex1Constr_def {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ex1Constr A b x = toEuclideanCLM A x - b := rfl

/-- Smoothness (`C²`) of `ex1Cost W`. -/
theorem contDiff_ex1Cost {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ContDiff ℝ 2 (ex1Cost W) :=
  (contDiff_id).inner ℝ (toEuclideanCLM W).contDiff

/-- Smoothness (`C²`) of `ex1HalfCost W`. -/
theorem contDiff_ex1HalfCost {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 2 (ex1HalfCost W) :=
  contDiff_const.mul (contDiff_ex1Cost W)

/-- Smoothness (`C²`) of `ex1Constr A b`. -/
theorem contDiff_ex1Constr {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) : ContDiff ℝ 2 (ex1Constr A b) :=
  (toEuclideanCLM A).contDiff.sub contDiff_const

/-- Exact Fréchet gradient of `ex1Cost W`: `∇(xᵀ W x) = (W + Wᵀ) x`. -/
theorem hasGradientAt_ex1Cost {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (ex1Cost W) (toEuclideanCLM (W + Wᵀ) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasFDerivAt_id x).inner ℝ (toEuclideanCLM W).hasFDerivAt
  refine h.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    id_eq, toEuclideanCLM_add, inner_add_left]
  rw [← adjoint_toEuclideanCLM, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]
  rw [real_inner_comm ((toEuclideanCLM W) x) v, add_comm]

/-- Gradient formula for `ex1Cost W`. -/
@[simp]
theorem gradient_ex1Cost {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (ex1Cost W) x = toEuclideanCLM (W + Wᵀ) x :=
  (hasGradientAt_ex1Cost W x).gradient

/-- When `W` is symmetric, the gradient of `ex1Cost W` is `2 • toEuclideanCLM W x`. -/
theorem gradient_ex1Cost_of_isSymm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (ex1Cost W) x = (2 : ℝ) • toEuclideanCLM W x := by
  rw [gradient_ex1Cost, toEuclideanCLM_add, hW.eq, two_smul]

/-- For symmetric `W`, the gradient of `ex1HalfCost W` is `toEuclideanCLM W x`. -/
theorem hasGradientAt_ex1HalfCost_of_isSymm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsSymm) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (ex1HalfCost W) (toEuclideanCLM W x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasGradientAt_ex1Cost W x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  refine h.congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    toEuclideanCLM_add, hW.eq, inner_add_left]
  ring

/-- Gradient formula for `ex1HalfCost W` when `W` is symmetric. -/
theorem gradient_ex1HalfCost_of_isSymm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (x : EuclideanSpace ℝ (Fin n)) :
    gradient (ex1HalfCost W) x = toEuclideanCLM W x :=
  (hasGradientAt_ex1HalfCost_of_isSymm hW x).gradient

/-- Exact Fréchet derivative of `ex1Constr A b`. -/
theorem hasFDerivAt_ex1Constr {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (ex1Constr A b) (toEuclideanCLM A) x :=
  (toEuclideanCLM A).hasFDerivAt.sub_const b

/-- Value of `fderiv ℝ (ex1Constr A b) x`. -/
@[simp]
theorem fderiv_ex1Constr {n m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (ex1Constr A b) x = toEuclideanCLM A :=
  (hasFDerivAt_ex1Constr A b x).fderiv

/-- Primal PDGD field of the quadratic-affine problem with symmetric `W` and normalized
cost `ex1HalfCost W`: `pdgdPrimalField = -W x - Aᵀ λ`. -/
theorem ex1_pdgdPrimalField {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    pdgdPrimalField (ex1HalfCost W) (ex1Constr A b) x lam =
      -toEuclideanCLM W x - toEuclideanCLM Aᵀ lam := by
  rw [pdgdPrimalField_def, gradient_ex1HalfCost_of_isSymm hW x, fderiv_ex1Constr,
    adjoint_toEuclideanCLM]

/-- Repaired PDGD control law for `ex1HalfCost W` (with symmetric `W`) and `ex1Constr A b`,
with `+ b` in `-(Ax - b) = -Ax + b`. -/
theorem ex1_pdgdControl {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsSymm)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    pdgdControl (ex1HalfCost W) (ex1Constr A b) k α x lam =
      -(toEuclideanCLM A x - b) +
        k • toEuclideanCLM A (toEuclideanCLM W x + toEuclideanCLM Aᵀ lam) -
        (α / 2) • (lam + k • (toEuclideanCLM A x - b)) := by
  rw [pdgdControl_def, ex1_pdgdPrimalField hW, fderiv_ex1Constr, ex1Constr_def]
  have hneg : -toEuclideanCLM W x - toEuclideanCLM Aᵀ lam =
      -(toEuclideanCLM W x + toEuclideanCLM Aᵀ lam) := by abel
  rw [hneg, map_neg, smul_neg, sub_neg_eq_add]

/-- Exponential manifold attractivity instantiated on the quadratic-affine problem
(`ex1HalfCost W`, `ex1Constr A b`), including `n = 3, m = 2`. -/
theorem ex1_pdgdStorage_le_exp {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀,
      HasDerivAt x (pdgdPrimalField (ex1HalfCost W) (ex1Constr A b) (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀,
      HasDerivAt lam
        (ex1Constr A b (x s) + pdgdControl (ex1HalfCost W) (ex1Constr A b) k α (x s) (lam s)) s) :
    pdgdStorage (ex1Constr A b) k (x t) (lam t) ≤
      pdgdStorage (ex1Constr A b) k (x t₀) (lam t₀) * Real.exp (-α * (t - t₀)) :=
  pdgdStorage_le_exp ht hx hlam fun s _ ↦ (hasFDerivAt_ex1Constr A b (x s)).differentiableAt

/-- Forward invariance of `pdgdManifold (ex1Constr A b) k` instantiated on the quadratic-affine
problem, including `n = 3, m = 2`. -/
theorem ex1_mem_pdgdManifold_of_mem {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t)
    (hinit : (x t₀, lam t₀) ∈ pdgdManifold (ex1Constr A b) k)
    (hx : ∀ s ∈ Ici t₀,
      HasDerivAt x (pdgdPrimalField (ex1HalfCost W) (ex1Constr A b) (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀,
      HasDerivAt lam
        (ex1Constr A b (x s) + pdgdControl (ex1HalfCost W) (ex1Constr A b) k α (x s) (lam s)) s) :
    (x t, lam t) ∈ pdgdManifold (ex1Constr A b) k ∧
      HasDerivAt x (pdgdTargetField (ex1HalfCost W) (ex1Constr A b) k (x t)) t :=
  mem_pdgdManifold_of_mem ht hinit hx hlam
    fun s _ ↦ (hasFDerivAt_ex1Constr A b (x s)).differentiableAt

/-- For `W = 1`, `gradient (ex1Cost 1) x = 2 • x ≠ x` whenever `x ≠ 0`. -/
theorem ex1Cost_one_gradient_ne {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gradient (ex1Cost (1 : Matrix (Fin n) (Fin n) ℝ)) x = (2 : ℝ) • x ∧
      gradient (ex1Cost (1 : Matrix (Fin n) (Fin n) ℝ)) x ≠ x := by
  have hg : gradient (ex1Cost (1 : Matrix (Fin n) (Fin n) ℝ)) x = (2 : ℝ) • x := by
    rw [gradient_ex1Cost_of_isSymm Matrix.isSymm_one, toEuclideanCLM_one]
  refine ⟨hg, fun heq ↦ hx ?_⟩
  rw [hg, two_smul, add_eq_left] at heq
  exact heq

/-- Literal control expression `-Ax - b + k A W x + k A Aᵀ λ - (α / 2)(λ + k A x - k b)`
with `-b` in place of `+b`. -/
noncomputable def ex1LiteralControl {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  -toEuclideanCLM A x - b + k • toEuclideanCLM A (toEuclideanCLM W x + toEuclideanCLM Aᵀ lam) -
    (α / 2) • (lam + k • (toEuclideanCLM A x - b))

/-- Definitional unfolding of `ex1LiteralControl`. -/
theorem ex1LiteralControl_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    ex1LiteralControl W A b k α x lam =
      -toEuclideanCLM A x - b + k • toEuclideanCLM A (toEuclideanCLM W x + toEuclideanCLM Aᵀ lam) -
        (α / 2) • (lam + k • (toEuclideanCLM A x - b)) := rfl

/-- Counterexample for literal `ex1LiteralControl` at `n = 3, m = 2`: with `W = 1`,
`A = !![1, 0, 0; 0, 1, 0]`, `b = !₂[1, 0]`, `k = 1`, `α = 10`, `x₀ = 0`,
`lam₀ = !₂[4 / 5, 0] ∈ dualOrthant 2`, the closed-loop trajectory satisfies
`S'(0) = 1 / 5 > 0 > -(1 / 5) = -α * S(0)`, refuting `S' ≤ -α * S`. -/
theorem ex1LiteralControl_storage_erratum :
    let W : Matrix (Fin 3) (Fin 3) ℝ := 1
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 0], ![0, 1, 0]]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let k : ℝ := 1
    let α : ℝ := 10
    let x₀ : EuclideanSpace ℝ (Fin 3) := 0
    let lam₀ : EuclideanSpace ℝ (Fin 2) := !₂[4 / 5, 0]
    lam₀ ∈ dualOrthant 2 ∧
      ∃ (x : ℝ → EuclideanSpace ℝ (Fin 3)) (lam : ℝ → EuclideanSpace ℝ (Fin 2)),
        x 0 = x₀ ∧ lam 0 = lam₀ ∧
        HasDerivAt x (pdgdPrimalField (ex1Cost W) (ex1Constr A b) x₀ lam₀) 0 ∧
        HasDerivAt lam (ex1Constr A b x₀ + ex1LiteralControl W A b k α x₀ lam₀) 0 ∧
        HasDerivAt (fun s ↦ pdgdStorage (ex1Constr A b) k (x s) (lam s)) (1 / 5 : ℝ) 0 ∧
        pdgdStorage (ex1Constr A b) k x₀ lam₀ = 1 / 50 ∧
        (0 : ℝ) < (1 / 5 : ℝ) ∧ -(α * pdgdStorage (ex1Constr A b) k x₀ lam₀) < (1 / 5 : ℝ) := by
  intro W A b k α x₀ lam₀
  have hdual : lam₀ ∈ dualOrthant 2 := by
    rw [mem_dualOrthant_iff]
    intro i; fin_cases i <;> simp [lam₀]; norm_num
  let x'₀ : EuclideanSpace ℝ (Fin 3) := pdgdPrimalField (ex1Cost W) (ex1Constr A b) x₀ lam₀
  let lam'₀ : EuclideanSpace ℝ (Fin 2) := ex1Constr A b x₀ + ex1LiteralControl W A b k α x₀ lam₀
  let x : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ x₀ + s • x'₀
  let lam : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ lam₀ + s • lam'₀
  have hx : HasDerivAt x x'₀ 0 := by
    simpa [x] using ((hasDerivAt_id (0 : ℝ)).smul_const x'₀).const_add x₀
  have hlam : HasDerivAt lam lam'₀ 0 := by
    simpa [lam] using ((hasDerivAt_id (0 : ℝ)).smul_const lam'₀).const_add lam₀
  have hgx : HasDerivAt (fun s ↦ k • ex1Constr A b (x s)) (k • toEuclideanCLM A x'₀) 0 :=
    ((hasFDerivAt_ex1Constr A b (x 0)).comp_hasDerivAt 0 hx).const_smul k
  have hz : HasDerivAt (fun s ↦ lam s + k • ex1Constr A b (x s))
      (lam'₀ + k • toEuclideanCLM A x'₀) 0 := hlam.add hgx
  have hS_deriv : HasDerivAt (fun s ↦ pdgdStorage (ex1Constr A b) k (x s) (lam s))
      ⟪lam₀ + k • ex1Constr A b x₀, lam'₀ + k • toEuclideanCLM A x'₀⟫_ℝ 0 := by
    refine ((hz.norm_sq).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [x, lam, zero_smul, add_zero]; ring
  have hx'₀_val : x'₀ = !₂[-(4 / 5 : ℝ), 0, 0] := by
    rw [show x'₀ = pdgdPrimalField (ex1Cost W) (ex1Constr A b) x₀ lam₀ from rfl,
      pdgdPrimalField_def, gradient_ex1Cost_of_isSymm Matrix.isSymm_one, fderiv_ex1Constr,
      adjoint_toEuclideanCLM]
    ext i; fin_cases i <;>
      simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclideanCLM_transpose_apply_coord, Fin.sum_univ_two, x₀, lam₀, A] <;> norm_num
  have hz₀_val : lam₀ + k • ex1Constr A b x₀ = !₂[-(1 / 5 : ℝ), 0] := by
    ext i; fin_cases i <;>
      simp only [ex1Constr_def, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclideanCLM_apply_coord, Fin.sum_univ_three, x₀, lam₀, b, k, A] <;> norm_num
  have hz'₀_val : lam'₀ + k • toEuclideanCLM A x'₀ = !₂[-(1 : ℝ), 0] := by
    rw [show lam'₀ = ex1Constr A b x₀ + ex1LiteralControl W A b k α x₀ lam₀ from rfl,
      ex1Constr_def, ex1LiteralControl_def, hx'₀_val]
    ext i; fin_cases i <;>
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclideanCLM_apply_coord, Fin.sum_univ_two, Fin.sum_univ_three, x₀, lam₀, A, W, b, k,
        α] <;> norm_num
  have hinner :
      ⟪lam₀ + k • ex1Constr A b x₀, lam'₀ + k • toEuclideanCLM A x'₀⟫_ℝ = (1 / 5 : ℝ) := by
    rw [hz₀_val, hz'₀_val, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hS0 : pdgdStorage (ex1Constr A b) k x₀ lam₀ = 1 / 50 := by
    rw [pdgdStorage_def, hz₀_val, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  rw [hinner] at hS_deriv
  refine ⟨hdual, x, lam, by simp [x], by simp [lam], hx, hlam, hS_deriv, hS0,
    by norm_num, by rw [hS0]; norm_num [α]⟩

end Example1

/-! ### Section 2.4, Example 2: Convex QP with Linear Constraints and Penalty Regularization -/

section Example2

/-- Quadratic weighting matrix `W = (1 / 4) I₂`. -/
noncomputable def ex2W : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 4, 0], ![0, 1 / 4]]

/-- Linear cost vector `F = (-1 / 2, 1 / 4)`. -/
noncomputable def ex2F : EuclideanSpace ℝ (Fin 2) :=
  !₂[-1 / 2, 1 / 4]

/-- Linear inequality constraint matrix `A = [[1, -1], [0, -1]]`. -/
noncomputable def ex2A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -1], ![0, -1]]

/-- Regularized convex quadratic cost `f(x) = (1 / 4) ‖x‖² - (1 / 2) x₀ + (1 / 4) x₁`. -/
noncomputable def ex2Cost (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1

/-- Definitional unfolding of `ex2Cost`. -/
theorem ex2Cost_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex2Cost x = (1 / 4 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * x 0 + (1 / 4 : ℝ) * x 1 := rfl

/-- Linear inequality constraint map `g(x) = A x`. -/
noncomputable def ex2Constr (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toEuclideanCLM ex2A x

/-- Definitional unfolding of `ex2Constr`. -/
theorem ex2Constr_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex2Constr x = toEuclideanCLM ex2A x := rfl

/-- Exact constrained minimizer `x* = (1 / 4, 1 / 4)` for `ex2Cost` on `feasibleSet ex2Constr`. -/
noncomputable def ex2Opt : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / 4, 1 / 4]

/-- Symmetry of `ex2W`. -/
theorem ex2W_isSymm : ex2W.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Matrix-inner-product identity `ex2Cost x = ⟪x, ex2W x⟫ + ⟪ex2F, x⟫`. -/
theorem ex2Cost_eq_quad (x : EuclideanSpace ℝ (Fin 2)) :
    ex2Cost x = ⟪x, toEuclideanCLM ex2W x⟫_ℝ + ⟪ex2F, x⟫_ℝ := by
  rw [ex2Cost_def, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [toEuclideanCLM_apply_coord, Fin.sum_univ_two, ex2W, ex2F, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
  ring

/-- Smoothness (`C²`) of `ex2Cost`. -/
theorem contDiff_ex2Cost : ContDiff ℝ 2 ex2Cost := by
  have heq : ex2Cost = fun x ↦ ⟪x, toEuclideanCLM ex2W x⟫_ℝ + ⟪ex2F, x⟫_ℝ := funext ex2Cost_eq_quad
  rw [heq]
  exact ((contDiff_id).inner ℝ (toEuclideanCLM ex2W).contDiff).add
    ((contDiff_const).inner ℝ contDiff_id)

/-- Exact Fréchet gradient of `ex2Cost`: `2 W x + F = (1 / 2) x + F`. -/
theorem hasGradientAt_ex2Cost (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ex2Cost ((2 : ℝ) • toEuclideanCLM ex2W x + ex2F) x := by
  have h1 : HasGradientAt (fun y ↦ ⟪y, toEuclideanCLM ex2W y⟫_ℝ)
      ((2 : ℝ) • toEuclideanCLM ex2W x) x := by
    have hg := hasGradientAt_ex1Cost ex2W x
    rwa [toEuclideanCLM_add, ex2W_isSymm.eq, ← two_smul ℝ] at hg
  have h2 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪ex2F, y⟫_ℝ) ex2F x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ex2F).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum := h1.hasFDerivAt.add h2.hasFDerivAt
  rw [← map_add] at hsum
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  dsimp only [Pi.add_apply]
  exact ex2Cost_eq_quad y

/-- Gradient formula for `ex2Cost` in matrix form and simplified `(1 / 2) • x + ex2F` form. -/
theorem gradient_ex2Cost (x : EuclideanSpace ℝ (Fin 2)) :
    gradient ex2Cost x = (2 : ℝ) • toEuclideanCLM ex2W x + ex2F ∧
      gradient ex2Cost x = (1 / 2 : ℝ) • x + ex2F := by
  have h1 := (hasGradientAt_ex2Cost x).gradient
  have h2 : (2 : ℝ) • toEuclideanCLM ex2W x = (1 / 2 : ℝ) • x := by
    ext i; revert i; rw [Fin.forall_fin_two]
    constructor <;>
      (simp only [PiLp.smul_apply, smul_eq_mul, toEuclideanCLM_apply_coord, Fin.sum_univ_two,
        ex2W, Matrix.of_apply]; norm_num; ring)
  exact ⟨h1, by rw [h1, h2]⟩

/-- Strong convexity of `ex2Cost` on `Set.univ` with modulus `μ = 1 / 2`. -/
theorem strongConvexOn_ex2Cost : StrongConvexOn Set.univ (1 / 2 : ℝ) ex2Cost := by
  have hgrad : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      HasGradientAt ex2Cost ((1 / 2 : ℝ) • x + ex2F) x := fun x _ ↦ by
    rw [← (gradient_ex2Cost x).2, (gradient_ex2Cost x).1]; exact hasGradientAt_ex2Cost x
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ hgrad]
  intro x _ y _
  have hdiff : ((1 / 2 : ℝ) • y + ex2F) - ((1 / 2 : ℝ) • x + ex2F) = (1 / 2 : ℝ) • (y - x) := by
    module
  rw [hdiff, inner_smul_left, real_inner_self_eq_norm_sq, starRingEnd_apply, star_trivial]

/-- Second-order Hessian coercivity `HasStrongConvexHessian ex2Cost (1 / 2)`. -/
theorem hasStrongConvexHessian_ex2Cost : HasStrongConvexHessian ex2Cost (1 / 2 : ℝ) :=
  (hasStrongConvexHessian_iff_strongConvexOn (by norm_num) contDiff_ex2Cost).mpr
    strongConvexOn_ex2Cost

/-- Matrix bound `ex2Aᵀ * ex2A ≤ 3 • I₂`. -/
theorem ex2A_transpose_mul_self_le :
    ex2Aᵀ * ex2A ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [transpose_mul_self_le_iff]
  intro v
  rw [PiLp.inner_apply, Fin.sum_univ_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [ex2A, toEuclideanCLM_apply_coord, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]

/-- Exact Fréchet derivative of `ex2Constr`. -/
theorem fderiv_ex2Constr (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ex2Constr x = toEuclideanCLM ex2A :=
  (toEuclideanCLM ex2A).hasFDerivAt.fderiv

/-- Primal PDGD field for `(ex2Cost, ex2Constr)`: `pdgdPrimalField = -2 W x - F - Aᵀ λ`. -/
theorem ex2_pdgdPrimalField (x lam : EuclideanSpace ℝ (Fin 2)) :
    pdgdPrimalField ex2Cost ex2Constr x lam =
      -(2 : ℝ) • toEuclideanCLM ex2W x - ex2F - toEuclideanCLM ex2Aᵀ lam := by
  rw [pdgdPrimalField_def, (gradient_ex2Cost x).1, fderiv_ex2Constr, adjoint_toEuclideanCLM]
  module

/-- Controlled PDGD feedback law for `(ex2Cost, ex2Constr)`:
`-A x + 2 k A W x + k A F + k A Aᵀ λ - (α / 2)(λ + k A x)`. -/
theorem ex2_pdgdControl (k α : ℝ) (x lam : EuclideanSpace ℝ (Fin 2)) :
    pdgdControl ex2Cost ex2Constr k α x lam =
      -toEuclideanCLM ex2A x + (2 * k) • toEuclideanCLM ex2A (toEuclideanCLM ex2W x) +
        k • toEuclideanCLM ex2A ex2F + k • toEuclideanCLM ex2A (toEuclideanCLM ex2Aᵀ lam) -
        (α / 2) • (lam + k • toEuclideanCLM ex2A x) := by
  rw [pdgdControl_def, ex2_pdgdPrimalField, fderiv_ex2Constr, ex2Constr_def]
  have h1 : -(2 : ℝ) • toEuclideanCLM ex2W x - ex2F - toEuclideanCLM ex2Aᵀ lam =
      -(((2 : ℝ) • toEuclideanCLM ex2W x + ex2F) + toEuclideanCLM ex2Aᵀ lam) := by module
  rw [h1, map_neg, map_add, map_add, map_smul, smul_neg, sub_neg_eq_add, smul_add, smul_add,
    smul_smul]
  module

/-- Exponential manifold attractivity instantiated on `(ex2Cost, ex2Constr)`. -/
theorem ex2_pdgdStorage_le_exp {k α t₀ t : ℝ}
    {x lam : ℝ → EuclideanSpace ℝ (Fin 2)} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField ex2Cost ex2Constr (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀,
      HasDerivAt lam (ex2Constr (x s) + pdgdControl ex2Cost ex2Constr k α (x s) (lam s)) s) :
    pdgdStorage ex2Constr k (x t) (lam t) ≤
      pdgdStorage ex2Constr k (x t₀) (lam t₀) * Real.exp (-α * (t - t₀)) :=
  pdgdStorage_le_exp ht hx hlam fun _ _ ↦ (toEuclideanCLM ex2A).differentiableAt

/-- Instantiation of `target_exp_stable_matrix` on `(ex2Cost, ex2Constr)` with `k = 1 / 100`
(`0.01`), `μ = 1 / 2`, `q₂ = 3`, and rate `μ - k * q₂ = 47 / 100 > 0`. -/
theorem ex2_target_exp_stable :
    ∃ xEq : EuclideanSpace ℝ (Fin 2),
      pdgdTargetField ex2Cost ex2Constr (1 / 100 : ℝ) xEq = 0 ∧
      (∀ y, pdgdTargetField ex2Cost ex2Constr (1 / 100 : ℝ) y = 0 → y = xEq) ∧
      (∀ (x : ℝ → EuclideanSpace ℝ (Fin 2)) (t₀ t : ℝ), t₀ ≤ t →
        (∀ s ∈ Ici t₀,
          HasDerivAt x (pdgdTargetField ex2Cost ex2Constr (1 / 100 : ℝ) (x s)) s) →
        ‖pdgdTargetField ex2Cost ex2Constr (1 / 100 : ℝ) (x t)‖ ≤
          ‖pdgdTargetField ex2Cost ex2Constr (1 / 100 : ℝ) (x t₀)‖ *
            Real.exp (-(47 / 100 : ℝ) * (t - t₀)) ∧
        ‖x t - xEq‖ ≤
          (100 / 47 : ℝ) * ‖pdgdTargetField ex2Cost ex2Constr (1 / 100 : ℝ) (x t₀)‖ *
            Real.exp (-(47 / 100 : ℝ) * (t - t₀))) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ toEuclideanCLM ex2A z - 0) = ex2Constr := by
    ext z i; simp [ex2Constr_def]
  have h := target_exp_stable_matrix (f := ex2Cost) ex2A 0 (k := (1 / 100 : ℝ))
    (μ := (1 / 2 : ℝ)) (q₂ := (3 : ℝ)) (by norm_num) (by norm_num) contDiff_ex2Cost
    strongConvexOn_ex2Cost ex2A_transpose_mul_self_le
  simpa only [heq, show (1 / 2 : ℝ) - (1 / 100 : ℝ) * 3 = 47 / 100 by norm_num,
    show (47 / 100 : ℝ)⁻¹ = 100 / 47 by norm_num] using h

/-- `ex2Opt = (1 / 4, 1 / 4)` belongs to `feasibleSet ex2Constr`. -/
theorem ex2Opt_mem_feasibleSet : ex2Opt ∈ feasibleSet ex2Constr := by
  rw [mem_feasibleSet_iff]
  intro i
  fin_cases i <;>
    simp only [ex2Constr_def, toEuclideanCLM_apply_coord, Fin.sum_univ_two, ex2Opt, ex2A,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num

/-- `ex2Opt = (1 / 4, 1 / 4)` is the unique global minimizer of `ex2Cost` on
`feasibleSet ex2Constr`. -/
theorem ex2Opt_unique_isMinOn :
    ∀ x ∈ feasibleSet ex2Constr,
      ex2Cost ex2Opt ≤ ex2Cost x ∧ (ex2Cost x = ex2Cost ex2Opt → x = ex2Opt) := by
  intro x hx
  have hx0 : x 0 - x 1 ≤ 0 := by
    have h0 := (mem_feasibleSet_iff ex2Constr x).mp hx 0
    simpa only [ex2Constr_def, toEuclideanCLM_apply_coord, Fin.sum_univ_two, ex2A,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul,
      ← sub_eq_add_neg] using h0
  have hid : ex2Cost x - ex2Cost ex2Opt =
      (1 / 4 : ℝ) * ((x 0 - 1 / 4) ^ 2 + (x 1 - 1 / 4) ^ 2) + (3 / 8 : ℝ) * (x 1 - x 0) := by
    simp only [ex2Cost_def, ex2Opt, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hnonneg : 0 ≤ ex2Cost x - ex2Cost ex2Opt := by
    rw [hid]; nlinarith [sq_nonneg (x 0 - 1 / 4), sq_nonneg (x 1 - 1 / 4)]
  refine ⟨by linarith, fun heq ↦ ?_⟩
  have hzero : (1 / 4 : ℝ) * ((x 0 - 1 / 4) ^ 2 + (x 1 - 1 / 4) ^ 2) +
      (3 / 8 : ℝ) * (x 1 - x 0) = 0 := by linarith
  have hsq0 : x 0 - 1 / 4 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (x 1 - 1 / 4)]) (sq_nonneg _))
  have hsq1 : x 1 - 1 / 4 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg (x 0 - 1 / 4)]) (sq_nonneg _))
  ext i; fin_cases i <;> simp [ex2Opt] <;> linarith

/-- The unconstrained minimizer `(1, -1 / 2)` of `ex2Cost` lies outside `feasibleSet ex2Constr`. -/
theorem ex2UnconstrainedMin_not_mem_feasibleSet :
    (!₂[1, -1 / 2] : EuclideanSpace ℝ (Fin 2)) ∉ feasibleSet ex2Constr ∧
      gradient ex2Cost !₂[1, -1 / 2] = 0 := by
  refine ⟨fun hmem ↦ ?_, ?_⟩
  · have h1 := (mem_feasibleSet_iff ex2Constr !₂[1, -1 / 2]).mp hmem 1
    simp only [ex2Constr_def, toEuclideanCLM_apply_coord, Fin.sum_univ_two, ex2A,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    linarith
  · rw [(gradient_ex2Cost !₂[1, -1 / 2]).2]
    ext i; fin_cases i <;> simp [ex2F] <;> norm_num

end Example2

/-! ### Section 2.4, Example 3 & Remark 4: Rosenbrock Cost, Disk Constraint, Condition Number -/

section Example3

/-- Rosenbrock test function `f(x) = (1 - x₀)² + 100 (x₁ - x₀²)²`. -/
noncomputable def rosenbrock (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - x 0) ^ 2 + 100 * (x 1 - (x 0) ^ 2) ^ 2

/-- Definitional unfolding of `rosenbrock`. -/
theorem rosenbrock_def (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrock x = (1 - x 0) ^ 2 + 100 * (x 1 - (x 0) ^ 2) ^ 2 := rfl

/-- Unique global minimizer `(1, 1)` of `rosenbrock`. -/
noncomputable def rosenbrockMin : EuclideanSpace ℝ (Fin 2) :=
  !₂[1, 1]

/-- Gradient vector field of `rosenbrock`. -/
noncomputable def rosenbrockGrad (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * x 0 - 2 - 400 * x 0 * (x 1 - (x 0) ^ 2), 200 * (x 1 - (x 0) ^ 2)]

/-- Disk inequality constraint `g(x) = x₀² + x₁² - 2`. -/
noncomputable def ex3Constr (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  !₂[(x 0) ^ 2 + (x 1) ^ 2 - 2]

/-- Definitional unfolding of `ex3Constr`. -/
theorem ex3Constr_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex3Constr x = !₂[(x 0) ^ 2 + (x 1) ^ 2 - 2] := rfl

/-- Global unconstrained and constrained optimality properties of `rosenbrockMin = (1, 1)`. -/
theorem rosenbrock_min_props :
    rosenbrock rosenbrockMin = 0 ∧ (∀ x, 0 ≤ rosenbrock x) ∧
      (∀ x, rosenbrock x = 0 → x = rosenbrockMin) ∧ rosenbrockMin ∈ feasibleSet ex3Constr := by
  refine ⟨by simp [rosenbrock_def, rosenbrockMin], fun x ↦ by rw [rosenbrock_def]; positivity,
    fun x hx ↦ ?_, ?_⟩
  · rw [rosenbrock_def] at hx
    have h0 : 1 - x 0 = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by nlinarith [sq_nonneg (x 1 - (x 0) ^ 2)]) (sq_nonneg _))
    have h1 : x 1 - (x 0) ^ 2 = 0 := sq_eq_zero_iff.mp (le_antisymm
      (by nlinarith [sq_nonneg (1 - x 0)]) (sq_nonneg _))
    ext i; fin_cases i <;> simp [rosenbrockMin]
    · linarith
    · nlinarith
  · rw [mem_feasibleSet_iff]; intro i; fin_cases i
    simp [ex3Constr_def, rosenbrockMin]; norm_num

/-- Smoothness (`C²`) of `rosenbrock`. -/
theorem contDiff_rosenbrock : ContDiff ℝ 2 rosenbrock := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have heq : rosenbrock = fun x ↦ (1 - p₀ x) ^ 2 + 100 * (p₁ x - (p₀ x) ^ 2) ^ 2 := rfl
  rw [heq]
  exact ((contDiff_const.sub p₀.contDiff).pow 2).add
    (contDiff_const.mul ((p₁.contDiff.sub (p₀.contDiff.pow 2)).pow 2))

/-- Exact Fréchet gradient of `rosenbrock`. -/
theorem hasGradientAt_rosenbrock (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt rosenbrock (rosenbrockGrad x) x := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp₀ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) p₀ x := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) p₁ x := p₁.hasFDerivAt
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 - z 0) ^ 2)
      ((-2 * (1 - x 0)) • p₀) x := by
    refine ((hp₀.const_sub 1).pow 2).congr_fderiv ?_
    ext v; simp [p₀]
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 100 * (z 1 - (z 0) ^ 2) ^ 2)
      ((200 * (x 1 - (x 0) ^ 2)) • (p₁ - (2 * x 0) • p₀)) x := by
    have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2) ((2 * x 0) • p₀) x := by
      refine (hp₀.pow 2).congr_fderiv ?_
      ext v; simp [p₀]
    refine (((hp₁.sub hsq).pow 2).const_mul (100 : ℝ)).congr_fderiv ?_
    ext v; simp [p₀, p₁]; ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h1.add h2).congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp [rosenbrockGrad, p₀, p₁]; ring

/-- Gradient of `rosenbrock`. -/
@[simp]
theorem gradient_rosenbrock (x : EuclideanSpace ℝ (Fin 2)) :
    gradient rosenbrock x = rosenbrockGrad x :=
  (hasGradientAt_rosenbrock x).gradient

/-- Exact Fréchet derivative of `ex3Constr`. -/
theorem hasFDerivAt_ex3Constr (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ex3Constr (toEuclideanCLM (Matrix.of ![![2 * x 0, 2 * x 1]])) x := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp₀ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) p₀ x := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) p₁ x := p₁.hasFDerivAt
  have hs0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2) ((2 * x 0) • p₀) x := by
    refine (hp₀.pow 2).congr_fderiv ?_; ext v; simp [p₀]
  have hs1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1) ^ 2) ((2 * x 1) • p₁) x := by
    refine (hp₁.pow 2).congr_fderiv ?_; ext v; simp [p₁]
  refine hasFDerivAt_fin1_euc ((hs0.add hs1).sub_const 2) fun v ↦ ?_
  simp only [add_apply, smul_apply, smul_eq_mul, toEuclideanCLM_apply_coord,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, p₀, p₁]; rfl

/-- Derivative of `ex3Constr`. -/
@[simp]
theorem fderiv_ex3Constr (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ex3Constr x = toEuclideanCLM (Matrix.of ![![2 * x 0, 2 * x 1]]) :=
  (hasFDerivAt_ex3Constr x).fderiv

/-- Primal PDGD vector field for `(rosenbrock, ex3Constr)`. -/
theorem ex3_pdgdPrimalField (x : EuclideanSpace ℝ (Fin 2)) (lam : EuclideanSpace ℝ (Fin 1)) :
    pdgdPrimalField rosenbrock ex3Constr x lam =
      !₂[400 * x 0 * (x 1 - (x 0) ^ 2) + 2 - 2 * x 0 - 2 * x 0 * lam 0,
        200 * (x 0) ^ 2 - 200 * x 1 - 2 * x 1 * lam 0] := by
  rw [pdgdPrimalField_def, gradient_rosenbrock, fderiv_ex3Constr, adjoint_toEuclideanCLM]
  ext i; revert i; rw [Fin.forall_fin_two]
  have hcoord : ∀ i : Fin 2, (-rosenbrockGrad x -
      toEuclideanCLM (Matrix.of ![![2 * x 0, 2 * x 1]])ᵀ lam) i =
      (!₂[400 * x 0 * (x 1 - (x 0) ^ 2) + 2 - 2 * x 0 - 2 * x 0 * lam 0,
        200 * (x 0) ^ 2 - 200 * x 1 - 2 * x 1 * lam 0] : EuclideanSpace ℝ (Fin 2)) i := fun i ↦ by
    rw [PiLp.sub_apply, PiLp.neg_apply, toEuclideanCLM_transpose_apply_coord, Fin.sum_univ_one]
    fin_cases i <;> simp [rosenbrockGrad] <;> ring
  exact ⟨hcoord 0, hcoord 1⟩

/-- Controlled PDGD dual control for `(rosenbrock, ex3Constr)`. -/
theorem ex3_pdgdControl (k α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (lam : EuclideanSpace ℝ (Fin 1)) :
    pdgdControl rosenbrock ex3Constr k α x lam 0 =
      -(x 0) ^ 2 - (x 1) ^ 2 + 2 -
        k * (800 * (x 0) ^ 2 * (x 1 - (x 0) ^ 2) + 4 * x 0 - 4 * (x 0) ^ 2 -
          4 * (x 0) ^ 2 * lam 0) -
        k * (400 * (x 0) ^ 2 * x 1 - 400 * (x 1) ^ 2 - 4 * (x 1) ^ 2 * lam 0) -
        (α / 2) * (lam 0 + k * ((x 0) ^ 2 + (x 1) ^ 2 - 2)) := by
  rw [pdgdControl_def, ex3_pdgdPrimalField, fderiv_ex3Constr, ex3Constr_def]
  simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    toEuclideanCLM_apply_coord, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Control law for `(rosenbrock, ex3Constr)` specialized to `k = 1 / 1000`, `α = 5`. -/
theorem ex3_pdgdControl_params (x : EuclideanSpace ℝ (Fin 2)) (lam : EuclideanSpace ℝ (Fin 1)) :
    pdgdControl rosenbrock ex3Constr (1 / 1000 : ℝ) 5 x lam 0 =
      -(x 0) ^ 2 - (x 1) ^ 2 + 2 -
        (1 / 1000 : ℝ) * (800 * (x 0) ^ 2 * (x 1 - (x 0) ^ 2) + 4 * x 0 - 4 * (x 0) ^ 2 -
          4 * (x 0) ^ 2 * lam 0) -
        (1 / 1000 : ℝ) * (400 * (x 0) ^ 2 * x 1 - 400 * (x 1) ^ 2 - 4 * (x 1) ^ 2 * lam 0) -
        (5 / 2 : ℝ) * (lam 0 + (1 / 1000 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2 - 2)) :=
  ex3_pdgdControl (1 / 1000 : ℝ) 5 x lam

/-- Storage derivative and exponential decay instantiated on `(rosenbrock, ex3Constr)` with
`k = 1 / 1000`, `α = 5`. -/
theorem ex3_pdgdStorage_le_exp {t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {lam : ℝ → EuclideanSpace ℝ (Fin 1)} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField rosenbrock ex3Constr (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀,
      HasDerivAt lam
        (ex3Constr (x s) + pdgdControl rosenbrock ex3Constr (1 / 1000 : ℝ) 5 (x s) (lam s)) s) :
    HasDerivAt (fun s ↦ pdgdStorage ex3Constr (1 / 1000 : ℝ) (x s) (lam s))
        (-5 * pdgdStorage ex3Constr (1 / 1000 : ℝ) (x t) (lam t)) t ∧
      pdgdStorage ex3Constr (1 / 1000 : ℝ) (x t) (lam t) ≤
        pdgdStorage ex3Constr (1 / 1000 : ℝ) (x t₀) (lam t₀) * Real.exp (-5 * (t - t₀)) :=
  ⟨hasDerivAt_pdgdStorage (hx t ht) (hlam t ht) (hasFDerivAt_ex3Constr (x t)).differentiableAt,
    pdgdStorage_le_exp ht hx hlam fun s _ ↦ (hasFDerivAt_ex3Constr (x s)).differentiableAt⟩

/-- Exact Hessian matrix of `rosenbrock` at `rosenbrockMin = (1, 1)` in the standard basis:
`[[802, -400], [-400, 200]]`. -/
theorem hessianMatrix_rosenbrock_at_min :
    TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) rosenbrock rosenbrockMin =
      Matrix.of ![![802, -400], ![-400, 200]] := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0v : ∀ v : EuclideanSpace ℝ (Fin 2), p₀ v = v 0 := fun _ ↦ rfl
  have hp1v : ∀ v : EuclideanSpace ℝ (Fin 2), p₁ v = v 1 := fun _ ↦ rfl
  have hp₀ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) p₀ rosenbrockMin := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) p₁ rosenbrockMin := p₁.hasFDerivAt
  have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2)
      ((2 : ℝ) • p₀) rosenbrockMin := by
    refine (hp₀.pow 2).congr_fderiv ?_; ext v; simp [rosenbrockMin, p₀]
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
      2 * z 0 - 2 - 400 * z 0 * (z 1 - (z 0) ^ 2)) ((802 : ℝ) • p₀ - (400 : ℝ) • p₁)
      rosenbrockMin := by
    have hlin := (hp₀.const_mul (2 : ℝ)).sub_const 2
    have hmul : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (400 * z 0) * (z 1 - (z 0) ^ 2))
        ((400 : ℝ) • (p₁ - (2 : ℝ) • p₀)) rosenbrockMin := by
      refine ((hp₀.const_mul 400).mul (hp₁.sub hsq)).congr_fderiv ?_
      ext v; simp [rosenbrockMin, p₀, p₁]
    refine (hlin.sub hmul).congr_fderiv ?_
    ext v; simp [p₀, p₁]; ring
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ 200 * (z 1 - (z 0) ^ 2))
      ((200 : ℝ) • (p₁ - (2 : ℝ) • p₀)) rosenbrockMin :=
    (hp₁.sub hsq).const_mul 200
  have hgrad_fderiv :
      HasFDerivAt (gradient rosenbrock)
        (toEuclideanCLM (Matrix.of ![![802, -400], ![-400, 200]])) rosenbrockMin := by
    rw [show gradient rosenbrock = rosenbrockGrad from funext gradient_rosenbrock]
    refine hasFDerivAt_fin2_euc hd0 hd1 (fun v ↦ ?_) (fun v ↦ ?_) <;>
      simp only [sub_apply, smul_apply, smul_eq_mul, hp0v, hp1v,
        toEuclideanCLM_apply_coord, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> ring
  have hop : TauCeti.hessianOperator rosenbrock rosenbrockMin =
      toEuclideanCLM (Matrix.of ![![802, -400], ![-400, 200]]) := by
    rw [← TauCeti.fderiv_gradient]
    exact hgrad_fderiv.fderiv
  ext i j
  rw [TauCeti.hessianMatrix_apply, ← TauCeti.inner_hessianOperator_left, hop,
    PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [EuclideanSpace.basisFun_apply]

/-- Largest eigenvalue `λ_max = 501 + √250601` of the Rosenbrock Hessian at `(1, 1)`. -/
noncomputable def lamMax : ℝ :=
  501 + Real.sqrt 250601

/-- Smallest eigenvalue `λ_min = 501 - √250601` of the Rosenbrock Hessian at `(1, 1)`. -/
noncomputable def lamMin : ℝ :=
  501 - Real.sqrt 250601

/-- Positivity, ordering, trace (`1002`), and determinant (`400`) of `lamMax` and `lamMin`. -/
theorem rosenbrock_eigenvalues_pos_lt_sum_mul :
    0 < lamMin ∧ lamMin < lamMax ∧ lamMax + lamMin = 1002 ∧ lamMax * lamMin = 400 := by
  have hsqrt_pos : 0 < Real.sqrt 250601 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 250601 < 501 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq : Real.sqrt 250601 ^ 2 = 250601 := Real.sq_sqrt (by norm_num)
  refine ⟨by dsimp [lamMin]; linarith, by dsimp [lamMin, lamMax]; linarith,
    by dsimp [lamMax, lamMin]; ring, by dsimp [lamMax, lamMin]; nlinarith⟩

/-- Explicit nonzero eigenvectors for `lamMax` and `lamMin` of the Rosenbrock Hessian
at `(1, 1)`. -/
theorem rosenbrock_hessian_eigenvectors :
    let H := TauCeti.hessianMatrix (EuclideanSpace.basisFun (Fin 2) ℝ) rosenbrock rosenbrockMin
    let vMax : Fin 2 → ℝ := ![lamMax - 200, -400]
    let vMin : Fin 2 → ℝ := ![lamMin - 200, -400]
    vMax ≠ 0 ∧ vMin ≠ 0 ∧ H *ᵥ vMax = lamMax • vMax ∧ H *ᵥ vMin = lamMin • vMin := by
  intro H vMax vMin
  have hH : H = Matrix.of ![![802, -400], ![-400, 200]] := hessianMatrix_rosenbrock_at_min
  have hsq : Real.sqrt 250601 ^ 2 = 250601 := Real.sq_sqrt (by norm_num)
  have hpolyMax : lamMax ^ 2 - 1002 * lamMax + 400 = 0 := by dsimp [lamMax]; nlinarith
  have hpolyMin : lamMin ^ 2 - 1002 * lamMin + 400 = 0 := by dsimp [lamMin]; nlinarith
  refine ⟨fun h ↦ by simpa [vMax] using congrFun h 1,
    fun h ↦ by simpa [vMin] using congrFun h 1, ?_, ?_⟩
  · ext i; rw [hH]; fin_cases i <;> simp [vMax, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination -hpolyMax
    · ring
  · ext i; rw [hH]; fin_cases i <;> simp [vMin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination -hpolyMin
    · ring

/-- Spectral condition number bounds `2508 < λ_max / λ_min < 2508.01` at `(1, 1)`. -/
theorem rosenbrock_condition_number_bounds :
    (2508 : ℝ) < lamMax / lamMin ∧ lamMax / lamMin < (250801 / 100 : ℝ) := by
  have hvals := rosenbrock_eigenvalues_pos_lt_sum_mul
  have hratio : lamMax / lamMin = lamMax ^ 2 / 400 := by
    field_simp [hvals.1.ne']; nlinarith [hvals.2.2.2]
  have hsq : Real.sqrt 250601 ^ 2 = 250601 := Real.sq_sqrt (by norm_num)
  have hrew : (1002 : ℝ) * Real.sqrt 250601 = Real.sqrt (1002 ^ 2 * 250601) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hlow_sqrt : (501598 : ℝ) < 1002 * Real.sqrt 250601 :=
    hrew ▸ (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hup_sqrt : (1002 : ℝ) * Real.sqrt 250601 < 501602 :=
    hrew ▸ (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hlam_sq : lamMax ^ 2 = 501602 + 1002 * Real.sqrt 250601 := by dsimp [lamMax]; nlinarith
  rw [hratio, hlam_sq]
  constructor <;> linarith

end Example3

/-! ### Section 2.4, Example 4: Nonconvex Constraints and Literal `u₁` Erratum -/

section Example4

/-- Nonconvex constraint map `g(x) = ((x₀ - 1)³ - x₁ + 1, x₀ + x₁ - 2)`. -/
noncomputable def ex4Constr (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(x 0 - 1) ^ 3 - x 1 + 1, x 0 + x 1 - 2]

/-- Definitional unfolding of `ex4Constr`. -/
theorem ex4Constr_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex4Constr x = !₂[(x 0 - 1) ^ 3 - x 1 + 1, x 0 + x 1 - 2] := rfl

/-- Feasibility and global constrained optimality of `rosenbrockMin = (1, 1)` under `ex4Constr`. -/
theorem rosenbrockMin_mem_feasibleSet_ex4 :
    rosenbrockMin ∈ feasibleSet ex4Constr ∧ ex4Constr rosenbrockMin = 0 ∧
      IsMinOn rosenbrock (feasibleSet ex4Constr) rosenbrockMin := by
  have h0 : ex4Constr rosenbrockMin = 0 := by
    ext i; fin_cases i <;> simp [ex4Constr_def, rosenbrockMin]; norm_num
  have hmem : rosenbrockMin ∈ feasibleSet ex4Constr := by
    rw [mem_feasibleSet_iff]; intro i; rw [h0]; simp
  refine ⟨hmem, h0, fun x _ ↦ ?_⟩
  rw [rosenbrock_min_props.1]
  exact rosenbrock_min_props.2.1 x

/-- Exact Fréchet derivative of `ex4Constr`. -/
theorem hasFDerivAt_ex4Constr (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ex4Constr
      (toEuclideanCLM (Matrix.of ![![3 * (x 0 - 1) ^ 2, -1], ![1, 1]])) x := by
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hp0v : ∀ v : EuclideanSpace ℝ (Fin 2), p₀ v = v 0 := fun _ ↦ rfl
  have hp1v : ∀ v : EuclideanSpace ℝ (Fin 2), p₁ v = v 1 := fun _ ↦ rfl
  have hp₀ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) p₀ x := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) p₁ x := p₁.hasFDerivAt
  have hcub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 - 1) ^ 3)
      ((3 * (x 0 - 1) ^ 2) • p₀) x := by
    refine ((hp₀.sub_const 1).pow 3).congr_fderiv ?_
    ext v; simp [p₀]
  refine hasFDerivAt_fin2_euc ((hcub.sub hp₁).add_const 1) ((hp₀.add hp₁).sub_const 2)
      (fun v ↦ ?_) (fun v ↦ ?_) <;>
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hp0v, hp1v,
      toEuclideanCLM_apply_coord, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring

/-- Derivative of `ex4Constr`. -/
@[simp]
theorem fderiv_ex4Constr (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ ex4Constr x = toEuclideanCLM (Matrix.of ![![3 * (x 0 - 1) ^ 2, -1], ![1, 1]]) :=
  (hasFDerivAt_ex4Constr x).fderiv

/-- Primal PDGD vector field of `(rosenbrock, ex4Constr)`. -/
theorem ex4_pdgdPrimalField (x lam : EuclideanSpace ℝ (Fin 2)) :
    pdgdPrimalField rosenbrock ex4Constr x lam =
      !₂[400 * x 0 * (x 1 - (x 0) ^ 2) - 2 * x 0 + 2 - 3 * lam 0 * (x 0 - 1) ^ 2 - lam 1,
        200 * (x 0) ^ 2 - 200 * x 1 + lam 0 - lam 1] := by
  rw [pdgdPrimalField_def, gradient_rosenbrock, fderiv_ex4Constr, adjoint_toEuclideanCLM]
  ext i; revert i; rw [Fin.forall_fin_two]
  have hcoord : ∀ i : Fin 2, (-rosenbrockGrad x -
      toEuclideanCLM (Matrix.of ![![3 * (x 0 - 1) ^ 2, -1], ![1, 1]])ᵀ lam) i =
      (!₂[400 * x 0 * (x 1 - (x 0) ^ 2) - 2 * x 0 + 2 - 3 * lam 0 * (x 0 - 1) ^ 2 - lam 1,
        200 * (x 0) ^ 2 - 200 * x 1 + lam 0 - lam 1] : EuclideanSpace ℝ (Fin 2)) i := fun i ↦ by
    rw [PiLp.sub_apply, PiLp.neg_apply, toEuclideanCLM_transpose_apply_coord, Fin.sum_univ_two]
    fin_cases i <;> simp [rosenbrockGrad] <;> ring
  exact ⟨hcoord 0, hcoord 1⟩

/-- First coordinate of `pdgdControl` for `(rosenbrock, ex4Constr)` (repaired `u₁` with
`+ k * (200 * (x 0)^2 - 200 * x 1 + lam 0 - lam 1)`). -/
theorem ex4_pdgdControl_zero (k α : ℝ) (x lam : EuclideanSpace ℝ (Fin 2)) :
    pdgdControl rosenbrock ex4Constr k α x lam 0 =
      -(x 0 - 1) ^ 3 + x 1 - 1 -
        3 * k * (x 0 - 1) ^ 2 * (400 * x 0 * (x 1 - (x 0) ^ 2)) -
        3 * k * (x 0 - 1) ^ 2 * (-2 * x 0 + 2 - 3 * lam 0 * (x 0 - 1) ^ 2 - lam 1) +
        k * (200 * (x 0) ^ 2 - 200 * x 1 + lam 0 - lam 1) -
        (α / 2) * (lam 0 + k * ((x 0 - 1) ^ 3 - x 1 + 1)) := by
  rw [pdgdControl_def, ex4_pdgdPrimalField, fderiv_ex4Constr, ex4Constr_def]
  simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    toEuclideanCLM_apply_coord, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Second coordinate of `pdgdControl` for `(rosenbrock, ex4Constr)`. -/
theorem ex4_pdgdControl_one (k α : ℝ) (x lam : EuclideanSpace ℝ (Fin 2)) :
    pdgdControl rosenbrock ex4Constr k α x lam 1 =
      -x 0 - x 1 + 2 -
        k * (400 * x 0 * (x 1 - (x 0) ^ 2) - 2 * x 0 + 2 - 3 * lam 0 * (x 0 - 1) ^ 2 - lam 1) -
        k * (200 * (x 0) ^ 2 - 200 * x 1 + lam 0 - lam 1) -
        (α / 2) * (lam 1 + k * (x 0 + x 1 - 2)) := by
  rw [pdgdControl_def, ex4_pdgdPrimalField, fderiv_ex4Constr, ex4Constr_def]
  simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    toEuclideanCLM_apply_coord, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Exponential manifold attractivity instantiated on `(rosenbrock, ex4Constr)`. -/
theorem ex4_pdgdStorage_le_exp {k α t₀ t : ℝ} {x lam : ℝ → EuclideanSpace ℝ (Fin 2)} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField rosenbrock ex4Constr (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀,
      HasDerivAt lam (ex4Constr (x s) + pdgdControl rosenbrock ex4Constr k α (x s) (lam s)) s) :
    pdgdStorage ex4Constr k (x t) (lam t) ≤
      pdgdStorage ex4Constr k (x t₀) (lam t₀) * Real.exp (-α * (t - t₀)) :=
  pdgdStorage_le_exp ht hx hlam fun s _ ↦ (hasFDerivAt_ex4Constr (x s)).differentiableAt

/-- Literal first-coordinate control expression with the inverted sign
`- k * (200 * (x 0)^2 - 200 * x 1 + lam 0 - lam 1)`. -/
noncomputable def ex4LiteralU1 (k α : ℝ) (x lam : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(x 0 - 1) ^ 3 + x 1 - 1 -
    3 * k * (x 0 - 1) ^ 2 * (400 * x 0 * (x 1 - (x 0) ^ 2)) -
    3 * k * (x 0 - 1) ^ 2 * (-2 * x 0 + 2 - 3 * lam 0 * (x 0 - 1) ^ 2 - lam 1) -
    k * (200 * (x 0) ^ 2 - 200 * x 1 + lam 0 - lam 1) -
    (α / 2) * (lam 0 + k * ((x 0 - 1) ^ 3 - x 1 + 1))

/-- Definitional unfolding of `ex4LiteralU1`. -/
theorem ex4LiteralU1_def (k α : ℝ) (x lam : EuclideanSpace ℝ (Fin 2)) :
    ex4LiteralU1 k α x lam =
      -(x 0 - 1) ^ 3 + x 1 - 1 -
        3 * k * (x 0 - 1) ^ 2 * (400 * x 0 * (x 1 - (x 0) ^ 2)) -
        3 * k * (x 0 - 1) ^ 2 * (-2 * x 0 + 2 - 3 * lam 0 * (x 0 - 1) ^ 2 - lam 1) -
        k * (200 * (x 0) ^ 2 - 200 * x 1 + lam 0 - lam 1) -
        (α / 2) * (lam 0 + k * ((x 0 - 1) ^ 3 - x 1 + 1)) := rfl

/-- Counterexample for literal `ex4LiteralU1`: at `k = 1`, `α = 5`, `x₀ = (0, 1)`,
`lam₀ = (2, 0) ∈ dualOrthant 2`, the closed-loop storage derivative under `ex4LiteralU1` is
`391 > 0 > -5 = -α * S(x₀, lam₀)`, refuting `S' ≤ -α * S`. -/
theorem ex4_literal_control_erratum :
    let k : ℝ := 1
    let α : ℝ := 5
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let lam₀ : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let uLit : EuclideanSpace ℝ (Fin 2) :=
      !₂[ex4LiteralU1 k α x₀ lam₀, pdgdControl rosenbrock ex4Constr k α x₀ lam₀ 1]
    lam₀ ∈ dualOrthant 2 ∧
      ∃ (x lam : ℝ → EuclideanSpace ℝ (Fin 2)),
        x 0 = x₀ ∧ lam 0 = lam₀ ∧
        HasDerivAt x (pdgdPrimalField rosenbrock ex4Constr x₀ lam₀) 0 ∧
        HasDerivAt lam (ex4Constr x₀ + uLit) 0 ∧
        HasDerivAt (fun s ↦ pdgdStorage ex4Constr k (x s) (lam s)) (391 : ℝ) 0 ∧
        pdgdStorage ex4Constr k x₀ lam₀ = 1 ∧
        (0 : ℝ) < (391 : ℝ) ∧ -(α * pdgdStorage ex4Constr k x₀ lam₀) < (391 : ℝ) := by
  intro k α x₀ lam₀ uLit
  have hdual : lam₀ ∈ dualOrthant 2 := by
    rw [mem_dualOrthant_iff]; intro i; fin_cases i <;> simp [lam₀]
  let x'₀ : EuclideanSpace ℝ (Fin 2) := pdgdPrimalField rosenbrock ex4Constr x₀ lam₀
  let lam'₀ : EuclideanSpace ℝ (Fin 2) := ex4Constr x₀ + uLit
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x₀ + s • x'₀
  let lam : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ lam₀ + s • lam'₀
  have hx0 : x 0 = x₀ := by simp [x]
  have hx : HasDerivAt x x'₀ 0 := by
    simpa [x] using ((hasDerivAt_id (0 : ℝ)).smul_const x'₀).const_add x₀
  have hlam : HasDerivAt lam lam'₀ 0 := by
    simpa [lam] using ((hasDerivAt_id (0 : ℝ)).smul_const lam'₀).const_add lam₀
  have hgx : HasDerivAt (fun s ↦ k • ex4Constr (x s))
      (k • toEuclideanCLM (Matrix.of ![![3 * (x₀ 0 - 1) ^ 2, -1], ![1, 1]]) x'₀) 0 := by
    have h1 := (hasFDerivAt_ex4Constr (x 0)).comp_hasDerivAt 0 hx
    rw [hx0] at h1
    exact h1.const_smul k
  have hz : HasDerivAt (fun s ↦ lam s + k • ex4Constr (x s))
      (lam'₀ + k • toEuclideanCLM (Matrix.of ![![3 * (x₀ 0 - 1) ^ 2, -1], ![1, 1]]) x'₀) 0 :=
    hlam.add hgx
  have hS_deriv : HasDerivAt (fun s ↦ pdgdStorage ex4Constr k (x s) (lam s))
      ⟪lam₀ + k • ex4Constr x₀,
        lam'₀ + k • toEuclideanCLM (Matrix.of ![![3 * (x₀ 0 - 1) ^ 2, -1], ![1, 1]]) x'₀⟫_ℝ 0 := by
    refine ((hz.norm_sq).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [x, lam, zero_smul, add_zero]; ring
  have hx'₀_val : x'₀ = !₂[-4, -198] := by
    rw [show x'₀ = pdgdPrimalField rosenbrock ex4Constr x₀ lam₀ from rfl, ex4_pdgdPrimalField]
    ext i; fin_cases i <;> simp [x₀, lam₀] <;> norm_num
  have hz₀_val : lam₀ + k • ex4Constr x₀ = !₂[1, -1] := by
    ext i; fin_cases i <;> simp [ex4Constr_def, x₀, lam₀, k] <;> norm_num
  have huLit_val : uLit = !₂[417 / 2, 411 / 2] := by
    ext i; fin_cases i
    · change ex4LiteralU1 k α x₀ lam₀ = 417 / 2
      rw [ex4LiteralU1_def]; simp [x₀, lam₀, k, α]; norm_num
    · change pdgdControl rosenbrock ex4Constr k α x₀ lam₀ 1 = 411 / 2
      rw [ex4_pdgdControl_one]; simp [x₀, lam₀, k, α]; norm_num
  have hz'₀_val :
      lam'₀ + k • toEuclideanCLM (Matrix.of ![![3 * (x₀ 0 - 1) ^ 2, -1], ![1, 1]]) x'₀ =
        !₂[787 / 2, 5 / 2] := by
    rw [show lam'₀ = ex4Constr x₀ + uLit from rfl, huLit_val, hx'₀_val]
    ext i; fin_cases i <;>
      simp only [ex4Constr_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclideanCLM_apply_coord, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, x₀, k] <;> norm_num
  have hinner :
      ⟪lam₀ + k • ex4Constr x₀, lam'₀ + k •
        toEuclideanCLM (Matrix.of ![![3 * (x₀ 0 - 1) ^ 2, -1], ![1, 1]]) x'₀⟫_ℝ = 391 := by
    rw [hz₀_val, hz'₀_val, PiLp.inner_apply, Fin.sum_univ_two]; simp; norm_num
  have hS0 : pdgdStorage ex4Constr k x₀ lam₀ = 1 := by
    rw [pdgdStorage_def, hz₀_val, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  rw [hinner] at hS_deriv
  refine ⟨hdual, x, lam, hx0, by simp [lam], hx, hlam, hS_deriv, hS0,
    by norm_num, by rw [hS0]; norm_num [α]⟩

end Example4

/-! ### Section 3.3: CBF-Inspired Controlled PDGD Numerical Example -/

section CBFExample

/-- Explicit evaluation of `cbfControl` on `ex2Cost` and `ex2Constr`. -/
theorem ex2_cbfControl_apply (k α : ℝ) (x lam : EuclideanSpace ℝ (Fin 2)) :
    cbfControl ex2Cost ex2Constr k α x lam =
      !₂[-toEuclideanCLM ex2A x 0 - (1 / (2 * lam 0)) *
          (-2 * k * toEuclideanCLM ex2A (toEuclideanCLM ex2W x) 0 -
            k * toEuclideanCLM ex2A ex2F 0 -
            k * toEuclideanCLM ex2A (toEuclideanCLM ex2Aᵀ lam) 0 +
            (α / 2) * ((lam 0) ^ 2 + k * toEuclideanCLM ex2A x 0)),
        -toEuclideanCLM ex2A x 1 - (1 / (2 * lam 1)) *
          (-2 * k * toEuclideanCLM ex2A (toEuclideanCLM ex2W x) 1 -
            k * toEuclideanCLM ex2A ex2F 1 -
            k * toEuclideanCLM ex2A (toEuclideanCLM ex2Aᵀ lam) 1 +
            (α / 2) * ((lam 1) ^ 2 + k * toEuclideanCLM ex2A x 1))] := by
  ext i; revert i; rw [Fin.forall_fin_two]
  have step : ∀ i : Fin 2, cbfControl ex2Cost ex2Constr k α x lam i =
      -toEuclideanCLM ex2A x i - (1 / (2 * lam i)) *
        (-2 * k * toEuclideanCLM ex2A (toEuclideanCLM ex2W x) i -
          k * toEuclideanCLM ex2A ex2F i -
          k * toEuclideanCLM ex2A (toEuclideanCLM ex2Aᵀ lam) i +
          (α / 2) * ((lam i) ^ 2 + k * toEuclideanCLM ex2A x i)) := fun i ↦ by
    rw [cbfControl_apply, fderiv_ex2Constr, ex2_pdgdPrimalField, ex2Constr_def]
    have hp : -(2 : ℝ) • toEuclideanCLM ex2W x - ex2F - toEuclideanCLM ex2Aᵀ lam =
        -((2 : ℝ) • toEuclideanCLM ex2W x + ex2F + toEuclideanCLM ex2Aᵀ lam) := by module
    rw [hp, map_neg, map_add, map_add, map_smul]
    simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  exact ⟨by simpa using step 0, by simpa using step 1⟩

/-- Coordinate form of `cbfDualField` on `ex2Cost`, `ex2Constr` with `k = 1 / 5`, `α = 10`. -/
theorem ex2_cbfDualField_apply (x lam : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    cbfDualField ex2Cost ex2Constr (1 / 5 : ℝ) 10 x lam i =
      -(1 / (2 * lam i)) *
        (-(2 / 5 : ℝ) * toEuclideanCLM ex2A (toEuclideanCLM ex2W x) i -
          (1 / 5 : ℝ) * toEuclideanCLM ex2A ex2F i -
          (1 / 5 : ℝ) * toEuclideanCLM ex2A (toEuclideanCLM ex2Aᵀ lam) i +
          5 * ((lam i) ^ 2 + (1 / 5 : ℝ) * toEuclideanCLM ex2A x i)) := by
  rw [cbfDualField_apply, fderiv_ex2Constr, ex2_pdgdPrimalField, ex2Constr_def]
  have hp : -(2 : ℝ) • toEuclideanCLM ex2W x - ex2F - toEuclideanCLM ex2Aᵀ lam =
      -((2 : ℝ) • toEuclideanCLM ex2W x + ex2F + toEuclideanCLM ex2Aᵀ lam) := by module
  rw [hp, map_neg, map_add, map_add, map_smul]
  simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Storage derivative, exponential decay, and feasible-set forward invariance instantiated on the
CBF-controlled `(ex2Cost, ex2Constr)` dynamics with `k = 1 / 5`, `α = 10`. -/
theorem ex2_cbf_instantiation {t₀ t : ℝ} {x lam : ℝ → EuclideanSpace ℝ (Fin 2)} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField ex2Cost ex2Constr (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀,
      HasDerivAt lam (cbfDualField ex2Cost ex2Constr (1 / 5 : ℝ) 10 (x s) (lam s)) s)
    (hne : ∀ s ∈ Ici t₀, ∀ i, lam s i ≠ 0) :
    HasDerivAt (fun s ↦ cbfStorage ex2Constr (1 / 5 : ℝ) (x s) (lam s))
        (-10 * cbfStorage ex2Constr (1 / 5 : ℝ) (x t) (lam t)) t ∧
      cbfStorage ex2Constr (1 / 5 : ℝ) (x t) (lam t) ≤
        cbfStorage ex2Constr (1 / 5 : ℝ) (x t₀) (lam t₀) * Real.exp (-10 * (t - t₀)) ∧
      ((x t₀, lam t₀) ∈ cbfManifold ex2Constr (1 / 5 : ℝ) → x t ∈ feasibleSet ex2Constr) := by
  have hg : ∀ s ∈ Ici t₀, DifferentiableAt ℝ ex2Constr (x s) :=
    fun s _ ↦ (toEuclideanCLM ex2A).differentiableAt
  refine ⟨hasDerivAt_cbfStorage (hx t ht) (hlam t ht) (hg t ht) (hne t ht),
    cbfStorage_le_exp ht hx hlam hg hne, fun hinit ↦ ?_⟩
  exact mem_feasibleSet_of_mem_cbfManifold_traj (by norm_num) ht hinit hx hlam hg hne

/-- Concrete positive-multiplier point on `cbfManifold ex2Constr (1 / 5)`. -/
theorem ex2_cbfManifold_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-25, 20]
    let lam₀ : EuclideanSpace ℝ (Fin 2) := !₂[3, 2]
    (x₀, lam₀) ∈ cbfManifold ex2Constr (1 / 5 : ℝ) ∧
      x₀ ∈ feasibleSet ex2Constr ∧ ∀ i, 0 < lam₀ i := by
  intro x₀ lam₀
  have hmem : (x₀, lam₀) ∈ cbfManifold ex2Constr (1 / 5 : ℝ) := by
    rw [mem_cbfManifold_iff]; intro i; fin_cases i <;>
      simp only [ex2Constr_def, toEuclideanCLM_apply_coord, Fin.sum_univ_two, x₀, lam₀, ex2A,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  exact ⟨hmem, mem_feasibleSet_of_mem_cbfManifold (by norm_num) hmem,
    fun i ↦ by fin_cases i <;> simp [lam₀]⟩

end CBFExample

/-! ### Section 4.2: Two- and Three-Parameter Controlled Gradient Estimator Examples -/

section CGEExamples

/-- Non-PE regressor for the two-parameter CGE example. -/
noncomputable def ex2Regressor (t : ℝ) : Fin 2 → ℝ :=
  ![1, (Real.sin t + Real.cos t) / (1 + t) ^ (1 / 2 : ℝ) -
    Real.sin t / (2 * (1 + t) ^ (3 / 2 : ℝ))]

/-- Definitional unfolding of `ex2Regressor`. -/
theorem ex2Regressor_def (t : ℝ) :
    ex2Regressor t = ![1, (Real.sin t + Real.cos t) / (1 + t) ^ (1 / 2 : ℝ) -
      Real.sin t / (2 * (1 + t) ^ (3 / 2 : ℝ))] := rfl

/-- Non-PE regressor for the three-parameter CGE example. -/
noncomputable def ex3Regressor (t : ℝ) : Fin 3 → ℝ :=
  ![1, Real.cos t, ex2Regressor t 1]

/-- Definitional unfolding of `ex3Regressor`. -/
theorem ex3Regressor_def (t : ℝ) :
    ex3Regressor t = ![1, Real.cos t, ex2Regressor t 1] := rfl

/-- True unknown parameter vector `θ = col(2, -2)` for the two-parameter CGE example. -/
noncomputable def ex2Theta : Fin 2 → ℝ :=
  ![2, -2]

/-- True unknown parameter vector `θ = col(1, 2, 3)` for the three-parameter CGE example. -/
noncomputable def ex3Theta : Fin 3 → ℝ :=
  ![1, 2, 3]

/-- Noise-free LRE outputs for `ex2Theta` and `ex3Theta`. -/
theorem ex_cge_lre_outputs (t : ℝ) :
    lreOutput ex2Regressor ex2Theta 0 t = 2 - 2 * ex2Regressor t 1 ∧
      lreOutput ex3Regressor ex3Theta 0 t = 1 + 2 * Real.cos t + 3 * ex2Regressor t 1 := by
  constructor
  · simp [lreOutput_apply, ex2Regressor_def, ex2Theta, dotProduct, Fin.sum_univ_two]; ring
  · simp [lreOutput_apply, ex3Regressor_def, ex3Theta, dotProduct, Fin.sum_univ_three]; ring

/-- Decay bound `|ex2Regressor t 1| ≤ 5 / (1 + t) ^ (1 / 2)` for `t ≥ 0`. -/
theorem ex2Regressor_coord_one_abs_le (t : ℝ) (ht : 0 ≤ t) :
    |ex2Regressor t 1| ≤ 5 / (1 + t) ^ (1 / 2 : ℝ) := by
  have h1t : 1 ≤ 1 + t := by linarith
  have hp1_pos : 0 < (1 + t) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hp_le : (1 + t) ^ (1 / 2 : ℝ) ≤ (1 + t) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1t (by norm_num)
  have hsin : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
  have hcos : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
  have hterm1 :
      |(Real.sin t + Real.cos t) / (1 + t) ^ (1 / 2 : ℝ)| ≤ 2 / (1 + t) ^ (1 / 2 : ℝ) := by
    rw [abs_div, abs_of_pos hp1_pos]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (by linarith)) hp1_pos.le
  have hterm2 :
      |Real.sin t / (2 * (1 + t) ^ (3 / 2 : ℝ))| ≤ 1 / (2 * (1 + t) ^ (1 / 2 : ℝ)) := by
    have hden : 0 < 2 * (1 + t) ^ (3 / 2 : ℝ) := by linarith [hp1_pos]
    rw [abs_div, abs_of_pos hden]
    calc |Real.sin t| / (2 * (1 + t) ^ (3 / 2 : ℝ))
        ≤ 1 / (2 * (1 + t) ^ (3 / 2 : ℝ)) := div_le_div_of_nonneg_right hsin hden.le
      _ ≤ 1 / (2 * (1 + t) ^ (1 / 2 : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hcoord : ex2Regressor t 1 = (Real.sin t + Real.cos t) / (1 + t) ^ (1 / 2 : ℝ) -
      Real.sin t / (2 * (1 + t) ^ (3 / 2 : ℝ)) := by simp [ex2Regressor_def]
  rw [hcoord]
  have htri : |(Real.sin t + Real.cos t) / (1 + t) ^ (1 / 2 : ℝ) -
        Real.sin t / (2 * (1 + t) ^ (3 / 2 : ℝ))| ≤
      |(Real.sin t + Real.cos t) / (1 + t) ^ (1 / 2 : ℝ)| +
        |Real.sin t / (2 * (1 + t) ^ (3 / 2 : ℝ))| := by
    simpa [sub_eq_add_neg, abs_neg] using
      abs_add_le ((Real.sin t + Real.cos t) / (1 + t) ^ (1 / 2 : ℝ))
        (-(Real.sin t / (2 * (1 + t) ^ (3 / 2 : ℝ))))
  calc |(Real.sin t + Real.cos t) / (1 + t) ^ (1 / 2 : ℝ) -
        Real.sin t / (2 * (1 + t) ^ (3 / 2 : ℝ))|
      ≤ |(Real.sin t + Real.cos t) / (1 + t) ^ (1 / 2 : ℝ)| +
        |Real.sin t / (2 * (1 + t) ^ (3 / 2 : ℝ))| := htri
    _ ≤ 2 / (1 + t) ^ (1 / 2 : ℝ) + 1 / (2 * (1 + t) ^ (1 / 2 : ℝ)) := add_le_add hterm1 hterm2
    _ = (5 / 2 : ℝ) / (1 + t) ^ (1 / 2 : ℝ) := by ring
    _ ≤ 5 / (1 + t) ^ (1 / 2 : ℝ) := div_le_div_of_nonneg_right (by norm_num) hp1_pos.le

/-- Inverse-linear square decay `(ex2Regressor t 1) ^ 2 ≤ 25 / (1 + t)` for `t ≥ 0`. -/
theorem ex2Regressor_sq_le (t : ℝ) (ht : 0 ≤ t) :
    (ex2Regressor t 1) ^ 2 ≤ 25 / (1 + t) := by
  have h1t : 0 < 1 + t := by linarith
  have hpow : ((1 + t) ^ (1 / 2 : ℝ)) ^ 2 = 1 + t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1t.le]; norm_num
  calc (ex2Regressor t 1) ^ 2 = |ex2Regressor t 1| ^ 2 := (sq_abs _).symm
    _ ≤ (5 / (1 + t) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (ex2Regressor_coord_one_abs_le t ht) 2
    _ = 25 / (1 + t) := by rw [div_pow, hpow]; norm_num

/-- Uniform boundedness of `ex2Regressor` on `[0, ∞)`. -/
theorem ex2Regressor_bounded (t : ℝ) (ht : 0 ≤ t) :
    |ex2Regressor t 1| ≤ 5 ∧ ex2Regressor t ⬝ᵥ ex2Regressor t ≤ 26 ∧ ‖ex2Regressor t‖ ≤ 5 := by
  have h1 : 1 ≤ (1 + t) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have habs : |ex2Regressor t 1| ≤ 5 :=
    (ex2Regressor_coord_one_abs_le t ht).trans (div_le_self (by norm_num) h1)
  have hsq : (ex2Regressor t 1) ^ 2 ≤ 25 :=
    (ex2Regressor_sq_le t ht).trans (div_le_self (by norm_num) (by linarith))
  have hdot : ex2Regressor t ⬝ᵥ ex2Regressor t ≤ 26 := by
    have h0 : ex2Regressor t 0 = 1 := by simp [ex2Regressor_def]
    simp only [dotProduct, Fin.sum_univ_two, h0]; linarith
  have hnorm : ‖ex2Regressor t‖ ≤ 5 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i
    · simp [ex2Regressor_def]
    · simpa [Real.norm_eq_abs] using habs
  exact ⟨habs, hdot, hnorm⟩

/-- Uniform boundedness of `ex3Regressor` on `[0, ∞)`. -/
theorem ex3Regressor_bounded (t : ℝ) (ht : 0 ≤ t) :
    ex3Regressor t ⬝ᵥ ex3Regressor t ≤ 27 ∧ ‖ex3Regressor t‖ ≤ 5 := by
  have hbd2 := ex2Regressor_bounded t ht
  have hsq : (ex2Regressor t 1) ^ 2 ≤ 25 :=
    (ex2Regressor_sq_le t ht).trans (div_le_self (by norm_num) (by linarith))
  have hcos : Real.cos t ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one t) 2
    rw [sq_abs] at h; linarith
  have hdot : ex3Regressor t ⬝ᵥ ex3Regressor t ≤ 27 := by
    simp only [ex3Regressor_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; linarith
  have hnorm : ‖ex3Regressor t‖ ≤ 5 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; fin_cases i
    · simp [ex3Regressor_def]
    · simp only [ex3Regressor_def, Real.norm_eq_abs]
      exact (Real.abs_cos_le_one t).trans (by norm_num)
    · simpa [ex3Regressor_def, Real.norm_eq_abs] using hbd2.1
  exact ⟨hdot, hnorm⟩

private lemma continuousOn_ex2_coord_one :
    ContinuousOn (fun τ : ℝ ↦ ex2Regressor τ 1) (Ici 0) := by
  have heq : (fun τ : ℝ ↦ ex2Regressor τ 1) = fun τ ↦
      (Real.sin τ + Real.cos τ) / (1 + τ) ^ (1 / 2 : ℝ) -
        Real.sin τ / (2 * (1 + τ) ^ (3 / 2 : ℝ)) := by ext τ; simp [ex2Regressor_def]
  rw [heq]
  have hbase : ContinuousOn (fun τ : ℝ ↦ 1 + τ) (Ici 0) := continuousOn_const.add continuousOn_id
  have hpos : ∀ τ ∈ Ici (0 : ℝ), 1 + τ ≠ 0 := fun τ hτ ↦ by have : 0 ≤ τ := hτ; linarith
  have hp1 : ContinuousOn (fun τ : ℝ ↦ (1 + τ) ^ (1 / 2 : ℝ)) (Ici 0) :=
    hbase.rpow_const fun τ hτ ↦ Or.inl (hpos τ hτ)
  have hp2 : ContinuousOn (fun τ : ℝ ↦ 2 * (1 + τ) ^ (3 / 2 : ℝ)) (Ici 0) :=
    continuousOn_const.mul (hbase.rpow_const fun τ hτ ↦ Or.inl (hpos τ hτ))
  have hne1 : ∀ τ ∈ Ici (0 : ℝ), (1 + τ) ^ (1 / 2 : ℝ) ≠ 0 :=
    fun τ hτ ↦ (Real.rpow_pos_of_pos (by have : 0 ≤ τ := hτ; linarith) _).ne'
  have hne2 : ∀ τ ∈ Ici (0 : ℝ), 2 * (1 + τ) ^ (3 / 2 : ℝ) ≠ 0 :=
    fun τ hτ ↦ mul_ne_zero two_ne_zero
      (Real.rpow_pos_of_pos (by have : 0 ≤ τ := hτ; linarith) _).ne'
  exact ((Real.continuous_sin.continuousOn.add Real.continuous_cos.continuousOn).div hp1 hne1).sub
    (Real.continuous_sin.continuousOn.div hp2 hne2)

private lemma integral_decay_and_not_pe {q : ℕ} {φ : ℝ → Fin q → ℝ} (v : Fin q → ℝ)
    (hv_dot : v ⬝ᵥ v = 1) (hdot_eq : ∀ τ, φ τ ⬝ᵥ v = ex2Regressor τ 1) :
    (∀ {t T : ℝ}, 0 ≤ t → 0 ≤ T →
      ∫ τ in t..(t + T), (φ τ ⬝ᵥ v) ^ 2 ≤ 25 * T / (1 + t)) ∧
    (∀ T : ℝ, 0 ≤ T → Tendsto (fun t ↦ ∫ τ in t..(t + T), (φ τ ⬝ᵥ v) ^ 2) atTop (𝓝 0)) ∧
    (∀ T α : ℝ, ¬ IsPersistentlyExciting φ T α) := by
  have hint_le : ∀ {t T : ℝ}, 0 ≤ t → 0 ≤ T →
      ∫ τ in t..(t + T), (φ τ ⬝ᵥ v) ^ 2 ≤ 25 * T / (1 + t) := by
    intro t T ht hT
    have hcont : ContinuousOn (fun τ ↦ (φ τ ⬝ᵥ v) ^ 2) (Icc t (t + T)) := by
      have heq : (fun τ ↦ (φ τ ⬝ᵥ v) ^ 2) = fun τ ↦ (ex2Regressor τ 1) ^ 2 := by
        ext τ; rw [hdot_eq]
      rw [heq]
      exact (continuousOn_ex2_coord_one.mono
        (fun τ (hτ : τ ∈ Icc t (t + T)) ↦ ht.trans hτ.1)).pow 2
    have hmono := intervalIntegral.integral_mono_on (by linarith)
      (hcont.intervalIntegrable_of_Icc (by linarith)) (intervalIntegrable_const (μ := volume))
      (fun τ hτ ↦ by
        rw [hdot_eq]
        calc (ex2Regressor τ 1) ^ 2 ≤ 25 / (1 + τ) := ex2Regressor_sq_le τ (ht.trans hτ.1)
          _ ≤ 25 / (1 + t) :=
              div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [hτ.1]))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith [show (t + T - t) * (25 / (1 + t)) = 25 * T / (1 + t) by ring]
  have htend : ∀ T : ℝ, 0 ≤ T →
      Tendsto (fun t ↦ ∫ τ in t..(t + T), (φ τ ⬝ᵥ v) ^ 2) atTop (𝓝 0) := fun T hT ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_id))
      (Eventually.of_forall fun t ↦
        intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun _ _ ↦ sq_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hint_le ht hT)
  refine ⟨hint_le, htend, fun T α hPE ↦ ?_⟩
  rcases (isPersistentlyExciting_iff φ T α).mp hPE with ⟨hT, hα, hbound⟩
  let t : ℝ := max 0 (25 * T / α)
  have ht0 : 0 ≤ t := le_max_left _ _
  have h1t : 25 * T / α < 1 + t := by linarith [le_max_right (0 : ℝ) (25 * T / α)]
  have hlt : 25 * T / (1 + t) < α := by
    rw [div_lt_iff₀ (by linarith)]
    calc 25 * T = α * (25 * T / α) := by field_simp [hα.ne']
      _ < α * (1 + t) := mul_lt_mul_of_pos_left h1t hα
  have h1 := hbound t ht0 v
  rw [hv_dot, mul_one] at h1
  linarith [hint_le ht0 hT.le]

/-- Decay of the directional excitation integral and failure of persistent excitation for
`ex2Regressor` (testing along `v = ![0, 1]`). -/
theorem ex2Regressor_not_pe :
    (∀ {t T : ℝ}, 0 ≤ t → 0 ≤ T →
      ∫ τ in t..(t + T), (ex2Regressor τ ⬝ᵥ ![0, 1]) ^ 2 ≤ 25 * T / (1 + t)) ∧
    (∀ T : ℝ, 0 ≤ T →
      Tendsto (fun t ↦ ∫ τ in t..(t + T), (ex2Regressor τ ⬝ᵥ ![0, 1]) ^ 2) atTop (𝓝 0)) ∧
    (∀ T α : ℝ, ¬ IsPersistentlyExciting ex2Regressor T α) :=
  integral_decay_and_not_pe ![0, 1] (by simp [dotProduct, Fin.sum_univ_two])
    (fun τ ↦ by simp [ex2Regressor_def, dotProduct, Fin.sum_univ_two])

/-- Decay of the directional excitation integral and failure of persistent excitation for
`ex3Regressor` (testing along `v = ![0, 0, 1]`). -/
theorem ex3Regressor_not_pe :
    (∀ {t T : ℝ}, 0 ≤ t → 0 ≤ T →
      ∫ τ in t..(t + T), (ex3Regressor τ ⬝ᵥ ![0, 0, 1]) ^ 2 ≤ 25 * T / (1 + t)) ∧
    (∀ T : ℝ, 0 ≤ T →
      Tendsto (fun t ↦ ∫ τ in t..(t + T), (ex3Regressor τ ⬝ᵥ ![0, 0, 1]) ^ 2) atTop (𝓝 0)) ∧
    (∀ T α : ℝ, ¬ IsPersistentlyExciting ex3Regressor T α) :=
  integral_decay_and_not_pe ![0, 0, 1] (by simp [dotProduct, Fin.sum_univ_three])
    (fun τ ↦ by simp [ex3Regressor_def, dotProduct, Fin.sum_univ_three])

/-- Positive definiteness of `P + Pᵀ` and global exponential stability of the `q = 2` CGE PEE for
`β = 3 / 4` (`0.75`, since `(2 - 1)(3/4)² < 8`) and `γ = 10`. -/
theorem ex2_cge_stability {Ω : Matrix (Fin 2) (Fin 2) ℝ} (hΩ : Ω.PosDef)
    {θErr : ℝ → Fin 2 → ℝ}
    (hODE : ∀ t ≥ 0,
      HasDerivAt θErr (-(10 : ℝ) • (cgeScalingMatrix 2 (3 / 4 : ℝ) *ᵥ (Ω *ᵥ θErr t))) t) :
    (cgeScalingMatrix 2 (3 / 4 : ℝ) + (cgeScalingMatrix 2 (3 / 4 : ℝ))ᵀ).PosDef ∧
      ∃ rate > 0, ∀ t ≥ 0,
        θErr t ⬝ᵥ (Ω *ᵥ θErr t) ≤ (θErr 0 ⬝ᵥ (Ω *ᵥ θErr 0)) * Real.exp (-rate * t) ∧
          Tendsto θErr atTop (𝓝 0) :=
  ⟨cgeScalingMatrix_symmPart_posDef (by norm_num) (by norm_num),
    cgePEE_posDef_exp_decay (by norm_num) hΩ (by norm_num) (by norm_num) hODE⟩

/-- Positive definiteness of `P + Pᵀ` and global exponential stability of the `q = 3` CGE PEE for
`β = 19 / 20` (`0.95`, since `(3 - 1)(19/20)² < 8`) and `γ = 100`. -/
theorem ex3_cge_stability {Ω : Matrix (Fin 3) (Fin 3) ℝ} (hΩ : Ω.PosDef)
    {θErr : ℝ → Fin 3 → ℝ}
    (hODE : ∀ t ≥ 0,
      HasDerivAt θErr (-(100 : ℝ) • (cgeScalingMatrix 3 (19 / 20 : ℝ) *ᵥ (Ω *ᵥ θErr t))) t) :
    (cgeScalingMatrix 3 (19 / 20 : ℝ) + (cgeScalingMatrix 3 (19 / 20 : ℝ))ᵀ).PosDef ∧
      ∃ rate > 0, ∀ t ≥ 0,
        θErr t ⬝ᵥ (Ω *ᵥ θErr t) ≤ (θErr 0 ⬝ᵥ (Ω *ᵥ θErr 0)) * Real.exp (-rate * t) ∧
          Tendsto θErr atTop (𝓝 0) :=
  ⟨cgeScalingMatrix_symmPart_posDef (by norm_num) (by norm_num),
    cgePEE_posDef_exp_decay (by norm_num) hΩ (by norm_num) (by norm_num) hODE⟩

end CGEExamples

end Papers.arxiv_2407_00780
