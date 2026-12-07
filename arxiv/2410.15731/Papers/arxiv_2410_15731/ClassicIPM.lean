module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Gao, Jinxin Xiong, Akang Wang, Qihong
   Duan, Jiang Xue, Qingjiang Shi, "IPM-LSTM: A Learning-Based Interior Point Method for Solving
   Nonlinear Programs", arXiv:2410.15731 (arXiv:2410.15731v1), https://arxiv.org/abs/2410.15731.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.Optimization.InteriorPoint.StandardFormQP
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Optimization.SteepestDescent.Kantorovich

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Classic Primal-Dual Interior Point Method and Newton Least-Squares Formulation

Formalization of Section 3.1 and the Newton least-squares problem of Section 3.2 of Gao et al.,
"IPM-LSTM: A Learning-Based Interior Point Method for Solving Nonlinear Programs"
(`arXiv:2410.15731`, `arXiv:2410.15731v1`, `main.tex`,
lines 221-298):

1. **Standard-Form Nonlinear Programs (`ClassicNLP`)**:
   Models the nonnegative-variable equality-constrained NLP
   $\min_{x \in \mathbb{R}^n} \{ f(x) \mid h(x) = 0,\, x \ge 0 \}$ on `EuclideanSpace ℝ (Fin n)`
   and `EuclideanSpace ℝ (Fin m)` (`ClassicNLP`, `ClassicNLP.IsC2`, `ClassicNLP.IsFeasible`,
   `ClassicNLP.lagrangian`), together with an exact bridge `ClassicNLP.toNonlinearProgram` to
   `Optimization.NonlinearProgram` preserving feasibility, Lagrangians, gradients, and Hessians.
2. **Euclidean $\ell_2$ Primal-Dual Carrier (`KKTVec`)**:
   Defines `KKTVec n m := EuclideanSpace ℝ (Fin n ⊕ Fin m ⊕ Fin n)` so the norm on primal-dual
   vectors $(x, \lambda, z)$ is the genuine Euclidean $\ell_2$ norm
   $\sqrt{\|x\|_2^2 + \|\lambda\|_2^2 + \|z\|_2^2}$, with packing/projection operators `packKKT`,
   `primalPart`, `eqDualPart`, `boundDualPart`, their continuous linear map forms, and full
   linearity, norm-splitting, and smoothness APIs.
3. **Perturbed KKT System and Centrality Estimates (`kktResidual`, `perturbedResidual`)**:
   Defines the perturbed KKT residual map $F_\mu(x, \lambda, z)$ and unperturbed system $F_0$,
   proves the equivalence between `IsPerturbedKKT 0` and `Optimization.NonlinearProgram.IsKKTPoint`,
   defines the centrality measure $\mu = \sigma [(z^\top x)/n]$ via
   `Optimization.InteriorPoint.compMeasure`, and proves the Cauchy-Schwarz / $\ell_2$
   complementarity bounds $(z^\top x) \le \sqrt{n} \|F_0(w)\|_2$ and
   $\|F_\mu(w) - F_0(w)\|_2 \le \sigma \|F_0(w)\|_2$.
4. **Block Newton Jacobian and Exact Fréchet Derivative (`kktJacobian`, `hasFDerivAt`)**:
   Constructs the $3 \times 3$ block Jacobian $J(x, \lambda, z)$ from `hessianMatrix` and
   constraint gradients, proves that `(Matrix.toEuclideanLin (P.kktJacobian w))`
   `.toContinuousLinearMap` is the exact Fréchet derivative of `P.kktResidual μ` at every $w$
   when `P.IsC2`, and establishes continuity of `P.kktJacobian` and `P.kktResidual 0`.
5. **Newton Linear System, Least-Squares Bridge, and Fraction-to-Boundary Step**:
   Formalizes the exact Newton equation $J(w) y = -F_{\mu}(w)$ (`IsExactNewtonStep`), connects it
   to `Matrix.IsLeastSquaresSol`, the normal equations, and `Optimization.quadLeastSquaresObj`
   (unconditionally and when `IsUnit (P.kktJacobian w)`), builds the classic fraction-to-boundary
   step using `Optimization.InteriorPoint.stepToBoundary` with strict positivity preservation, and
   gives a concrete non-degenerate `Fin 2` NLP witness.

## Main declarations

- `ClassicNLP`, `ClassicNLP.IsC2`, `ClassicNLP.IsFeasible`, `ClassicNLP.lagrangian`,
  `ClassicNLP.toNonlinearProgram`, `ClassicNLP.isFeasible_iff_toNonlinearProgram`,
  `ClassicNLP.lagrangian_eq_toNonlinearProgram`.
- `KKTVec`, `packKKT`, `primalPart`, `eqDualPart`, `boundDualPart`, `packKKTCLM`, `primalPartCLM`,
  `eqDualPartCLM`, `boundDualPartCLM`, `norm_sq_packKKT`.
- `ClassicNLP.kktResidual`, `ClassicNLP.IsPerturbedKKT`,
  `ClassicNLP.isPerturbedKKT_zero_iff_isKKTPoint`, `centralityMeasure`, `muParam`,
  `ClassicNLP.perturbedResidual`, `dotProduct_boundDual_primal_le`,
  `centralityMeasure_le_norm_kktResidual_zero`, `norm_perturbedResidual_sub_kktResidual_zero_eq`,
  `norm_perturbedResidual_sub_kktResidual_zero_le`.
- `ClassicNLP.eqConJacobian`, `ClassicNLP.lagrangianHessian`,
  `ClassicNLP.lagrangianHessian_eq_toNonlinearProgram`, `ClassicNLP.kktJacobian`,
  `ClassicNLP.hasFDerivAt_kktResidual`, `ClassicNLP.continuous_kktJacobian`,
  `ClassicNLP.continuous_kktResidual`.
- `ClassicNLP.IsExactNewtonStep`, `ClassicNLP.isExactNewtonStep_iff_isLeastSquaresSol_of_isUnit`,
  `ClassicNLP.isExactNewtonStep_iff_quadLeastSquaresObj_eq_zero`,
  `ClassicNLP.isLeastSquaresSol_newton_iff_normal_eq`, `classicStepToBoundary`,
  `ClassicIPMFractionStep`, `classicStepToBoundary_pos`, `classicIPMFractionStep_pos`,
  `fin2_classicNLP_newton_leastSquares_witness`.

## Source correspondence

- Standard-form NLP (`eq:NLP`, lines 222-233): `ClassicNLP`, `ClassicNLP.IsC2`,
  `ClassicNLP.IsFeasible`, `ClassicNLP.toNonlinearProgram`.
- Perturbed KKT conditions (`eq:KKT`, lines 234-242): `ClassicNLP.kktResidual`,
  `ClassicNLP.IsPerturbedKKT`, `ClassicNLP.isPerturbedKKT_zero_iff_isKKTPoint`.
- Block Newton Jacobian & linear system (`eq:linear_system`, lines 242-261):
  `ClassicNLP.eqConJacobian`, `ClassicNLP.lagrangianHessian`, `ClassicNLP.kktJacobian`,
  `ClassicNLP.hasFDerivAt_kktResidual`, `ClassicNLP.IsExactNewtonStep`.
- Classic IPM algorithm & perturbation update (`alg:ipm`, lines 263-280): `centralityMeasure`,
  `muParam`, `ClassicNLP.perturbedResidual`, `classicStepToBoundary`, `ClassicIPMFractionStep`.
- Least-squares reformulation (`prob:LS`, lines 288-297):
  `ClassicNLP.isExactNewtonStep_iff_isLeastSquaresSol_of_isUnit`,
  `ClassicNLP.isExactNewtonStep_iff_quadLeastSquaresObj_eq_zero`,
  `ClassicNLP.isLeastSquaresSol_newton_iff_normal_eq`.

## Formalization Notes

None for Section 3.1 (`eq:NLP`, `eq:KKT`, `eq:linear_system`, `alg:ipm`) and eq. (`prob:LS`).

-/

public section

open scoped BigOperators Matrix ContDiff RealInnerProductSpace Gradient

namespace Papers.arxiv_2410_15731

/-! ### 1. Standard-Form Nonlinear Programs and KKT Bridge -/

section ClassicNLPDef

/-- Standard-form nonlinear program over `EuclideanSpace ℝ (Fin n)` with `m` equality constraints
`eqCon x = 0` and nonnegativity constraints `0 ≤ x_i`. -/
@[ext]
structure ClassicNLP (n m : ℕ) where
  /-- Scalar objective function `f : ℝ^n → ℝ`. -/
  obj : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Vector-valued equality constraint map `h : ℝ^n → ℝ^m`. -/
  eqCon : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)

namespace ClassicNLP

variable {n m : ℕ}

/-- Twice continuous differentiability (`C^2`) of the objective and equality constraints of `P`. -/
@[expose] def IsC2 (P : ClassicNLP n m) : Prop :=
  ContDiff ℝ 2 P.obj ∧ ContDiff ℝ 2 P.eqCon

/-- Definitional unfolding of `ClassicNLP.IsC2`. -/
theorem isC2_def (P : ClassicNLP n m) :
    P.IsC2 = (ContDiff ℝ 2 P.obj ∧ ContDiff ℝ 2 P.eqCon) := rfl

@[grind =] theorem isC2_iff (P : ClassicNLP n m) :
    P.IsC2 ↔ ContDiff ℝ 2 P.obj ∧ ContDiff ℝ 2 P.eqCon := Iff.rfl

/-- Feasibility predicate for `ClassicNLP`: `P.eqCon x = 0` and `0 ≤ x.ofLp i` for all `i`. -/
@[expose] def IsFeasible (P : ClassicNLP n m) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.eqCon x = 0 ∧ ∀ i : Fin n, 0 ≤ x.ofLp i

/-- Definitional unfolding of `ClassicNLP.IsFeasible`. -/
theorem isFeasible_def (P : ClassicNLP n m) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x = (P.eqCon x = 0 ∧ ∀ i : Fin n, 0 ≤ x.ofLp i) := rfl

@[grind =] theorem isFeasible_iff (P : ClassicNLP n m) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x ↔ P.eqCon x = 0 ∧ ∀ i : Fin n, 0 ≤ x.ofLp i := Iff.rfl

/-- Lagrangian `L(x, λ, z) = f(x) + ⟨λ, h(x)⟩ - ⟨z, x⟩` for the standard-form NLP. -/
@[expose] noncomputable def lagrangian (P : ClassicNLP n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.obj x + inner ℝ lam (P.eqCon x) - inner ℝ z x

/-- Definitional unfolding of `ClassicNLP.lagrangian`. -/
theorem lagrangian_def (P : ClassicNLP n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    P.lagrangian x lam z = P.obj x + inner ℝ lam (P.eqCon x) - inner ℝ z x := rfl

@[simp, grind =] theorem lagrangian_apply (P : ClassicNLP n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    P.lagrangian x lam z = P.obj x + inner ℝ lam (P.eqCon x) - inner ℝ z x := rfl

/-- Embeds `P : ClassicNLP n m` into `Optimization.NonlinearProgram`. -/
@[expose] def toNonlinearProgram (P : ClassicNLP n m) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) (Fin n) where
  obj := P.obj
  eqCon i x := (P.eqCon x).ofLp i
  ineqCon j x := x.ofLp j

/-- Definitional unfolding of `ClassicNLP.toNonlinearProgram`. -/
theorem toNonlinearProgram_def (P : ClassicNLP n m) :
    P.toNonlinearProgram =
      { obj := P.obj, eqCon := fun i x ↦ (P.eqCon x).ofLp i, ineqCon := fun j x ↦ x.ofLp j } :=
  rfl

@[simp, grind =] theorem toNonlinearProgram_obj (P : ClassicNLP n m) :
    P.toNonlinearProgram.obj = P.obj := rfl

@[simp, grind =] theorem toNonlinearProgram_eqCon (P : ClassicNLP n m) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.eqCon i x = (P.eqCon x).ofLp i := rfl

@[simp, grind =] theorem toNonlinearProgram_ineqCon (P : ClassicNLP n m) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.toNonlinearProgram.ineqCon j x = x.ofLp j := rfl

/-- Equivalence between `P.IsFeasible x` and feasibility of `P.toNonlinearProgram`. -/
theorem isFeasible_iff_toNonlinearProgram (P : ClassicNLP n m) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x ↔ P.toNonlinearProgram.IsFeasible x := by
  rw [P.isFeasible_iff, P.toNonlinearProgram.isFeasible_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i; simp [h]
  · intro h; ext i; simpa using h i

/-- Equality between `P.lagrangian x lam z` and `P.toNonlinearProgram.lagrangian`. -/
theorem lagrangian_eq_toNonlinearProgram (P : ClassicNLP n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    P.lagrangian x lam z = P.toNonlinearProgram.lagrangian x (-lam.ofLp) z.ofLp := by
  rw [lagrangian_apply, Optimization.NonlinearProgram.lagrangian_apply,
    Optimization.inner_eq_dotProduct_ofLp, Optimization.inner_eq_dotProduct_ofLp]
  simp only [toNonlinearProgram_obj, toNonlinearProgram_eqCon, toNonlinearProgram_ineqCon,
    dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

end ClassicNLP

end ClassicNLPDef

/-! ### 2. Euclidean L² Primal-Dual Carrier `KKTVec` -/

section KKTVecCarrier

/-- Genuine Euclidean $\ell_2$ carrier for primal-dual iterates `(x, λ, z) ∈ ℝ^n × ℝ^m × ℝ^n`. -/
abbrev KKTVec (n m : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin m ⊕ Fin n)

variable {n m : ℕ}

/-- Packs `(x, λ, z)` into a single Euclidean $\ell_2$ vector in `KKTVec n m`. -/
@[expose] noncomputable def packKKT (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) : KKTVec n m :=
  WithLp.toLp 2 (Sum.elim x.ofLp (Sum.elim lam.ofLp z.ofLp))

theorem packKKT_def (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    packKKT x lam z = WithLp.toLp 2 (Sum.elim x.ofLp (Sum.elim lam.ofLp z.ofLp)) := rfl

@[simp, grind =] theorem packKKT_ofLp_inl (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (packKKT x lam z).ofLp (Sum.inl i) = x.ofLp i := rfl

@[simp, grind =] theorem packKKT_ofLp_inr_inl (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    (packKKT x lam z).ofLp (Sum.inr (Sum.inl i)) = lam.ofLp i := rfl

@[simp, grind =] theorem packKKT_ofLp_inr_inr (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (packKKT x lam z).ofLp (Sum.inr (Sum.inr i)) = z.ofLp i := rfl

/-- Extracts the primal block `x` from `w : KKTVec n m`. -/
@[expose] noncomputable def primalPart (w : KKTVec n m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ w.ofLp (Sum.inl i))

theorem primalPart_def (w : KKTVec n m) :
    primalPart w = WithLp.toLp 2 (fun i ↦ w.ofLp (Sum.inl i)) := rfl

@[simp, grind =] theorem primalPart_ofLp (w : KKTVec n m) (i : Fin n) :
    (primalPart w).ofLp i = w.ofLp (Sum.inl i) := rfl

/-- Extracts the equality multiplier block `λ` from `w : KKTVec n m`. -/
@[expose] noncomputable def eqDualPart (w : KKTVec n m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ w.ofLp (Sum.inr (Sum.inl i)))

theorem eqDualPart_def (w : KKTVec n m) :
    eqDualPart w = WithLp.toLp 2 (fun i ↦ w.ofLp (Sum.inr (Sum.inl i))) := rfl

@[simp, grind =] theorem eqDualPart_ofLp (w : KKTVec n m) (i : Fin m) :
    (eqDualPart w).ofLp i = w.ofLp (Sum.inr (Sum.inl i)) := rfl

/-- Extracts the bound multiplier block `z` from `w : KKTVec n m`. -/
@[expose] noncomputable def boundDualPart (w : KKTVec n m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ w.ofLp (Sum.inr (Sum.inr i)))

theorem boundDualPart_def (w : KKTVec n m) :
    boundDualPart w = WithLp.toLp 2 (fun i ↦ w.ofLp (Sum.inr (Sum.inr i))) := rfl

@[simp, grind =] theorem boundDualPart_ofLp (w : KKTVec n m) (i : Fin n) :
    (boundDualPart w).ofLp i = w.ofLp (Sum.inr (Sum.inr i)) := rfl

@[simp, grind =] theorem primalPart_packKKT (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    primalPart (packKKT x lam z) = x := by ext i; rfl
@[simp, grind =] theorem eqDualPart_packKKT (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    eqDualPart (packKKT x lam z) = lam := by ext i; rfl
@[simp, grind =] theorem boundDualPart_packKKT (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    boundDualPart (packKKT x lam z) = z := by ext i; rfl
@[simp, grind =] theorem packKKT_eta (w : KKTVec n m) :
    packKKT (primalPart w) (eqDualPart w) (boundDualPart w) = w := by ext (i | i | i) <;> rfl
@[simp, grind =] theorem packKKT_zero :
    packKKT (0 : EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin m))
      (0 : EuclideanSpace ℝ (Fin n)) = 0 := by ext (i | i | i) <;> rfl
@[simp, grind =] theorem primalPart_zero : primalPart (0 : KKTVec n m) = 0 := by ext i; rfl
@[simp, grind =] theorem eqDualPart_zero : eqDualPart (0 : KKTVec n m) = 0 := by ext i; rfl
@[simp, grind =] theorem boundDualPart_zero : boundDualPart (0 : KKTVec n m) = 0 := by ext i; rfl

@[simp, grind =] theorem packKKT_add (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin m)) (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    packKKT (x₁ + x₂) (lam₁ + lam₂) (z₁ + z₂) = packKKT x₁ lam₁ z₁ + packKKT x₂ lam₂ z₂ := by
  ext (i | i | i) <;> rfl
@[simp, grind =] theorem packKKT_sub (x₁ x₂ : EuclideanSpace ℝ (Fin n))
    (lam₁ lam₂ : EuclideanSpace ℝ (Fin m)) (z₁ z₂ : EuclideanSpace ℝ (Fin n)) :
    packKKT (x₁ - x₂) (lam₁ - lam₂) (z₁ - z₂) = packKKT x₁ lam₁ z₁ - packKKT x₂ lam₂ z₂ := by
  ext (i | i | i) <;> rfl
@[simp, grind =] theorem packKKT_neg (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    packKKT (-x) (-lam) (-z) = -packKKT x lam z := by ext (i | i | i) <;> rfl
@[simp, grind =] theorem packKKT_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) (z : EuclideanSpace ℝ (Fin n)) :
    packKKT (c • x) (c • lam) (c • z) = c • packKKT x lam z := by ext (i | i | i) <;> rfl

@[simp, grind =] theorem primalPart_add (u v : KKTVec n m) :
    primalPart (u + v) = primalPart u + primalPart v := by ext i; rfl
@[simp, grind =] theorem primalPart_sub (u v : KKTVec n m) :
    primalPart (u - v) = primalPart u - primalPart v := by ext i; rfl
@[simp, grind =] theorem primalPart_neg (w : KKTVec n m) :
    primalPart (-w) = -primalPart w := by ext i; rfl
@[simp, grind =] theorem primalPart_smul (c : ℝ) (w : KKTVec n m) :
    primalPart (c • w) = c • primalPart w := by ext i; rfl
@[simp, grind =] theorem eqDualPart_add (u v : KKTVec n m) :
    eqDualPart (u + v) = eqDualPart u + eqDualPart v := by ext i; rfl
@[simp, grind =] theorem eqDualPart_sub (u v : KKTVec n m) :
    eqDualPart (u - v) = eqDualPart u - eqDualPart v := by ext i; rfl
@[simp, grind =] theorem eqDualPart_neg (w : KKTVec n m) :
    eqDualPart (-w) = -eqDualPart w := by ext i; rfl
@[simp, grind =] theorem eqDualPart_smul (c : ℝ) (w : KKTVec n m) :
    eqDualPart (c • w) = c • eqDualPart w := by ext i; rfl
@[simp, grind =] theorem boundDualPart_add (u v : KKTVec n m) :
    boundDualPart (u + v) = boundDualPart u + boundDualPart v := by ext i; rfl
@[simp, grind =] theorem boundDualPart_sub (u v : KKTVec n m) :
    boundDualPart (u - v) = boundDualPart u - boundDualPart v := by ext i; rfl
@[simp, grind =] theorem boundDualPart_neg (w : KKTVec n m) :
    boundDualPart (-w) = -boundDualPart w := by ext i; rfl
@[simp, grind =] theorem boundDualPart_smul (c : ℝ) (w : KKTVec n m) :
    boundDualPart (c • w) = c • boundDualPart w := by ext i; rfl

/-- Squared Euclidean $\ell_2$ norm of `packKKT x lam z` equals `‖x‖^2 + ‖lam‖^2 + ‖z‖^2`. -/
theorem norm_sq_packKKT (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖packKKT x lam z‖ ^ 2 = ‖x‖ ^ 2 + ‖lam‖ ^ 2 + ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, packKKT_ofLp_inl,
    packKKT_ofLp_inr_inl, packKKT_ofLp_inr_inr, add_assoc]

/-- Squared Euclidean $\ell_2$ norm decomposition of `w : KKTVec n m`. -/
theorem norm_sq_kktVec (w : KKTVec n m) :
    ‖w‖ ^ 2 = ‖primalPart w‖ ^ 2 + ‖eqDualPart w‖ ^ 2 + ‖boundDualPart w‖ ^ 2 := by
  conv_lhs => rw [← packKKT_eta w]
  exact norm_sq_packKKT (primalPart w) (eqDualPart w) (boundDualPart w)

theorem norm_primalPart_le (w : KKTVec n m) : ‖primalPart w‖ ≤ ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_kktVec w]; linarith [sq_nonneg ‖eqDualPart w‖, sq_nonneg ‖boundDualPart w‖]

theorem norm_eqDualPart_le (w : KKTVec n m) : ‖eqDualPart w‖ ≤ ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_kktVec w]; linarith [sq_nonneg ‖primalPart w‖, sq_nonneg ‖boundDualPart w‖]

theorem norm_boundDualPart_le (w : KKTVec n m) : ‖boundDualPart w‖ ≤ ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_kktVec w]; linarith [sq_nonneg ‖primalPart w‖, sq_nonneg ‖eqDualPart w‖]

/-- Continuous linear map extracting `primalPart` from `KKTVec n m`. -/
@[expose] noncomputable def primalPartCLM (n m : ℕ) : KKTVec n m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := primalPart, map_add' := primalPart_add, map_smul' := primalPart_smul }
    1 (fun w ↦ by change ‖primalPart w‖ ≤ 1 * ‖w‖; simpa only [one_mul] using norm_primalPart_le w)

/-- Continuous linear map extracting `eqDualPart` from `KKTVec n m`. -/
@[expose] noncomputable def eqDualPartCLM (n m : ℕ) : KKTVec n m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.mkContinuous
    { toFun := eqDualPart, map_add' := eqDualPart_add, map_smul' := eqDualPart_smul }
    1 (fun w ↦ by change ‖eqDualPart w‖ ≤ 1 * ‖w‖; simpa only [one_mul] using norm_eqDualPart_le w)

/-- Continuous linear map extracting `boundDualPart` from `KKTVec n m`. -/
@[expose] noncomputable def boundDualPartCLM (n m : ℕ) :
    KKTVec n m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := boundDualPart, map_add' := boundDualPart_add, map_smul' := boundDualPart_smul }
    1 (fun w ↦ by
      change ‖boundDualPart w‖ ≤ 1 * ‖w‖; simpa only [one_mul] using norm_boundDualPart_le w)

@[simp, grind =] theorem primalPartCLM_apply (w : KKTVec n m) :
    primalPartCLM n m w = primalPart w := rfl
@[simp, grind =] theorem eqDualPartCLM_apply (w : KKTVec n m) :
    eqDualPartCLM n m w = eqDualPart w := rfl
@[simp, grind =] theorem boundDualPartCLM_apply (w : KKTVec n m) :
    boundDualPartCLM n m w = boundDualPart w := rfl

private lemma coe_primalPartCLM : ⇑(primalPartCLM n m) = primalPart := funext primalPartCLM_apply
private lemma coe_eqDualPartCLM : ⇑(eqDualPartCLM n m) = eqDualPart := funext eqDualPartCLM_apply
private lemma coe_boundDualPartCLM : ⇑(boundDualPartCLM n m) = boundDualPart :=
  funext boundDualPartCLM_apply

/-- Continuous linear packing map from triples `(x, λ, z)` into `KKTVec n m`. -/
@[expose] noncomputable def packKKTCLM (n m : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) →L[ℝ]
      KKTVec n m :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ packKKT p.1 p.2.1 p.2.2
      map_add' := fun p q ↦ packKKT_add p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2
      map_smul' := fun c p ↦ packKKT_smul c p.1 p.2.1 p.2.2 }
    3
    (fun p ↦ by
      change ‖packKKT p.1 p.2.1 p.2.2‖ ≤ 3 * ‖p‖
      have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
      have h2 : ‖p.2.1‖ ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
      have h3 : ‖p.2.2‖ ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [norm_sq_packKKT]
      nlinarith [sq_le_sq₀ (norm_nonneg p.1) (norm_nonneg p) |>.mpr h1,
        sq_le_sq₀ (norm_nonneg p.2.1) (norm_nonneg p) |>.mpr h2,
        sq_le_sq₀ (norm_nonneg p.2.2) (norm_nonneg p) |>.mpr h3,
        sq_nonneg ‖p‖])

@[simp, grind =] theorem packKKTCLM_apply
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :
    packKKTCLM n m p = packKKT p.1 p.2.1 p.2.2 := rfl

private lemma coe_packKKTCLM :
    ⇑(packKKTCLM n m) = fun p ↦ packKKT p.1 p.2.1 p.2.2 :=
  funext packKKTCLM_apply

theorem contDiff_primalPart {k : WithTop ℕ∞} :
    ContDiff ℝ k (primalPart (n := n) (m := m)) := by
  rw [← coe_primalPartCLM]; exact (primalPartCLM n m).contDiff
theorem contDiff_eqDualPart {k : WithTop ℕ∞} :
    ContDiff ℝ k (eqDualPart (n := n) (m := m)) := by
  rw [← coe_eqDualPartCLM]; exact (eqDualPartCLM n m).contDiff
theorem contDiff_boundDualPart {k : WithTop ℕ∞} :
    ContDiff ℝ k (boundDualPart (n := n) (m := m)) := by
  rw [← coe_boundDualPartCLM]; exact (boundDualPartCLM n m).contDiff
theorem contDiff_packKKT {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
        packKKT p.1 p.2.1 p.2.2) := by
  rw [← coe_packKKTCLM]; exact (packKKTCLM n m).contDiff
theorem continuous_primalPart : Continuous (primalPart (n := n) (m := m)) :=
  contDiff_primalPart (k := 0) |>.continuous
theorem continuous_eqDualPart : Continuous (eqDualPart (n := n) (m := m)) :=
  contDiff_eqDualPart (k := 0) |>.continuous
theorem continuous_boundDualPart : Continuous (boundDualPart (n := n) (m := m)) :=
  contDiff_boundDualPart (k := 0) |>.continuous
theorem continuous_packKKT :
    Continuous (fun p :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
        packKKT p.1 p.2.1 p.2.2) :=
  contDiff_packKKT (k := 0) |>.continuous

end KKTVecCarrier

/-! ### 3. Perturbed KKT Residual Map and Centrality Norm Bounds -/

section PerturbedKKT

variable {n m : ℕ}

namespace ClassicNLP

/-- The perturbed KKT residual map `F_μ(x, λ, z)`:
- primal stationarity: `∇f(x) + ∑_i λ_i ∇h_i(x) - z`,
- equality feasibility: `h(x)`,
- perturbed complementarity: `(z_i * x_i - μ)_{i = 1}^n`. -/
@[expose] noncomputable def kktResidual (P : ClassicNLP n m) (μ : ℝ) (w : KKTVec n m) :
    KKTVec n m :=
  let x := primalPart w
  let lam := eqDualPart w
  let z := boundDualPart w
  let stat : EuclideanSpace ℝ (Fin n) :=
    ∇ P.obj x + (∑ i : Fin m, lam.ofLp i • ∇ (fun u ↦ (P.eqCon u).ofLp i) x) - z
  let comp : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp i * x.ofLp i - μ)
  packKKT stat (P.eqCon x) comp

/-- Definitional unfolding of `ClassicNLP.kktResidual`. -/
theorem kktResidual_def (P : ClassicNLP n m) (μ : ℝ) (w : KKTVec n m) :
    P.kktResidual μ w =
      packKKT (∇ P.obj (primalPart w) +
          (∑ i : Fin m, (eqDualPart w).ofLp i • ∇ (fun u ↦ (P.eqCon u).ofLp i) (primalPart w)) -
          boundDualPart w)
        (P.eqCon (primalPart w))
        (WithLp.toLp 2 (fun i : Fin n ↦
          (boundDualPart w).ofLp i * (primalPart w).ofLp i - μ)) := rfl

@[simp, grind =] theorem primalPart_kktResidual (P : ClassicNLP n m) (μ : ℝ) (w : KKTVec n m) :
    primalPart (P.kktResidual μ w) =
      ∇ P.obj (primalPart w) +
        (∑ i : Fin m, (eqDualPart w).ofLp i • ∇ (fun u ↦ (P.eqCon u).ofLp i) (primalPart w)) -
        boundDualPart w := by
  simp [kktResidual_def]

@[simp, grind =] theorem eqDualPart_kktResidual (P : ClassicNLP n m) (μ : ℝ) (w : KKTVec n m) :
    eqDualPart (P.kktResidual μ w) = P.eqCon (primalPart w) := by
  simp [kktResidual_def]

@[simp, grind =] theorem boundDualPart_kktResidual (P : ClassicNLP n m) (μ : ℝ) (w : KKTVec n m) :
    boundDualPart (P.kktResidual μ w) =
      WithLp.toLp 2 (fun i : Fin n ↦
        (boundDualPart w).ofLp i * (primalPart w).ofLp i - μ) := by
  simp [kktResidual_def]

theorem norm_sq_kktResidual (P : ClassicNLP n m) (μ : ℝ) (w : KKTVec n m) :
    ‖P.kktResidual μ w‖ ^ 2 =
      ‖primalPart (P.kktResidual μ w)‖ ^ 2 + ‖P.eqCon (primalPart w)‖ ^ 2 +
        ∑ i : Fin n, ((boundDualPart w).ofLp i * (primalPart w).ofLp i - μ) ^ 2 := by
  rw [norm_sq_kktVec, P.eqDualPart_kktResidual, P.boundDualPart_kktResidual]
  congr 1
  simp only [EuclideanSpace.real_norm_sq_eq]

/-- Perturbed KKT conditions at parameter `μ`: `P.kktResidual μ w = 0` and `x, z ≥ 0`. -/
@[expose] def IsPerturbedKKT (P : ClassicNLP n m) (μ : ℝ) (w : KKTVec n m) : Prop :=
  P.kktResidual μ w = 0 ∧ (∀ i : Fin n, 0 ≤ (primalPart w).ofLp i) ∧
    (∀ i : Fin n, 0 ≤ (boundDualPart w).ofLp i)

theorem isPerturbedKKT_def (P : ClassicNLP n m) (μ : ℝ) (w : KKTVec n m) :
    P.IsPerturbedKKT μ w =
      (P.kktResidual μ w = 0 ∧ (∀ i : Fin n, 0 ≤ (primalPart w).ofLp i) ∧
        (∀ i : Fin n, 0 ≤ (boundDualPart w).ofLp i)) := rfl

@[grind =] theorem isPerturbedKKT_iff (P : ClassicNLP n m) (μ : ℝ) (w : KKTVec n m) :
    P.IsPerturbedKKT μ w ↔ P.kktResidual μ w = 0 ∧ (∀ i : Fin n, 0 ≤ (primalPart w).ofLp i) ∧
      (∀ i : Fin n, 0 ≤ (boundDualPart w).ofLp i) := Iff.rfl

private lemma eq_zero_iff_blocks_eq_zero {u : KKTVec n m} :
    u = 0 ↔ primalPart u = 0 ∧ eqDualPart u = 0 ∧ boundDualPart u = 0 := by
  constructor
  · intro h; subst h; simp
  · rintro ⟨h1, h2, h3⟩; rw [← packKKT_eta u, h1, h2, h3, packKKT_zero]

/-- At `μ = 0`, `P.IsPerturbedKKT 0 w` is equivalent to `P.toNonlinearProgram.IsKKTPoint`. -/
theorem isPerturbedKKT_zero_iff_isKKTPoint (P : ClassicNLP n m) (w : KKTVec n m) :
    P.IsPerturbedKKT 0 w ↔
      P.toNonlinearProgram.IsKKTPoint (primalPart w) (-(eqDualPart w).ofLp)
        (boundDualPart w).ofLp := by
  rw [isPerturbedKKT_iff, eq_zero_iff_blocks_eq_zero,
    Optimization.NonlinearProgram.isKKTPoint_iff_gradient,
    ← isFeasible_iff_toNonlinearProgram, isFeasible_iff]
  have hineqGrad : ∀ j : Fin n, ∇ (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp j) (primalPart w) =
      EuclideanSpace.single j (1 : ℝ) := fun j ↦ by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
    rw [toDual_gradient]
    have hfd : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp j) (primalPart w) =
        EuclideanSpace.proj (𝕜 := ℝ) j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.fderiv
    rw [hfd]
    ext v
    simp [EuclideanSpace.inner_single_left]
  have hsum_single : (∑ j : Fin n, (boundDualPart w).ofLp j •
      ∇ (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp j) (primalPart w)) = boundDualPart w := by
    ext j
    simp [hineqGrad, Pi.single_apply]
  have hstat_eq :
      ∇ P.obj (primalPart w) +
          (∑ i : Fin m, (eqDualPart w).ofLp i •
            ∇ (fun u ↦ (P.eqCon u).ofLp i) (primalPart w)) -
          boundDualPart w =
        ∇ P.toNonlinearProgram.obj (primalPart w) -
          (∑ i : Fin m, (-(eqDualPart w).ofLp i) •
            ∇ (P.toNonlinearProgram.eqCon i) (primalPart w)) -
          (∑ j : Fin n, (boundDualPart w).ofLp j •
            ∇ (P.toNonlinearProgram.ineqCon j) (primalPart w)) := by
    change ∇ P.obj (primalPart w) +
        (∑ i : Fin m, (eqDualPart w).ofLp i •
          ∇ (fun u ↦ (P.eqCon u).ofLp i) (primalPart w)) -
        boundDualPart w =
      ∇ P.obj (primalPart w) -
        (∑ i : Fin m, (-(eqDualPart w).ofLp i) •
          ∇ (fun u ↦ (P.eqCon u).ofLp i) (primalPart w)) -
        (∑ j : Fin n, (boundDualPart w).ofLp j •
          ∇ (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp j) (primalPart w))
    rw [hsum_single]
    simp only [neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add]
  have hcomp_iff :
      WithLp.toLp 2 (fun i : Fin n ↦
        (boundDualPart w).ofLp i * (primalPart w).ofLp i - 0) = 0 ↔
        ∀ j : Fin n, (boundDualPart w).ofLp j * (primalPart w).ofLp j = 0 := by
    simp [WithLp.ext_iff, funext_iff]
  simp only [primalPart_kktResidual, eqDualPart_kktResidual, boundDualPart_kktResidual,
    hstat_eq, hcomp_iff, toNonlinearProgram_ineqCon]
  tauto

end ClassicNLP

/-- Average complementarity measure `compMeasure z x = (z ⬝ᵥ x) / n`. -/
@[expose] noncomputable def centralityMeasure (w : KKTVec n m) : ℝ :=
  Optimization.InteriorPoint.compMeasure (boundDualPart w).ofLp (primalPart w).ofLp

theorem centralityMeasure_def (w : KKTVec n m) :
    centralityMeasure w =
      Optimization.InteriorPoint.compMeasure (boundDualPart w).ofLp (primalPart w).ofLp := rfl

theorem centralityMeasure_eq_div (hn : 0 < n) (w : KKTVec n m) :
    centralityMeasure w = ((boundDualPart w).ofLp ⬝ᵥ (primalPart w).ofLp) / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [centralityMeasure_def, Fintype.card_fin] using
    Optimization.InteriorPoint.compMeasure_eq_div (boundDualPart w).ofLp (primalPart w).ofLp

theorem centralityMeasure_nonneg {w : KKTVec n m}
    (hx : ∀ i : Fin n, 0 ≤ (primalPart w).ofLp i)
    (hz : ∀ i : Fin n, 0 ≤ (boundDualPart w).ofLp i) :
    0 ≤ centralityMeasure w :=
  Optimization.InteriorPoint.compMeasure_nonneg hz hx

theorem centralityMeasure_pos (hn : 0 < n) {w : KKTVec n m}
    (hx : ∀ i : Fin n, 0 < (primalPart w).ofLp i)
    (hz : ∀ i : Fin n, 0 < (boundDualPart w).ofLp i) :
    0 < centralityMeasure w := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Optimization.InteriorPoint.compMeasure_pos hz hx

/-- IPM perturbation parameter `μ(σ, w) := σ * centralityMeasure w`. -/
@[expose] noncomputable def muParam (σ : ℝ) (w : KKTVec n m) : ℝ :=
  σ * centralityMeasure w

theorem muParam_def (σ : ℝ) (w : KKTVec n m) :
    muParam σ w = σ * centralityMeasure w := rfl

namespace ClassicNLP

/-- Perturbed KKT residual `F_{μ(σ, w)}(w)` at `μ(σ, w) = σ * ((zᵀ x) / n)`. -/
@[expose] noncomputable def perturbedResidual (P : ClassicNLP n m) (σ : ℝ) (w : KKTVec n m) :
    KKTVec n m :=
  P.kktResidual (muParam σ w) w

theorem perturbedResidual_def (P : ClassicNLP n m) (σ : ℝ) (w : KKTVec n m) :
    P.perturbedResidual σ w = P.kktResidual (muParam σ w) w := rfl

theorem perturbedResidual_sub_kktResidual_zero (P : ClassicNLP n m) (σ : ℝ) (w : KKTVec n m) :
    P.perturbedResidual σ w - P.kktResidual 0 w =
      packKKT 0 0 (WithLp.toLp 2 (fun _ : Fin n ↦ -muParam σ w)) := by
  ext (i | i | i) <;> simp [P.perturbedResidual_def, P.kktResidual_def]

end ClassicNLP

private lemma dotProduct_nonneg_le_sqrt_mul_norm_comp {n : ℕ} (x z : Fin n → ℝ) :
    z ⬝ᵥ x ≤ Real.sqrt n * Real.sqrt (∑ i : Fin n, (z i * x i) ^ 2) := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
    (fun i ↦ z i * x i)
  have h1 : (∑ _i : Fin n, (1 : ℝ) ^ 2) = n := by simp
  have hdot : (∑ i : Fin n, (1 : ℝ) * (z i * x i)) = z ⬝ᵥ x := by simp [dotProduct]
  rw [hdot, h1] at hcs
  exact hcs

/-- Cauchy-Schwarz complementarity bound: `(zᵀ x) ≤ √n * ‖F_0(w)‖_2`. -/
theorem dotProduct_boundDual_primal_le (P : ClassicNLP n m) {w : KKTVec n m} :
    (boundDualPart w).ofLp ⬝ᵥ (primalPart w).ofLp ≤ Real.sqrt n * ‖P.kktResidual 0 w‖ := by
  have hcs := dotProduct_nonneg_le_sqrt_mul_norm_comp (primalPart w).ofLp (boundDualPart w).ofLp
  have hnorm : Real.sqrt (∑ i : Fin n, ((boundDualPart w).ofLp i * (primalPart w).ofLp i) ^ 2) ≤
      ‖P.kktResidual 0 w‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [ClassicNLP.norm_sq_kktResidual]
    have h1 : 0 ≤ ‖primalPart (P.kktResidual 0 w)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖P.eqCon (primalPart w)‖ ^ 2 := sq_nonneg _
    simp only [sub_zero]
    linarith
  exact hcs.trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg n))

/-- The centrality measure satisfies `centralityMeasure w ≤ ‖F_0(w)‖_2` for all `w`. -/
theorem centralityMeasure_le_norm_kktResidual_zero (P : ClassicNLP n m) (w : KKTVec n m) :
    centralityMeasure w ≤ ‖P.kktResidual 0 w‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [centralityMeasure_def, Optimization.InteriorPoint.compMeasure_def]
  · rw [centralityMeasure_eq_div hn]
    have hbound := dotProduct_boundDual_primal_le P (w := w)
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) * (n : ℝ)) :=
            Real.sqrt_le_sqrt (le_mul_of_one_le_left (by positivity) hn1)
        _ = (n : ℝ) := Real.sqrt_mul_self (by positivity)
    have hdot_le : (boundDualPart w).ofLp ⬝ᵥ (primalPart w).ofLp ≤
        (n : ℝ) * ‖P.kktResidual 0 w‖ :=
      hbound.trans (mul_le_mul_of_nonneg_right hsqrt_le (norm_nonneg _))
    exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr (by linarith)

/-- Exact Euclidean norm identity `‖F_μ(w) - F_0(w)‖_2 = σ * ((zᵀ x) / √n)` for `0 < n`, `0 ≤ σ`,
and `x, z ≥ 0`. -/
theorem norm_perturbedResidual_sub_kktResidual_zero_eq (P : ClassicNLP n m) (hn : 0 < n) {σ : ℝ}
    (hσ : 0 ≤ σ) {w : KKTVec n m}
    (hx : ∀ i : Fin n, 0 ≤ (primalPart w).ofLp i)
    (hz : ∀ i : Fin n, 0 ≤ (boundDualPart w).ofLp i) :
    ‖P.perturbedResidual σ w - P.kktResidual 0 w‖ =
      σ * ((boundDualPart w).ofLp ⬝ᵥ (primalPart w).ofLp) / Real.sqrt n := by
  have hmu_nn : 0 ≤ muParam σ w := mul_nonneg hσ (centralityMeasure_nonneg hx hz)
  have hsq : ‖P.perturbedResidual σ w - P.kktResidual 0 w‖ ^ 2 =
      (n : ℝ) * (muParam σ w) ^ 2 := by
    rw [ClassicNLP.perturbedResidual_sub_kktResidual_zero, norm_sq_packKKT]
    simp [EuclideanSpace.real_norm_sq_eq]
  have hnorm : ‖P.perturbedResidual σ w - P.kktResidual 0 w‖ = Real.sqrt n * muParam σ w := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_mul (Nat.cast_nonneg n),
      Real.sqrt_sq hmu_nn]
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [hnorm, muParam_def, centralityMeasure_eq_div hn]
  have hsq_n : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  field_simp [hsqrt_pos.ne']
  rw [hsq_n]
  ring

/-- Centrality perturbation bound: for `0 ≤ σ` and `x, z ≥ 0`,
`‖F_{μ(σ, w)}(w) - F_0(w)‖_2 ≤ σ * ‖F_0(w)‖_2`. -/
theorem norm_perturbedResidual_sub_kktResidual_zero_le (P : ClassicNLP n m) {σ : ℝ} (hσ : 0 ≤ σ)
    {w : KKTVec n m}
    (hx : ∀ i : Fin n, 0 ≤ (primalPart w).ofLp i)
    (hz : ∀ i : Fin n, 0 ≤ (boundDualPart w).ofLp i) :
    ‖P.perturbedResidual σ w - P.kktResidual 0 w‖ ≤ σ * ‖P.kktResidual 0 w‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : P.perturbedResidual σ w - P.kktResidual 0 w = 0 := by
      ext (i | i | i)
      · exact Fin.elim0 i
      · simp [ClassicNLP.perturbedResidual_sub_kktResidual_zero]
      · exact Fin.elim0 i
    rw [hsub, norm_zero]
    exact mul_nonneg hσ (norm_nonneg _)
  · rw [norm_perturbedResidual_sub_kktResidual_zero_eq P hn hσ hx hz]
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hbound := dotProduct_boundDual_primal_le P (w := w)
    rw [div_le_iff₀ hsqrt_pos]
    calc σ * ((boundDualPart w).ofLp ⬝ᵥ (primalPart w).ofLp)
        ≤ σ * (Real.sqrt n * ‖P.kktResidual 0 w‖) := mul_le_mul_of_nonneg_left hbound hσ
      _ = σ * ‖P.kktResidual 0 w‖ * Real.sqrt n := by ring

end PerturbedKKT

/-! ### 4. Block Newton Jacobian and Exact Fréchet Derivative -/

section JacobianAndDerivative

variable {n m : ℕ}

namespace ClassicNLP

/-- Equality-constraint Jacobian matrix `∇h(x) : Matrix (Fin m) (Fin n) ℝ`. -/
@[expose] noncomputable def eqConJacobian (P : ClassicNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (∇ (fun u ↦ (P.eqCon u).ofLp i) x).ofLp j

theorem eqConJacobian_def (P : ClassicNLP n m) (x : EuclideanSpace ℝ (Fin n)) :
    P.eqConJacobian x = Matrix.of fun i j ↦ (∇ (fun u ↦ (P.eqCon u).ofLp i) x).ofLp j := rfl

@[simp, grind =] theorem eqConJacobian_apply (P : ClassicNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    P.eqConJacobian x i j = (∇ (fun u ↦ (P.eqCon u).ofLp i) x).ofLp j := rfl

/-- Hessian matrix of the Lagrangian `∇^2 f(x) + ∑_i λ_i ∇^2 h_i(x)`. -/
@[expose] noncomputable def lagrangianHessian (P : ClassicNLP n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) : Matrix (Fin n) (Fin n) ℝ :=
  Optimization.hessianMatrix P.obj x +
    ∑ i : Fin m, lam.ofLp i • Optimization.hessianMatrix (fun u ↦ (P.eqCon u).ofLp i) x

theorem lagrangianHessian_def (P : ClassicNLP n m) (x : EuclideanSpace ℝ (Fin n))
    (lam : EuclideanSpace ℝ (Fin m)) :
    P.lagrangianHessian x lam = Optimization.hessianMatrix P.obj x +
      ∑ i : Fin m, lam.ofLp i • Optimization.hessianMatrix (fun u ↦ (P.eqCon u).ofLp i) x := rfl

@[simp, grind =] theorem lagrangianHessian_apply (P : ClassicNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) (j k : Fin n) :
    P.lagrangianHessian x lam j k = Optimization.hessianMatrix P.obj x j k +
      ∑ i : Fin m, lam.ofLp i * Optimization.hessianMatrix (fun u ↦ (P.eqCon u).ofLp i) x j k := by
  simp [lagrangianHessian_def, Matrix.sum_apply]

/-- Under `P.IsC2`, `P.lagrangianHessian x lam` equals the Lagrangian Hessian
`P.toNonlinearProgram.lagrangianHessianMatrix x (-lam.ofLp) z.ofLp`. -/
theorem lagrangianHessian_eq_toNonlinearProgram (P : ClassicNLP n m) (hP : P.IsC2)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m))
    (z : EuclideanSpace ℝ (Fin n)) :
    P.lagrangianHessian x lam =
      P.toNonlinearProgram.lagrangianHessianMatrix x (-lam.ofLp) z.ofLp := by
  have hobj : ContDiffAt ℝ 2 P.toNonlinearProgram.obj x := hP.1.contDiffAt
  have heq : ∀ i : Fin m, ContDiffAt ℝ 2 (P.toNonlinearProgram.eqCon i) x := fun i ↦ by
    change ContDiffAt ℝ 2 (fun u ↦ (P.eqCon u).ofLp i) x
    exact ((contDiff_piLp 2).1 hP.2 i).contDiffAt
  have hineq : ∀ j : Fin n, ContDiffAt ℝ 2 (P.toNonlinearProgram.ineqCon j) x := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
  have hineq_hess :
      ∀ j : Fin n, Optimization.hessianMatrix (P.toNonlinearProgram.ineqCon j) x = 0 :=
    fun j ↦ by
      ext a b
      rw [Optimization.hessianMatrix_apply]
      have hfd : fderiv ℝ (P.toNonlinearProgram.ineqCon j) =
          Function.const (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.proj (𝕜 := ℝ) j) := by
        ext y v
        have hproj : fderiv ℝ (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp j) y =
            EuclideanSpace.proj (𝕜 := ℝ) j :=
          (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.fderiv
        exact congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L v) hproj
      rw [hfd, fderiv_const]
      simp
  rw [P.toNonlinearProgram.lagrangianHessianMatrix_eq_sub (-lam.ofLp) z.ofLp hobj heq hineq]
  change Optimization.hessianMatrix P.obj x +
      ∑ i : Fin m, lam.ofLp i • Optimization.hessianMatrix (fun u ↦ (P.eqCon u).ofLp i) x =
    Optimization.hessianMatrix P.obj x -
      (∑ i : Fin m, (-lam.ofLp i) • Optimization.hessianMatrix (fun u ↦ (P.eqCon u).ofLp i) x) -
      ∑ j : Fin n, z.ofLp j • Optimization.hessianMatrix (P.toNonlinearProgram.ineqCon j) x
  simp only [hineq_hess, smul_zero, Finset.sum_const_zero, sub_zero, neg_smul,
    Finset.sum_neg_distrib, sub_neg_eq_add]

/-- The $3 \times 3$ block Newton Jacobian matrix `J(x, λ, z)` indexed on `Fin n ⊕ Fin m ⊕ Fin n`.
-/
@[expose] noncomputable def kktJacobian (P : ClassicNLP n m) (w : KKTVec n m) :
    Matrix (Fin n ⊕ Fin m ⊕ Fin n) (Fin n ⊕ Fin m ⊕ Fin n) ℝ :=
  let x := primalPart w
  let lam := eqDualPart w
  let z := boundDualPart w
  let H := P.lagrangianHessian x lam
  let Dh := P.eqConJacobian x
  Matrix.fromBlocks H (Matrix.fromCols Dhᵀ (-1))
    (Matrix.fromRows Dh (Matrix.diagonal z.ofLp))
    (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 0 0 (Matrix.diagonal x.ofLp))

theorem kktJacobian_def (P : ClassicNLP n m) (w : KKTVec n m) :
    P.kktJacobian w =
      Matrix.fromBlocks (P.lagrangianHessian (primalPart w) (eqDualPart w))
        (Matrix.fromCols (P.eqConJacobian (primalPart w))ᵀ (-1))
        (Matrix.fromRows (P.eqConJacobian (primalPart w)) (Matrix.diagonal (boundDualPart w).ofLp))
        (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) 0 0
          (Matrix.diagonal (primalPart w).ofLp)) := rfl

private lemma eqConJacobian_mulVec_ofLp (P : ClassicNLP n m) (x v : EuclideanSpace ℝ (Fin n))
    (i : Fin m) :
    ((P.eqConJacobian x) *ᵥ v.ofLp) i = fderiv ℝ (fun u ↦ (P.eqCon u).ofLp i) x v := by
  rw [Matrix.mulVec]
  change (fun j ↦ (∇ (fun u ↦ (P.eqCon u).ofLp i) x).ofLp j) ⬝ᵥ v.ofLp = _
  rw [← Optimization.inner_eq_dotProduct_ofLp, inner_gradient_left]

private lemma eqConJacobian_transpose_mulVec_ofLp (P : ClassicNLP n m)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    (P.eqConJacobian x)ᵀ *ᵥ u.ofLp =
      (∑ i : Fin m, u.ofLp i • ∇ (fun y ↦ (P.eqCon y).ofLp i) x).ofLp := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, eqConJacobian_apply,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma hasFDerivAt_gradient_fun {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (∇ φ) (Matrix.toEuclideanLin (Optimization.hessianMatrix φ x)).toContinuousLinearMap
      x := by
  let toDualInv : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have hgrad : (∇ φ) = toDualInv ∘ fderiv ℝ φ := by ext y k; rfl
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hφ.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hchain : HasFDerivAt (∇ φ) (toDualInv.comp (fderiv ℝ (fderiv ℝ φ) x)) x := by
    rw [hgrad]
    exact toDualInv.hasFDerivAt.comp x hfd2.hasFDerivAt
  refine hchain.congr_fderiv ?_
  ext v k
  have hk_inner :
      (toDualInv (fderiv ℝ (fderiv ℝ φ) x v)).ofLp k =
        inner ℝ (toDualInv (fderiv ℝ (fderiv ℝ φ) x v)) (EuclideanSpace.single k (1 : ℝ)) := by
    simp [EuclideanSpace.inner_single_right]
  have hk_dual :
      inner ℝ (toDualInv (fderiv ℝ (fderiv ℝ φ) x v)) (EuclideanSpace.single k (1 : ℝ)) =
        fderiv ℝ (fderiv ℝ φ) x v (EuclideanSpace.single k (1 : ℝ)) := by
    simp [toDualInv]
  have hsymm := ((hφ.contDiffAt (x := x)).isSymmSndFDerivAt (by norm_num)).eq
    (EuclideanSpace.single k (1 : ℝ)) v
  have hmat :
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single k (1 : ℝ)) v =
        (Optimization.hessianMatrix φ x *ᵥ v.ofLp) k := by
    rw [Optimization.fderiv_fderiv_eq_dotProduct_mulVec φ x (EuclideanSpace.single k (1 : ℝ)) v]
    simp [dotProduct, Matrix.mulVec]
  calc (toDualInv.comp (fderiv ℝ (fderiv ℝ φ) x) v).ofLp k
      = (toDualInv (fderiv ℝ (fderiv ℝ φ) x v)).ofLp k := rfl
    _ = fderiv ℝ (fderiv ℝ φ) x v (EuclideanSpace.single k (1 : ℝ)) := hk_inner.trans hk_dual
    _ = fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single k (1 : ℝ)) v := hsymm.symm
    _ = (Optimization.hessianMatrix φ x *ᵥ v.ofLp) k := hmat
    _ = ((Matrix.toEuclideanLin (Optimization.hessianMatrix φ x)).toContinuousLinearMap v).ofLp k :=
          by simp [Matrix.toLpLin_apply]

private lemma packKKTCLM_comp_eq (P : ClassicNLP n m) (w : KKTVec n m)
    {D₁ : KKTVec n m →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {D₂ : KKTVec n m →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {D₃ : KKTVec n m →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h1 : ∀ h : KKTVec n m, D₁ h =
      Matrix.toEuclideanLin (P.lagrangianHessian (primalPart w) (eqDualPart w)) (primalPart h) +
        Matrix.toEuclideanLin (P.eqConJacobian (primalPart w))ᵀ (eqDualPart h) - boundDualPart h)
    (h2 : ∀ h : KKTVec n m, D₂ h =
      Matrix.toEuclideanLin (P.eqConJacobian (primalPart w)) (primalPart h))
    (h3 : ∀ h : KKTVec n m, D₃ h =
      WithLp.toLp 2 (fun i : Fin n ↦
        (boundDualPart w).ofLp i * (primalPart h).ofLp i +
          (primalPart w).ofLp i * (boundDualPart h).ofLp i)) :
    (packKKTCLM n m).comp (D₁.prod (D₂.prod D₃)) =
      (Matrix.toEuclideanLin (P.kktJacobian w)).toContinuousLinearMap := by
  ext v (j | i | j)
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, packKKTCLM_apply,
      packKKT_ofLp_inl, h1, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, kktJacobian_def, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.neg_apply, Matrix.one_apply]
    simp [primalPart_ofLp, eqDualPart_ofLp, boundDualPart_ofLp, mul_comm, sub_eq_add_neg,
      add_assoc]
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, packKKTCLM_apply,
      packKKT_ofLp_inr_inl, h2, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, kktJacobian_def,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromRows_apply_inl, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero]
    rfl
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, packKKTCLM_apply,
      packKKT_ofLp_inr_inr, h3, WithLp.ofLp_toLp, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, kktJacobian_def,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.fromRows_apply_inr,
      Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.zero_apply, Finset.sum_const_zero, zero_add]
    simp [primalPart_ofLp, boundDualPart_ofLp]

/-- Under `P.IsC2` and fixed `μ : ℝ`, `P.kktResidual μ` has exact Fréchet derivative
`(Matrix.toEuclideanLin (P.kktJacobian w)).toContinuousLinearMap` at every `w : KKTVec n m`. -/
theorem hasFDerivAt_kktResidual (P : ClassicNLP n m) (hP : P.IsC2) (μ : ℝ) (w : KKTVec n m) :
    HasFDerivAt (P.kktResidual μ)
      (Matrix.toEuclideanLin (P.kktJacobian w)).toContinuousLinearMap w := by
  let x := primalPart w
  let lam := eqDualPart w
  have hx_fderiv : HasFDerivAt (primalPart (n := n) (m := m)) (primalPartCLM n m) w := by
    rw [← coe_primalPartCLM]; exact (primalPartCLM n m).hasFDerivAt
  have hz_fderiv : HasFDerivAt (boundDualPart (n := n) (m := m)) (boundDualPartCLM n m) w := by
    rw [← coe_boundDualPartCLM]; exact (boundDualPartCLM n m).hasFDerivAt
  have hlam_fderiv : HasFDerivAt (eqDualPart (n := n) (m := m)) (eqDualPartCLM n m) w := by
    rw [← coe_eqDualPartCLM]; exact (eqDualPartCLM n m).hasFDerivAt
  have hobj_grad : HasFDerivAt (fun u ↦ ∇ P.obj (primalPart u))
      ((Matrix.toEuclideanLin (Optimization.hessianMatrix P.obj x)).toContinuousLinearMap.comp
        (primalPartCLM n m)) w := by
    simpa only [Function.comp_def] using (hasFDerivAt_gradient_fun hP.1 x).comp w hx_fderiv
  have heq_coord_c2 : ∀ i : Fin m, ContDiff ℝ 2 (fun u ↦ (P.eqCon u).ofLp i) :=
    (contDiff_piLp 2).1 hP.2
  have hsum_fderiv :
      HasFDerivAt
        (fun u ↦ ∑ i : Fin m,
          (eqDualPart u).ofLp i • ∇ (fun y ↦ (P.eqCon y).ofLp i) (primalPart u))
        (∑ i : Fin m,
          (((EuclideanSpace.proj (𝕜 := ℝ) i).comp (eqDualPartCLM n m)).smulRight
              (∇ (fun y ↦ (P.eqCon y).ofLp i) x) +
            lam.ofLp i •
              ((Matrix.toEuclideanLin (Optimization.hessianMatrix (fun y ↦
                (P.eqCon y).ofLp i) x)).toContinuousLinearMap.comp (primalPartCLM n m))))
        w := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hlami : HasFDerivAt (fun u ↦ (eqDualPart u).ofLp i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (eqDualPartCLM n m)) w :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp w hlam_fderiv
    have hgradi : HasFDerivAt (fun u ↦ ∇ (fun y ↦ (P.eqCon y).ofLp i) (primalPart u))
        ((Matrix.toEuclideanLin
          (Optimization.hessianMatrix (fun y ↦ (P.eqCon y).ofLp i) x)).toContinuousLinearMap.comp
          (primalPartCLM n m)) w := by
      simpa only [Function.comp_def] using
        (hasFDerivAt_gradient_fun (heq_coord_c2 i) x).comp w hx_fderiv
    rw [add_comm]
    exact hlami.smul hgradi
  have hstat_fderiv := (hobj_grad.fun_add hsum_fderiv).fun_sub hz_fderiv
  have heq_fderiv :
      HasFDerivAt (fun u ↦ P.eqCon (primalPart u))
        ((Matrix.toEuclideanLin (P.eqConJacobian x)).toContinuousLinearMap.comp (primalPartCLM n m))
        w := by
    have hpi : HasFDerivAt (fun u ↦ (P.eqCon (primalPart u)).ofLp)
        (ContinuousLinearMap.pi fun i : Fin m ↦
          (fderiv ℝ (fun y ↦ (P.eqCon y).ofLp i) x).comp (primalPartCLM n m)) w := by
      refine hasFDerivAt_pi.2 fun i ↦ ?_
      have hi_diff : DifferentiableAt ℝ (fun y ↦ (P.eqCon y).ofLp i) x :=
        ((heq_coord_c2 i).differentiable (by norm_num) x)
      exact hi_diff.hasFDerivAt.comp w hx_fderiv
    have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.hasFDerivAt.comp w hpi
    refine hcomp.congr_fderiv ?_
    ext h i
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, WithLp.ofLp_toLp, ContinuousLinearMap.pi_apply,
      primalPartCLM_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
    exact (eqConJacobian_mulVec_ofLp P x (primalPart h) i).symm
  have hcomp_fderiv :
      HasFDerivAt
        (fun u : KKTVec n m ↦
          WithLp.toLp 2 (fun i : Fin n ↦ (boundDualPart u).ofLp i * (primalPart u).ofLp i - μ))
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin n ↦
            ((boundDualPart w).ofLp i •
              ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (primalPartCLM n m)) +
            (primalPart w).ofLp i •
              ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (boundDualPartCLM n m)))))
        w := by
    have hpi : HasFDerivAt
        (fun (u : KKTVec n m) (i : Fin n) ↦ (boundDualPart u).ofLp i * (primalPart u).ofLp i - μ)
        (ContinuousLinearMap.pi fun i : Fin n ↦
          (boundDualPart w).ofLp i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (primalPartCLM n m)) +
          (primalPart w).ofLp i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (boundDualPartCLM n m)))
        w := by
      refine hasFDerivAt_pi.2 fun i ↦ ?_
      have hzi : HasFDerivAt (fun u ↦ (boundDualPart u).ofLp i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (boundDualPartCLM n m)) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp w hz_fderiv
      have hxi : HasFDerivAt (fun u ↦ (primalPart u).ofLp i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (primalPartCLM n m)) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp w hx_fderiv
      have hmul := (hzi.fun_mul hxi).sub_const μ
      refine hmul.congr_fderiv ?_
      ext h
      simp [add_comm]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.hasFDerivAt.comp w hpi
  have hraw := (packKKTCLM n m).hasFDerivAt.comp w
    (hstat_fderiv.prodMk (heq_fderiv.prodMk hcomp_fderiv))
  change HasFDerivAt (P.kktResidual μ) ((packKKTCLM n m).comp _) w at hraw
  refine hraw.congr_fderiv (packKKTCLM_comp_eq P w ?_ ?_ ?_)
  · intro h
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      primalPartCLM_apply, eqDualPartCLM_apply, boundDualPartCLM_apply, PiLp.proj_apply]
    have hhess_sum :
        (∑ i : Fin m, lam.ofLp i •
          Matrix.toEuclideanLin (Optimization.hessianMatrix (fun y ↦ (P.eqCon y).ofLp i) x)
            (primalPart h)) +
          Matrix.toEuclideanLin (Optimization.hessianMatrix P.obj x) (primalPart h) =
          Matrix.toEuclideanLin (P.lagrangianHessian x lam) (primalPart h) := by
      ext j
      simp [lagrangianHessian_def, Matrix.toLpLin_apply, add_comm]
    have hjac_t :
        (∑ i : Fin m, (eqDualPart h).ofLp i • ∇ (fun y ↦ (P.eqCon y).ofLp i) x) =
          Matrix.toEuclideanLin (P.eqConJacobian x)ᵀ (eqDualPart h) := by
      ext j
      simp [Matrix.toLpLin_apply, eqConJacobian_transpose_mulVec_ofLp]
    rw [Finset.sum_add_distrib]
    calc _ = (Matrix.toEuclideanLin (Optimization.hessianMatrix P.obj x) (primalPart h) +
          ∑ i : Fin m, lam.ofLp i • Matrix.toEuclideanLin
            (Optimization.hessianMatrix (fun y ↦ (P.eqCon y).ofLp i) x) (primalPart h)) +
          (∑ i : Fin m, (eqDualPart h).ofLp i • ∇ (fun y ↦ (P.eqCon y).ofLp i) x) -
          boundDualPart h := by abel
      _ = _ := by rw [add_comm (Matrix.toEuclideanLin _ _) _, hhess_sum, hjac_t]
  · intro h; simp [x]
  · intro h; ext i; simp [PiLp.continuousLinearEquiv_symm_apply]

/-- Continuity of `w ↦ P.kktResidual μ w` under `P.IsC2`. -/
theorem continuous_kktResidual (P : ClassicNLP n m) (hP : P.IsC2) (μ : ℝ) :
    Continuous (P.kktResidual μ) :=
  continuous_iff_continuousAt.2 fun w ↦ (P.hasFDerivAt_kktResidual hP μ w).continuousAt

/-- Continuity of `w ↦ (Matrix.toEuclideanLin (P.kktJacobian w)).toContinuousLinearMap` under
`P.IsC2`. -/
theorem continuous_kktJacobianCLM (P : ClassicNLP n m) (hP : P.IsC2) :
    Continuous (fun w : KKTVec n m ↦
      (Matrix.toEuclideanLin (P.kktJacobian w)).toContinuousLinearMap) := by
  have heq :
      (fun w : KKTVec n m ↦
        (Matrix.toEuclideanLin (P.kktJacobian w)).toContinuousLinearMap) =
        fderiv ℝ (P.kktResidual 0) := by
    ext w v (j | i | j) <;> rw [(P.hasFDerivAt_kktResidual hP 0 w).fderiv]
  rw [heq]
  have hcd1 : ContDiff ℝ 1 (P.kktResidual 0) := by
    have heq_coord : ∀ i : Fin m, ContDiff ℝ 2 (fun u ↦ (P.eqCon u).ofLp i) :=
      (contDiff_piLp 2).1 hP.2
    have hgrad_obj : ContDiff ℝ 1 (fun u ↦ ∇ P.obj u) := by
      let toDualInv :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
      have hcomp : (∇ P.obj) = toDualInv ∘ fderiv ℝ P.obj := by ext y k; rfl
      rw [hcomp]
      exact toDualInv.contDiff.comp (hP.1.fderiv_right (m := 1) le_rfl)
    have hgrad_eq : ∀ i : Fin m, ContDiff ℝ 1 (fun u ↦ ∇ (fun y ↦ (P.eqCon y).ofLp i) u) := by
      intro i
      let toDualInv :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
      have hcomp : (∇ (fun y ↦ (P.eqCon y).ofLp i)) =
          toDualInv ∘ fderiv ℝ (fun y ↦ (P.eqCon y).ofLp i) := by ext y k; rfl
      rw [hcomp]
      exact toDualInv.contDiff.comp ((heq_coord i).fderiv_right (m := 1) le_rfl)
    have hstat : ContDiff ℝ 1 (fun w : KKTVec n m ↦
        ∇ P.obj (primalPart w) +
          (∑ i : Fin m, (eqDualPart w).ofLp i • ∇ (fun u ↦ (P.eqCon u).ofLp i) (primalPart w)) -
          boundDualPart w) := by
      refine ((hgrad_obj.comp contDiff_primalPart).add ?_).sub contDiff_boundDualPart
      refine ContDiff.sum fun i _ ↦ ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_eqDualPart).smul
        ((hgrad_eq i).comp contDiff_primalPart)
    have heqc : ContDiff ℝ 1 (fun w : KKTVec n m ↦ P.eqCon (primalPart w)) :=
      (hP.2.of_le one_le_two).comp contDiff_primalPart
    have hcomp : ContDiff ℝ 1 (fun w : KKTVec n m ↦
        WithLp.toLp 2 (fun i : Fin n ↦
          (boundDualPart w).ofLp i * (primalPart w).ofLp i - 0)) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.contDiff.comp ?_
      refine contDiff_pi.2 fun i ↦ ?_
      exact (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_boundDualPart).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_primalPart)).sub contDiff_const
    exact contDiff_packKKT.comp (hstat.prodMk (heqc.prodMk hcomp))
  exact hcd1.continuous_fderiv one_ne_zero

/-- Continuity of the block Newton Jacobian `w ↦ P.kktJacobian w` under `P.IsC2`. -/
theorem continuous_kktJacobian (P : ClassicNLP n m) (hP : P.IsC2) :
    Continuous P.kktJacobian := by
  have heq : P.kktJacobian = fun w ↦
      (Matrix.toEuclideanCLM (n := Fin n ⊕ Fin m ⊕ Fin n) (𝕜 := ℝ)).symm
        ((Matrix.toEuclideanLin (P.kktJacobian w)).toContinuousLinearMap) := by
    ext w i j
    change P.kktJacobian w i j =
      ((Matrix.toEuclideanCLM (n := Fin n ⊕ Fin m ⊕ Fin n) (𝕜 := ℝ)).symm
        (Matrix.toEuclideanCLM (n := Fin n ⊕ Fin m ⊕ Fin n) (𝕜 := ℝ) (P.kktJacobian w))) i j
    rw [StarAlgEquiv.symm_apply_apply]
  rw [heq]
  exact Matrix.continuous_toEuclideanCLM_symm.comp (P.continuous_kktJacobianCLM hP)

end ClassicNLP

end JacobianAndDerivative

/-! ### 5. Newton Linear System, Least-Squares `(prob:LS)` Bridge, and Fraction-to-Boundary -/

section NewtonAndLeastSquares

variable {n m : ℕ}

namespace ClassicNLP

/-- Exact Newton linear system `J(w) y = -F_{μ(σ, w)}(w)` for `(σ, w)`. -/
@[expose] def IsExactNewtonStep (P : ClassicNLP n m) (σ : ℝ) (w y : KKTVec n m) : Prop :=
  Matrix.toEuclideanLin (P.kktJacobian w) y = -(P.perturbedResidual σ w)

theorem isExactNewtonStep_def (P : ClassicNLP n m) (σ : ℝ) (w y : KKTVec n m) :
    P.IsExactNewtonStep σ w y =
      (Matrix.toEuclideanLin (P.kktJacobian w) y = -(P.perturbedResidual σ w)) := rfl

@[simp, grind =] theorem isExactNewtonStep_iff (P : ClassicNLP n m) (σ : ℝ) (w y : KKTVec n m) :
    P.IsExactNewtonStep σ w y ↔
      Matrix.toEuclideanLin (P.kktJacobian w) y = -(P.perturbedResidual σ w) := Iff.rfl

/-- Unconditional normal-equations equivalence for the Newton least-squares problem `(prob:LS)`. -/
theorem isLeastSquaresSol_newton_iff_normal_eq (P : ClassicNLP n m) (σ : ℝ)
    (w y : KKTVec n m) :
    Matrix.IsLeastSquaresSol (P.kktJacobian w) (-(P.perturbedResidual σ w)) y ↔
      Matrix.toEuclideanLin ((P.kktJacobian w)ᵀ * P.kktJacobian w) y =
        Matrix.toEuclideanLin (P.kktJacobian w)ᵀ (-(P.perturbedResidual σ w)) := by
  simpa using (Matrix.isLeastSquaresSol_iff_normal_eq
    (A := P.kktJacobian w) (b := -(P.perturbedResidual σ w)) (x := y))

/-- Every exact Newton step is a Euclidean least-squares solution to `(prob:LS)`. -/
theorem IsExactNewtonStep.isLeastSquaresSol (P : ClassicNLP n m) {σ : ℝ} {w y : KKTVec n m}
    (hy : P.IsExactNewtonStep σ w y) :
    Matrix.IsLeastSquaresSol (P.kktJacobian w) (-(P.perturbedResidual σ w)) y :=
  Matrix.isLeastSquaresSol_of_toEuclideanLin_eq ((P.isExactNewtonStep_iff σ w y).mp hy)

/-- Equivalence between `P.IsExactNewtonStep σ w y` and vanishing of
`Optimization.quadLeastSquaresObj (P.kktJacobian w) (P.perturbedResidual σ w) y`. -/
theorem isExactNewtonStep_iff_quadLeastSquaresObj_eq_zero (P : ClassicNLP n m) (σ : ℝ)
    (w y : KKTVec n m) :
    P.IsExactNewtonStep σ w y ↔
      Optimization.quadLeastSquaresObj (P.kktJacobian w) (P.perturbedResidual σ w) y = 0 := by
  rw [isExactNewtonStep_iff, Optimization.quadLeastSquaresObj_def,
    Optimization.euclideanLin_eq_toEuclideanLin]
  constructor
  · intro hy; rw [hy, neg_add_cancel, norm_zero, zero_pow two_ne_zero, mul_zero]
  · intro h0
    have hnorm : ‖Matrix.toEuclideanLin (P.kktJacobian w) y + P.perturbedResidual σ w‖ = 0 := by
      have hsq : ‖Matrix.toEuclideanLin (P.kktJacobian w) y + P.perturbedResidual σ w‖ ^ 2 = 0 := by
        linarith
      exact sq_eq_zero_iff.mp hsq
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hnorm)

/-- When `P.kktJacobian w` is invertible (`IsUnit`), exact Newton steps, Euclidean least-squares
solutions, and `-J(w)⁻¹ F(w)` coincide. -/
theorem isExactNewtonStep_iff_isLeastSquaresSol_of_isUnit (P : ClassicNLP n m) (σ : ℝ)
    {w : KKTVec n m} (hJ : IsUnit (P.kktJacobian w)) (y : KKTVec n m) :
    P.IsExactNewtonStep σ w y ↔
      Matrix.IsLeastSquaresSol (P.kktJacobian w) (-(P.perturbedResidual σ w)) y := by
  refine ⟨IsExactNewtonStep.isLeastSquaresSol P, fun hls ↦ ?_⟩
  rw [isLeastSquaresSol_newton_iff_normal_eq] at hls
  have hmul : Matrix.toEuclideanLin (P.kktJacobian w)ᵀ
      (Matrix.toEuclideanLin (P.kktJacobian w) y + P.perturbedResidual σ w) = 0 := by
    rw [map_add, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hls, map_neg, neg_add_cancel]
  have hT : IsUnit (P.kktJacobian w)ᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hJ
  have hdetT : IsUnit ((P.kktJacobian w)ᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp hT
  have hzero : Matrix.toEuclideanLin (P.kktJacobian w) y + P.perturbedResidual σ w = 0 := by
    have hinv := congrArg (Matrix.toEuclideanLin ((P.kktJacobian w)ᵀ)⁻¹) hmul
    rw [map_zero, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.nonsing_inv_mul _ hdetT, Matrix.toLpLin_one, LinearMap.id_apply] at hinv
    exact hinv
  exact eq_neg_of_add_eq_zero_left hzero

/-- When `IsUnit (P.kktJacobian w)`, `P.IsExactNewtonStep σ w y` holds iff
`y = -Matrix.toEuclideanLin (P.kktJacobian w)⁻¹ (P.perturbedResidual σ w)`. -/
theorem isExactNewtonStep_iff_eq_neg_inv_of_isUnit (P : ClassicNLP n m) (σ : ℝ)
    {w : KKTVec n m} (hJ : IsUnit (P.kktJacobian w)) (y : KKTVec n m) :
    P.IsExactNewtonStep σ w y ↔
      y = -Matrix.toEuclideanLin (P.kktJacobian w)⁻¹ (P.perturbedResidual σ w) := by
  have hdet : IsUnit (P.kktJacobian w).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  constructor
  · intro hy
    have hinv := congrArg (Matrix.toEuclideanLin (P.kktJacobian w)⁻¹) hy
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul _ hdet,
      Matrix.toLpLin_one, LinearMap.id_apply, map_neg] at hinv
    exact hinv
  · intro hy
    rw [isExactNewtonStep_iff, hy, map_neg, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ hdet, Matrix.toLpLin_one, LinearMap.id_apply]

/-- Combined 3-way equivalence when `IsUnit (P.kktJacobian w)`. -/
theorem isExactNewtonStep_tfae_of_isUnit (P : ClassicNLP n m) (σ : ℝ) {w : KKTVec n m}
    (hJ : IsUnit (P.kktJacobian w)) (y : KKTVec n m) :
    List.TFAE [
      P.IsExactNewtonStep σ w y,
      Matrix.IsLeastSquaresSol (P.kktJacobian w) (-(P.perturbedResidual σ w)) y,
      y = -Matrix.toEuclideanLin (P.kktJacobian w)⁻¹ (P.perturbedResidual σ w)] := by
  tfae_have 1 ↔ 2 := P.isExactNewtonStep_iff_isLeastSquaresSol_of_isUnit σ hJ y
  tfae_have 1 ↔ 3 := P.isExactNewtonStep_iff_eq_neg_inv_of_isUnit σ hJ y
  tfae_finish

end ClassicNLP

/-- Maximum boundary stepsize (capped at `1`) for a primal or bound-dual block, matching
$\sup \{ \alpha \in (0, 1] \mid v_i + \alpha \, \Delta v_i \ge 0 \}$. -/
@[expose] noncomputable def classicStepToBoundary (v dv : EuclideanSpace ℝ (Fin n)) : ℝ :=
  min 1 (Optimization.InteriorPoint.stepToBoundary v.ofLp dv.ofLp)

theorem classicStepToBoundary_def (v dv : EuclideanSpace ℝ (Fin n)) :
    classicStepToBoundary v dv =
      min 1 (Optimization.InteriorPoint.stepToBoundary v.ofLp dv.ofLp) := rfl

theorem classicStepToBoundary_pos {v dv : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ i : Fin n, 0 < v.ofLp i) : 0 < classicStepToBoundary v dv :=
  lt_min zero_lt_one (Optimization.InteriorPoint.stepToBoundary_pos hv)

theorem classicStepToBoundary_le_one (v dv : EuclideanSpace ℝ (Fin n)) :
    classicStepToBoundary v dv ≤ 1 :=
  min_le_left _ _

/-- Equivalence between `classicStepToBoundary` and the capped fraction-to-boundary supremum
`sSup {α ∈ (0, 1] | ∀ i, 0 ≤ v_i + α * dv_i}` when `v` is strictly positive. -/
theorem classicStepToBoundary_eq_sSup {v dv : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ i : Fin n, 0 < v.ofLp i) :
    classicStepToBoundary v dv =
      sSup {α : ℝ | α ∈ Set.Ioc 0 1 ∧ ∀ i : Fin n, 0 ≤ v.ofLp i + α * dv.ofLp i} := by
  let S : Set ℝ := {α : ℝ | α ∈ Set.Ioc 0 1 ∧ ∀ i : Fin n, 0 ≤ v.ofLp i + α * dv.ofLp i}
  let b : ℝ := min 1 (Optimization.InteriorPoint.stepToBoundary v.ofLp dv.ofLp)
  have hb_pos : 0 < b := lt_min zero_lt_one (Optimization.InteriorPoint.stepToBoundary_pos hv)
  have hb_mem : b ∈ S := by
    refine ⟨⟨hb_pos, min_le_left _ _⟩, fun i ↦ ?_⟩
    by_cases hi : dv.ofLp i < 0
    · have hb_le : b ≤ -v.ofLp i / dv.ofLp i :=
        (min_le_right _ _).trans (Optimization.InteriorPoint.stepToBoundary_le_neg_div hi)
      have hmul := mul_le_mul_of_nonpos_right hb_le hi.le
      have hne : dv.ofLp i ≠ 0 := hi.ne
      have hsimp : (-v.ofLp i / dv.ofLp i) * dv.ofLp i = -v.ofLp i := by field_simp
      linarith
    · linarith [hv i, mul_nonneg hb_pos.le (le_of_not_gt hi)]
  have hb_ub : b ∈ upperBounds S := by
    rintro α ⟨⟨_, hα1⟩, hα_nonneg⟩
    refine le_min hα1 ?_
    by_cases hneg : ∃ j : Fin n, dv.ofLp j < 0
    · rw [Optimization.InteriorPoint.stepToBoundary_def]
      simp only [hneg, ↓reduceDIte, Finset.le_inf'_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro j hj
      have hj0 := hα_nonneg j
      have hpos : 0 < -dv.ofLp j := neg_pos.mpr hj
      calc α ≤ v.ofLp j / (-dv.ofLp j) := (le_div_iff₀ hpos).2 (by linarith)
        _ = -v.ofLp j / dv.ofLp j := by rw [div_neg, neg_div]
    · rw [Optimization.InteriorPoint.stepToBoundary_def]
      simpa [hneg] using hα1
  exact le_antisymm (le_csSup ⟨b, hb_ub⟩ hb_mem) (csSup_le ⟨b, hb_mem⟩ hb_ub)

/-- Classic IPM fraction-to-boundary primal-dual step from iterate `w` along direction `y` with
damping parameter `τ ∈ (0, 1)`. -/
@[expose] noncomputable def ClassicIPMFractionStep (w y : KKTVec n m) (τ : ℝ) : KKTVec n m :=
  let αx := τ * classicStepToBoundary (primalPart w) (primalPart y)
  let αz := τ * classicStepToBoundary (boundDualPart w) (boundDualPart y)
  packKKT (primalPart w + αx • primalPart y)
    (eqDualPart w + αx • eqDualPart y)
    (boundDualPart w + αz • boundDualPart y)

theorem classicIPMFractionStep_def (w y : KKTVec n m) (τ : ℝ) :
    ClassicIPMFractionStep w y τ =
      packKKT (primalPart w +
          (τ * classicStepToBoundary (primalPart w) (primalPart y)) • primalPart y)
        (eqDualPart w +
          (τ * classicStepToBoundary (primalPart w) (primalPart y)) • eqDualPart y)
        (boundDualPart w +
          (τ * classicStepToBoundary (boundDualPart w) (boundDualPart y)) • boundDualPart y) :=
  rfl

theorem add_smul_pos_of_lt_classicStepToBoundary {v dv : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ i : Fin n, 0 < v.ofLp i) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : α < classicStepToBoundary v dv) (i : Fin n) :
    0 < (v + α • dv).ofLp i :=
  Optimization.InteriorPoint.add_smul_pos_of_lt_stepToBoundary hv hα0
    (lt_of_lt_of_le hα (min_le_right _ _)) i

/-- For `0 ≤ τ < 1` and strictly positive `x, z`, both fraction-to-boundary step sizes in
`ClassicIPMFractionStep` lie in `[0, τ] ⊆ [0, 1)`. -/
theorem classicIPMFractionStep_stepSize_bounds {w y : KKTVec n m} {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hx : ∀ i : Fin n, 0 < (primalPart w).ofLp i)
    (hz : ∀ i : Fin n, 0 < (boundDualPart w).ofLp i) :
    (0 ≤ τ * classicStepToBoundary (primalPart w) (primalPart y) ∧
      τ * classicStepToBoundary (primalPart w) (primalPart y) ≤ τ ∧
      τ * classicStepToBoundary (primalPart w) (primalPart y) < 1) ∧
    (0 ≤ τ * classicStepToBoundary (boundDualPart w) (boundDualPart y) ∧
      τ * classicStepToBoundary (boundDualPart w) (boundDualPart y) ≤ τ ∧
      τ * classicStepToBoundary (boundDualPart w) (boundDualPart y) < 1) := by
  have hx_pos := classicStepToBoundary_pos (dv := primalPart y) hx
  have hz_pos := classicStepToBoundary_pos (dv := boundDualPart y) hz
  have hx_τ : τ * classicStepToBoundary (primalPart w) (primalPart y) ≤ τ :=
    mul_le_of_le_one_right hτ0 (classicStepToBoundary_le_one _ _)
  have hz_τ : τ * classicStepToBoundary (boundDualPart w) (boundDualPart y) ≤ τ :=
    mul_le_of_le_one_right hτ0 (classicStepToBoundary_le_one _ _)
  exact ⟨⟨mul_nonneg hτ0 hx_pos.le, hx_τ, lt_of_le_of_lt hx_τ hτ1⟩,
    ⟨mul_nonneg hτ0 hz_pos.le, hz_τ, lt_of_le_of_lt hz_τ hτ1⟩⟩

/-- Any damping parameter `0 ≤ τ < 1` in `ClassicIPMFractionStep` preserves strict positivity
`0 < x_i` and `0 < z_i` of the new iterate. -/
theorem classicIPMFractionStep_pos {w y : KKTVec n m} {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hx : ∀ i : Fin n, 0 < (primalPart w).ofLp i)
    (hz : ∀ i : Fin n, 0 < (boundDualPart w).ofLp i) :
    (∀ i : Fin n, 0 < (primalPart (ClassicIPMFractionStep w y τ)).ofLp i) ∧
      (∀ i : Fin n, 0 < (boundDualPart (ClassicIPMFractionStep w y τ)).ofLp i) := by
  have hx_pos := classicStepToBoundary_pos (dv := primalPart y) hx
  have hz_pos := classicStepToBoundary_pos (dv := boundDualPart y) hz
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := add_smul_pos_of_lt_classicStepToBoundary hx (mul_nonneg hτ0 hx_pos.le)
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right hτ1 hx_pos) i
    simpa [classicIPMFractionStep_def] using hi
  · have hi := add_smul_pos_of_lt_classicStepToBoundary hz (mul_nonneg hτ0 hz_pos.le)
      (by simpa only [one_mul] using mul_lt_mul_of_pos_right hτ1 hz_pos) i
    simpa [classicIPMFractionStep_def] using hi

end NewtonAndLeastSquares

/-! ### 6. Concrete Non-Degenerate `Fin 2` NLP Witness -/

section ConcreteWitness

/-- Objective for the concrete `Fin 2` quadratic NLP witness. -/
@[expose] noncomputable def fin2Obj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((x.ofLp 0 - 1) ^ 2 + (x.ofLp 1 - 1) ^ 2) / 2

/-- Equality constraint `x_0 + x_1 - 1 = 0` for the concrete `Fin 2` quadratic NLP witness. -/
@[expose] noncomputable def fin2EqCon (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![x.ofLp 0 + x.ofLp 1 - 1]

/-- Non-degenerate `n = 2, m = 1` standard-form NLP witness:
$\min \{ \tfrac{1}{2}((x_0 - 1)^2 + (x_1 - 1)^2) \mid x_0 + x_1 = 1,\ x \ge 0 \}$. -/
@[expose] noncomputable def fin2ClassicNLP : ClassicNLP 2 1 :=
  ⟨fin2Obj, fin2EqCon⟩

private lemma proj_contDiff (k : Fin 2) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp k) :=
  (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff

private lemma fin2Obj_contDiff : ContDiff ℝ 2 fin2Obj :=
  ((((proj_contDiff 0).sub contDiff_const).pow 2).add
    (((proj_contDiff 1).sub contDiff_const).pow 2)).div_const 2

private lemma fin2EqCon_contDiff : ContDiff ℝ 2 fin2EqCon := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff.comp ?_
  refine contDiff_pi.2 fun i ↦ ?_
  fin_cases i
  exact ((proj_contDiff 0).add (proj_contDiff 1)).sub contDiff_const

private lemma fin2Obj_hasGradientAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt fin2Obj (WithLp.toLp 2 ![x.ofLp 0 - 1, x.ofLp 1 - 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp : ∀ k : Fin 2, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u.ofLp k - 1) ^ 2)
      ((2 * (x.ofLp k - 1)) • EuclideanSpace.proj (𝕜 := ℝ) k) x := fun k ↦ by
    simpa [pow_one, mul_comm] using
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.sub_const (1 : ℝ)).pow 2
  have hcm := ((hp 0).fun_add (hp 1)).const_mul (2⁻¹ : ℝ)
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦
      2⁻¹ * ((y.ofLp 0 - 1) ^ 2 + (y.ofLp 1 - 1) ^ 2)) = fin2Obj from
    funext fun y ↦ by simp [fin2Obj, div_eq_inv_mul]] at hcm
  refine hcm.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  ring

private lemma fin2EqCon0_hasGradientAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun u ↦ (fin2EqCon u).ofLp 0) (WithLp.toLp 2 ![1, 1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) x := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) x := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  refine ((hp0.add hp1).sub_const (1 : ℝ)).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]

private lemma fin2Obj_hessian (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMatrix fin2Obj x = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hgrad : ∇ fin2Obj = fun u : EuclideanSpace ℝ (Fin 2) ↦
      u - WithLp.toLp 2 ![(1 : ℝ), 1] := by
    ext u j; rw [(fin2Obj_hasGradientAt u).gradient]; fin_cases j <;> simp
  have hdiff : DifferentiableAt ℝ (fderiv ℝ fin2Obj) x :=
    (fin2Obj_contDiff.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgrad_fd :
      HasFDerivAt (∇ fin2Obj) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
    rw [hgrad]; exact (hasFDerivAt_id x).sub_const _
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k, hgrad_fd.fderiv]
  fin_cases j <;> fin_cases k <;> simp

private lemma fin2EqCon0_hessian (x : EuclideanSpace ℝ (Fin 2)) :
    Optimization.hessianMatrix (fun u ↦ (fin2EqCon u).ofLp 0) x = 0 := by
  have hgrad : ∇ (fun u ↦ (fin2EqCon u).ofLp 0) =
      Function.const (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![(1 : ℝ), 1]) :=
    funext fun u ↦ (fin2EqCon0_hasGradientAt u).gradient
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun u ↦ (fin2EqCon u).ofLp 0)) x :=
    (((contDiff_piLp 2).1 fin2EqCon_contDiff 0).contDiffAt.fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  ext j k
  rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k, hgrad, fderiv_const]
  simp

/-- Non-degenerate `n = 2, m = 1` witness: `fin2ClassicNLP` satisfies `IsC2`, `x₀ = (1/2, 1/2)` is
feasible, its $5 \times 5$ Newton Jacobian at `w₀ = ((1/2, 1/2), 0, (1, 1))` is invertible, and
there exists an exact Newton step `y` solving `IsExactNewtonStep`, `Matrix.IsLeastSquaresSol`, and
`quadLeastSquaresObj = 0`. -/
theorem fin2_classicNLP_newton_leastSquares_witness :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let lam₀ : EuclideanSpace ℝ (Fin 1) := 0
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let w₀ := packKKT x₀ lam₀ z₀
    fin2ClassicNLP.IsC2 ∧ fin2ClassicNLP.IsFeasible x₀ ∧
      IsUnit (fin2ClassicNLP.kktJacobian w₀) ∧
      ∃ y : KKTVec 2 1, fin2ClassicNLP.IsExactNewtonStep (1 / 2) w₀ y ∧
        Matrix.IsLeastSquaresSol (fin2ClassicNLP.kktJacobian w₀)
          (-(fin2ClassicNLP.perturbedResidual (1 / 2) w₀)) y ∧
        Optimization.quadLeastSquaresObj (fin2ClassicNLP.kktJacobian w₀)
          (fin2ClassicNLP.perturbedResidual (1 / 2) w₀) y = 0 := by
  dsimp only
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let lam₀ : EuclideanSpace ℝ (Fin 1) := 0
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let w₀ := packKKT x₀ lam₀ z₀
  have hC2 : fin2ClassicNLP.IsC2 := ⟨fin2Obj_contDiff, fin2EqCon_contDiff⟩
  have hFeas : fin2ClassicNLP.IsFeasible x₀ := by
    refine ⟨?_, fun i ↦ by fin_cases i <;> norm_num [x₀]⟩
    ext i; fin_cases i
    simp only [fin2ClassicNLP, fin2EqCon, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply]
    norm_num [x₀]
  have hJac_H : fin2ClassicNLP.lagrangianHessian x₀ lam₀ = 1 := by
    rw [ClassicNLP.lagrangianHessian_def]
    simp [fin2ClassicNLP, fin2Obj_hessian, fin2EqCon0_hessian]
  have hJac_Dh : fin2ClassicNLP.eqConJacobian x₀ = Matrix.of ![![(1 : ℝ), 1]] := by
    ext i j; fin_cases i
    rw [ClassicNLP.eqConJacobian_apply]
    change (∇ (fun u ↦ (fin2EqCon u).ofLp 0) x₀).ofLp j = _
    rw [(fin2EqCon0_hasGradientAt x₀).gradient]
    fin_cases j <;> simp
  have hdet : (fin2ClassicNLP.kktJacobian w₀).det ≠ 0 := by
    let J := fin2ClassicNLP.kktJacobian w₀
    have hinj : Function.Injective J.mulVec := by
      intro v₁ v₂ hv
      have hsub : J *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
      set d := v₁ - v₂
      have hJeq : J = Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (Matrix.fromCols (Matrix.of ![![(1 : ℝ), 1]])ᵀ (-1))
          (Matrix.fromRows (Matrix.of ![![(1 : ℝ), 1]]) (Matrix.diagonal z₀.ofLp))
          (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 (Matrix.diagonal x₀.ofLp)) := by
        rw [show J = fin2ClassicNLP.kktJacobian w₀ from rfl, ClassicNLP.kktJacobian_def,
          primalPart_packKKT, eqDualPart_packKKT, boundDualPart_packKKT, hJac_H, hJac_Dh]
      rw [hJeq] at hsub
      have hd0 := congrFun hsub (Sum.inl 0); have hd1 := congrFun hsub (Sum.inl 1)
      have hd2 := congrFun hsub (Sum.inr (Sum.inl 0))
      have hd3 := congrFun hsub (Sum.inr (Sum.inr 0))
      have hd4 := congrFun hsub (Sum.inr (Sum.inr 1))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Matrix.one_apply,
        Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.neg_apply, Matrix.zero_apply, Matrix.diagonal_apply] at hd0 hd1 hd2 hd3 hd4
      norm_num [x₀, z₀] at hd0 hd1 hd2 hd3 hd4
      have hsol : ∀ a : Fin 2 ⊕ Fin 1 ⊕ Fin 2, d a = 0 := by
        have hx0 : d (Sum.inl 0) = 0 := by linarith
        have hx1 : d (Sum.inl 1) = 0 := by linarith
        have hz0 : d (Sum.inr (Sum.inr 0)) = 0 := by linarith
        have hz1 : d (Sum.inr (Sum.inr 1)) = 0 := by linarith
        have hl0 : d (Sum.inr (Sum.inl 0)) = 0 := by linarith
        rintro (i | i | i) <;> fin_cases i <;> assumption
      exact sub_eq_zero.mp (funext hsol)
    intro h0
    exact ((Matrix.isUnit_iff_isUnit_det J).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
      h0
  have hUnit : IsUnit (fin2ClassicNLP.kktJacobian w₀) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  let y := -Matrix.toEuclideanLin (fin2ClassicNLP.kktJacobian w₀)⁻¹
    (fin2ClassicNLP.perturbedResidual (1 / 2) w₀)
  have hy_step : fin2ClassicNLP.IsExactNewtonStep (1 / 2) w₀ y :=
    (fin2ClassicNLP.isExactNewtonStep_iff_eq_neg_inv_of_isUnit (1 / 2) hUnit y).mpr rfl
  refine ⟨hC2, hFeas, hUnit, y, hy_step, hy_step.isLeastSquaresSol,
    (fin2ClassicNLP.isExactNewtonStep_iff_quadLeastSquaresObj_eq_zero (1 / 2) w₀ y).mp hy_step⟩

end ConcreteWitness

end Papers.arxiv_2410_15731
