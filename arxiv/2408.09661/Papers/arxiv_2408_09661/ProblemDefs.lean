module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengwei Xu, Yu-Hong Dai, Xin-Wei Liu, Bo
   Wang, "Enhanced Barrier-Smoothing Technique for Bilevel Optimization with Nonsmooth
   Mappings", arXiv:2408.09661v2, https://arxiv.org/abs/2408.09661v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Problem Formulation, Block Operators, and Lower-Level Regularity

Core block-operator primitives, Euclidean nonpositive-orthant projection, constrained bilevel
optimization problem data, lower-level nonlinear programming structure, Karush-Kuhn-Tucker
optimality, critical cones, and strong regularity predicates.

## Main declarations

- `Papers.arxiv_2408_09661.HasBoundedInverseCLM`, `blockCLM`, `colCLM`, `primalProjCLM`,
  `diagEuclideanCLM`, `negOrthantProj`: operator and projection primitives on canonical
  `EuclideanSpace ℝ` and `WithLp 2` product carriers.
- `Papers.arxiv_2408_09661.BilevelProblem`: constrained bilevel optimization data
  $(F, G, H, f, g)$.
- `Papers.arxiv_2408_09661.BilevelProblem.lowerLevelNLP`, `lowerSolSet`, `lowerValueFn`,
  `bilevelFeasibleSet`, `spFeasibleSet`, `IsLocalMinSP`: lower-level problem $(P_x)$, bilevel
  program $(BP)$, and single-level reformulation $(SP)$.
- `Papers.arxiv_2408_09661.BilevelProblem.IsLowerKKT`, `criticalCone`,
  `lowerLagrangianHessianYY`, `lowerLagrangianHessianXY`, `HasLowerStrongRegularity`,
  `HasExtendedLowerLICQ`, `activeStrictSet`, `biactiveSet`, `inactiveSet`: lower-level KKT,
  strong regularity, extended LICQ, and active/biactive/inactive index sets.

## Source correspondence

- `arXiv:2408.09661v2`, Section 1 (`(BP)`, `(P_x)`, `(SP)`, lines 120-150, 287-295).
- `arXiv:2408.09661v2`, Section 2.1 (`\label{strongregular}`, lines 495-593).
- `arXiv:2408.09661v2`, Section 3.2 (index sets $\bar{\mathcal{I}}, \bar{\mathcal{J}},
  \bar{\mathcal{K}}$, lines 1635-1639).
- `arXiv:2408.09661v2`, Section 4 (extended LICQ, lines 2140-2142).

## Formalization Notes

None in this file.
-/

public section

namespace Papers.arxiv_2408_09661

open Filter Topology BigOperators
open scoped Gradient

section BlockOperators

/-- Bounded-inverse predicate for a continuous linear endomorphism `T : E →L[ℝ] E` with bound `μ`:
asserts that `T` is invertible as a continuous linear equivalence whose inverse has operator norm
at most `μ`, avoiding totalized division-by-zero conventions on singular operators. -/
def HasBoundedInverseCLM {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (μ : ℝ) : Prop :=
  ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = T ∧ ‖e.symm.toContinuousLinearMap‖ ≤ μ

theorem hasBoundedInverseCLM_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (μ : ℝ) :
    HasBoundedInverseCLM T μ =
      ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = T ∧ ‖e.symm.toContinuousLinearMap‖ ≤ μ := by
  rfl

@[simp, grind =]
theorem hasBoundedInverseCLM_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E} {μ : ℝ} :
    HasBoundedInverseCLM T μ ↔
      ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = T ∧ ‖e.symm.toContinuousLinearMap‖ ≤ μ := by
  rfl

/-- Continuous linear map assembling a `2 × 2` block operator on `WithLp 2 (E₁ × E₂)` into
`WithLp 2 (F₁ × F₂)`. -/
noncomputable def blockCLM {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (A₁₁ : E₁ →L[ℝ] F₁) (A₁₂ : E₂ →L[ℝ] F₁)
    (A₂₁ : E₁ →L[ℝ] F₂) (A₂₂ : E₂ →L[ℝ] F₂) :
    WithLp 2 (E₁ × E₂) →L[ℝ] WithLp 2 (F₁ × F₂) :=
  let eIn := (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap
  let eOut := (WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm.toContinuousLinearMap
  let row₁ := (A₁₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂)) +
    (A₁₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂))
  let row₂ := (A₂₁.comp (ContinuousLinearMap.fst ℝ E₁ E₂)) +
    (A₂₂.comp (ContinuousLinearMap.snd ℝ E₁ E₂))
  eOut.comp ((row₁.prod row₂).comp eIn)

@[simp, grind =]
theorem blockCLM_apply {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (A₁₁ : E₁ →L[ℝ] F₁) (A₁₂ : E₂ →L[ℝ] F₁)
    (A₂₁ : E₁ →L[ℝ] F₂) (A₂₂ : E₂ →L[ℝ] F₂)
    (v : WithLp 2 (E₁ × E₂)) :
    blockCLM A₁₁ A₁₂ A₂₁ A₂₂ v =
      WithLp.toLp 2 (A₁₁ v.ofLp.1 + A₁₂ v.ofLp.2, A₂₁ v.ofLp.1 + A₂₂ v.ofLp.2) := by
  rfl

/-- Continuous linear map assembling a `2 × 1` block column operator from `D` into
`WithLp 2 (F₁ × F₂)`. -/
noncomputable def colCLM {D F₁ F₂ : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (B₁ : D →L[ℝ] F₁) (B₂ : D →L[ℝ] F₂) :
    D →L[ℝ] WithLp 2 (F₁ × F₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ F₁ F₂).symm.toContinuousLinearMap.comp (B₁.prod B₂)

@[simp, grind =]
theorem colCLM_apply {D F₁ F₂ : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (B₁ : D →L[ℝ] F₁) (B₂ : D →L[ℝ] F₂) (v : D) :
    colCLM B₁ B₂ v = WithLp.toLp 2 (B₁ v, B₂ v) := by
  rfl

/-- First-block projection `(I_l, 0)` from `WithLp 2 (E₁ × E₂)` onto `E₁`. -/
noncomputable def primalProjCLM (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    WithLp 2 (E₁ × E₂) →L[ℝ] E₁ :=
  (ContinuousLinearMap.fst ℝ E₁ E₂).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).toContinuousLinearMap

@[simp, grind =]
theorem primalProjCLM_apply {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (v : WithLp 2 (E₁ × E₂)) :
    primalProjCLM E₁ E₂ v = v.ofLp.1 := by
  rfl

/-- Diagonal continuous linear operator on `EuclideanSpace ℝ (Fin m)` with diagonal entries `w`. -/
noncomputable def diagEuclideanCLM {m : ℕ} (w : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (VariationalAnalysis.euclideanCLMToMatrix m m).symm (Matrix.diagonal w)

theorem diagEuclideanCLM_def {m : ℕ} (w : Fin m → ℝ) :
    diagEuclideanCLM w =
      (VariationalAnalysis.euclideanCLMToMatrix m m).symm (Matrix.diagonal w) := by
  rfl

@[simp, grind =]
theorem diagEuclideanCLM_apply {m : ℕ} (w : Fin m → ℝ)
    (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    diagEuclideanCLM w v i = w i * v i := by
  have h := congr_fun
    (VariationalAnalysis.ofLp_euclideanCLMToMatrix_symm_apply (Matrix.diagonal w) v) i
  simp only [diagEuclideanCLM, Matrix.mulVec_diagonal] at h ⊢
  exact h

/-- Euclidean projector $\Pi_{\mathbb{R}_-^m}$ onto the nonpositive orthant $\mathbb{R}_-^m$,
defined via `BoxProjection.extendedEuclideanBoxProj`. -/
noncomputable def negOrthantProj (m : ℕ) :
    EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
  BoxProjection.extendedEuclideanBoxProj (fun _ : Fin m ↦ (⊥ : EReal))
    (fun _ : Fin m ↦ ((0 : ℝ) : EReal))

theorem negOrthantProj_def (m : ℕ) :
    negOrthantProj m =
      BoxProjection.extendedEuclideanBoxProj (fun _ : Fin m ↦ (⊥ : EReal))
        (fun _ : Fin m ↦ ((0 : ℝ) : EReal)) := by
  rfl

@[simp, grind =]
theorem negOrthantProj_apply {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    negOrthantProj m v i = min (v i) 0 := by
  rw [negOrthantProj, BoxProjection.extendedEuclideanBoxProj_apply,
    BoxProjection.extendedScalarBoxProj_bot_coe]

theorem lipschitzWith_one_negOrthantProj (m : ℕ) :
    LipschitzWith 1 (negOrthantProj m) :=
  BoxProjection.lipschitzWith_one_extendedEuclideanBoxProj _ _

end BlockOperators

/-- Problem data for the constrained bilevel optimization program
$\min_{x, y} F(x, y)$ subject to $G(x, y) \le 0$, $H(x, y) = 0$, and
$y \in \arg\min_{y'} \{f(x, y') : g(x, y') \le 0\}$ on canonical Euclidean spaces. -/
structure BilevelProblem (d l m p q : ℕ) where
  /-- Upper-level objective function $F : \mathbb{R}^d \times \mathbb{R}^l \to \mathbb{R}$. -/
  upperObj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → ℝ
  /-- Upper-level inequality constraint mapping
  $G : \mathbb{R}^d \times \mathbb{R}^l \to \mathbb{R}^p$ ($G(x, y) \le 0$). -/
  upperIneq : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin p)
  /-- Upper-level equality constraint mapping
  $H : \mathbb{R}^d \times \mathbb{R}^l \to \mathbb{R}^q$ ($H(x, y) = 0$). -/
  upperEq : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin q)
  /-- Lower-level objective function $f : \mathbb{R}^d \times \mathbb{R}^l \to \mathbb{R}$. -/
  lowerObj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → ℝ
  /-- Lower-level inequality constraint mapping
  $g : \mathbb{R}^d \times \mathbb{R}^l \to \mathbb{R}^m$ ($g(x, y) \le 0$). -/
  lowerIneq : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin m)

namespace BilevelProblem

variable {d l m p q : ℕ}

/-- Standing smoothness assumptions on the bilevel problem data: $F, G, H$ are continuously
differentiable and $f, g$ are twice continuously differentiable on
$\mathbb{R}^d \times \mathbb{R}^l$. -/
def HasStandingSmoothness (P : BilevelProblem d l m p q) : Prop :=
  ContDiff ℝ 1
      (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.upperObj xy.ofLp.1 xy.ofLp.2) ∧
    ContDiff ℝ 1
      (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.upperIneq xy.ofLp.1 xy.ofLp.2) ∧
    ContDiff ℝ 1
      (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.upperEq xy.ofLp.1 xy.ofLp.2) ∧
    ContDiff ℝ 2
      (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.lowerObj xy.ofLp.1 xy.ofLp.2) ∧
    ContDiff ℝ 2
      (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
        P.lowerIneq xy.ofLp.1 xy.ofLp.2)

theorem hasStandingSmoothness_def (P : BilevelProblem d l m p q) :
    P.HasStandingSmoothness =
      (ContDiff ℝ 1
          (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
            P.upperObj xy.ofLp.1 xy.ofLp.2) ∧
        ContDiff ℝ 1
          (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
            P.upperIneq xy.ofLp.1 xy.ofLp.2) ∧
        ContDiff ℝ 1
          (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
            P.upperEq xy.ofLp.1 xy.ofLp.2) ∧
        ContDiff ℝ 2
          (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
            P.lowerObj xy.ofLp.1 xy.ofLp.2) ∧
        ContDiff ℝ 2
          (fun xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l)) ↦
            P.lowerIneq xy.ofLp.1 xy.ofLp.2)) := by
  rfl

/-- Lower-level parameterized nonlinear program $(P_x)$: $\min_y f(x, y)$ subject to
$g_i(x, y) \le 0$ (encoded via `0 ≤ -g_i(x, y)` on `Optimization.NonlinearProgram`). -/
def lowerLevelNLP (P : BilevelProblem d l m p q) (x : EuclideanSpace ℝ (Fin d)) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin l)) Empty (Fin m) where
  obj := P.lowerObj x
  eqCon := isEmptyElim
  ineqCon := fun i y ↦ -P.lowerIneq x y i

@[simp, grind =]
theorem lowerLevelNLP_obj (P : BilevelProblem d l m p q) (x : EuclideanSpace ℝ (Fin d)) :
    (P.lowerLevelNLP x).obj = P.lowerObj x := by
  rfl

@[simp, grind =]
theorem lowerLevelNLP_eqCon (P : BilevelProblem d l m p q) (x : EuclideanSpace ℝ (Fin d)) :
    (P.lowerLevelNLP x).eqCon = isEmptyElim := by
  rfl

@[simp, grind =]
theorem lowerLevelNLP_ineqCon (P : BilevelProblem d l m p q) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin m) (y : EuclideanSpace ℝ (Fin l)) :
    (P.lowerLevelNLP x).ineqCon i y = -P.lowerIneq x y i := by
  rfl

theorem lowerLevelNLP_isFeasible_iff (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)} :
    (P.lowerLevelNLP x).IsFeasible y ↔ ∀ i : Fin m, P.lowerIneq x y i ≤ 0 := by
  simp [Optimization.NonlinearProgram.isFeasible_iff, lowerLevelNLP]

theorem mem_lowerLevelNLP_activeSet_iff (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)} {i : Fin m} :
    i ∈ (P.lowerLevelNLP x).activeSet y ↔ P.lowerIneq x y i = 0 := by
  simp [Optimization.NonlinearProgram.mem_activeSet_iff, lowerLevelNLP]

/-- Solution set $S(x) = \arg\min_{y} \{f(x, y) : g(x, y) \le 0\}$ of the lower-level problem
$(P_x)$. -/
def lowerSolSet (P : BilevelProblem d l m p q) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin l)) :=
  {y ∈ (P.lowerLevelNLP x).feasibleSet |
    IsMinOn (P.lowerObj x) (P.lowerLevelNLP x).feasibleSet y}

theorem lowerSolSet_def (P : BilevelProblem d l m p q) (x : EuclideanSpace ℝ (Fin d)) :
    P.lowerSolSet x =
      {y ∈ (P.lowerLevelNLP x).feasibleSet |
        IsMinOn (P.lowerObj x) (P.lowerLevelNLP x).feasibleSet y} := by
  rfl

@[simp, grind =]
theorem mem_lowerSolSet_iff (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)} :
    y ∈ P.lowerSolSet x ↔
      (∀ i : Fin m, P.lowerIneq x y i ≤ 0) ∧
        ∀ y' : EuclideanSpace ℝ (Fin l),
          (∀ i : Fin m, P.lowerIneq x y' i ≤ 0) → P.lowerObj x y ≤ P.lowerObj x y' := by
  simp [lowerSolSet, Optimization.NonlinearProgram.mem_feasibleSet_iff, isMinOn_iff]

/-- Optimal value function $V(x) = \inf \{f(x, y) : g(x, y) \le 0\}$ of the lower-level problem
$(P_x)$. -/
noncomputable def lowerValueFn (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (P.lowerObj x '' (P.lowerLevelNLP x).feasibleSet)

theorem lowerValueFn_def (P : BilevelProblem d l m p q) (x : EuclideanSpace ℝ (Fin d)) :
    P.lowerValueFn x = sInf (P.lowerObj x '' (P.lowerLevelNLP x).feasibleSet) := by
  rfl

/-- Feasible region of the bilevel optimization problem $(BP)$. -/
def bilevelFeasibleSet (P : BilevelProblem d l m p q) :
    Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l))) :=
  {xy | (∀ i : Fin p, P.upperIneq xy.ofLp.1 xy.ofLp.2 i ≤ 0) ∧
    P.upperEq xy.ofLp.1 xy.ofLp.2 = 0 ∧ xy.ofLp.2 ∈ P.lowerSolSet xy.ofLp.1}

theorem bilevelFeasibleSet_def (P : BilevelProblem d l m p q) :
    P.bilevelFeasibleSet =
      {xy | (∀ i : Fin p, P.upperIneq xy.ofLp.1 xy.ofLp.2 i ≤ 0) ∧
        P.upperEq xy.ofLp.1 xy.ofLp.2 = 0 ∧ xy.ofLp.2 ∈ P.lowerSolSet xy.ofLp.1} := by
  rfl

@[simp, grind =]
theorem mem_bilevelFeasibleSet_iff (P : BilevelProblem d l m p q)
    {xy : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin l))} :
    xy ∈ P.bilevelFeasibleSet ↔
      (∀ i : Fin p, P.upperIneq xy.ofLp.1 xy.ofLp.2 i ≤ 0) ∧
        P.upperEq xy.ofLp.1 xy.ofLp.2 = 0 ∧ xy.ofLp.2 ∈ P.lowerSolSet xy.ofLp.1 := by
  rfl

/-- Feasible set of the single-level reformulation $(SP)$ associated with a lower-level solution
mapping `ySol`. -/
def spFeasibleSet (P : BilevelProblem d l m p q)
    (ySol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ i : Fin p, P.upperIneq x (ySol x) i ≤ 0) ∧ P.upperEq x (ySol x) = 0}

theorem spFeasibleSet_def (P : BilevelProblem d l m p q)
    (ySol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)) :
    P.spFeasibleSet ySol =
      {x | (∀ i : Fin p, P.upperIneq x (ySol x) i ≤ 0) ∧ P.upperEq x (ySol x) = 0} := by
  rfl

@[simp, grind =]
theorem mem_spFeasibleSet_iff (P : BilevelProblem d l m p q)
    (ySol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l))
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ P.spFeasibleSet ySol ↔
      (∀ i : Fin p, P.upperIneq x (ySol x) i ≤ 0) ∧ P.upperEq x (ySol x) = 0 := by
  rfl

/-- Local minimizer predicate for the single-level reformulation $(SP)$ at `xBar` with
`ySol xBar = yBar`. -/
def IsLocalMinSP (P : BilevelProblem d l m p q)
    (ySol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l))
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l)) : Prop :=
  ySol xBar = yBar ∧ xBar ∈ P.spFeasibleSet ySol ∧
    IsLocalMinOn (fun x ↦ P.upperObj x (ySol x)) (P.spFeasibleSet ySol) xBar

theorem isLocalMinSP_def (P : BilevelProblem d l m p q)
    (ySol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l))
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l)) :
    P.IsLocalMinSP ySol xBar yBar =
      (ySol xBar = yBar ∧ xBar ∈ P.spFeasibleSet ySol ∧
        IsLocalMinOn (fun x ↦ P.upperObj x (ySol x)) (P.spFeasibleSet ySol) xBar) := by
  rfl

@[simp, grind =]
theorem isLocalMinSP_iff (P : BilevelProblem d l m p q)
    {ySol : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin l)}
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)} :
    P.IsLocalMinSP ySol xBar yBar ↔
      ySol xBar = yBar ∧ xBar ∈ P.spFeasibleSet ySol ∧
        IsLocalMinOn (fun x ↦ P.upperObj x (ySol x)) (P.spFeasibleSet ySol) xBar := by
  rfl

/-- Lower-level Lagrangian $\mathcal{L}(x, y, u) = f(x, y) + \sum_{i=1}^m u_i g_i(x, y)$. -/
noncomputable def lowerLagrangian (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (P.lowerLevelNLP x).lagrangian y isEmptyElim u

theorem lowerLagrangian_def (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    P.lowerLagrangian x y u = (P.lowerLevelNLP x).lagrangian y isEmptyElim u := by
  rfl

@[simp, grind =]
theorem lowerLagrangian_apply (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    P.lowerLagrangian x y u = P.lowerObj x y + ∑ i : Fin m, u i * P.lowerIneq x y i := by
  simp [lowerLagrangian, Optimization.NonlinearProgram.lagrangian_apply,
    lowerLevelNLP, sub_neg_eq_add]

/-- Karush-Kuhn-Tucker condition for $(P_x)$ at primal-dual pair $(y, u)$. -/
def IsLowerKKT (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  (P.lowerLevelNLP x).IsKKTPoint y isEmptyElim u

theorem isLowerKKT_def (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    P.IsLowerKKT x y u = (P.lowerLevelNLP x).IsKKTPoint y isEmptyElim u := by
  rfl

theorem isLowerKKT_iff_gradient (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)} :
    P.IsLowerKKT x y u ↔
      (∀ i : Fin m, P.lowerIneq x y i ≤ 0) ∧
        (∀ i : Fin m, 0 ≤ u i) ∧
        (∀ i : Fin m, u i * P.lowerIneq x y i = 0) ∧
        ∇ (P.lowerObj x) y + ∑ i : Fin m, u i • ∇ (fun y' ↦ P.lowerIneq x y' i) y = 0 := by
  rw [IsLowerKKT, Optimization.NonlinearProgram.isKKTPoint_iff_gradient]
  have hgrad : ∀ i : Fin m,
      ∇ (fun y' ↦ -P.lowerIneq x y' i) y = -∇ (fun y' ↦ P.lowerIneq x y' i) y := by
    intro i
    change (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l))).symm
        (fderiv ℝ (-(fun y' ↦ P.lowerIneq x y' i)) y) = _
    rw [fderiv_neg, map_neg]
    rfl
  have hsum :
      (∑ j : Fin m, u j • ∇ ((P.lowerLevelNLP x).ineqCon j) y) =
        -∑ j : Fin m, u j • ∇ (fun y' ↦ P.lowerIneq x y' j) y := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change u j • ∇ (fun y' ↦ -P.lowerIneq x y' j) y = _
    rw [hgrad j, smul_neg]
  simp only [lowerLevelNLP_isFeasible_iff, lowerLevelNLP_obj, lowerLevelNLP_ineqCon, mul_neg,
    neg_eq_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, hsum, sub_neg_eq_add]

theorem lowerLevelNLP_hasLICQ_iff (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    (P.lowerLevelNLP x).HasLICQ y ↔
      ∀ lam : Fin m → ℝ, (∀ i : Fin m, P.lowerIneq x y i ≠ 0 → lam i = 0) →
        ∑ i : Fin m, lam i • ∇ (fun y' ↦ P.lowerIneq x y' i) y = 0 →
          ∀ i : Fin m, lam i = 0 := by
  rw [Optimization.NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
  have hfneg : ∀ i : Fin m,
      fderiv ℝ ((P.lowerLevelNLP x).ineqCon i) y =
        -fderiv ℝ (fun y' ↦ P.lowerIneq x y' i) y := by
    intro i
    change fderiv ℝ (-(fun y' ↦ P.lowerIneq x y' i)) y = _
    exact fderiv_neg
  constructor
  · intro h lam hsupp hsum i
    have hsum' :
        (∑ e : Empty, (isEmptyElim e : ℝ) • fderiv ℝ ((P.lowerLevelNLP x).eqCon e) y) +
          ∑ j : Fin m, (-lam j) • fderiv ℝ ((P.lowerLevelNLP x).ineqCon j) y = 0 := by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, hfneg, neg_smul, smul_neg,
        neg_neg]
      have hdual := congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l))) hsum
      simpa [map_sum, map_smul] using hdual
    have hact : ∀ j : Fin m, j ∉ (P.lowerLevelNLP x).activeSet y → -lam j = 0 := by
      intro j hj
      rw [mem_lowerLevelNLP_activeSet_iff] at hj
      simp [hsupp j hj]
    have hzero := congr_fun (h isEmptyElim (fun j ↦ -lam j) hact hsum').2 i
    simpa using hzero
  · intro h μ lam hact hsum
    refine ⟨Subsingleton.elim _ _, funext fun i ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, hfneg, smul_neg,
      Finset.sum_neg_distrib, neg_eq_zero] at hsum
    have hgrad : ∑ j : Fin m, lam j • ∇ (fun y' ↦ P.lowerIneq x y' j) y = 0 := by
      have hsymm := congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin l))).symm hsum
      simpa [map_sum, map_smul, gradient] using hsymm
    refine h lam (fun j hj ↦ hact j ?_) hgrad i
    rwa [mem_lowerLevelNLP_activeSet_iff]

/-- Critical cone $C_x(y) = \{d_y \in \mathbb{R}^l : \nabla_y g_i(x, y)^T d_y \le 0 \text{ for }
i \in I_x(y),\; \nabla_y f(x, y)^T d_y \le 0\}$ of $(P_x)$ at $y$. -/
def criticalCone (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    Set (EuclideanSpace ℝ (Fin l)) :=
  {dy | (∀ i ∈ (P.lowerLevelNLP x).activeSet y,
      inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy ≤ 0) ∧
    inner ℝ (∇ (P.lowerObj x) y) dy ≤ 0}

theorem criticalCone_def (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    P.criticalCone x y =
      {dy | (∀ i ∈ (P.lowerLevelNLP x).activeSet y,
          inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy ≤ 0) ∧
        inner ℝ (∇ (P.lowerObj x) y) dy ≤ 0} := by
  rfl

@[simp, grind =]
theorem mem_criticalCone_iff (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y dy : EuclideanSpace ℝ (Fin l)} :
    dy ∈ P.criticalCone x y ↔
      (∀ i : Fin m, P.lowerIneq x y i = 0 →
          inner ℝ (∇ (fun y' ↦ P.lowerIneq x y' i) y) dy ≤ 0) ∧
        inner ℝ (∇ (P.lowerObj x) y) dy ≤ 0 := by
  simp [criticalCone]

theorem zero_mem_criticalCone (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    (0 : EuclideanSpace ℝ (Fin l)) ∈ P.criticalCone x y := by
  simp [criticalCone]

/-- Lower-level Lagrangian Hessian operator with respect to $y$:
$\nabla_{yy}^2 \mathcal{L}(x, y, u) = \nabla_{yy}^2 f(x, y) +
\sum_{i=1}^m u_i \nabla_{yy}^2 g_i(x, y)$. -/
noncomputable def lowerLagrangianHessianYY (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
  fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x) y') y +
    ∑ i : Fin m, u i • fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y

theorem lowerLagrangianHessianYY_def (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    P.lowerLagrangianHessianYY x y u =
      fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x) y') y +
        ∑ i : Fin m, u i • fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y := by
  rfl

@[simp, grind =]
theorem lowerLagrangianHessianYY_apply (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) (dy : EuclideanSpace ℝ (Fin l)) :
    P.lowerLagrangianHessianYY x y u dy =
      fderiv ℝ (fun y' ↦ ∇ (P.lowerObj x) y') y dy +
        ∑ i : Fin m, u i • fderiv ℝ (fun y' ↦ ∇ (fun z ↦ P.lowerIneq x z i) y') y dy := by
  simp [lowerLagrangianHessianYY]

/-- Lower-level Lagrangian mixed second-derivative operator with respect to $x$:
$\nabla_{xy}^2 \mathcal{L}(x, y, u) = \nabla_{xy}^2 f(x, y) +
\sum_{i=1}^m u_i \nabla_{xy}^2 g_i(x, y)$. -/
noncomputable def lowerLagrangianHessianXY (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
  fderiv ℝ (fun x' ↦ ∇ (P.lowerObj x') y) x +
    ∑ i : Fin m, u i • fderiv ℝ (fun x' ↦ ∇ (fun z ↦ P.lowerIneq x' z i) y) x

theorem lowerLagrangianHessianXY_def (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    P.lowerLagrangianHessianXY x y u =
      fderiv ℝ (fun x' ↦ ∇ (P.lowerObj x') y) x +
        ∑ i : Fin m, u i • fderiv ℝ (fun x' ↦ ∇ (fun z ↦ P.lowerIneq x' z i) y) x := by
  rfl

@[simp, grind =]
theorem lowerLagrangianHessianXY_apply (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) (dx : EuclideanSpace ℝ (Fin d)) :
    P.lowerLagrangianHessianXY x y u dx =
      fderiv ℝ (fun x' ↦ ∇ (P.lowerObj x') y) x dx +
        ∑ i : Fin m, u i • fderiv ℝ (fun x' ↦ ∇ (fun z ↦ P.lowerIneq x' z i) y) x dx := by
  simp [lowerLagrangianHessianXY]

/-- Lower-level strong regularity assumption (LICQ and strong second-order sufficient optimality
condition on the affine hull $\mathrm{aff}\, C_x(y) \setminus \{0\}$) for $(P_x)$ at $(y, u)$. -/
def HasLowerStrongRegularity (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) : Prop :=
  (P.lowerLevelNLP x).HasLICQ y ∧
    ∀ dy : EuclideanSpace ℝ (Fin l),
      dy ∈ (affineSpan ℝ (P.criticalCone x y) : Set (EuclideanSpace ℝ (Fin l))) →
        dy ≠ 0 → 0 < inner ℝ (P.lowerLagrangianHessianYY x y u dy) dy

theorem hasLowerStrongRegularity_def (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l))
    (u : EuclideanSpace ℝ (Fin m)) :
    P.HasLowerStrongRegularity x y u =
      ((P.lowerLevelNLP x).HasLICQ y ∧
        ∀ dy : EuclideanSpace ℝ (Fin l),
          dy ∈ (affineSpan ℝ (P.criticalCone x y) : Set (EuclideanSpace ℝ (Fin l))) →
            dy ≠ 0 → 0 < inner ℝ (P.lowerLagrangianHessianYY x y u dy) dy) := by
  rfl

@[simp, grind =]
theorem hasLowerStrongRegularity_iff (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)}
    {u : EuclideanSpace ℝ (Fin m)} :
    P.HasLowerStrongRegularity x y u ↔
      (P.lowerLevelNLP x).HasLICQ y ∧
        ∀ dy : EuclideanSpace ℝ (Fin l),
          dy ∈ (affineSpan ℝ (P.criticalCone x y) : Set (EuclideanSpace ℝ (Fin l))) →
            dy ≠ 0 → 0 < inner ℝ (P.lowerLagrangianHessianYY x y u dy) dy := by
  rfl

/-- Extended linear independence constraint qualification for $(P_x)$ at a possibly infeasible
point $y$: linear independence of $\{\nabla_y g_i(x, y) : g_i(x, y) \ge 0\}$. -/
def HasExtendedLowerLICQ (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) : Prop :=
  LinearIndependent ℝ
    (fun i : {i : Fin m // 0 ≤ P.lowerIneq x y i} ↦
      ∇ (fun y' ↦ P.lowerIneq x y' i.1) y)

theorem hasExtendedLowerLICQ_def (P : BilevelProblem d l m p q)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin l)) :
    P.HasExtendedLowerLICQ x y =
      LinearIndependent ℝ
        (fun i : {i : Fin m // 0 ≤ P.lowerIneq x y i} ↦
          ∇ (fun y' ↦ P.lowerIneq x y' i.1) y) := by
  rfl

@[simp, grind =]
theorem hasExtendedLowerLICQ_iff (P : BilevelProblem d l m p q)
    {x : EuclideanSpace ℝ (Fin d)} {y : EuclideanSpace ℝ (Fin l)} :
    P.HasExtendedLowerLICQ x y ↔
      LinearIndependent ℝ
        (fun i : {i : Fin m // 0 ≤ P.lowerIneq x y i} ↦
          ∇ (fun y' ↦ P.lowerIneq x y' i.1) y) := by
  rfl

/-- Strict-complementarity active index set
$\bar{\mathcal{I}} = \{i : g_i(\bar{x}, \bar{y}) = 0 \text{ and } \bar{u}_i > 0\}$. -/
def activeStrictSet (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l))
    (uBar : EuclideanSpace ℝ (Fin m)) : Set (Fin m) :=
  {i | P.lowerIneq xBar yBar i = 0 ∧ 0 < uBar i}

theorem activeStrictSet_def (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l))
    (uBar : EuclideanSpace ℝ (Fin m)) :
    P.activeStrictSet xBar yBar uBar = {i | P.lowerIneq xBar yBar i = 0 ∧ 0 < uBar i} := by
  rfl

@[simp, grind =]
theorem mem_activeStrictSet_iff (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {i : Fin m} :
    i ∈ P.activeStrictSet xBar yBar uBar ↔ P.lowerIneq xBar yBar i = 0 ∧ 0 < uBar i := by
  rfl

/-- Biactive (degenerate) index set
$\bar{\mathcal{J}} = \{i : g_i(\bar{x}, \bar{y}) = 0 \text{ and } \bar{u}_i = 0\}$. -/
def biactiveSet (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l))
    (uBar : EuclideanSpace ℝ (Fin m)) : Set (Fin m) :=
  {i | P.lowerIneq xBar yBar i = 0 ∧ uBar i = 0}

theorem biactiveSet_def (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l))
    (uBar : EuclideanSpace ℝ (Fin m)) :
    P.biactiveSet xBar yBar uBar = {i | P.lowerIneq xBar yBar i = 0 ∧ uBar i = 0} := by
  rfl

@[simp, grind =]
theorem mem_biactiveSet_iff (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {i : Fin m} :
    i ∈ P.biactiveSet xBar yBar uBar ↔ P.lowerIneq xBar yBar i = 0 ∧ uBar i = 0 := by
  rfl

/-- Inactive constraint index set
$\bar{\mathcal{K}} = \{i : g_i(\bar{x}, \bar{y}) < 0 \text{ and } \bar{u}_i = 0\}$. -/
def inactiveSet (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l))
    (uBar : EuclideanSpace ℝ (Fin m)) : Set (Fin m) :=
  {i | P.lowerIneq xBar yBar i < 0 ∧ uBar i = 0}

theorem inactiveSet_def (P : BilevelProblem d l m p q)
    (xBar : EuclideanSpace ℝ (Fin d)) (yBar : EuclideanSpace ℝ (Fin l))
    (uBar : EuclideanSpace ℝ (Fin m)) :
    P.inactiveSet xBar yBar uBar = {i | P.lowerIneq xBar yBar i < 0 ∧ uBar i = 0} := by
  rfl

@[simp, grind =]
theorem mem_inactiveSet_iff (P : BilevelProblem d l m p q)
    {xBar : EuclideanSpace ℝ (Fin d)} {yBar : EuclideanSpace ℝ (Fin l)}
    {uBar : EuclideanSpace ℝ (Fin m)} {i : Fin m} :
    i ∈ P.inactiveSet xBar yBar uBar ↔ P.lowerIneq xBar yBar i < 0 ∧ uBar i = 0 := by
  rfl

end BilevelProblem

end Papers.arxiv_2408_09661
