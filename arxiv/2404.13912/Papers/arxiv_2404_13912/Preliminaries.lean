module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yonghong Yao, Lateef O. Jolaoso, Yekini Shehu, "Linear Convergence Results for Inertial Type
Projection Algorithm for Quasi-Variational Inequalities", arXiv:2404.13912 (v1),
https://arxiv.org/abs/2404.13912. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2404_13912/README.md. -/

public import PaperLib.Optimization.VariationalAnalysis.ProjectionComplement

/-!
# Preliminaries and Classical Projection Schemes for Quasi-Variational Inequalities

This module formalizes Sections 1 and 2 of Yonghong Yao, Lateef O. Jolaoso, and Yekini Shehu,
*Linear Convergence Results for Inertial Type Projection Algorithm for Quasi-Variational
Inequalities* (`arXiv:2404.13912v1`), in `namespace Papers.arxiv_2404_13912`:

1. **Quasi-variational inequalities, variational inequality reduction, and classical projection
   schemes**: re-exposes `Optimization.IsQuasiVariationalInequalitySol` and
   `Optimization.isQuasiVariationalInequalitySol_const_iff`, provides the direct unfolded
   constant-constraint Stampacchia variational inequality equivalence
   `Papers.arxiv_2404_13912.isQuasiVariationalInequalitySol_const_iff_mem_and_inner_nonneg`, and
   defines the
   single-step operators of Antipin's gradient projection
   (`Papers.arxiv_2404_13912.antipinGradProjStep`),
   Antipin's extragradient scheme (`Papers.arxiv_2404_13912.antipinExtragradStep`), Mijajlović's
   relaxed one-
   and two-step projection methods (`Papers.arxiv_2404_13912.mijajlovicRelaxedStep`,
   `Papers.arxiv_2404_13912.mijajlovicTwoStep`), and Shehu's inertial gradient projection scheme
   (`Papers.arxiv_2404_13912.shehuInertialExtrap`, `Papers.arxiv_2404_13912.shehuInertialStep`),
   together with their
   special-case reductions at unit relaxation and zero auxiliary/inertial weights.
2. **Lipschitz continuous and strongly monotone operators**: defines norm-Lipschitz operators
   `Papers.arxiv_2404_13912.IsLipschitzOperator L A` (`∀ x y, ‖A x - A y‖ ≤ L * ‖x - y‖`), bridges
   them with
   Mathlib's `LipschitzWith (Real.toNNReal L) A` for `0 ≤ L` and with
   `IsStronglyMonotoneOperator μ A`, establishes `μ ≤ L` on nontrivial spaces, and proves the
   squared-norm contraction estimate for the forward step `x ↦ x - γ • A x`.
3. **Metric projection onto nonempty closed convex sets**: proves unique nearest-point existence
   `Papers.arxiv_2404_13912.existsUnique_nearestPoint_of_isClosed_convex` in real Hilbert spaces
   and
   characterizes `Metric.nearestPointProj C x` via both norm minimization and the obtuse-angle
   variational inequality `0 ≤ ⟪x - p, p - y⟫_ℝ`
   (`Optimization.eq_nearestPointProj_iff_inner_ge_zero`).
4. **Unique solvability and projected fixed-point characterization of QVIs**: proves Noor's
   contraction existence-and-uniqueness criterion
   `Papers.arxiv_2404_13912.qvi_existsUnique_of_proj_lipschitz`
   under parametric projection Lipschitz stability `lam + √(1 - μ ^ 2 / L ^ 2) < 1` (instantiated
   on a non-constant planar moving-set QVI) and establishes both the all-step-size and single-step
   projected fixed-point characterizations
   (`Papers.arxiv_2404_13912.qvi_sol_iff_fixedPoint_forall_pos`,
   `Papers.arxiv_2404_13912.qvi_sol_iff_fixedPoint`,
   `Papers.arxiv_2404_13912.qvi_sol_iff_antipinGradProjStep`).
5. **Hilbert-space polarization and affine norm-square identities**: proves both real polarization
   formulas (`Papers.arxiv_2404_13912.two_mul_inner_eq_norm_sq_sub_norm_sub_sq`,
   `Papers.arxiv_2404_13912.two_mul_inner_eq_norm_add_sq_sub`) and the affine combination
   norm-square
   identities (`Papers.arxiv_2404_13912.norm_smul_add_one_sub_smul_sq`,
   `Papers.arxiv_2404_13912.norm_one_sub_smul_add_smul_sq_eq`,
   `Papers.arxiv_2404_13912.norm_one_sub_smul_add_smul_sub_sq`).

## Main declarations

- `Papers.arxiv_2404_13912.isQuasiVariationalInequalitySol_const_iff_mem_and_inner_nonneg`: direct
  constant-set
  variational inequality characterization of `Optimization.IsQuasiVariationalInequalitySol`.
- `Papers.arxiv_2404_13912.antipinGradProjStep`,
  `Papers.arxiv_2404_13912.antipinGradProjStep_def`,
  `Papers.arxiv_2404_13912.antipinGradProjStep_apply`,
  `Papers.arxiv_2404_13912.antipinGradProjStep_eq_qviForwardBackward`: Antipin gradient projection
  operator.
- `Papers.arxiv_2404_13912.antipinExtragradStep`,
  `Papers.arxiv_2404_13912.antipinExtragradStep_def`,
  `Papers.arxiv_2404_13912.antipinExtragradStep_apply`: Antipin extragradient operator.
- `Papers.arxiv_2404_13912.mijajlovicRelaxedStep`,
  `Papers.arxiv_2404_13912.mijajlovicRelaxedStep_def`,
  `Papers.arxiv_2404_13912.mijajlovicRelaxedStep_apply`,
  `Papers.arxiv_2404_13912.mijajlovicRelaxedStep_one`: Mijajlović
  relaxed projection operator and its `α = 1` reduction to `antipinGradProjStep`.
- `Papers.arxiv_2404_13912.mijajlovicTwoStep`, `Papers.arxiv_2404_13912.mijajlovicTwoStep_def`,
  `Papers.arxiv_2404_13912.mijajlovicTwoStep_apply`,
  `Papers.arxiv_2404_13912.mijajlovicTwoStep_zero_beta`: Mijajlović
  two-step relaxed projection operator and its `β = 0` reduction to `mijajlovicRelaxedStep`.
- `Papers.arxiv_2404_13912.shehuInertialExtrap`,
  `Papers.arxiv_2404_13912.shehuInertialExtrap_def`,
  `Papers.arxiv_2404_13912.shehuInertialExtrap_apply`,
  `Papers.arxiv_2404_13912.shehuInertialExtrap_zero`,
  `Papers.arxiv_2404_13912.shehuInertialStep`, `Papers.arxiv_2404_13912.shehuInertialStep_def`,
  `Papers.arxiv_2404_13912.shehuInertialStep_apply`,
  `Papers.arxiv_2404_13912.shehuInertialStep_zero_theta`: Shehu
  inertial extrapolation and relaxed projection step, plus zero-inertia reductions.
- `Papers.arxiv_2404_13912.IsLipschitzOperator`,
  `Papers.arxiv_2404_13912.isLipschitzOperator_def`,
  `Papers.arxiv_2404_13912.isLipschitzOperator_iff`,
  `Papers.arxiv_2404_13912.IsLipschitzOperator.norm_sub_le`,
  `Papers.arxiv_2404_13912.isLipschitzOperator_iff_lipschitzWith`,
  `Papers.arxiv_2404_13912.IsLipschitzOperator.lipschitzWith`,
  `Papers.arxiv_2404_13912.IsLipschitzOperator.mono`,
  `Papers.arxiv_2404_13912.isLipschitzOperator_one_id`,
  `Papers.arxiv_2404_13912.le_of_isStronglyMonotoneOperator_of_isLipschitzOperator`,
  `Papers.arxiv_2404_13912.norm_sub_smul_sub_sq_le_of_isStronglyMonotone_isLipschitz`:
  norm-Lipschitz
  operators and joint estimates with `IsStronglyMonotoneOperator`.
- `Papers.arxiv_2404_13912.existsUnique_nearestPoint_of_isClosed_convex`,
  `Papers.arxiv_2404_13912.eq_nearestPointProj_iff_norm_le_of_isClosed_convex`,
  `Papers.arxiv_2404_13912.nearestPointProj_mem_and_norm_le_of_isClosed_convex`,
  `Papers.arxiv_2404_13912.nearestPointProj_mem_and_inner_ge_zero_of_isClosed_convex`: unique
  nearest-point
  existence and metric/variational characterizations of `Metric.nearestPointProj`.
- `Papers.arxiv_2404_13912.qvi_existsUnique_of_proj_lipschitz`,
  `Papers.arxiv_2404_13912.qvi_existsUnique_planarContractionShift`: unique QVI solvability under
  Lipschitz
  projection sensitivity and planar moving-set non-vacuity witness.
- `Papers.arxiv_2404_13912.qvi_sol_iff_fixedPoint`,
  `Papers.arxiv_2404_13912.qvi_sol_iff_fixedPoint_forall_pos`,
  `Papers.arxiv_2404_13912.qvi_sol_iff_antipinGradProjStep`: projected fixed-point
  characterizations of QVI
  solutions.
- `Papers.arxiv_2404_13912.two_mul_inner_eq_norm_sq_sub_norm_sub_sq`,
  `Papers.arxiv_2404_13912.two_mul_inner_eq_norm_add_sq_sub`,
  `Papers.arxiv_2404_13912.norm_smul_add_one_sub_smul_sq`,
  `Papers.arxiv_2404_13912.norm_one_sub_smul_add_smul_sq_eq`,
  `Papers.arxiv_2404_13912.norm_one_sub_smul_add_smul_sub_sq`: Hilbert-space polarization and
  affine
  norm-square identities.

## Source correspondence

Anchored to `Inertial_type_QVI.tex` (`arXiv:2404.13912v1`):

- Section 1, `\label{eq:QVI}` and `\label{eq:VIP}` (lines 88–99):
  `Optimization.IsQuasiVariationalInequalitySol` (re-exported),
  `Optimization.isQuasiVariationalInequalitySol_const_iff` (re-exported),
  `Papers.arxiv_2404_13912.isQuasiVariationalInequalitySol_const_iff_mem_and_inner_nonneg`.
- Section 1, `\label{extra5}`
  and special-case reductions (lines 102–141):
  `Papers.arxiv_2404_13912.antipinGradProjStep`,
  `Papers.arxiv_2404_13912.antipinGradProjStep_def`,
  `Papers.arxiv_2404_13912.antipinGradProjStep_apply`,
  `Papers.arxiv_2404_13912.antipinGradProjStep_eq_qviForwardBackward`,
  `Papers.arxiv_2404_13912.antipinExtragradStep`,
  `Papers.arxiv_2404_13912.antipinExtragradStep_def`,
  `Papers.arxiv_2404_13912.antipinExtragradStep_apply`,
  `Papers.arxiv_2404_13912.mijajlovicRelaxedStep`,
  `Papers.arxiv_2404_13912.mijajlovicRelaxedStep_def`,
  `Papers.arxiv_2404_13912.mijajlovicRelaxedStep_apply`,
  `Papers.arxiv_2404_13912.mijajlovicRelaxedStep_one`,
  `Papers.arxiv_2404_13912.mijajlovicTwoStep`, `Papers.arxiv_2404_13912.mijajlovicTwoStep_def`,
  `Papers.arxiv_2404_13912.mijajlovicTwoStep_apply`,
  `Papers.arxiv_2404_13912.mijajlovicTwoStep_zero_beta`,
  `Papers.arxiv_2404_13912.shehuInertialExtrap`,
  `Papers.arxiv_2404_13912.shehuInertialExtrap_def`,
  `Papers.arxiv_2404_13912.shehuInertialExtrap_apply`,
  `Papers.arxiv_2404_13912.shehuInertialExtrap_zero`,
  `Papers.arxiv_2404_13912.shehuInertialStep`, `Papers.arxiv_2404_13912.shehuInertialStep_def`,
  `Papers.arxiv_2404_13912.shehuInertialStep_apply`,
  `Papers.arxiv_2404_13912.shehuInertialStep_zero_theta`.
- Section 2, Definition 2.1 (lines 164–179):
  `Papers.arxiv_2404_13912.IsLipschitzOperator`,
  `Papers.arxiv_2404_13912.isLipschitzOperator_def`,
  `Papers.arxiv_2404_13912.isLipschitzOperator_iff`,
  `Papers.arxiv_2404_13912.IsLipschitzOperator.norm_sub_le`,
  `Papers.arxiv_2404_13912.isLipschitzOperator_iff_lipschitzWith`,
  `Papers.arxiv_2404_13912.IsLipschitzOperator.lipschitzWith`,
  `Papers.arxiv_2404_13912.IsLipschitzOperator.mono`,
  `Papers.arxiv_2404_13912.isLipschitzOperator_one_id`, `IsStronglyMonotoneOperator`
  (re-exported),
  `Papers.arxiv_2404_13912.le_of_isStronglyMonotoneOperator_of_isLipschitzOperator`,
  `Papers.arxiv_2404_13912.norm_sub_smul_sub_sq_le_of_isStronglyMonotone_isLipschitz`.
- Section 2, metric projection characterization, `\label{eq:2.2}` and `\label{eq:2.3}`
  (lines 180–196): `Papers.arxiv_2404_13912.existsUnique_nearestPoint_of_isClosed_convex`,
  `Papers.arxiv_2404_13912.eq_nearestPointProj_iff_norm_le_of_isClosed_convex`,
  `Papers.arxiv_2404_13912.nearestPointProj_mem_and_norm_le_of_isClosed_convex`,
  `Papers.arxiv_2404_13912.nearestPointProj_mem_and_inner_ge_zero_of_isClosed_convex`,
  `Optimization.eq_nearestPointProj_iff_inner_ge_zero` (re-exported).
- Section 2, Lemma 2.2 and `\label{eq: lambda condition}` (lines 202–208):
  `Papers.arxiv_2404_13912.qvi_existsUnique_of_proj_lipschitz`,
  `Papers.arxiv_2404_13912.qvi_existsUnique_planarContractionShift`.
- Section 2, Lemma 2.3 (lines 211–216):
  `Papers.arxiv_2404_13912.qvi_sol_iff_fixedPoint_forall_pos`,
  `Papers.arxiv_2404_13912.qvi_sol_iff_fixedPoint`,
  `Papers.arxiv_2404_13912.qvi_sol_iff_antipinGradProjStep`.
- Section 2, Lemma 2.4 (`\label{lm2}`, lines 221–231):
  `Papers.arxiv_2404_13912.two_mul_inner_eq_norm_sq_sub_norm_sub_sq`,
  `Papers.arxiv_2404_13912.two_mul_inner_eq_norm_add_sq_sub`,
  `Papers.arxiv_2404_13912.norm_smul_add_one_sub_smul_sq`,
  `Papers.arxiv_2404_13912.norm_one_sub_smul_add_smul_sq_eq`,
  `Papers.arxiv_2404_13912.norm_one_sub_smul_add_smul_sub_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2404_13912

open Optimization

/-! ### 1. Quasi-variational inequalities, VIP reduction, and classical projection schemes -/

section ClassicalProjectionOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a constant constraint multifunction `fun _ ↦ C`, `IsQuasiVariationalInequalitySol` reduces
directly to the Stampacchia variational inequality condition `xStar ∈ C` and
`0 ≤ ⟪A xStar, x - xStar⟫_ℝ` for all `x ∈ C`. -/
theorem isQuasiVariationalInequalitySol_const_iff_mem_and_inner_nonneg
    {C : Set H} {A : H → H} {xStar : H} :
    IsQuasiVariationalInequalitySol (fun _ ↦ C) A xStar ↔
      xStar ∈ C ∧ ∀ x ∈ C, 0 ≤ ⟪A xStar, x - xStar⟫_ℝ :=
  isQuasiVariationalInequalitySol_iff

/-- Antipin's gradient projection step `x ↦ P_{K(x)}(x - γ • A x)` for solving $\mathrm{QVI}(K, A)$
with step size `γ : ℝ`. -/
noncomputable def antipinGradProjStep (K : H → Set H) (A : H → H) (γ : ℝ) (x : H) : H :=
  Metric.nearestPointProj (K x) (x - γ • A x)

/-- Function-level definitional unfolding of `Papers.arxiv_2404_13912.antipinGradProjStep`. -/
theorem antipinGradProjStep_def (K : H → Set H) (A : H → H) (γ : ℝ) :
    antipinGradProjStep K A γ = fun x ↦ Metric.nearestPointProj (K x) (x - γ • A x) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2404_13912.antipinGradProjStep`. -/
@[simp, grind =]
theorem antipinGradProjStep_apply (K : H → Set H) (A : H → H) (γ : ℝ) (x : H) :
    antipinGradProjStep K A γ x = Metric.nearestPointProj (K x) (x - γ • A x) :=
  rfl

/-- `Papers.arxiv_2404_13912.antipinGradProjStep` coincides with
`Optimization.qviForwardBackward`. -/
theorem antipinGradProjStep_eq_qviForwardBackward (K : H → Set H) (A : H → H) (γ : ℝ) (x : H) :
    antipinGradProjStep K A γ x = qviForwardBackward K A γ x :=
  rfl

/-- Antipin's extragradient step `x ↦ P_{K(x)}(x - γ • A(P_{K(x)}(x - γ • A x)))` for solving
$\mathrm{QVI}(K, A)$ with step size `γ : ℝ`. -/
noncomputable def antipinExtragradStep (K : H → Set H) (A : H → H) (γ : ℝ) (x : H) : H :=
  let y := Metric.nearestPointProj (K x) (x - γ • A x)
  Metric.nearestPointProj (K x) (x - γ • A y)

/-- Function-level definitional unfolding of `Papers.arxiv_2404_13912.antipinExtragradStep`. -/
theorem antipinExtragradStep_def (K : H → Set H) (A : H → H) (γ : ℝ) :
    antipinExtragradStep K A γ = fun x ↦
      let y := Metric.nearestPointProj (K x) (x - γ • A x)
      Metric.nearestPointProj (K x) (x - γ • A y) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2404_13912.antipinExtragradStep`. -/
@[simp, grind =]
theorem antipinExtragradStep_apply (K : H → Set H) (A : H → H) (γ : ℝ) (x : H) :
    antipinExtragradStep K A γ x =
      (let y := Metric.nearestPointProj (K x) (x - γ • A x)
       Metric.nearestPointProj (K x) (x - γ • A y)) :=
  rfl

/-- Mijajlović's single-step relaxed projection operator
`x ↦ (1 - α) • x + α • P_{K(x)}(x - γ • A x)` with step size `γ : ℝ` and relaxation parameter
`α : ℝ`. -/
noncomputable def mijajlovicRelaxedStep (K : H → Set H) (A : H → H) (γ α : ℝ) (x : H) : H :=
  (1 - α) • x + α • Metric.nearestPointProj (K x) (x - γ • A x)

/-- Function-level definitional unfolding of `Papers.arxiv_2404_13912.mijajlovicRelaxedStep`. -/
theorem mijajlovicRelaxedStep_def (K : H → Set H) (A : H → H) (γ α : ℝ) :
    mijajlovicRelaxedStep K A γ α =
      fun x ↦ (1 - α) • x + α • Metric.nearestPointProj (K x) (x - γ • A x) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2404_13912.mijajlovicRelaxedStep`. -/
@[simp, grind =]
theorem mijajlovicRelaxedStep_apply (K : H → Set H) (A : H → H) (γ α : ℝ) (x : H) :
    mijajlovicRelaxedStep K A γ α x =
      (1 - α) • x + α • Metric.nearestPointProj (K x) (x - γ • A x) :=
  rfl

/-- Mijajlović's two-step relaxed projection operator with step size `γ : ℝ` and relaxation weights
`α, β : ℝ`, setting `y = (1 - β) • x + β • P_{K(x)}(x - γ • A x)` and returning
`(1 - α) • x + α • P_{K(y)}(y - γ • A y)`. -/
noncomputable def mijajlovicTwoStep (K : H → Set H) (A : H → H) (γ α β : ℝ) (x : H) : H :=
  let y := (1 - β) • x + β • Metric.nearestPointProj (K x) (x - γ • A x)
  (1 - α) • x + α • Metric.nearestPointProj (K y) (y - γ • A y)

/-- Function-level definitional unfolding of `Papers.arxiv_2404_13912.mijajlovicTwoStep`. -/
theorem mijajlovicTwoStep_def (K : H → Set H) (A : H → H) (γ α β : ℝ) :
    mijajlovicTwoStep K A γ α β = fun x ↦
      let y := (1 - β) • x + β • Metric.nearestPointProj (K x) (x - γ • A x)
      (1 - α) • x + α • Metric.nearestPointProj (K y) (y - γ • A y) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2404_13912.mijajlovicTwoStep`. -/
@[simp, grind =]
theorem mijajlovicTwoStep_apply (K : H → Set H) (A : H → H) (γ α β : ℝ) (x : H) :
    mijajlovicTwoStep K A γ α β x =
      (let y := (1 - β) • x + β • Metric.nearestPointProj (K x) (x - γ • A x)
       (1 - α) • x + α • Metric.nearestPointProj (K y) (y - γ • A y)) :=
  rfl

/-- Shehu's inertial extrapolation step `(x, xPrev) ↦ x + θ • (x - xPrev)` with inertial factor
`θ : ℝ`. -/
def shehuInertialExtrap (θ : ℝ) (x xPrev : H) : H :=
  x + θ • (x - xPrev)

/-- Function-level definitional unfolding of `Papers.arxiv_2404_13912.shehuInertialExtrap`. -/
theorem shehuInertialExtrap_def (θ : ℝ) :
    shehuInertialExtrap (H := H) θ = fun x xPrev ↦ x + θ • (x - xPrev) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2404_13912.shehuInertialExtrap`. -/
@[simp, grind =]
theorem shehuInertialExtrap_apply (θ : ℝ) (x xPrev : H) :
    shehuInertialExtrap θ x xPrev = x + θ • (x - xPrev) :=
  rfl

/-- With zero inertial weight `θ = 0`, `shehuInertialExtrap` returns the current iterate `x`. -/
@[simp high]
theorem shehuInertialExtrap_zero (x xPrev : H) :
    shehuInertialExtrap 0 x xPrev = x := by
  rw [shehuInertialExtrap_apply, zero_smul, add_zero]

/-- Shehu's inertial relaxed gradient projection step: given current and previous iterates
`x, xPrev : H`, forms `y = shehuInertialExtrap θ x xPrev` and returns
`(1 - α) • y + α • P_{K(y)}(y - γ • A y)`. -/
noncomputable def shehuInertialStep (K : H → Set H) (A : H → H) (γ α θ : ℝ) (x xPrev : H) : H :=
  let y := shehuInertialExtrap θ x xPrev
  (1 - α) • y + α • Metric.nearestPointProj (K y) (y - γ • A y)

/-- Function-level definitional unfolding of `Papers.arxiv_2404_13912.shehuInertialStep`. -/
theorem shehuInertialStep_def (K : H → Set H) (A : H → H) (γ α θ : ℝ) :
    shehuInertialStep K A γ α θ = fun x xPrev ↦
      let y := shehuInertialExtrap θ x xPrev
      (1 - α) • y + α • Metric.nearestPointProj (K y) (y - γ • A y) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2404_13912.shehuInertialStep`. -/
@[simp, grind =]
theorem shehuInertialStep_apply (K : H → Set H) (A : H → H) (γ α θ : ℝ) (x xPrev : H) :
    shehuInertialStep K A γ α θ x xPrev =
      (let y := shehuInertialExtrap θ x xPrev
       (1 - α) • y + α • Metric.nearestPointProj (K y) (y - γ • A y)) :=
  rfl

/-- At unit relaxation `α = 1`, `mijajlovicRelaxedStep` reduces to `antipinGradProjStep`. -/
@[simp high]
theorem mijajlovicRelaxedStep_one (K : H → Set H) (A : H → H) (γ : ℝ) (x : H) :
    mijajlovicRelaxedStep K A γ 1 x = antipinGradProjStep K A γ x := by
  rw [mijajlovicRelaxedStep_apply, antipinGradProjStep_apply, sub_self, zero_smul, zero_add,
    one_smul]

/-- At `β = 0`, `mijajlovicTwoStep` reduces to `mijajlovicRelaxedStep`. -/
@[simp high]
theorem mijajlovicTwoStep_zero_beta (K : H → Set H) (A : H → H) (γ α : ℝ) (x : H) :
    mijajlovicTwoStep K A γ α 0 x = mijajlovicRelaxedStep K A γ α x := by
  rw [mijajlovicTwoStep_apply, mijajlovicRelaxedStep_apply]
  simp only [sub_zero, one_smul, zero_smul, add_zero]

/-- At zero inertia `θ = 0`, `shehuInertialStep` reduces to `mijajlovicRelaxedStep`. -/
@[simp high]
theorem shehuInertialStep_zero_theta (K : H → Set H) (A : H → H) (γ α : ℝ) (x xPrev : H) :
    shehuInertialStep K A γ α 0 x xPrev = mijajlovicRelaxedStep K A γ α x := by
  rw [shehuInertialStep_apply, shehuInertialExtrap_zero, mijajlovicRelaxedStep_apply]

end ClassicalProjectionOperators

/-! ### 2. Lipschitz continuous and strongly monotone operators -/

section LipschitzOperator

variable {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- An operator `A : E → F` between seminormed additive commutative groups is `L`-*Lipschitz
continuous* in norm if `‖A x - A y‖ ≤ L * ‖x - y‖` for all `x, y : E`. -/
def IsLipschitzOperator (L : ℝ) (A : E → F) : Prop :=
  ∀ x y : E, ‖A x - A y‖ ≤ L * ‖x - y‖

/-- Definitional equality for `Papers.arxiv_2404_13912.IsLipschitzOperator`. -/
theorem isLipschitzOperator_def (L : ℝ) (A : E → F) :
    IsLipschitzOperator L A = (∀ x y : E, ‖A x - A y‖ ≤ L * ‖x - y‖) :=
  rfl

/-- Characterization of `Papers.arxiv_2404_13912.IsLipschitzOperator` by `‖A x - A y‖ ≤ L * ‖x -
y‖`. -/
@[simp, grind =]
theorem isLipschitzOperator_iff {L : ℝ} {A : E → F} :
    IsLipschitzOperator L A ↔ ∀ x y : E, ‖A x - A y‖ ≤ L * ‖x - y‖ :=
  Iff.rfl

/-- Pointwise norm bound `‖A x - A y‖ ≤ L * ‖x - y‖` extracted from `IsLipschitzOperator L A`. -/
theorem IsLipschitzOperator.norm_sub_le {L : ℝ} {A : E → F} (hA : IsLipschitzOperator L A)
    (x y : E) : ‖A x - A y‖ ≤ L * ‖x - y‖ :=
  hA x y

/-- For `0 ≤ L`, `IsLipschitzOperator L A` is equivalent to `LipschitzWith (Real.toNNReal L) A`. -/
theorem isLipschitzOperator_iff_lipschitzWith {L : ℝ} (hL : 0 ≤ L) {A : E → F} :
    IsLipschitzOperator L A ↔ LipschitzWith (Real.toNNReal L) A := by
  rw [isLipschitzOperator_iff, lipschitzWith_iff_dist_le_mul, Real.coe_toNNReal L hL]
  simp only [dist_eq_norm]

/-- Converts `IsLipschitzOperator L A` with `0 ≤ L` into `LipschitzWith (Real.toNNReal L) A`. -/
theorem IsLipschitzOperator.lipschitzWith {L : ℝ} {A : E → F} (hA : IsLipschitzOperator L A)
    (hL : 0 ≤ L) : LipschitzWith (Real.toNNReal L) A :=
  (isLipschitzOperator_iff_lipschitzWith hL).mp hA

/-- Monotonicity of `IsLipschitzOperator` in the Lipschitz constant `L`. -/
theorem IsLipschitzOperator.mono {L₁ L₂ : ℝ} {A : E → F} (hL : L₁ ≤ L₂)
    (hA : IsLipschitzOperator L₁ A) : IsLipschitzOperator L₂ A :=
  fun x y ↦ (hA x y).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg (x - y)))

/-- The identity map on any seminormed additive commutative group is `1`-Lipschitz. -/
theorem isLipschitzOperator_one_id : IsLipschitzOperator 1 (id : E → E) :=
  fun x y ↦ by simp

end LipschitzOperator

section StronglyMonotoneAndLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- On any nontrivial real inner product space, if `A : H → H` is `μ`-strongly monotone and
`L`-Lipschitz continuous, then `μ ≤ L`. -/
theorem le_of_isStronglyMonotoneOperator_of_isLipschitzOperator [Nontrivial H] {μ L : ℝ}
    {A : H → H} (hStrong : IsStronglyMonotoneOperator μ A) (hLip : IsLipschitzOperator L A) :
    μ ≤ L := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne H
  have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  have hle : μ * ‖x - y‖ ≤ L * ‖x - y‖ :=
    (hStrong.mul_norm_sub_le x y).trans (hLip.norm_sub_le x y)
  exact le_of_mul_le_mul_right hle hpos

/-- Zarantonello forward-step norm-square estimate: if `A : H → H` is `μ`-strongly monotone and
`L`-Lipschitz continuous and `0 ≤ γ`, then
`‖(x - γ • A x) - (y - γ • A y)‖ ^ 2 ≤ (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) * ‖x - y‖ ^ 2` for all
`x, y : H`. -/
theorem norm_sub_smul_sub_sq_le_of_isStronglyMonotone_isLipschitz {μ L γ : ℝ} {A : H → H}
    (hStrong : IsStronglyMonotoneOperator μ A) (hLip : IsLipschitzOperator L A) (hγ : 0 ≤ γ)
    (x y : H) :
    ‖(x - γ • A x) - (y - γ • A y)‖ ^ 2 ≤ (1 - 2 * μ * γ + γ ^ 2 * L ^ 2) * ‖x - y‖ ^ 2 := by
  have hrew : (x - γ • A x) - (y - γ • A y) = (x - y) - γ • (A x - A y) := by
    rw [smul_sub]
    abel
  rw [hrew, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (A x - A y) (x - y),
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hmon : μ * ‖x - y‖ ^ 2 ≤ ⟪A x - A y, x - y⟫_ℝ := hStrong x y
  have hlip_sq : ‖A x - A y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
    rcases eq_or_ne x y with rfl | hne
    · simp
    · have hpos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hne
      have hbound : ‖A x - A y‖ ≤ L * ‖x - y‖ := hLip.norm_sub_le x y
      have hL_nonneg : 0 ≤ L := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hbound) hpos
      have hpow : ‖A x - A y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbound 2
      rwa [mul_pow] at hpow
  have hterm1 : 2 * μ * γ * ‖x - y‖ ^ 2 ≤ 2 * (γ * ⟪A x - A y, x - y⟫_ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hmon (mul_nonneg zero_le_two hγ)
    linarith
  have hterm2 : γ ^ 2 * ‖A x - A y‖ ^ 2 ≤ γ ^ 2 * (L ^ 2 * ‖x - y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hlip_sq (sq_nonneg γ)
  linarith

end StronglyMonotoneAndLipschitz

/-! ### 3. Metric projection characterization on nonempty closed convex sets -/

section MetricProjectionCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a real Hilbert space, every `x : H` admits a unique nearest point `p` in any nonempty closed
convex subset `C : Set H`, i.e., `∃! p : H, p ∈ C ∧ ∀ y ∈ C, ‖x - p‖ ≤ ‖x - y‖`. -/
theorem existsUnique_nearestPoint_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    ∃! p : H, p ∈ C ∧ ∀ y ∈ C, ‖x - p‖ ≤ ‖x - y‖ := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
    exact mem_univ x
  have hex : ∃! p : H, p ∈ Metric.metricProjSet C x :=
    Metric.hasUniqueNearestPoint_iff.mp (Metric.mem_unpSet_iff.mp hunp)
  exact existsUnique_congr (fun _ ↦ Metric.mem_metricProjSet_iff_norm) |>.mp hex

/-- Norm-minimization characterization of `Metric.nearestPointProj C x` onto a nonempty closed
convex subset `C` of a real Hilbert space: `p = Metric.nearestPointProj C x` if and only if
`p ∈ C` and `‖x - p‖ ≤ ‖x - y‖` for all `y ∈ C`. -/
theorem eq_nearestPointProj_iff_norm_le_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {x p : H} :
    p = Metric.nearestPointProj C x ↔ p ∈ C ∧ ∀ y ∈ C, ‖x - p‖ ≤ ‖x - y‖ := by
  have hunp : x ∈ Metric.unpSet C := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hC_ne hC_closed hC_conv]
    exact mem_univ x
  rw [← Metric.mem_metricProjSet_iff_norm,
    Metric.metricProjSet_eq_singleton_of_mem_unpSet hunp, mem_singleton_iff]

/-- In a real Hilbert space, `Metric.nearestPointProj C x` belongs to `C` and minimizes `‖x - y‖`
over all `y ∈ C` whenever `C` is nonempty, closed, and convex. -/
theorem nearestPointProj_mem_and_norm_le_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x ∈ C ∧
      ∀ y ∈ C, ‖x - Metric.nearestPointProj C x‖ ≤ ‖x - y‖ :=
  (eq_nearestPointProj_iff_norm_le_of_isClosed_convex hC_ne hC_closed hC_conv).mp rfl

/-- In a real Hilbert space, `Metric.nearestPointProj C x` belongs to `C` and satisfies the
obtuse-angle variational inequality `0 ≤ ⟪x - P_C(x), P_C(x) - y⟫_ℝ` for all `y ∈ C` whenever `C`
is nonempty, closed, and convex. -/
theorem nearestPointProj_mem_and_inner_ge_zero_of_isClosed_convex {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (x : H) :
    Metric.nearestPointProj C x ∈ C ∧
      ∀ y ∈ C, 0 ≤ ⟪x - Metric.nearestPointProj C x, Metric.nearestPointProj C x - y⟫_ℝ :=
  (eq_nearestPointProj_iff_inner_ge_zero hC_ne hC_closed hC_conv).mp rfl

end MetricProjectionCharacterization

/-! ### 4. Unique solvability and fixed-point characterization of QVIs -/

section QVISolvabilityAndFixedPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Noor's unique-solvability criterion for quasi-variational inequalities**: in a real Hilbert
space `H`, if `A : H → H` is `L`-Lipschitz continuous (`0 < L`) and `μ`-strongly monotone
(`0 < μ`), each constraint set `K x` is nonempty, closed, and convex, and there exists `lam ≥ 0`
such that `‖P_{K(x)}(z) - P_{K(y)}(z)‖ ≤ lam * ‖x - y‖` for all `x, y, z : H` with
`lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1`, then $\mathrm{QVI}(K, A)$ admits a unique solution
`xStar : H`. -/
theorem qvi_existsUnique_of_proj_lipschitz
    {K : H → Set H} {A : H → H} {L μ lam : ℝ}
    (hL : 0 < L) (hμ : 0 < μ)
    (hLip : IsLipschitzOperator L A)
    (hStrong : IsStronglyMonotoneOperator μ A)
    (hK_ne : ∀ x, (K x).Nonempty)
    (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x))
    (hlam : 0 ≤ lam)
    (hProj : ∀ x y z,
      ‖Metric.nearestPointProj (K x) z - Metric.nearestPointProj (K y) z‖ ≤ lam * ‖x - y‖)
    (hSmall : lam + Real.sqrt (1 - μ ^ 2 / L ^ 2) < 1) :
    ∃! xStar : H, IsQuasiVariationalInequalitySol K A xStar :=
  existsUnique_isQuasiVariationalInequalitySol_of_add_sqrt_lt_one hμ hL hStrong hLip.norm_sub_le
    hK_ne hK_closed hK_conv hlam hProj hSmall

/-- Fixed-step-size projected fixed-point characterization of $\mathrm{QVI}(K, A)$: in a real
Hilbert space, if `K xStar` is nonempty, closed, and convex and `0 < γ`, then `xStar` solves
$\mathrm{QVI}(K, A)$ if and only if
`xStar = Metric.nearestPointProj (K xStar) (xStar - γ • A xStar)`. -/
theorem qvi_sol_iff_fixedPoint {K : H → Set H} {A : H → H} {xStar : H}
    (hK_ne : (K xStar).Nonempty) (hK_closed : IsClosed (K xStar)) (hK_conv : Convex ℝ (K xStar))
    {γ : ℝ} (hγ : 0 < γ) :
    IsQuasiVariationalInequalitySol K A xStar ↔
      xStar = Metric.nearestPointProj (K xStar) (xStar - γ • A xStar) := by
  rw [isQuasiVariationalInequalitySol_iff_eq_qviForwardBackward hK_ne hK_closed hK_conv hγ,
    qviForwardBackward_apply]

/-- All-step-size projected fixed-point characterization of $\mathrm{QVI}(K, A)$: in a real Hilbert
space, if `K` has nonempty, closed, and convex values, then `xStar` solves $\mathrm{QVI}(K, A)$ if
and only if `xStar = Metric.nearestPointProj (K xStar) (xStar - γ • A xStar)` holds for every
`γ > 0`. -/
theorem qvi_sol_iff_fixedPoint_forall_pos {K : H → Set H} {A : H → H} {xStar : H}
    (hK_ne : ∀ x, (K x).Nonempty) (hK_closed : ∀ x, IsClosed (K x))
    (hK_conv : ∀ x, Convex ℝ (K x)) :
    IsQuasiVariationalInequalitySol K A xStar ↔
      ∀ γ : ℝ, 0 < γ → xStar = Metric.nearestPointProj (K xStar) (xStar - γ • A xStar) :=
  ⟨fun h _ hγ ↦
    (qvi_sol_iff_fixedPoint (hK_ne xStar) (hK_closed xStar) (hK_conv xStar) hγ).mp h,
   fun h ↦
    (qvi_sol_iff_fixedPoint (hK_ne xStar) (hK_closed xStar) (hK_conv xStar) one_pos).mpr
      (h 1 one_pos)⟩

/-- Fixed-point characterization of $\mathrm{QVI}(K, A)$ in terms of `antipinGradProjStep`: when
`K xStar` is nonempty, closed, and convex and `0 < γ`, `xStar` solves $\mathrm{QVI}(K, A)$ if and
only if `xStar = antipinGradProjStep K A γ xStar`. -/
theorem qvi_sol_iff_antipinGradProjStep {K : H → Set H} {A : H → H} {xStar : H}
    (hK_ne : (K xStar).Nonempty) (hK_closed : IsClosed (K xStar)) (hK_conv : Convex ℝ (K xStar))
    {γ : ℝ} (hγ : 0 < γ) :
    IsQuasiVariationalInequalitySol K A xStar ↔ xStar = antipinGradProjStep K A γ xStar :=
  qvi_sol_iff_fixedPoint hK_ne hK_closed hK_conv hγ

end QVISolvabilityAndFixedPoint

section PlanarNonVacuityWitness

/-- Joint intended-domain non-vacuity witness instantiating `qvi_existsUnique_of_proj_lipschitz` on
`EuclideanSpace ℝ (Fin 2)` with the non-constant moving set `planarContractionShift`
(`L = 1`, `μ = 1`, `lam = 1 / 2`). -/
theorem qvi_existsUnique_planarContractionShift :
    ∃! xStar : EuclideanSpace ℝ (Fin 2),
      IsQuasiVariationalInequalitySol planarContractionShift id xStar :=
  qvi_existsUnique_of_proj_lipschitz
    (L := 1) (μ := 1) (lam := 1 / 2)
    one_pos one_pos
    isLipschitzOperator_one_id
    isStronglyMonotoneOperator_one_id
    (fun x ↦ ⟨(1 / 2 : ℝ) • x + EuclideanSpace.single 0 1, rfl⟩)
    (fun _ ↦ isClosed_singleton)
    (fun _ ↦ convex_singleton _)
    (by norm_num)
    (fun x y z ↦ (norm_nearestPointProj_planarContractionShift_sub x y z).le)
    (by norm_num)

end PlanarNonVacuityWitness

/-! ### 5. Hilbert-space polarization and affine norm-square identities -/

section InnerProductIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Difference-form real polarization identity in a real inner product space:
`2 * ⟪x, y⟫_ℝ = ‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2`. -/
theorem two_mul_inner_eq_norm_sq_sub_norm_sub_sq (x y : H) :
    2 * ⟪x, y⟫_ℝ = ‖x‖ ^ 2 + ‖y‖ ^ 2 - ‖x - y‖ ^ 2 := by
  have h := norm_sub_sq_real x y
  linarith

/-- Sum-form real polarization identity in a real inner product space:
`2 * ⟪x, y⟫_ℝ = ‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2`. -/
theorem two_mul_inner_eq_norm_add_sq_sub (x y : H) :
    2 * ⟪x, y⟫_ℝ = ‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2 := by
  have h := norm_add_sq_real x y
  linarith

/-- Affine combination norm-square identity (`α • x + (1 - α) • y` form): for all `α : ℝ` and
`x, y : H`,
`‖α • x + (1 - α) • y‖ ^ 2 = α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2`. -/
theorem norm_smul_add_one_sub_smul_sq (α : ℝ) (x y : H) :
    ‖α • x + (1 - α) • y‖ ^ 2 =
      α * ‖x‖ ^ 2 + (1 - α) * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2 := by
  have hcomm : α • x + (1 - α) • y = (1 - α) • y + α • x := add_comm _ _
  rw [hcomm, norm_one_sub_smul_add_smul_sq α y x, norm_sub_rev y x]
  ring

/-- Affine combination norm-square identity (`(1 - α) • x + α • y` form): for all `α : ℝ` and
`x, y : H`,
`‖(1 - α) • x + α • y‖ ^ 2 = (1 - α) * ‖x‖ ^ 2 + α * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2`. -/
theorem norm_one_sub_smul_add_smul_sq_eq (α : ℝ) (x y : H) :
    ‖(1 - α) • x + α • y‖ ^ 2 =
      (1 - α) * ‖x‖ ^ 2 + α * ‖y‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2 :=
  norm_one_sub_smul_add_smul_sq α x y

/-- Centered affine combination norm-square identity: for all `α : ℝ` and `x, y, z : H`,
`‖(1 - α) • x + α • y - z‖ ^ 2 =
  (1 - α) * ‖x - z‖ ^ 2 + α * ‖y - z‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2`. -/
theorem norm_one_sub_smul_add_smul_sub_sq (α : ℝ) (x y z : H) :
    ‖(1 - α) • x + α • y - z‖ ^ 2 =
      (1 - α) * ‖x - z‖ ^ 2 + α * ‖y - z‖ ^ 2 - α * (1 - α) * ‖x - y‖ ^ 2 := by
  have hshift : (1 - α) • x + α • y - z = (1 - α) • (x - z) + α • (y - z) := by
    rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  have hdiff : (x - z) - (y - z) = x - y := sub_sub_sub_cancel_right x y z
  rw [hshift, norm_one_sub_smul_add_smul_sq_eq, hdiff]

end InnerProductIdentities

end Papers.arxiv_2404_13912
