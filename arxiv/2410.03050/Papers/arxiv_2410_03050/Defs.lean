module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Romero, Damián Fernández, and Germán
   Ariel Torres, "Enhancing sharp augmented Lagrangian methods with smoothing techniques for
   nonlinear programming", arXiv:2410.03050 (v1), https://arxiv.org/abs/2410.03050. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Formalization license: Apache-2.0.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Equality-Constrained NLP and Extended-Real Smoothing of the Sharp Augmented Lagrangian

Foundational definitions and calculus under standard Lean axioms for equality-constrained nonlinear
programming, Powell–Hestenes–Rockafellar (PHR) and sharp augmented Lagrangians, penalty-parameter
scalarization, and the extended-real smoothing function $\tilde{L}_{\lambda, r}$.

## Main declarations

- **Equality NLP**: `Papers.arxiv_2410_03050.nlpFeasibleSet`,
  `Papers.arxiv_2410_03050.equalityNLP`, `Papers.arxiv_2410_03050.nlpLagrangian`,
  `Papers.arxiv_2410_03050.adjoint_fderiv_eq_sum_gradient`,
  `Papers.arxiv_2410_03050.hasGradientAt_nlpLagrangian`,
  `Papers.arxiv_2410_03050.gradient_nlpLagrangian`,
  `Papers.arxiv_2410_03050.IsNLPStationaryWith`, `Papers.arxiv_2410_03050.IsNLPStationary`,
  `Papers.arxiv_2410_03050.isNLPStationaryWith_iff_gradient`,
  `Papers.arxiv_2410_03050.isNLPStationaryWith_iff_isKKTPoint`,
  `Papers.arxiv_2410_03050.IsInfeasibilityStationary`,
  `Papers.arxiv_2410_03050.gradient_norm_sq_comp`,
  `Papers.arxiv_2410_03050.isInfeasibilityStationary_iff_adjoint`.
- **Augmented Lagrangians & scalarization**: `Papers.arxiv_2410_03050.phrAugLag`,
  `Papers.arxiv_2410_03050.sharpAugLag`,
  `Papers.arxiv_2410_03050.isGLB_phrAugLag_scalarization`,
  `Papers.arxiv_2410_03050.bddBelow_phrAugLag_scalarization`,
  `Papers.arxiv_2410_03050.sharpAugLag_eq_sInf_phrAugLag`.
- **Extended-real smoothing & calculus**: `Papers.arxiv_2410_03050.smoothAugLag`,
  `Papers.arxiv_2410_03050.smoothAugLagReal`,
  `Papers.arxiv_2410_03050.smoothAugLag_eq_coe_smoothAugLagReal`,
  `Papers.arxiv_2410_03050.smoothAugLagReal_eq_phrAugLag`,
  `Papers.arxiv_2410_03050.sharpAugLag_le_smoothAugLagReal`,
  `Papers.arxiv_2410_03050.sharpAugLag_le_smoothAugLag`,
  `Papers.arxiv_2410_03050.smoothAugLag_norm_eq_sharpAugLag`,
  `Papers.arxiv_2410_03050.smoothAugLag_eq_sharpAugLag_iff`,
  `Papers.arxiv_2410_03050.isLeast_smoothAugLag_Ici`,
  `Papers.arxiv_2410_03050.continuousAt_smoothAugLagReal`,
  `Papers.arxiv_2410_03050.lowerSemicontinuous_smoothAugLag`,
  `Papers.arxiv_2410_03050.contDiffOn_smoothAugLagReal`,
  `Papers.arxiv_2410_03050.smoothAugLagPrimalGrad`,
  `Papers.arxiv_2410_03050.hasGradientAt_smoothAugLagReal_fst`,
  `Papers.arxiv_2410_03050.smoothAugLagPrimalGrad_eq`,
  `Papers.arxiv_2410_03050.smoothAugLagPrimalGrad_eq_gradient_nlpLagrangian`,
  `Papers.arxiv_2410_03050.hasDerivAt_smoothAugLagReal_snd`,
  `Papers.arxiv_2410_03050.deriv_smoothAugLagReal_snd`,
  `Papers.arxiv_2410_03050.hasGradientAt_smoothAugLagReal`,
  `Papers.arxiv_2410_03050.gradient_smoothAugLagReal`,
  `Papers.arxiv_2410_03050.norm_sq_gradient_smoothAugLagReal`.

## Source correspondence

Corresponds to `paper_ROMERO.tex` (`arXiv:2410.03050v1`):
Section 1 (`\label{eq:nlp}`,
scalarization identity, and definition/regularity of $\tilde{L}_{\lambda, r}$) and Section 3
primal derivative formula.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_03050

open Filter Optimization Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

section EqualityNLP
variable {n m : ℕ}
local notation "Rn" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => EuclideanSpace ℝ (Fin m)

/-- Feasible set $\{x \in \mathbb{R}^n \mid h(x) = 0\}$ of an equality-constrained NLP. -/
def nlpFeasibleSet (h : Rn → Rm) : Set Rn := {x | h x = 0}

/-- Definitional unfolding of `nlpFeasibleSet`. -/
theorem nlpFeasibleSet_def (h : Rn → Rm) : nlpFeasibleSet h = {x | h x = 0} := by rfl

@[simp, grind =] theorem mem_nlpFeasibleSet_iff (h : Rn → Rm) {x : Rn} :
    x ∈ nlpFeasibleSet h ↔ h x = 0 := by rfl

/-- Equality-constrained NLP $\min \{f(x) \mid h(x) = 0\}$ packaged as a `NonlinearProgram`. -/
def equalityNLP (f : Rn → ℝ) (h : Rn → Rm) : NonlinearProgram Rn (Fin m) Empty :=
  ⟨f, fun i x ↦ h x i, isEmptyElim⟩

/-- Definitional unfolding of `equalityNLP`. -/
theorem equalityNLP_def (f : Rn → ℝ) (h : Rn → Rm) :
    equalityNLP f h = ⟨f, fun i x ↦ h x i, isEmptyElim⟩ := by rfl

@[simp] theorem equalityNLP_obj (f : Rn → ℝ) (h : Rn → Rm) : (equalityNLP f h).obj = f := by rfl

@[simp] theorem equalityNLP_eqCon (f : Rn → ℝ) (h : Rn → Rm) (i : Fin m) :
    (equalityNLP f h).eqCon i = fun x ↦ h x i := by rfl

@[simp] theorem equalityNLP_ineqCon (f : Rn → ℝ) (h : Rn → Rm) (j : Empty) :
    (equalityNLP f h).ineqCon j = isEmptyElim j := by rfl

/-- Feasibility for `equalityNLP f h` is equivalent to `h x = 0`. -/
theorem isFeasible_equalityNLP_iff (f : Rn → ℝ) (h : Rn → Rm) {x : Rn} :
    (equalityNLP f h).IsFeasible x ↔ h x = 0 := by
  simp only [NonlinearProgram.isFeasible_iff, equalityNLP_eqCon, IsEmpty.forall_iff, and_true]
  exact ⟨fun hx ↦ PiLp.ext fun i ↦ by simpa using hx i, fun hx i ↦ by simp [hx]⟩

/-- The feasible set of `equalityNLP f h` coincides with `nlpFeasibleSet h`. -/
theorem feasibleSet_equalityNLP (f : Rn → ℝ) (h : Rn → Rm) :
    (equalityNLP f h).feasibleSet = nlpFeasibleSet h := by
  ext x
  rw [NonlinearProgram.mem_feasibleSet_iff, isFeasible_equalityNLP_iff, mem_nlpFeasibleSet_iff]

/-- Lagrangian $L(x, \lambda) = f(x) + \langle \lambda, h(x) \rangle$ of the equality NLP. -/
noncomputable def nlpLagrangian (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) (lam : Rm) : ℝ :=
  f x + ⟪lam, h x⟫_ℝ

/-- Definitional unfolding of `nlpLagrangian`. -/
theorem nlpLagrangian_def (f : Rn → ℝ) (h : Rn → Rm) :
    nlpLagrangian f h = fun x lam ↦ f x + ⟪lam, h x⟫_ℝ := by rfl

@[simp, grind =] theorem nlpLagrangian_apply (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) (lam : Rm) :
    nlpLagrangian f h x lam = f x + ⟪lam, h x⟫_ℝ := by rfl

/-- The sign-reversed `NonlinearProgram.lagrangian` of `equalityNLP f h` equals `nlpLagrangian`. -/
theorem lagrangian_equalityNLP (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) (lam : Rm) :
    (equalityNLP f h).lagrangian x (fun i ↦ -lam i) isEmptyElim = nlpLagrangian f h x lam := by
  simp [NonlinearProgram.lagrangian_apply, PiLp.inner_apply, mul_comm, sub_eq_add_neg]

/-- Adjoint of $Dh(x)$ as a linear combination of coordinate gradients:
$(Dh(x))^* \lambda = \sum_i \lambda_i \nabla h_i(x)$. -/
theorem adjoint_fderiv_eq_sum_gradient {h : Rn → Rm} {x : Rn} (hh : DifferentiableAt ℝ h x)
    (lam : Rm) : (fderiv ℝ h x).adjoint lam = ∑ i : Fin m, lam i • ∇ (fun y ↦ h y i) x := by
  refine ext_inner_right ℝ fun d ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, sum_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hh.hasFDerivAt
  have hcoord : fderiv ℝ (fun y ↦ h y i) x =
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ h x) := hproj.fderiv
  rw [real_inner_smul_left, inner_gradient_left, hcoord]
  simp only [RCLike.inner_apply, conj_trivial, ContinuousLinearMap.comp_apply, mul_comm]; rfl

private theorem hasGradientAt_inner_const_left {h : Rn → Rm} {x : Rn}
    (hh : DifferentiableAt ℝ h x) (lam : Rm) :
    HasGradientAt (fun y ↦ ⟪lam, h y⟫_ℝ) ((fderiv ℝ h x).adjoint lam) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hclm : InnerProductSpace.toDual ℝ Rn ((fderiv ℝ h x).adjoint lam) =
      (InnerProductSpace.toDual ℝ Rm lam).comp (fderiv ℝ h x) := by
    ext d; simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hclm]; exact (InnerProductSpace.toDual ℝ Rm lam).hasFDerivAt.comp x hh.hasFDerivAt

/-- Gradient (`HasGradientAt`) of `fun y ↦ nlpLagrangian f h y lam` at `x`. -/
theorem hasGradientAt_nlpLagrangian {f : Rn → ℝ} {h : Rn → Rm} {x : Rn}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm) :
    HasGradientAt (fun y ↦ nlpLagrangian f h y lam) (∇ f x + (fderiv ℝ h x).adjoint lam) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact hf.hasGradientAt.hasFDerivAt.fun_add (hasGradientAt_inner_const_left hh lam).hasFDerivAt

/-- Gradient formula $\nabla_x L(x, \lambda) = \nabla f(x) + (Dh(x))^* \lambda$. -/
theorem gradient_nlpLagrangian {f : Rn → ℝ} {h : Rn → Rm} {x : Rn}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm) :
    ∇ (fun y ↦ nlpLagrangian f h y lam) x = ∇ f x + (fderiv ℝ h x).adjoint lam :=
  (hasGradientAt_nlpLagrangian hf hh lam).gradient

/-- First-order stationarity of `(x, lam)` for $\min \{f(x) \mid h(x) = 0\}$. -/
def IsNLPStationaryWith (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) (lam : Rm) : Prop :=
  ∇ (fun y ↦ nlpLagrangian f h y lam) x = 0 ∧ h x = 0

/-- Definitional unfolding of `IsNLPStationaryWith`. -/
theorem isNLPStationaryWith_def (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) (lam : Rm) :
    IsNLPStationaryWith f h x lam = (∇ (fun y ↦ nlpLagrangian f h y lam) x = 0 ∧ h x = 0) := by rfl

@[simp, grind =] theorem isNLPStationaryWith_iff (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) (lam : Rm) :
    IsNLPStationaryWith f h x lam ↔ ∇ (fun y ↦ nlpLagrangian f h y lam) x = 0 ∧ h x = 0 := by rfl

/-- First-order stationarity of `x` for $\min \{f(x) \mid h(x) = 0\}$. -/
def IsNLPStationary (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) : Prop :=
  ∃ lam : Rm, IsNLPStationaryWith f h x lam

/-- Definitional unfolding of `IsNLPStationary`. -/
theorem isNLPStationary_def (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) :
    IsNLPStationary f h x = ∃ lam : Rm, IsNLPStationaryWith f h x lam := by rfl

@[simp, grind =] theorem isNLPStationary_iff (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) :
    IsNLPStationary f h x ↔ ∃ lam : Rm, IsNLPStationaryWith f h x lam := by rfl

/-- Gradient-plus-adjoint characterization of `IsNLPStationaryWith` under differentiability. -/
theorem isNLPStationaryWith_iff_gradient {f : Rn → ℝ} {h : Rn → Rm} {x : Rn}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm) :
    IsNLPStationaryWith f h x lam ↔ ∇ f x + (fderiv ℝ h x).adjoint lam = 0 ∧ h x = 0 := by
  rw [isNLPStationaryWith_iff, gradient_nlpLagrangian hf hh lam]

/-- Equivalence between `IsNLPStationaryWith f h x lam` and KKT stationarity on
`equalityNLP f h`. -/
theorem isNLPStationaryWith_iff_isKKTPoint {f : Rn → ℝ} {h : Rn → Rm} {x : Rn}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm) :
    IsNLPStationaryWith f h x lam ↔
      (equalityNLP f h).IsKKTPoint x (fun i ↦ -lam i) isEmptyElim := by
  have hEq : ∀ i : Fin m, DifferentiableAt ℝ ((equalityNLP f h).eqCon i) x := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hh :
      DifferentiableAt ℝ (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (h y)) x)
  rw [(equalityNLP f h).isKKTPoint_iff_gradient_lagrangian (fun i ↦ -lam i) isEmptyElim hf hEq
    isEmptyElim]
  have hgrad : ∇ (fun y ↦ (equalityNLP f h).lagrangian y (fun i ↦ -lam i) isEmptyElim) x =
      ∇ (fun y ↦ nlpLagrangian f h y lam) x := by
    congr 1; ext y; exact lagrangian_equalityNLP f h y lam
  rw [hgrad, isNLPStationaryWith_iff]
  simp only [NonlinearProgram.isFeasible_iff, equalityNLP_eqCon, IsEmpty.forall_iff, and_true,
    true_and]
  exact ⟨fun ⟨hg, hx⟩ ↦ ⟨fun i ↦ by simp [hx], hg⟩,
    fun ⟨hx, hg⟩ ↦ ⟨hg, PiLp.ext fun i ↦ by simpa using hx i⟩⟩

/-- Stationarity for minimizing infeasibility $\min_x \|h(x)\|^2$. -/
def IsInfeasibilityStationary (h : Rn → Rm) (x : Rn) : Prop := ∇ (fun y ↦ ‖h y‖ ^ 2) x = 0

/-- Definitional unfolding of `IsInfeasibilityStationary`. -/
theorem isInfeasibilityStationary_def (h : Rn → Rm) (x : Rn) :
    IsInfeasibilityStationary h x = (∇ (fun y ↦ ‖h y‖ ^ 2) x = 0) := by rfl

@[simp, grind =] theorem isInfeasibilityStationary_iff (h : Rn → Rm) (x : Rn) :
    IsInfeasibilityStationary h x ↔ ∇ (fun y ↦ ‖h y‖ ^ 2) x = 0 := by rfl

private theorem hasGradientAt_norm_sq_comp {h : Rn → Rm} {x : Rn} (hh : DifferentiableAt ℝ h x) :
    HasGradientAt (fun y ↦ ‖h y‖ ^ 2) ((2 : ℝ) • (fderiv ℝ h x).adjoint (h x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hclm : InnerProductSpace.toDual ℝ Rn ((2 : ℝ) • (fderiv ℝ h x).adjoint (h x)) =
      2 • (innerSL ℝ (h x)).comp (fderiv ℝ h x) := by
    ext d; simp [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      two_smul]
  rw [hclm]; exact hh.hasFDerivAt.norm_sq

/-- Gradient $\nabla (\|h(\cdot)\|^2)(x) = 2 (Dh(x))^* h(x)$ at a differentiable point $x$. -/
theorem gradient_norm_sq_comp {h : Rn → Rm} {x : Rn} (hh : DifferentiableAt ℝ h x) :
    ∇ (fun y ↦ ‖h y‖ ^ 2) x = (2 : ℝ) • (fderiv ℝ h x).adjoint (h x) :=
  (hasGradientAt_norm_sq_comp hh).gradient

/-- Infeasibility stationarity at a differentiable point $x$ holds iff $(Dh(x))^* h(x) = 0$. -/
theorem isInfeasibilityStationary_iff_adjoint {h : Rn → Rm} {x : Rn} (hh : DifferentiableAt ℝ h x) :
    IsInfeasibilityStationary h x ↔ (fderiv ℝ h x).adjoint (h x) = 0 := by
  rw [isInfeasibilityStationary_iff, gradient_norm_sq_comp hh, smul_eq_zero]; norm_num

end EqualityNLP

section AugmentedLagrangians
variable {n m : ℕ}
local notation "Rn" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => EuclideanSpace ℝ (Fin m)

/-- PHR augmented Lagrangian
$\bar{L}_2(x; \lambda, r) = f(x) + \langle \lambda, h(x) \rangle + \frac{r}{2} \|h(x)\|^2$. -/
noncomputable def phrAugLag (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) (lam : Rm) (r : ℝ) : ℝ :=
  f x + ⟪lam, h x⟫_ℝ + (r / 2) * ‖h x‖ ^ 2

/-- Definitional unfolding of `phrAugLag`. -/
theorem phrAugLag_def (f : Rn → ℝ) (h : Rn → Rm) :
    phrAugLag f h = fun x lam r ↦ f x + ⟪lam, h x⟫_ℝ + (r / 2) * ‖h x‖ ^ 2 := by rfl

@[simp, grind =] theorem phrAugLag_apply (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) (lam : Rm) (r : ℝ) :
    phrAugLag f h x lam r = f x + ⟪lam, h x⟫_ℝ + (r / 2) * ‖h x‖ ^ 2 := by rfl

/-- At a feasible point $h(x) = 0$, `phrAugLag` reduces to $f(x)$. -/
theorem phrAugLag_of_eq_zero (f : Rn → ℝ) (h : Rn → Rm) {x : Rn} (hx : h x = 0)
    (lam : Rm) (r : ℝ) : phrAugLag f h x lam r = f x := by simp [hx]

/-- Sharp augmented Lagrangian
$\bar{L}_1(x; \lambda, r) = f(x) + \langle \lambda, h(x) \rangle + r \|h(x)\|$. -/
noncomputable def sharpAugLag (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) (lam : Rm) (r : ℝ) : ℝ :=
  f x + ⟪lam, h x⟫_ℝ + r * ‖h x‖

/-- Definitional unfolding of `sharpAugLag`. -/
theorem sharpAugLag_def (f : Rn → ℝ) (h : Rn → Rm) :
    sharpAugLag f h = fun x lam r ↦ f x + ⟪lam, h x⟫_ℝ + r * ‖h x‖ := by rfl

@[simp, grind =] theorem sharpAugLag_apply (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) (lam : Rm) (r : ℝ) :
    sharpAugLag f h x lam r = f x + ⟪lam, h x⟫_ℝ + r * ‖h x‖ := by rfl

/-- At a feasible point $h(x) = 0$, `sharpAugLag` reduces to $f(x)$. -/
theorem sharpAugLag_of_eq_zero (f : Rn → ℝ) (h : Rn → Rm) {x : Rn} (hx : h x = 0)
    (lam : Rm) (r : ℝ) : sharpAugLag f h x lam r = f x := by simp [hx]

private lemma phrAugLag_scalarization_sub_sharpAugLag (f : Rn → ℝ) (h : Rn → Rm) (x : Rn)
    (lam : Rm) (r : ℝ) {t : ℝ} (ht : t ≠ 0) :
    (phrAugLag f h x lam (r / t) + (r / 2) * t) - sharpAugLag f h x lam r =
      (r / (2 * t)) * (‖h x‖ - t) ^ 2 := by
  simp only [phrAugLag_apply, sharpAugLag_apply]; field_simp; ring

/-- Scalarization identity: for $r > 0$, $\bar{L}_1(x; \lambda, r)$ is the greatest lower bound
of $\{\bar{L}_2(x; \lambda, r / t) + \frac{r}{2} t \mid t > 0\}$. -/
theorem isGLB_phrAugLag_scalarization (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) (lam : Rm)
    {r : ℝ} (hr : 0 < r) :
    IsGLB ((fun t : ℝ ↦ phrAugLag f h x lam (r / t) + (r / 2) * t) '' Set.Ioi 0)
      (sharpAugLag f h x lam r) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 < t := ht
    have hdiff := phrAugLag_scalarization_sub_sharpAugLag f h x lam r ht0.ne'
    have hnonneg : 0 ≤ (r / (2 * t)) * (‖h x‖ - t) ^ 2 := by positivity
    linarith
  · intro b hb; by_cases hx : h x = 0
    · by_contra! hlt; rw [sharpAugLag_of_eq_zero f h hx lam r] at hlt
      let t : ℝ := (b - f x) / r
      have hmem := hb ⟨t, div_pos (sub_pos.2 hlt) hr, rfl⟩
      simp only [phrAugLag_of_eq_zero f h hx] at hmem
      have hval : f x + (r / 2) * t = f x + (b - f x) / 2 := by dsimp only [t]; field_simp
      linarith
    · have hnorm : 0 < ‖h x‖ := norm_pos_iff.2 hx
      have hmem := hb ⟨‖h x‖, hnorm, rfl⟩
      have hdiff := phrAugLag_scalarization_sub_sharpAugLag f h x lam r hnorm.ne'
      rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_eq_zero] at hdiff; linarith

/-- Lower boundedness of the scalarization family for $r > 0$. -/
theorem bddBelow_phrAugLag_scalarization (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) (lam : Rm)
    {r : ℝ} (hr : 0 < r) :
    BddBelow ((fun t : ℝ ↦ phrAugLag f h x lam (r / t) + (r / 2) * t) '' Set.Ioi 0) :=
  (isGLB_phrAugLag_scalarization f h x lam hr).bddBelow

/-- Infimum formulation of the scalarization identity for $r > 0$:
$\bar{L}_1(x; \lambda, r) = \inf_{t > 0} (\bar{L}_2(x; \lambda, r / t) + \frac{r}{2} t)$. -/
theorem sharpAugLag_eq_sInf_phrAugLag (f : Rn → ℝ) (h : Rn → Rm) (x : Rn) (lam : Rm)
    {r : ℝ} (hr : 0 < r) :
    sharpAugLag f h x lam r =
      sInf ((fun t : ℝ ↦ phrAugLag f h x lam (r / t) + (r / 2) * t) '' Set.Ioi 0) :=
  ((isGLB_phrAugLag_scalarization f h x lam hr).csInf_eq ⟨_, 1, zero_lt_one, rfl⟩).symm

end AugmentedLagrangians

section SmoothAugLag
variable {n m : ℕ}
local notation "Rn" => EuclideanSpace ℝ (Fin n)
local notation "Rm" => EuclideanSpace ℝ (Fin m)
local notation "PrimalSmooth" => WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)

/-- Extended-real smoothing function $\tilde{L}_{\lambda, r}(x, t)$: finite and smooth on
$t > 0$, equal to $f(x)$ when $t = 0$ and $h(x) = 0$, and $\top$ otherwise. -/
noncomputable def smoothAugLag (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) (r : ℝ)
    (x : Rn) (t : ℝ) : EReal :=
  if 0 < t then ((f x + ⟪lam, h x⟫_ℝ + (r / (2 * t)) * ‖h x‖ ^ 2 + (r / 2) * t : ℝ) : EReal)
  else if t = 0 ∧ h x = 0 then (f x : EReal) else ⊤

/-- Definitional unfolding of `smoothAugLag`. -/
theorem smoothAugLag_def (f : Rn → ℝ) (h : Rn → Rm) :
    smoothAugLag f h = fun lam r x t ↦ if 0 < t then
      ((f x + ⟪lam, h x⟫_ℝ + (r / (2 * t)) * ‖h x‖ ^ 2 + (r / 2) * t : ℝ) : EReal)
    else if t = 0 ∧ h x = 0 then (f x : EReal) else ⊤ := by rfl

@[simp] theorem smoothAugLag_of_pos (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) (r : ℝ)
    (x : Rn) {t : ℝ} (ht : 0 < t) : smoothAugLag f h lam r x t =
      ((f x + ⟪lam, h x⟫_ℝ + (r / (2 * t)) * ‖h x‖ ^ 2 + (r / 2) * t : ℝ) : EReal) := by
  simp only [smoothAugLag, ht, ↓reduceIte]

@[simp] theorem smoothAugLag_zero_of_eq_zero (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r : ℝ) {x : Rn} (hx : h x = 0) : smoothAugLag f h lam r x 0 = (f x : EReal) := by
  simp [smoothAugLag, hx]

@[simp] theorem smoothAugLag_zero_of_ne_zero (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r : ℝ) {x : Rn} (hx : h x ≠ 0) : smoothAugLag f h lam r x 0 = ⊤ := by simp [smoothAugLag, hx]

@[simp] theorem smoothAugLag_of_neg (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) (r : ℝ)
    (x : Rn) {t : ℝ} (ht : t < 0) : smoothAugLag f h lam r x t = ⊤ := by
  simp [smoothAugLag, ht.not_gt, ht.ne]

@[simp] theorem smoothAugLag_ne_bot (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) (r : ℝ)
    (x : Rn) (t : ℝ) : smoothAugLag f h lam r x t ≠ ⊥ := by
  by_cases ht : 0 < t
  · rw [smoothAugLag_of_pos f h lam r x ht]; exact EReal.coe_ne_bot _
  · simp only [smoothAugLag, ht, ↓reduceIte]; split_ifs <;> simp

/-- Real-valued branch of $\tilde{L}_{\lambda, r}$ on $t > 0$ over
`WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)`. -/
noncomputable def smoothAugLagReal (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) (r : ℝ)
    (z : PrimalSmooth) : ℝ :=
  f z.ofLp.1 + ⟪lam, h z.ofLp.1⟫_ℝ + (r / (2 * z.ofLp.2)) * ‖h z.ofLp.1‖ ^ 2 + (r / 2) * z.ofLp.2

/-- Definitional unfolding of `smoothAugLagReal`. -/
theorem smoothAugLagReal_def (f : Rn → ℝ) (h : Rn → Rm) :
    smoothAugLagReal f h = fun lam r z ↦ f z.ofLp.1 + ⟪lam, h z.ofLp.1⟫_ℝ +
      (r / (2 * z.ofLp.2)) * ‖h z.ofLp.1‖ ^ 2 + (r / 2) * z.ofLp.2 := by rfl

@[simp, grind =] theorem smoothAugLagReal_apply (f : Rn → ℝ) (h : Rn → Rm)
    (lam : Rm) (r : ℝ) (z : PrimalSmooth) : smoothAugLagReal f h lam r z =
      f z.ofLp.1 + ⟪lam, h z.ofLp.1⟫_ℝ +
        (r / (2 * z.ofLp.2)) * ‖h z.ofLp.1‖ ^ 2 + (r / 2) * z.ofLp.2 := by rfl

/-- On $t > 0$, `smoothAugLag` agrees with the coercion of `smoothAugLagReal`. -/
theorem smoothAugLag_eq_coe_smoothAugLagReal (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r : ℝ) (x : Rn) {t : ℝ} (ht : 0 < t) :
    smoothAugLag f h lam r x t = (smoothAugLagReal f h lam r (WithLp.toLp 2 (x, t)) : EReal) := by
  simp [ht]

/-- Relation $\tilde{L}_{\lambda, r}(x, t) = \bar{L}_2(x; \lambda, r / t) + \frac{r}{2} t$ for
$t > 0$. -/
theorem smoothAugLagReal_eq_phrAugLag (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r : ℝ) (x : Rn) {t : ℝ} (_ht : 0 < t) :
    smoothAugLagReal f h lam r (WithLp.toLp 2 (x, t)) =
      phrAugLag f h x lam (r / t) + (r / 2) * t := by
  simp only [smoothAugLagReal_apply, phrAugLag_apply]; ring

/-- Real-branch lower bound $\bar{L}_1(x; \lambda, r) \le \tilde{L}_{\lambda, r}(x, t)$ for
$r > 0$ and $t > 0$. -/
theorem sharpAugLag_le_smoothAugLagReal (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    {r : ℝ} (hr : 0 < r) (x : Rn) {t : ℝ} (ht : 0 < t) :
    sharpAugLag f h x lam r ≤ smoothAugLagReal f h lam r (WithLp.toLp 2 (x, t)) := by
  rw [smoothAugLagReal_eq_phrAugLag f h lam r x ht]
  have hdiff := phrAugLag_scalarization_sub_sharpAugLag f h x lam r ht.ne'
  have hnonneg : 0 ≤ (r / (2 * t)) * (‖h x‖ - t) ^ 2 := by positivity
  linarith

/-- Lower bound $\bar{L}_1(x; \lambda, r) \le \tilde{L}_{\lambda, r}(x, t)$ for $r > 0$. -/
theorem sharpAugLag_le_smoothAugLag (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    {r : ℝ} (hr : 0 < r) (x : Rn) (t : ℝ) :
    (sharpAugLag f h x lam r : EReal) ≤ smoothAugLag f h lam r x t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [smoothAugLag_of_neg f h lam r x ht]; exact le_top
  · by_cases hx : h x = 0
    · rw [smoothAugLag_zero_of_eq_zero f h lam r hx, sharpAugLag_of_eq_zero f h hx]
    · rw [smoothAugLag_zero_of_ne_zero f h lam r hx]; exact le_top
  · rw [smoothAugLag_eq_coe_smoothAugLagReal f h lam r x ht, EReal.coe_le_coe_iff]
    exact sharpAugLag_le_smoothAugLagReal f h lam hr x ht

/-- Attainment of the sharp augmented Lagrangian at $t = \|h(x)\|$ when $r > 0$. -/
theorem smoothAugLag_norm_eq_sharpAugLag (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    {r : ℝ} (_hr : 0 < r) (x : Rn) :
    smoothAugLag f h lam r x ‖h x‖ = (sharpAugLag f h x lam r : EReal) := by
  by_cases hx : h x = 0
  · simp [hx]
  · have ht : 0 < ‖h x‖ := norm_pos_iff.2 hx
    rw [smoothAugLag_eq_coe_smoothAugLagReal f h lam r x ht, EReal.coe_eq_coe_iff,
      smoothAugLagReal_eq_phrAugLag f h lam r x ht]
    have hdiff := phrAugLag_scalarization_sub_sharpAugLag f h x lam r ht.ne'
    rw [sub_self, zero_pow two_ne_zero, mul_zero] at hdiff; linarith

/-- Unique $t$-minimizer characterization: for $r > 0$,
$\tilde{L}_{\lambda, r}(x, t) = \bar{L}_1(x; \lambda, r) \iff t = \|h(x)\|$. -/
theorem smoothAugLag_eq_sharpAugLag_iff (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    {r : ℝ} (hr : 0 < r) (x : Rn) (t : ℝ) :
    smoothAugLag f h lam r x t = (sharpAugLag f h x lam r : EReal) ↔ t = ‖h x‖ := by
  refine ⟨fun heq ↦ ?_, fun hteq ↦ hteq ▸ smoothAugLag_norm_eq_sharpAugLag f h lam hr x⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [smoothAugLag_of_neg f h lam r x ht] at heq; exact absurd heq (EReal.top_ne_coe _)
  · by_cases hx : h x = 0
    · simp [hx]
    · rw [smoothAugLag_zero_of_ne_zero f h lam r hx] at heq; exact absurd heq (EReal.top_ne_coe _)
  · rw [smoothAugLag_eq_coe_smoothAugLagReal f h lam r x ht, EReal.coe_eq_coe_iff,
      smoothAugLagReal_eq_phrAugLag f h lam r x ht] at heq
    have hdiff := phrAugLag_scalarization_sub_sharpAugLag f h x lam r ht.ne'
    rw [heq, sub_self] at hdiff
    have hpos : 0 < r / (2 * t) := by positivity
    linarith [sq_eq_zero_iff.1 ((mul_eq_zero.1 hdiff.symm).resolve_left hpos.ne')]

/-- Least-element identity $\bar{L}_1(x; \lambda, r) = \min_{t \ge 0} \tilde{L}_{\lambda, r}(x, t)$
for $r > 0$. -/
theorem isLeast_smoothAugLag_Ici (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    {r : ℝ} (hr : 0 < r) (x : Rn) :
    IsLeast ((fun t : ℝ ↦ smoothAugLag f h lam r x t) '' Set.Ici 0)
      (sharpAugLag f h x lam r : EReal) :=
  ⟨⟨‖h x‖, norm_nonneg (h x), smoothAugLag_norm_eq_sharpAugLag f h lam hr x⟩,
    by rintro _ ⟨t, _, rfl⟩; exact sharpAugLag_le_smoothAugLag f h lam hr x t⟩

/-- Pointwise continuity of `smoothAugLagReal` at $(x, t)$ with $t > 0$ when $f, h$ are
continuous. -/
theorem continuousAt_smoothAugLagReal {f : Rn → ℝ} {h : Rn → Rm}
    (hf : Continuous f) (hh : Continuous h) (lam : Rm) (r : ℝ) {z : PrimalSmooth}
    (hz : 0 < z.ofLp.2) : ContinuousAt (smoothAugLagReal f h lam r) z := by
  have h1 : Continuous (fun w : PrimalSmooth ↦ w.ofLp.1) := (WithLp.fstL 2 ℝ Rn ℝ).continuous
  have h2 : Continuous (fun w : PrimalSmooth ↦ w.ofLp.2) := (WithLp.sndL 2 ℝ Rn ℝ).continuous
  refine (((hf.comp h1).continuousAt.add ((continuous_const.inner (hh.comp h1)).continuousAt)).add
    ((continuousAt_const.div (continuousAt_const.mul h2.continuousAt)
      (mul_ne_zero two_ne_zero hz.ne')).mul ((hh.comp h1).norm.pow 2).continuousAt)).add
    (continuousAt_const.mul h2.continuousAt)

private lemma exists_real_le_of_lt_top {b : EReal} (hb : b < ⊤) : ∃ B : ℝ, b ≤ (B : EReal) := by
  induction b with
  | bot => exact ⟨0, bot_le⟩ | coe r => exact ⟨r, le_rfl⟩
  | top => exact absurd hb (lt_irrefl _)

private lemma neg_inner_le_norm_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (lam v : E) : -⟪lam, v⟫_ℝ ≤ ‖lam‖ * ‖v‖ := by
  linarith [(abs_le.1 (abs_real_inner_le_norm lam v)).1]

/-- Lower semicontinuity of $\tilde{L}_{\lambda, r}$ on $\mathbb{R}^n \times \mathbb{R}$ when
$f, h$ are continuous and $r > 0$. -/
theorem lowerSemicontinuous_smoothAugLag {f : Rn → ℝ} {h : Rn → Rm}
    (hf : Continuous f) (hh : Continuous h) (lam : Rm) {r : ℝ} (hr : 0 < r) :
    LowerSemicontinuous (fun z : PrimalSmooth ↦ smoothAugLag f h lam r z.ofLp.1 z.ofLp.2) := by
  intro z₀ b hb
  have h1 : Continuous (fun w : PrimalSmooth ↦ w.ofLp.1) := (WithLp.fstL 2 ℝ Rn ℝ).continuous
  have h2 : Continuous (fun w : PrimalSmooth ↦ w.ofLp.2) := (WithLp.sndL 2 ℝ Rn ℝ).continuous
  rcases lt_trichotomy z₀.ofLp.2 0 with ht | ht | ht
  · have hb_top : b < ⊤ := by dsimp only at hb; rwa [smoothAugLag_of_neg f h lam r _ ht] at hb
    filter_upwards [h2.continuousAt (Iio_mem_nhds ht)] with z hz
    rwa [smoothAugLag_of_neg f h lam r _ hz]
  · by_cases hx₀ : h z₀.ofLp.1 = 0
    · have hb' : b < (f z₀.ofLp.1 : EReal) := by
        dsimp only at hb; rwa [ht, smoothAugLag_zero_of_eq_zero f h lam r hx₀] at hb
      obtain ⟨B, hB₁, hB₂⟩ : ∃ B : ℝ, b ≤ (B : EReal) ∧ B < f z₀.ofLp.1 := by
        induction b with
        | bot => exact ⟨f z₀.ofLp.1 - 1, bot_le, by linarith⟩
        | coe r₀ => exact ⟨r₀, le_rfl, EReal.coe_lt_coe_iff.1 hb'⟩
        | top => exact absurd hb' (not_lt_of_ge le_top)
      have hlow₀ : B < f z₀.ofLp.1 - ‖lam‖ * ‖h z₀.ofLp.1‖ := by
        rw [hx₀, norm_zero, mul_zero, sub_zero]; exact hB₂
      filter_upwards [((hf.sub (continuous_const.mul hh.norm)).comp h1).continuousAt
        (Ioi_mem_nhds hlow₀)] with z hz
      have hsharp : ((f z.ofLp.1 - ‖lam‖ * ‖h z.ofLp.1‖ : ℝ) : EReal) ≤
          (sharpAugLag f h z.ofLp.1 lam r : EReal) := by
        rw [EReal.coe_le_coe_iff, sharpAugLag_apply]
        linarith [neg_inner_le_norm_mul lam (h z.ofLp.1),
          mul_nonneg hr.le (norm_nonneg (h z.ofLp.1))]
      exact lt_of_lt_of_le (lt_of_le_of_lt hB₁ (EReal.coe_lt_coe_iff.2 hz))
        (hsharp.trans (sharpAugLag_le_smoothAugLag f h lam hr _ _))
    · obtain ⟨B, hB⟩ := exists_real_le_of_lt_top (by
        dsimp only at hb; rwa [ht, smoothAugLag_zero_of_ne_zero f h lam r hx₀] at hb)
      have hnorm₀ : 0 < ‖h z₀.ofLp.1‖ := norm_pos_iff.2 hx₀
      let M₀ : ℝ := max 1 (B - (f z₀.ofLp.1 + ⟪lam, h z₀.ofLp.1⟫_ℝ - 1) + 1)
      let δ : ℝ := (r * (‖h z₀.ofLp.1‖ / 2) ^ 2) / (2 * M₀)
      have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hδ : 0 < δ := by positivity
      filter_upwards [(hh.norm.comp h1).continuousAt (Ioi_mem_nhds
          (show ‖h z₀.ofLp.1‖ / 2 < ‖h z₀.ofLp.1‖ by linarith)),
        ((hf.add (continuous_const.inner hh)).comp h1).continuousAt (Ioi_mem_nhds
          (show f z₀.ofLp.1 + ⟪lam, h z₀.ofLp.1⟫_ℝ - 1 <
            f z₀.ofLp.1 + ⟪lam, h z₀.ofLp.1⟫_ℝ by linarith)),
        h2.continuousAt (Iio_mem_nhds (show z₀.ofLp.2 < δ by linarith [ht]))] with z hhz hbz htz
      have hhz' : ‖h z₀.ofLp.1‖ / 2 < ‖h z.ofLp.1‖ := hhz
      have hbz' : f z₀.ofLp.1 + ⟪lam, h z₀.ofLp.1⟫_ℝ - 1 < f z.ofLp.1 + ⟪lam, h z.ofLp.1⟫_ℝ := hbz
      have htz' : z.ofLp.2 < δ := htz
      rcases lt_trichotomy z.ofLp.2 0 with hzneg | hz0 | hzpos
      · exact lt_of_le_of_lt hB
          (by rw [smoothAugLag_of_neg f h lam r _ hzneg]; exact EReal.coe_lt_top _)
      · have hne : h z.ofLp.1 ≠ 0 := fun hzero ↦ by rw [hzero, norm_zero] at hhz'; linarith
        exact lt_of_le_of_lt hB
          (by rw [hz0, smoothAugLag_zero_of_ne_zero f h lam r hne]; exact EReal.coe_lt_top _)
      · have hmul : M₀ * (2 * z.ofLp.2) < r * (‖h z₀.ofLp.1‖ / 2) ^ 2 := by
          have hMδ : M₀ * (2 * δ) = r * (‖h z₀.ofLp.1‖ / 2) ^ 2 := by dsimp only [δ]; field_simp
          nlinarith
        have h2' := (lt_div_iff₀ (by positivity : 0 < 2 * z.ofLp.2)).2 hmul
        rw [show r * (‖h z₀.ofLp.1‖ / 2) ^ 2 / (2 * z.ofLp.2) =
          (r / (2 * z.ofLp.2)) * (‖h z₀.ofLp.1‖ / 2) ^ 2 by ring] at h2'
        have hdiv : M₀ < (r / (2 * z.ofLp.2)) * ‖h z.ofLp.1‖ ^ 2 :=
          lt_of_lt_of_le h2' (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
        have hB_lt_M : B - (f z₀.ofLp.1 + ⟪lam, h z₀.ofLp.1⟫_ℝ - 1) < M₀ :=
          lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
        have hterm : 0 ≤ (r / 2) * z.ofLp.2 := by positivity
        refine lt_of_le_of_lt hB (by
          rw [smoothAugLag_of_pos f h lam r _ hzpos]; exact EReal.coe_lt_coe_iff.2 (by linarith))
  · have hb' : b < (smoothAugLagReal f h lam r z₀ : EReal) := by
      dsimp only at hb; rwa [smoothAugLag_of_pos f h lam r _ ht] at hb
    have hcont : ContinuousAt (fun z : PrimalSmooth ↦ (smoothAugLagReal f h lam r z : EReal)) z₀ :=
      continuous_coe_real_ereal.continuousAt.comp (continuousAt_smoothAugLagReal hf hh lam r ht)
    filter_upwards [h2.continuousAt (Ioi_mem_nhds ht), hcont (Ioi_mem_nhds hb')] with z hz hbz
    rw [smoothAugLag_of_pos f h lam r _ hz]; exact hbz

/-- Smoothness ($C^k$) of `smoothAugLagReal` on $\{z \mid 0 < z.2\}$ whenever $f$ and $h$ are
$C^k$. -/
theorem contDiffOn_smoothAugLagReal {k : WithTop ℕ∞} {f : Rn → ℝ} {h : Rn → Rm}
    (hf : ContDiff ℝ k f) (hh : ContDiff ℝ k h) (lam : Rm) (r : ℝ) :
    ContDiffOn ℝ k (smoothAugLagReal f h lam r) {z : PrimalSmooth | 0 < z.ofLp.2} := by
  have h1 : ContDiff ℝ k (fun z : PrimalSmooth ↦ z.ofLp.1) := (WithLp.fstL 2 ℝ Rn ℝ).contDiff
  have h2 : ContDiff ℝ k (fun z : PrimalSmooth ↦ z.ofLp.2) := (WithLp.sndL 2 ℝ Rn ℝ).contDiff
  have hinv : ContDiffOn ℝ k (fun z : PrimalSmooth ↦ r / (2 * z.ofLp.2)) {z | 0 < z.ofLp.2} :=
    contDiffOn_const.div (contDiffOn_const.mul h2.contDiffOn) fun z hz ↦ by
      have hz' : 0 < z.ofLp.2 := hz; linarith
  exact (((hf.comp h1).contDiffOn.add (contDiff_const.inner ℝ (hh.comp h1)).contDiffOn).add
    (hinv.mul ((hh.comp h1).norm_sq ℝ).contDiffOn)).add (contDiff_const.mul h2).contDiffOn

/-- Primal gradient $\nabla_x \tilde{L}_{\lambda, r}(x, t)$ with respect to $x$. -/
noncomputable def smoothAugLagPrimalGrad (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r : ℝ) (x : Rn) (t : ℝ) : Rn :=
  ∇ (fun y ↦ smoothAugLagReal f h lam r (WithLp.toLp 2 (y, t))) x

/-- Definitional unfolding of `smoothAugLagPrimalGrad`. -/
theorem smoothAugLagPrimalGrad_def (f : Rn → ℝ) (h : Rn → Rm) :
    smoothAugLagPrimalGrad f h = fun lam r x t ↦
      ∇ (fun y ↦ smoothAugLagReal f h lam r (WithLp.toLp 2 (y, t))) x := by rfl

@[simp, grind =] theorem smoothAugLagPrimalGrad_apply (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r : ℝ) (x : Rn) (t : ℝ) :
    smoothAugLagPrimalGrad f h lam r x t =
      ∇ (fun y ↦ smoothAugLagReal f h lam r (WithLp.toLp 2 (y, t))) x := by rfl

/-- Primal `HasGradientAt` of `smoothAugLagReal` with respect to $x$ for $t > 0$. -/
theorem hasGradientAt_smoothAugLagReal_fst {f : Rn → ℝ} {h : Rn → Rm}
    {x : Rn} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm)
    (r : ℝ) {t : ℝ} (_ht : 0 < t) :
    HasGradientAt (fun y ↦ smoothAugLagReal f h lam r (WithLp.toLp 2 (y, t)))
      (∇ f x + (fderiv ℝ h x).adjoint (lam + (r / t) • h x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := hf.hasGradientAt.hasFDerivAt
  have h2 := (hasGradientAt_inner_const_left hh lam).hasFDerivAt
  have h3 := (hasGradientAt_norm_sq_comp hh).hasFDerivAt.const_mul (r / (2 * t))
  have hfun : (fun y ↦ smoothAugLagReal f h lam r (WithLp.toLp 2 (y, t))) =
      fun y ↦ (f y + ⟪lam, h y⟫_ℝ) + (r / (2 * t)) * ‖h y‖ ^ 2 + (r / 2) * t :=
    funext fun y ↦ by simp [smoothAugLagReal_apply]
  have hclm : InnerProductSpace.toDual ℝ Rn
      (∇ f x + (fderiv ℝ h x).adjoint (lam + (r / t) • h x)) =
      (InnerProductSpace.toDual ℝ Rn (∇ f x) +
        InnerProductSpace.toDual ℝ Rn ((fderiv ℝ h x).adjoint lam)) +
        (r / (2 * t)) • InnerProductSpace.toDual ℝ Rn ((2 : ℝ) • (fderiv ℝ h x).adjoint (h x)) := by
    ext d; simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, map_add,
      map_smul, smul_eq_mul]; ring
  rw [hfun, hclm]; exact ((h1.fun_add h2).fun_add h3).add_const ((r / 2) * t)

/-- Explicit primal gradient formula:
$\nabla_x \tilde{L}_{\lambda, r}(x, t) = \nabla f(x) + (Dh(x))^*(\lambda + \frac{r}{t} h(x))$. -/
theorem smoothAugLagPrimalGrad_eq {f : Rn → ℝ} {h : Rn → Rm} {x : Rn}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm) (r : ℝ)
    {t : ℝ} (ht : 0 < t) :
    smoothAugLagPrimalGrad f h lam r x t = ∇ f x + (fderiv ℝ h x).adjoint (lam + (r / t) • h x) :=
  (hasGradientAt_smoothAugLagReal_fst hf hh lam r ht).gradient

/-- The primal gradient of `smoothAugLagReal` equals the $x$-gradient of `nlpLagrangian`
evaluated at $\lambda + \frac{r}{t} h(x)$. -/
theorem smoothAugLagPrimalGrad_eq_gradient_nlpLagrangian {f : Rn → ℝ} {h : Rn → Rm}
    {x : Rn} (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm)
    (r : ℝ) {t : ℝ} (ht : 0 < t) :
    smoothAugLagPrimalGrad f h lam r x t =
      ∇ (fun y ↦ nlpLagrangian f h y (lam + (r / t) • h x)) x := by
  rw [smoothAugLagPrimalGrad_eq hf hh lam r ht, gradient_nlpLagrangian hf hh]

/-- `HasDerivAt` of `smoothAugLagReal` with respect to $t > 0$. -/
theorem hasDerivAt_smoothAugLagReal_snd (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm)
    (r : ℝ) (x : Rn) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ smoothAugLagReal f h lam r (WithLp.toLp 2 (x, τ)))
      ((r / 2) * (1 - ‖h x‖ ^ 2 / t ^ 2)) t := by
  have h1 := ((hasDerivAt_inv ht.ne').const_mul ((r / 2) * ‖h x‖ ^ 2)).add
    ((hasDerivAt_id t).const_mul (r / 2))
  have hfun : (fun τ ↦ smoothAugLagReal f h lam r (WithLp.toLp 2 (x, τ))) =
      fun τ ↦ (f x + ⟪lam, h x⟫_ℝ) + ((r / 2) * ‖h x‖ ^ 2 * τ⁻¹ + (r / 2) * τ) :=
    funext fun τ ↦ by simp only [smoothAugLagReal_apply]; ring
  rw [hfun, show (r / 2) * (1 - ‖h x‖ ^ 2 / t ^ 2) =
    (r / 2) * ‖h x‖ ^ 2 * (-(t ^ 2)⁻¹) + (r / 2) * 1 by field_simp; ring]
  exact h1.const_add (f x + ⟪lam, h x⟫_ℝ)

/-- Partial derivative $\frac{\partial \tilde{L}_{\lambda, r}}{\partial t}(x, t) =
\frac{r}{2}(1 - \frac{\|h(x)\|^2}{t^2})$ for $t > 0$. -/
theorem deriv_smoothAugLagReal_snd (f : Rn → ℝ) (h : Rn → Rm) (lam : Rm) (r : ℝ)
    (x : Rn) {t : ℝ} (ht : 0 < t) :
    deriv (fun τ ↦ smoothAugLagReal f h lam r (WithLp.toLp 2 (x, τ))) t =
      (r / 2) * (1 - ‖h x‖ ^ 2 / t ^ 2) := (hasDerivAt_smoothAugLagReal_snd f h lam r x ht).deriv

/-- Joint `HasGradientAt` of `smoothAugLagReal` at $(x, t)$ for $t > 0$. -/
theorem hasGradientAt_smoothAugLagReal {f : Rn → ℝ} {h : Rn → Rm} {x : Rn}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm) (r : ℝ)
    {t : ℝ} (ht : 0 < t) : HasGradientAt (smoothAugLagReal f h lam r)
      (WithLp.toLp 2 (smoothAugLagPrimalGrad f h lam r x t, (r / 2) * (1 - ‖h x‖ ^ 2 / t ^ 2)))
      (WithLp.toLp 2 (x, t)) := by
  let z₀ : PrimalSmooth := WithLp.toLp 2 (x, t)
  let fstL := WithLp.fstL 2 ℝ Rn ℝ; let sndL := WithLp.sndL 2 ℝ Rn ℝ
  have h1 := hf.hasFDerivAt.comp z₀ fstL.hasFDerivAt
  have h2 := (InnerProductSpace.toDual ℝ Rm lam).hasFDerivAt.comp z₀
    (hh.hasFDerivAt.comp z₀ fstL.hasFDerivAt)
  have hnormsq := (hh.hasFDerivAt.comp z₀ fstL.hasFDerivAt).norm_sq
  have hinv := ((hasDerivAt_inv ht.ne').const_mul (r / 2)).comp_hasFDerivAt z₀ sndL.hasFDerivAt
  have hlin := ((hasDerivAt_id t).const_mul (r / 2)).comp_hasFDerivAt z₀ sndL.hasFDerivAt
  have hfun : smoothAugLagReal f h lam r = fun z ↦ ((f z.ofLp.1 + ⟪lam, h z.ofLp.1⟫_ℝ) +
      ((fun y ↦ r / 2 * y⁻¹) ∘ sndL) z * ‖h z.ofLp.1‖ ^ 2) +
      ((fun y ↦ r / 2 * id y) ∘ sndL) z := funext fun z ↦ by
    simp only [smoothAugLagReal_apply, Function.comp_def, id_eq]
    have hsz : sndL z = z.ofLp.2 := rfl; rw [hsz]; ring
  have hclm : InnerProductSpace.toDual ℝ PrimalSmooth
      (WithLp.toLp 2 (smoothAugLagPrimalGrad f h lam r x t, (r / 2) * (1 - ‖h x‖ ^ 2 / t ^ 2))) =
      (((fderiv ℝ f x).comp fstL + (InnerProductSpace.toDual ℝ Rm lam).comp
          ((fderiv ℝ h x).comp fstL)) + (((r / 2 * t⁻¹) • (2 • (innerSL ℝ (h x)).comp
          ((fderiv ℝ h x).comp fstL))) + ‖h x‖ ^ 2 • ((r / 2 * -(t ^ 2)⁻¹) • sndL))) +
        ((r / 2 * 1) • sndL) := by
    ext w
    rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
      smoothAugLagPrimalGrad_eq hf hh lam r ht, inner_add_left, inner_gradient_left,
      ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul, inner_add_left,
      real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left]
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, conj_trivial]
    have hfw : fstL w = w.ofLp.1 := rfl; have hsw : sndL w = w.ofLp.2 := rfl
    rw [hfw, hsw]; field_simp; ring
  rw [hasGradientAt_iff_hasFDerivAt, hfun, hclm]
  exact ((h1.fun_add h2).fun_add (hinv.mul hnormsq)).fun_add hlin

/-- Joint gradient of `smoothAugLagReal` on `WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)` at
$(x, t)$ for $t > 0$. -/
theorem gradient_smoothAugLagReal {f : Rn → ℝ} {h : Rn → Rm} {x : Rn}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm) (r : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ∇ (smoothAugLagReal f h lam r) (WithLp.toLp 2 (x, t)) =
      WithLp.toLp 2 (smoothAugLagPrimalGrad f h lam r x t, (r / 2) * (1 - ‖h x‖ ^ 2 / t ^ 2)) :=
  (hasGradientAt_smoothAugLagReal hf hh lam r ht).gradient

/-- Squared Euclidean norm of the joint gradient of `smoothAugLagReal` at $(x, t)$ ($t > 0$). -/
theorem norm_sq_gradient_smoothAugLagReal {f : Rn → ℝ} {h : Rn → Rm} {x : Rn}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (lam : Rm) (r : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ‖∇ (smoothAugLagReal f h lam r) (WithLp.toLp 2 (x, t))‖ ^ 2 =
      ‖smoothAugLagPrimalGrad f h lam r x t‖ ^ 2 + ((r / 2) * (1 - ‖h x‖ ^ 2 / t ^ 2)) ^ 2 := by
  rw [gradient_smoothAugLagReal hf hh lam r ht, WithLp.prod_norm_sq_eq_of_L2]
  change ‖smoothAugLagPrimalGrad f h lam r x t‖ ^ 2 + ‖(r / 2) * (1 - ‖h x‖ ^ 2 / t ^ 2)‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs]

end SmoothAugLag

end Papers.arxiv_2410_03050
