module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Getachew K. Befekadu, "Further extensions
   on the successive approximation method for hierarchical optimal control problems and its
   application to learning", arXiv:2411.15889 (v1), https://arxiv.org/abs/2411.15889. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Problem Statement: Empirical Risk, Controlled Gradient Flows, and Stackelberg Hamiltonians

This module formalizes under standard Lean axioms the core learning-via-control problem
statement of Getachew K. Befekadu, *"Further extensions on the successive approximation method for
hierarchical optimal control problems and its application to learning"*, `arXiv:2411.15889v1`:
dataset resampling, empirical risk and its linear least-squares specialization, admissible
$L^\infty([0, T], U)$ controls, shifted velocity sets, Carathéodory controlled-gradient flows and
reachable sets, Stackelberg control partitions, hierarchical costs, Pontryagin Hamiltonians with
exact partial gradients, and a concrete two-dimensional (`p = 2`, `m₁ = 2`) standing-assumption
witness.

## Main declarations

* `Papers.«arxiv-2411.15889».bootstrapDataset`, `Papers.«arxiv-2411.15889».empiricalLoss`,
  `Papers.«arxiv-2411.15889».gradient_empiricalLoss`, `Papers.«arxiv-2411.15889».linearHypothesis`,
  `Papers.«arxiv-2411.15889».sqErrorLoss`, `Papers.«arxiv-2411.15889».empiricalHessianCLM`,
  `Papers.«arxiv-2411.15889».empiricalGradOffset`,
  `Papers.«arxiv-2411.15889».gradient_empiricalLoss_linearSq`,
  `Papers.«arxiv-2411.15889».lipschitzWith_gradient_empiricalLoss_linearSq`.
* `Papers.«arxiv-2411.15889».IsAdmissibleControl`, `Papers.«arxiv-2411.15889».velocitySet`,
  `Papers.«arxiv-2411.15889».IsUncontrolledTrajectoryOn`,
  `Papers.«arxiv-2411.15889».IsControlledTrajectoryOn`,
  `Papers.«arxiv-2411.15889».controlledTrajectory`,
  `Papers.«arxiv-2411.15889».norm_controlledTrajectory_sub_le`,
  `Papers.«arxiv-2411.15889».reachableSet`, `Papers.«arxiv-2411.15889».isBounded_reachableSet`.
* `Papers.«arxiv-2411.15889».splitControl`, `Papers.«arxiv-2411.15889».leaderCost`,
  `Papers.«arxiv-2411.15889».leaderReducedCost`, `Papers.«arxiv-2411.15889».followerCostFull`,
  `Papers.«arxiv-2411.15889».followerCost`, `Papers.«arxiv-2411.15889».followerReducedCost`,
  `Papers.«arxiv-2411.15889».followerHamiltonian`, `Papers.«arxiv-2411.15889».leaderHamiltonian`,
  `Papers.«arxiv-2411.15889».gradient_followerHamiltonian_costate`,
  `Papers.«arxiv-2411.15889».gradient_followerHamiltonian_state`,
  `Papers.«arxiv-2411.15889».gradient_followerHamiltonian_control`,
  `Papers.«arxiv-2411.15889».gradient_leaderHamiltonian_costate`,
  `Papers.«arxiv-2411.15889».gradient_leaderHamiltonian_state`,
  `Papers.«arxiv-2411.15889».gradient_leaderHamiltonian_control`,
  `Papers.«arxiv-2411.15889».standingAssumptions_witness_p_eq_two`.

## Source correspondence

* Section 2 (`\label{S2}`), `(i)`–`(iv)`, `\label{Eq2.1}`–`\label{Eq2.12}`,
  `\label{Eq2.14}`–`\label{Eq2.20}`, Footnotes 1–3.
-/

@[expose] public section

open Bornology Filter Function InnerProductSpace MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2411_15889

local notation "Euc[" p "]" => EuclideanSpace ℝ (Fin p)

section GradientHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma hasGradientAt_add_fn {f₁ f₂ : E → ℝ} {g₁ g₂ x : E}
    (hf₁ : HasGradientAt f₁ g₁ x) (hf₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt (fun y ↦ f₁ y + f₂ y) (g₁ + g₂) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf₁.hasFDerivAt.add hf₂.hasFDerivAt

private lemma hasGradientAt_const_smul_fn {f : E → ℝ} {g x : E} (c : ℝ)
    (hf : HasGradientAt f g x) : HasGradientAt (fun y ↦ c * f y) (c • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, show toDual ℝ E (c • g) = c • toDual ℝ E g by ext v; simp]
  exact hf.hasFDerivAt.const_mul c

private lemma hasGradientAt_sum_fn {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {g : ι → E} {x : E}
    (hf : ∀ i ∈ s, HasGradientAt (f i) (g i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasGradientAt_const x (0 : ℝ)
  | @insert a s ha ih =>
    rw [show (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y from
      funext fun _ ↦ Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasGradientAt_add_fn (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasGradientAt_inner_const_left (c x : E) :
    HasGradientAt (fun y ↦ inner ℝ c y) c x := (toDual ℝ E c).hasFDerivAt

private lemma hasGradientAt_inner_const_right (c x : E) :
    HasGradientAt (fun y ↦ inner ℝ y c) c x := by
  rw [show (fun y ↦ inner ℝ y c) = fun y ↦ inner ℝ c y from funext fun y ↦ real_inner_comm c y]
  exact hasGradientAt_inner_const_left c x

private lemma hasGradientAt_half_mul_norm_sq (c : ℝ) (x : E) :
    HasGradientAt (fun y : E ↦ (c / 2) * ‖y‖ ^ 2) (c • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (c / 2)).congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, toDual_apply_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]; ring

private lemma hasGradientAt_neg_comp_add_inner {g : E → E} {g' : E →L[ℝ] E} {b p x : E}
    (hg : HasFDerivAt g g' x) :
    HasGradientAt (fun y ↦ inner ℝ (-g y + b) p) (-g'.adjoint p) x := by
  rw [hasGradientAt_iff_hasFDerivAt, show (fun y ↦ inner ℝ (-g y + b) p) =
    (fun z ↦ inner ℝ p z) ∘ (fun y ↦ -g y + b) from funext fun y ↦ real_inner_comm p (-g y + b)]
  refine ((toDual ℝ E p).hasFDerivAt.comp x (hg.neg.add_const b)).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, neg_apply, toDual_apply_apply, inner_neg_right,
    inner_neg_left, ContinuousLinearMap.adjoint_inner_left]

end GradientHelpers

/-! ### Datasets and empirical risk -/

section EmpiricalRisk

/-- Resamples a finite dataset `Z₀` via an index map `idx : Fin m → Fin m₀`. -/
def bootstrapDataset {m₀ m : ℕ} {α : Type*} (Z₀ : Fin m₀ → α) (idx : Fin m → Fin m₀) :
    Fin m → α := fun i ↦ Z₀ (idx i)
theorem bootstrapDataset_def {m₀ m : ℕ} {α : Type*} (Z₀ : Fin m₀ → α) (idx : Fin m → Fin m₀) :
    bootstrapDataset Z₀ idx = fun i ↦ Z₀ (idx i) := rfl
@[simp, grind =] theorem bootstrapDataset_apply {m₀ m : ℕ} {α : Type*} (Z₀ : Fin m₀ → α)
    (idx : Fin m → Fin m₀) (i : Fin m) : bootstrapDataset Z₀ idx i = Z₀ (idx i) := rfl
/-- Every sample in a resampled dataset belongs to the range of the original dataset. -/
theorem range_bootstrapDataset_subset {m₀ m : ℕ} {α : Type*} (Z₀ : Fin m₀ → α)
    (idx : Fin m → Fin m₀) : range (bootstrapDataset Z₀ idx) ⊆ range Z₀ := by
  rintro _ ⟨i, rfl⟩; exact ⟨idx i, rfl⟩

variable {p m₁ : ℕ}

/-- Empirical risk functional `(1 / m₁) * ∑ i, ℓ (h θ xᵢ) yᵢ` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def empiricalLoss {X Y : Type*} (h : Euc[p] → X → Y) (ℓ : Y → Y → ℝ)
    (Z₁ : Fin m₁ → X × Y) (θ : Euc[p]) : ℝ :=
  (1 / (m₁ : ℝ)) * ∑ i : Fin m₁, ℓ (h θ (Z₁ i).1) (Z₁ i).2
theorem empiricalLoss_def {X Y : Type*} (h : Euc[p] → X → Y) (ℓ : Y → Y → ℝ)
    (Z₁ : Fin m₁ → X × Y) :
    empiricalLoss h ℓ Z₁ = fun θ ↦ (1 / (m₁ : ℝ)) * ∑ i : Fin m₁, ℓ (h θ (Z₁ i).1) (Z₁ i).2 := rfl
@[simp, grind =] theorem empiricalLoss_apply {X Y : Type*} (h : Euc[p] → X → Y) (ℓ : Y → Y → ℝ)
    (Z₁ : Fin m₁ → X × Y) (θ : Euc[p]) :
    empiricalLoss h ℓ Z₁ θ = (m₁ : ℝ)⁻¹ * ∑ i : Fin m₁, ℓ (h θ (Z₁ i).1) (Z₁ i).2 := by
  simp [empiricalLoss_def]

/-- Nonnegativity of `empiricalLoss` when each sample loss is nonnegative at `θ`. -/
theorem empiricalLoss_nonneg {X Y : Type*} (h : Euc[p] → X → Y) (ℓ : Y → Y → ℝ)
    (Z₁ : Fin m₁ → X × Y) (θ : Euc[p]) (hℓ : ∀ i : Fin m₁, 0 ≤ ℓ (h θ (Z₁ i).1) (Z₁ i).2) :
    0 ≤ empiricalLoss h ℓ Z₁ θ := by
  rw [empiricalLoss_apply]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m₁)) (Finset.sum_nonneg fun i _ ↦ hℓ i)

/-- `ContDiff` preservation for `empiricalLoss` when each sample loss is `C^n` in `θ`. -/
theorem contDiff_empiricalLoss {X Y : Type*} {n : WithTop ℕ∞} (h : Euc[p] → X → Y)
    (ℓ : Y → Y → ℝ) (Z₁ : Fin m₁ → X × Y)
    (hdiff : ∀ i : Fin m₁, ContDiff ℝ n (fun θ ↦ ℓ (h θ (Z₁ i).1) (Z₁ i).2)) :
    ContDiff ℝ n (empiricalLoss h ℓ Z₁) := by
  rw [empiricalLoss_def]; exact contDiff_const.mul (ContDiff.sum fun i _ ↦ hdiff i)

/-- Pointwise differentiability of `empiricalLoss` when sample losses are differentiable at `θ`. -/
theorem differentiableAt_empiricalLoss {X Y : Type*} (h : Euc[p] → X → Y) (ℓ : Y → Y → ℝ)
    (Z₁ : Fin m₁ → X × Y) (θ : Euc[p])
    (hdiff : ∀ i : Fin m₁, DifferentiableAt ℝ (fun θ' ↦ ℓ (h θ' (Z₁ i).1) (Z₁ i).2) θ) :
    DifferentiableAt ℝ (empiricalLoss h ℓ Z₁) θ := by
  rw [empiricalLoss_def]
  exact (DifferentiableAt.fun_sum fun i _ ↦ hdiff i).const_mul (1 / (m₁ : ℝ))

/-- Global differentiability of `empiricalLoss` when each sample loss is differentiable. -/
theorem differentiable_empiricalLoss {X Y : Type*} (h : Euc[p] → X → Y) (ℓ : Y → Y → ℝ)
    (Z₁ : Fin m₁ → X × Y)
    (hdiff : ∀ i : Fin m₁, Differentiable ℝ (fun θ' ↦ ℓ (h θ' (Z₁ i).1) (Z₁ i).2)) :
    Differentiable ℝ (empiricalLoss h ℓ Z₁) :=
  fun θ ↦ differentiableAt_empiricalLoss h ℓ Z₁ θ fun i ↦ hdiff i θ

/-- Pointwise `HasGradientAt` formula for `empiricalLoss` on a nonempty dataset (`0 < m₁`). -/
theorem hasGradientAt_empiricalLoss {X Y : Type*} (h : Euc[p] → X → Y) (ℓ : Y → Y → ℝ)
    (Z₁ : Fin m₁ → X × Y) (θ : Euc[p]) (hm₁ : 0 < m₁)
    (hdiff : ∀ i : Fin m₁, DifferentiableAt ℝ (fun θ' ↦ ℓ (h θ' (Z₁ i).1) (Z₁ i).2) θ) :
    HasGradientAt (empiricalLoss h ℓ Z₁)
      ((1 / (m₁ : ℝ)) • ∑ i : Fin m₁, gradient (fun θ' ↦ ℓ (h θ' (Z₁ i).1) (Z₁ i).2) θ) θ := by
  have hm_ne : (m₁ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm₁).ne'
  have hsum := hasGradientAt_sum_fn (Finset.univ : Finset (Fin m₁))
    (f := fun i θ' ↦ ℓ (h θ' (Z₁ i).1) (Z₁ i).2) (fun i _ ↦ (hdiff i).hasGradientAt)
  have hmul : HasGradientAt (fun θ' ↦ (m₁ : ℝ) * empiricalLoss h ℓ Z₁ θ')
      (∑ i : Fin m₁, gradient (fun θ' ↦ ℓ (h θ' (Z₁ i).1) (Z₁ i).2) θ) θ :=
    hsum.congr_of_eventuallyEq (Eventually.of_forall fun θ' ↦ by
      dsimp only; rw [empiricalLoss_apply, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul])
  exact (hasGradientAt_const_smul_fn (1 / (m₁ : ℝ)) hmul).congr_of_eventuallyEq
    (Eventually.of_forall fun θ' ↦ by
      dsimp only; rw [← mul_assoc, one_div_mul_cancel hm_ne, one_mul])
/-- Exact gradient formula for `empiricalLoss` on a nonempty dataset (`0 < m₁`). -/
theorem gradient_empiricalLoss {X Y : Type*} (h : Euc[p] → X → Y) (ℓ : Y → Y → ℝ)
    (Z₁ : Fin m₁ → X × Y) (θ : Euc[p]) (hm₁ : 0 < m₁)
    (hdiff : ∀ i : Fin m₁, DifferentiableAt ℝ (fun θ' ↦ ℓ (h θ' (Z₁ i).1) (Z₁ i).2) θ) :
    gradient (empiricalLoss h ℓ Z₁) θ =
      (1 / (m₁ : ℝ)) • ∑ i : Fin m₁, gradient (fun θ' ↦ ℓ (h θ' (Z₁ i).1) (Z₁ i).2) θ :=
  (hasGradientAt_empiricalLoss h ℓ Z₁ θ hm₁ hdiff).gradient

/-! ### Linear-regression squared-error specialization -/

/-- Linear hypothesis map `(θ, x) ↦ ⟪θ, x⟫` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def linearHypothesis (θ x : Euc[p]) : ℝ := inner ℝ θ x
theorem linearHypothesis_def : linearHypothesis (p := p) = fun θ x ↦ inner ℝ θ x := rfl
@[simp, grind =] theorem linearHypothesis_apply (θ x : Euc[p]) :
    linearHypothesis θ x = inner ℝ θ x := rfl

/-- Half-squared prediction error `(1 / 2) * (yHat - y) ^ 2`. -/
noncomputable def sqErrorLoss (yHat y : ℝ) : ℝ := (1 / 2 : ℝ) * (yHat - y) ^ 2
theorem sqErrorLoss_def : sqErrorLoss = fun yHat y ↦ (1 / 2 : ℝ) * (yHat - y) ^ 2 := rfl
@[simp, grind =] theorem sqErrorLoss_apply (yHat y : ℝ) :
    sqErrorLoss yHat y = 2⁻¹ * (yHat - y) ^ 2 := by simp [sqErrorLoss_def]
/-- Nonnegativity of the half-squared error loss. -/
theorem sqErrorLoss_nonneg (yHat y : ℝ) : 0 ≤ sqErrorLoss yHat y := by
  rw [sqErrorLoss_apply]; positivity

/-- Smoothness (`C^n` for every `n`) of the linear-regression squared-error empirical loss. -/
theorem contDiff_empiricalLoss_linearSq {n : WithTop ℕ∞} (Z₁ : Fin m₁ → Euc[p] × ℝ) :
    ContDiff ℝ n (empiricalLoss linearHypothesis sqErrorLoss Z₁) := by
  refine contDiff_empiricalLoss linearHypothesis sqErrorLoss Z₁ fun i ↦ ?_
  have hlin : ContDiff ℝ n (fun θ : Euc[p] ↦ inner ℝ θ (Z₁ i).1 - (Z₁ i).2) :=
    (contDiff_id.inner ℝ contDiff_const).sub contDiff_const
  simpa [sqErrorLoss_def] using contDiff_const.mul (hlin.pow 2)

/-- Empirical covariance / Hessian operator `(1 / m₁) • ∑ i, ⟪xᵢ, ·⟫ xᵢ`. -/
noncomputable def empiricalHessianCLM (Z₁ : Fin m₁ → Euc[p] × ℝ) : Euc[p] →L[ℝ] Euc[p] :=
  (1 / (m₁ : ℝ)) • ∑ i : Fin m₁, ContinuousLinearMap.smulRight (innerSL ℝ (Z₁ i).1) (Z₁ i).1
theorem empiricalHessianCLM_def (Z₁ : Fin m₁ → Euc[p] × ℝ) : empiricalHessianCLM Z₁ =
    (1 / (m₁ : ℝ)) • ∑ i : Fin m₁, ContinuousLinearMap.smulRight (innerSL ℝ (Z₁ i).1) (Z₁ i).1 :=
  rfl
@[simp, grind =] theorem empiricalHessianCLM_apply (Z₁ : Fin m₁ → Euc[p] × ℝ) (θ : Euc[p]) :
    empiricalHessianCLM Z₁ θ = (m₁ : ℝ)⁻¹ • ∑ i : Fin m₁, inner ℝ (Z₁ i).1 θ • (Z₁ i).1 := by
  simp [empiricalHessianCLM_def]

/-- Constant offset vector `-((1 / m₁) • ∑ i, yᵢ • xᵢ)` in the linear least-squares gradient. -/
noncomputable def empiricalGradOffset (Z₁ : Fin m₁ → Euc[p] × ℝ) : Euc[p] :=
  -((1 / (m₁ : ℝ)) • ∑ i : Fin m₁, (Z₁ i).2 • (Z₁ i).1)
theorem empiricalGradOffset_def (Z₁ : Fin m₁ → Euc[p] × ℝ) :
    empiricalGradOffset Z₁ = -((1 / (m₁ : ℝ)) • ∑ i : Fin m₁, (Z₁ i).2 • (Z₁ i).1) := rfl

/-- Symmetry of `empiricalHessianCLM Z₁` with respect to the Euclidean inner product. -/
theorem isSymmetric_empiricalHessianCLM (Z₁ : Fin m₁ → Euc[p] × ℝ) :
    (empiricalHessianCLM Z₁ : Euc[p] →ₗ[ℝ] Euc[p]).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, empiricalHessianCLM_apply, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, inner_sum, sum_inner]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm u (Z₁ i).1, mul_comm]
/-- The Hilbert-space adjoint of `empiricalHessianCLM Z₁` equals itself. -/
@[simp, grind =] theorem adjoint_empiricalHessianCLM (Z₁ : Fin m₁ → Euc[p] × ℝ) :
    (empiricalHessianCLM Z₁).adjoint = empiricalHessianCLM Z₁ :=
  (isSymmetric_empiricalHessianCLM Z₁).clm_adjoint_eq
/-- Positive semidefiniteness of `empiricalHessianCLM Z₁`. -/
theorem inner_empiricalHessianCLM_self_nonneg (Z₁ : Fin m₁ → Euc[p] × ℝ) (θ : Euc[p]) :
    0 ≤ inner ℝ (empiricalHessianCLM Z₁ θ) θ := by
  simp only [empiricalHessianCLM_apply, inner_smul_left, RCLike.conj_to_real, sum_inner]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m₁))
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (inner ℝ (Z₁ i).1 θ))

private lemma hasGradientAt_sample_linearSq (x : Euc[p]) (y : ℝ) (θ : Euc[p]) :
    HasGradientAt (fun θ' ↦ sqErrorLoss (linearHypothesis θ' x) y) ((inner ℝ θ x - y) • x) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun θ' : Euc[p] ↦ inner ℝ x θ' - y) (innerSL ℝ x) θ :=
    (innerSL ℝ x).hasFDerivAt.sub_const y
  have h2 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) (inner ℝ x θ - y) (inner ℝ x θ - y) := by
    simpa [one_div] using ((hasDerivAt_pow 2 (inner ℝ x θ - y)).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  rw [show (fun θ' ↦ sqErrorLoss (linearHypothesis θ' x) y) =
      (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) ∘ (fun θ' ↦ inner ℝ x θ' - y) by
    ext θ'; simp [sqErrorLoss_def, real_inner_comm]]
  refine (h2.comp_hasFDerivAt θ h1).congr_fderiv ?_
  ext v; simp [toDual_apply_apply, real_inner_comm θ x, mul_comm]

/-- Pointwise `HasGradientAt` formula for linear-regression squared-error empirical risk. -/
theorem hasGradientAt_empiricalLoss_linearSq (Z₁ : Fin m₁ → Euc[p] × ℝ) (θ : Euc[p]) :
    HasGradientAt (empiricalLoss linearHypothesis sqErrorLoss Z₁)
      (empiricalHessianCLM Z₁ θ + empiricalGradOffset Z₁) θ := by
  have hsum := hasGradientAt_sum_fn (Finset.univ : Finset (Fin m₁))
    (fun i _ ↦ hasGradientAt_sample_linearSq (Z₁ i).1 (Z₁ i).2 θ)
  have hscaled := hasGradientAt_const_smul_fn (1 / (m₁ : ℝ)) hsum
  have hvec : (1 / (m₁ : ℝ)) • ∑ i : Fin m₁, (inner ℝ θ (Z₁ i).1 - (Z₁ i).2) • (Z₁ i).1 =
      empiricalHessianCLM Z₁ θ + empiricalGradOffset Z₁ := by
    have hsplit : (∑ i : Fin m₁, (inner ℝ θ (Z₁ i).1 - (Z₁ i).2) • (Z₁ i).1) =
        (∑ i : Fin m₁, inner ℝ (Z₁ i).1 θ • (Z₁ i).1) - ∑ i : Fin m₁, (Z₁ i).2 • (Z₁ i).1 := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_smul, real_inner_comm]
    rw [hsplit, smul_sub, sub_eq_add_neg, empiricalHessianCLM_apply, empiricalGradOffset_def,
      one_div]
  rwa [← hvec]
/-- Explicit affine formula for the gradient of linear-regression squared-error empirical risk. -/
theorem gradient_empiricalLoss_linearSq (Z₁ : Fin m₁ → Euc[p] × ℝ) (θ : Euc[p]) :
    gradient (empiricalLoss linearHypothesis sqErrorLoss Z₁) θ =
      empiricalHessianCLM Z₁ θ + empiricalGradOffset Z₁ :=
  (hasGradientAt_empiricalLoss_linearSq Z₁ θ).gradient
/-- Differentiability of the gradient map of linear-regression squared-error empirical risk. -/
theorem differentiable_gradient_empiricalLoss_linearSq (Z₁ : Fin m₁ → Euc[p] × ℝ) :
    Differentiable ℝ (gradient (empiricalLoss linearHypothesis sqErrorLoss Z₁)) := by
  rw [funext (gradient_empiricalLoss_linearSq Z₁)]
  exact (empiricalHessianCLM Z₁).differentiable.add (differentiable_const _)
/-- The Fréchet derivative of the gradient of linear least-squares empirical risk is
`empiricalHessianCLM Z₁`. -/
@[simp, grind =] theorem fderiv_gradient_empiricalLoss_linearSq (Z₁ : Fin m₁ → Euc[p] × ℝ)
    (θ : Euc[p]) : fderiv ℝ (gradient (empiricalLoss linearHypothesis sqErrorLoss Z₁)) θ =
      empiricalHessianCLM Z₁ := by
  rw [funext (gradient_empiricalLoss_linearSq Z₁)]
  exact ((empiricalHessianCLM Z₁).hasFDerivAt.add_const (empiricalGradOffset Z₁)).fderiv
/-- Global Lipschitz continuity of the gradient of linear least-squares empirical risk. -/
theorem lipschitzWith_gradient_empiricalLoss_linearSq (Z₁ : Fin m₁ → Euc[p] × ℝ) :
    LipschitzWith ‖empiricalHessianCLM Z₁‖₊
      (gradient (empiricalLoss linearHypothesis sqErrorLoss Z₁)) := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rw [gradient_empiricalLoss_linearSq, gradient_empiricalLoss_linearSq, dist_eq_norm, dist_eq_norm,
    add_sub_add_right_eq_sub, ← map_sub]
  exact (empiricalHessianCLM Z₁).le_opNorm (θ₁ - θ₂)

end EmpiricalRisk

/-! ### Admissible controls, velocity sets, and controlled-gradient trajectories -/

section ControlledFlow

variable {p : ℕ}

/-- Admissible control predicate $u \in L^\infty([0, T], U)$ on `[0, T]`. -/
def IsAdmissibleControl (T : ℝ) (U : Set Euc[p]) (u : ℝ → Euc[p]) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
    MemLp u ⊤ (volume.restrict (Icc 0 T)) ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ U
theorem isAdmissibleControl_def (T : ℝ) (U : Set Euc[p]) (u : ℝ → Euc[p]) :
    IsAdmissibleControl T U u = (AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
      MemLp u ⊤ (volume.restrict (Icc 0 T)) ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ U) := rfl
@[simp, grind =] theorem isAdmissibleControl_iff (T : ℝ) (U : Set Euc[p]) (u : ℝ → Euc[p]) :
    IsAdmissibleControl T U u ↔ AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
      MemLp u ⊤ (volume.restrict (Icc 0 T)) ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ U := Iff.rfl
theorem IsAdmissibleControl.aestronglyMeasurable {T : ℝ} {U : Set Euc[p]} {u : ℝ → Euc[p]}
    (hu : IsAdmissibleControl T U u) : AEStronglyMeasurable u (volume.restrict (Icc 0 T)) := hu.1
theorem IsAdmissibleControl.memLp_top {T : ℝ} {U : Set Euc[p]} {u : ℝ → Euc[p]}
    (hu : IsAdmissibleControl T U u) : MemLp u ⊤ (volume.restrict (Icc 0 T)) := hu.2.1
theorem IsAdmissibleControl.ae_mem {T : ℝ} {U : Set Euc[p]} {u : ℝ → Euc[p]}
    (hu : IsAdmissibleControl T U u) : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ U := hu.2.2

/-- Every admissible control on `[0, T]` is Bochner-integrable on `[0, T]`. -/
theorem IsAdmissibleControl.integrableOn {T : ℝ} {U : Set Euc[p]} {u : ℝ → Euc[p]}
    (hu : IsAdmissibleControl T U u) : IntegrableOn u (Icc 0 T) volume :=
  hu.memLp_top.integrable le_top
/-- Every admissible control on `[0, T]` has integrable squared norm `t ↦ ‖u t‖ ^ 2` on `[0, T]`. -/
theorem IsAdmissibleControl.integrableOn_norm_sq {T : ℝ} {U : Set Euc[p]} {u : ℝ → Euc[p]}
    (hu : IsAdmissibleControl T U u) : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Icc 0 T) volume :=
  (hu.memLp_top.mono_exponent (le_top : (2 : ℝ≥0∞) ≤ ⊤)).integrable_norm_pow two_ne_zero
/-- Any a.e. strongly measurable control on `[0, T]` valued a.e. in compact `U` is admissible. -/
theorem isAdmissibleControl_of_isCompact {T : ℝ} {U : Set Euc[p]} {u : ℝ → Euc[p]}
    (hU : IsCompact U) (hmeas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hae : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ U) : IsAdmissibleControl T U u := by
  obtain ⟨C, hC⟩ := hU.isBounded.exists_norm_le
  refine ⟨hmeas, memLp_top_of_bound hmeas C ?_, hae⟩
  filter_upwards [hae] with t ht; exact hC (u t) ht
/-- Any a.e. strongly measurable control on `[0, T]` valued a.e. in compact `U` is admissible,
Bochner-integrable, and square-integrable on `[0, T]`. -/
theorem integrableOn_and_norm_sq_of_isCompact {T : ℝ} {U : Set Euc[p]} {u : ℝ → Euc[p]}
    (hU : IsCompact U) (hmeas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hae : ∀ᵐ t ∂volume.restrict (Icc 0 T), u t ∈ U) :
    IsAdmissibleControl T U u ∧ IntegrableOn u (Icc 0 T) volume ∧
      IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Icc 0 T) volume := by
  have hu := isAdmissibleControl_of_isCompact hU hmeas hae
  exact ⟨hu, hu.integrableOn, hu.integrableOn_norm_sq⟩
/-- Constant control `fun _ ↦ u₀` with `u₀ ∈ U` is admissible on `[0, T]`. -/
theorem isAdmissibleControl_const (T : ℝ) {U : Set Euc[p]} {u₀ : Euc[p]} (hu₀ : u₀ ∈ U) :
    IsAdmissibleControl T U (fun _ ↦ u₀) :=
  ⟨aestronglyMeasurable_const, memLp_top_const u₀, Eventually.of_forall fun _ ↦ hu₀⟩

/-- Shifted velocity set `{-∇J₀(θ) + u | u ∈ U}` of the controlled-gradient system at `θ`. -/
noncomputable def velocitySet (J₀ : Euc[p] → ℝ) (U : Set Euc[p]) (θ : Euc[p]) : Set Euc[p] :=
  {v | ∃ u ∈ U, -gradient J₀ θ + u = v}
theorem velocitySet_def (J₀ : Euc[p] → ℝ) (U : Set Euc[p]) (θ : Euc[p]) :
    velocitySet J₀ U θ = {v | ∃ u ∈ U, -gradient J₀ θ + u = v} := rfl
@[simp, grind =] theorem mem_velocitySet_iff (J₀ : Euc[p] → ℝ) (U : Set Euc[p]) (θ v : Euc[p]) :
    v ∈ velocitySet J₀ U θ ↔ ∃ u ∈ U, -gradient J₀ θ + u = v := Iff.rfl
theorem velocitySet_eq_image (J₀ : Euc[p] → ℝ) (U : Set Euc[p]) (θ : Euc[p]) :
    velocitySet J₀ U θ = (fun u ↦ -gradient J₀ θ + u) '' U := rfl
@[simp, grind =] theorem velocitySet_nonempty_iff (J₀ : Euc[p] → ℝ) (U : Set Euc[p]) (θ : Euc[p]) :
    (velocitySet J₀ U θ).Nonempty ↔ U.Nonempty := by rw [velocitySet_eq_image, image_nonempty]
/-- Convexity of `velocitySet J₀ U θ` is equivalent to convexity of `U`. -/
@[simp, grind =] theorem convex_velocitySet_iff (J₀ : Euc[p] → ℝ) (U : Set Euc[p]) (θ : Euc[p]) :
    Convex ℝ (velocitySet J₀ U θ) ↔ Convex ℝ U := by
  constructor
  · intro hconv u₁ hu₁ u₂ hu₂ a b ha hb hab
    rcases hconv ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, rfl⟩ ha hb hab with ⟨u, hu, heq⟩
    have hlin : a • (-gradient J₀ θ + u₁) + b • (-gradient J₀ θ + u₂) =
        -gradient J₀ θ + (a • u₁ + b • u₂) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [hlin] at heq; rwa [← add_left_cancel heq]
  · rintro hconv _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ a b ha hb hab
    refine ⟨a • u₁ + b • u₂, hconv hu₁ hu₂ ha hb hab, ?_⟩
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
/-- Compactness of `velocitySet J₀ U θ` is equivalent to compactness of `U`. -/
@[simp, grind =] theorem isCompact_velocitySet_iff (J₀ : Euc[p] → ℝ) (U : Set Euc[p]) (θ : Euc[p]) :
    IsCompact (velocitySet J₀ U θ) ↔ IsCompact U := by
  rw [velocitySet_eq_image]; exact (Homeomorph.addLeft (-gradient J₀ θ)).isCompact_image

/-- Carathéodory trajectory predicate on `[a, b]` for `θ'(t) = -∇J₀(θ(t))`, `θ(a) = θ₀`. -/
def IsUncontrolledTrajectoryOn (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ₀ : Euc[p]) (θ : ℝ → Euc[p]) : Prop :=
  AbsolutelyContinuousOnInterval θ a b ∧ θ a = θ₀ ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt θ (-gradient J₀ (θ t)) t
theorem isUncontrolledTrajectoryOn_def (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ₀ : Euc[p]) (θ : ℝ → Euc[p]) :
    IsUncontrolledTrajectoryOn J₀ a b θ₀ θ = (AbsolutelyContinuousOnInterval θ a b ∧ θ a = θ₀ ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt θ (-gradient J₀ (θ t)) t) := rfl
@[simp, grind =] theorem isUncontrolledTrajectoryOn_iff (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ₀ : Euc[p])
    (θ : ℝ → Euc[p]) : IsUncontrolledTrajectoryOn J₀ a b θ₀ θ ↔
      AbsolutelyContinuousOnInterval θ a b ∧ θ a = θ₀ ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt θ (-gradient J₀ (θ t)) t := Iff.rfl
/-- Carathéodory trajectory predicate on `[a, b]` for `θ'(t) = -∇J₀(θ(t)) + u(t)`, `θ(a) = θ₀`. -/
def IsControlledTrajectoryOn (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ₀ : Euc[p]) (u θ : ℝ → Euc[p]) : Prop :=
  AbsolutelyContinuousOnInterval θ a b ∧ θ a = θ₀ ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt θ (-gradient J₀ (θ t) + u t) t
theorem isControlledTrajectoryOn_def (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ₀ : Euc[p]) (u θ : ℝ → Euc[p]) :
    IsControlledTrajectoryOn J₀ a b θ₀ u θ = (AbsolutelyContinuousOnInterval θ a b ∧ θ a = θ₀ ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt θ (-gradient J₀ (θ t) + u t) t) := rfl
@[simp, grind =] theorem isControlledTrajectoryOn_iff (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ₀ : Euc[p])
    (u θ : ℝ → Euc[p]) : IsControlledTrajectoryOn J₀ a b θ₀ u θ ↔
      AbsolutelyContinuousOnInterval θ a b ∧ θ a = θ₀ ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt θ (-gradient J₀ (θ t) + u t) t := Iff.rfl
/-- An uncontrolled gradient-flow trajectory is a controlled trajectory under zero control. -/
theorem isUncontrolledTrajectoryOn_iff_zero (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ₀ : Euc[p])
    (θ : ℝ → Euc[p]) :
    IsUncontrolledTrajectoryOn J₀ a b θ₀ θ ↔ IsControlledTrajectoryOn J₀ a b θ₀ 0 θ := by
  simp [isUncontrolledTrajectoryOn_iff, isControlledTrajectoryOn_iff]

/-- When `gradient J₀` is `L`-Lipschitz and `u` is integrable on `[a, b]` (`a ≤ b`), the
controlled-gradient vector field `(t, θ) ↦ -gradient J₀ θ + u t` is $L^1$-Carathéodory-Lipschitz. -/
theorem isCaratheodoryLipschitzOn_controlledGrad {J₀ : Euc[p] → ℝ} {a b : ℝ} {L : ℝ≥0}
    {u : ℝ → Euc[p]} (hab : a ≤ b) (hL : LipschitzWith L (gradient J₀))
    (hu : IntegrableOn u (Icc a b) volume) :
    ODE.IsCaratheodoryLipschitzOn (fun t θ ↦ -gradient J₀ θ + u t) a b (fun _ ↦ (L : ℝ)) := by
  refine ⟨hab, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ NNReal.coe_nonneg L,
    fun x ↦ aestronglyMeasurable_const.add hu.aestronglyMeasurable,
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add hu,
    Eventually.of_forall fun t x y ↦ ?_⟩
  rw [add_sub_add_right_eq_sub, neg_sub_neg, norm_sub_rev]
  simpa only [dist_eq_norm] using hL.dist_le_mul x y

/-- Integral-equation characterization of `IsControlledTrajectoryOn` when `a ≤ b`, `gradient J₀` is
`L`-Lipschitz, and `u` is integrable on `[a, b]`. -/
theorem isControlledTrajectoryOn_iff_eq_add_intervalIntegral {J₀ : Euc[p] → ℝ} {a b : ℝ}
    {L : ℝ≥0} {θ₀ : Euc[p]} {u θ : ℝ → Euc[p]} (hab : a ≤ b)
    (hL : LipschitzWith L (gradient J₀)) (hu : IntegrableOn u (Icc a b) volume) :
    IsControlledTrajectoryOn J₀ a b θ₀ u θ ↔ ContinuousOn θ (Icc a b) ∧
      ∀ t ∈ Icc a b, θ t = θ₀ + ∫ s in a..t, (-gradient J₀ (θ s) + u s) := by
  have hf := isCaratheodoryLipschitzOn_controlledGrad hab hL hu
  constructor
  · rintro ⟨hθ_ac, hθa, hderiv⟩
    have hθ_cont : ContinuousOn θ (Icc a b) := uIcc_of_le hab ▸ hθ_ac.continuousOn
    have hint := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := θ) hab (hf.integrableOn_comp hθ_cont)).mp ⟨hθ_ac, hderiv⟩
    exact ⟨hθ_cont, fun t ht ↦ hθa ▸ hint t ht⟩
  · rintro ⟨hθ_cont, heq⟩
    have hθa : θ a = θ₀ := by
      simpa only [intervalIntegral.integral_same, add_zero] using heq a (left_mem_Icc.mpr hab)
    have hac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := θ) hab (hf.integrableOn_comp hθ_cont)).mpr fun t ht ↦ by rw [hθa]; exact heq t ht
    exact ⟨hac.1, hθa, hac.2⟩

/-- Canonical controlled-gradient trajectory on `[a, b]` starting at `θ₀` under control `u`,
defined via `ODE.IsCaratheodoryLipschitzOn.forwardSol` (falling back to constant `θ₀`). -/
noncomputable def controlledTrajectory (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ₀ : Euc[p])
    (u : ℝ → Euc[p]) : ℝ → Euc[p] := by
  classical
  exact if h : ∃ k, ODE.IsCaratheodoryLipschitzOn (fun t θ ↦ -gradient J₀ θ + u t) a b k then
    (Classical.choose_spec h).forwardSol θ₀ else fun _ ↦ θ₀
theorem controlledTrajectory_def (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ₀ : Euc[p]) (u : ℝ → Euc[p]) :
    controlledTrajectory J₀ a b θ₀ u =
      @dite _ (∃ k, ODE.IsCaratheodoryLipschitzOn (fun t θ ↦ -gradient J₀ θ + u t) a b k)
        (Classical.propDecidable _)
        (fun h ↦ (Classical.choose_spec h).forwardSol θ₀) (fun _ _ ↦ θ₀) := rfl
private lemma controlledTrajectory_eq_forwardSol {J₀ : Euc[p] → ℝ} {a b : ℝ} (θ₀ : Euc[p])
    {u : ℝ → Euc[p]}
    (h : ∃ k, ODE.IsCaratheodoryLipschitzOn (fun t θ ↦ -gradient J₀ θ + u t) a b k) :
    controlledTrajectory J₀ a b θ₀ u = (Classical.choose_spec h).forwardSol θ₀ := by
  rw [controlledTrajectory_def, dite_eq_left_of_eq_true (eq_true h)]
@[simp, grind =] theorem controlledTrajectory_initial (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ₀ : Euc[p])
    (u : ℝ → Euc[p]) : controlledTrajectory J₀ a b θ₀ u a = θ₀ := by
  classical rw [controlledTrajectory_def]; split_ifs with h
  · exact (Classical.choose_spec h).forwardSol_initial θ₀
  · rfl

/-- Continuity of `controlledTrajectory J₀ a b θ₀ u` on `[a, b]`. -/
theorem continuousOn_controlledTrajectory (J₀ : Euc[p] → ℝ) (a b : ℝ) (θ₀ : Euc[p])
    (u : ℝ → Euc[p]) : ContinuousOn (controlledTrajectory J₀ a b θ₀ u) (Icc a b) := by
  classical rw [controlledTrajectory_def]; split_ifs with h
  · exact (Classical.choose_spec h).continuousOn_forwardSol θ₀
  · exact continuousOn_const

/-- `controlledTrajectory J₀ a b θ₀ u` satisfies `IsControlledTrajectoryOn` whenever `a ≤ b`,
`gradient J₀` is `L`-Lipschitz, and `u` is integrable on `[a, b]`. -/
theorem isControlledTrajectoryOn_controlledTrajectory {J₀ : Euc[p] → ℝ} {a b : ℝ} {L : ℝ≥0}
    (θ₀ : Euc[p]) {u : ℝ → Euc[p]} (hab : a ≤ b) (hL : LipschitzWith L (gradient J₀))
    (hu : IntegrableOn u (Icc a b) volume) :
    IsControlledTrajectoryOn J₀ a b θ₀ u (controlledTrajectory J₀ a b θ₀ u) := by
  have hex := Exists.intro _ (isCaratheodoryLipschitzOn_controlledGrad hab hL hu)
  rw [controlledTrajectory_eq_forwardSol θ₀ hex]
  exact ⟨(Classical.choose_spec hex).absolutelyContinuousOnInterval_forwardSol θ₀,
    (Classical.choose_spec hex).forwardSol_initial θ₀,
    (Classical.choose_spec hex).ae_hasDerivAt_forwardSol θ₀⟩

/-- Integral equation satisfied by `controlledTrajectory J₀ a b θ₀ u` on `[a, b]`. -/
theorem controlledTrajectory_eq_add_intervalIntegral {J₀ : Euc[p] → ℝ} {a b : ℝ} {L : ℝ≥0}
    (θ₀ : Euc[p]) {u : ℝ → Euc[p]} (hab : a ≤ b) (hL : LipschitzWith L (gradient J₀))
    (hu : IntegrableOn u (Icc a b) volume) : ∀ t ∈ Icc a b, controlledTrajectory J₀ a b θ₀ u t =
      θ₀ + ∫ s in a..t, (-gradient J₀ (controlledTrajectory J₀ a b θ₀ u s) + u s) :=
  ((isControlledTrajectoryOn_iff_eq_add_intervalIntegral hab hL hu).mp
    (isControlledTrajectoryOn_controlledTrajectory θ₀ hab hL hu)).2

/-- Uniqueness on `[a, b]` of controlled-gradient Carathéodory trajectories. -/
theorem eqOn_controlledTrajectory_of_isControlledTrajectoryOn {J₀ : Euc[p] → ℝ} {a b : ℝ}
    {L : ℝ≥0} {θ₀ : Euc[p]} {u θ : ℝ → Euc[p]} (hab : a ≤ b) (hL : LipschitzWith L (gradient J₀))
    (hu : IntegrableOn u (Icc a b) volume) (hθ : IsControlledTrajectoryOn J₀ a b θ₀ u θ) :
    EqOn θ (controlledTrajectory J₀ a b θ₀ u) (Icc a b) := by
  have hex := Exists.intro _ (isCaratheodoryLipschitzOn_controlledGrad hab hL hu)
  obtain ⟨hθ_cont, hθ_int⟩ := (isControlledTrajectoryOn_iff_eq_add_intervalIntegral hab hL hu).mp hθ
  rw [controlledTrajectory_eq_forwardSol θ₀ hex]
  exact (Classical.choose_spec hex).eqOn_forwardSol_of_eq_add_intervalIntegral hθ_cont hθ_int

/-- Quantitative $L^1$-Grönwall stability bound between two controlled-gradient trajectories. -/
theorem norm_controlledTrajectory_sub_le {J₀ : Euc[p] → ℝ} {a b : ℝ} {L : ℝ≥0}
    (θ₀₁ θ₀₂ : Euc[p]) {u₁ u₂ : ℝ → Euc[p]} (hab : a ≤ b) (hL : LipschitzWith L (gradient J₀))
    (hu₁ : IntegrableOn u₁ (Icc a b) volume) (hu₂ : IntegrableOn u₂ (Icc a b) volume) :
    ∀ t ∈ Icc a b, ‖controlledTrajectory J₀ a b θ₀₁ u₁ t - controlledTrajectory J₀ a b θ₀₂ u₂ t‖ ≤
      (‖θ₀₁ - θ₀₂‖ + ∫ s in a..t, ‖u₁ s - u₂ s‖) * Real.exp ((L : ℝ) * (t - a)) := by
  intro t ht
  set θ₁ := controlledTrajectory J₀ a b θ₀₁ u₁; set θ₂ := controlledTrajectory J₀ a b θ₀₂ u₂
  have hf₁ := isCaratheodoryLipschitzOn_controlledGrad hab hL hu₁
  have hf₂ := isCaratheodoryLipschitzOn_controlledGrad hab hL hu₂
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₂ := fun s x ↦ -gradient J₀ x + u₂ s) hf₁ (continuousOn_controlledTrajectory J₀ a b θ₀₁ u₁)
    (continuousOn_controlledTrajectory J₀ a b θ₀₂ u₂)
    (hf₂.integrableOn_comp (continuousOn_controlledTrajectory J₀ a b θ₀₂ u₂))
    (fun r hr ↦ by
      rw [controlledTrajectory_initial]
      exact controlledTrajectory_eq_add_intervalIntegral θ₀₁ hab hL hu₁ r hr)
    (fun r hr ↦ by
      rw [controlledTrajectory_initial]
      exact controlledTrajectory_eq_add_intervalIntegral θ₀₂ hab hL hu₂ r hr) t ht
  have hdiff : (fun s ↦ ‖(-gradient J₀ (θ₂ s) + u₁ s) - (-gradient J₀ (θ₂ s) + u₂ s)‖) =
      fun s ↦ ‖u₁ s - u₂ s‖ := funext fun _ ↦ by rw [add_sub_add_left_eq_sub]
  have hint_L : (∫ _ in a..t, (L : ℝ)) = (L : ℝ) * (t - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  simpa only [θ₁, θ₂, controlledTrajectory_initial, hdiff, hint_L] using hbound

/-- Reachable set at horizon `T` starting from `θ₀` over all admissible controls. -/
noncomputable def reachableSet (J₀ : Euc[p] → ℝ) (T : ℝ) (U : Set Euc[p]) (θ₀ : Euc[p]) :
    Set Euc[p] := {θ_T | ∃ u, IsAdmissibleControl T U u ∧ controlledTrajectory J₀ 0 T θ₀ u T = θ_T}
theorem reachableSet_def (J₀ : Euc[p] → ℝ) (T : ℝ) (U : Set Euc[p]) (θ₀ : Euc[p]) :
    reachableSet J₀ T U θ₀ =
      {θ_T | ∃ u, IsAdmissibleControl T U u ∧ controlledTrajectory J₀ 0 T θ₀ u T = θ_T} := rfl
@[grind =] theorem mem_reachableSet_iff (J₀ : Euc[p] → ℝ) (T : ℝ) (U : Set Euc[p])
    (θ₀ θ_T : Euc[p]) : θ_T ∈ reachableSet J₀ T U θ₀ ↔
      ∃ u, IsAdmissibleControl T U u ∧ controlledTrajectory J₀ 0 T θ₀ u T = θ_T := Iff.rfl

/-- Characterization of `reachableSet` via `IsControlledTrajectoryOn` when `0 ≤ T` and `gradient J₀`
is `L`-Lipschitz. -/
theorem mem_reachableSet_iff_exists_isControlledTrajectoryOn {J₀ : Euc[p] → ℝ} {T : ℝ} {L : ℝ≥0}
    {U : Set Euc[p]} {θ₀ θ_T : Euc[p]} (hT : 0 ≤ T) (hL : LipschitzWith L (gradient J₀)) :
    θ_T ∈ reachableSet J₀ T U θ₀ ↔
      ∃ u θ, IsAdmissibleControl T U u ∧ IsControlledTrajectoryOn J₀ 0 T θ₀ u θ ∧ θ T = θ_T := by
  refine ⟨fun ⟨u, hu, hT_eq⟩ ↦ ⟨u, controlledTrajectory J₀ 0 T θ₀ u, hu,
    isControlledTrajectoryOn_controlledTrajectory θ₀ hT hL hu.integrableOn, hT_eq⟩, ?_⟩
  rintro ⟨u, θ, hu, hθ, rfl⟩
  exact ⟨u, hu, (eqOn_controlledTrajectory_of_isControlledTrajectoryOn hT hL hu.integrableOn hθ
    (right_mem_Icc.mpr hT)).symm⟩

/-- Nonemptiness of `reachableSet J₀ T U θ₀` whenever `U` is nonempty. -/
theorem reachableSet_nonempty (J₀ : Euc[p] → ℝ) (T : ℝ) {U : Set Euc[p]} (θ₀ : Euc[p])
    (hU : U.Nonempty) : (reachableSet J₀ T U θ₀).Nonempty := by
  rcases hU with ⟨u₀, hu₀⟩; exact ⟨_, ⟨fun _ ↦ u₀, isAdmissibleControl_const T hu₀, rfl⟩⟩

/-- Boundedness of `reachableSet J₀ T U θ₀` when `0 ≤ T`, `U` is compact, and `gradient J₀` is
`L`-Lipschitz. -/
theorem isBounded_reachableSet {J₀ : Euc[p] → ℝ} {T : ℝ} {L : ℝ≥0} {U : Set Euc[p]}
    (θ₀ : Euc[p]) (hT : 0 ≤ T) (hU : IsCompact U) (hL : LipschitzWith L (gradient J₀)) :
    IsBounded (reachableSet J₀ T U θ₀) := by
  obtain ⟨C, hC⟩ := hU.isBounded.exists_norm_le
  set C₀ : ℝ := max C 0
  refine (Metric.isBounded_closedBall (x := controlledTrajectory J₀ 0 T θ₀ 0 T)
    (r := (T * C₀) * Real.exp ((L : ℝ) * T))).subset fun _ ⟨u, hu, h_eq⟩ ↦ ?_
  rw [← h_eq, Metric.mem_closedBall, dist_eq_norm]
  have hgr := norm_controlledTrajectory_sub_le θ₀ θ₀ hT hL hu.integrableOn
    (integrableOn_zero (μ := volume)) T (right_mem_Icc.mpr hT)
  simp only [sub_self, norm_zero, zero_add, sub_zero] at hgr
  have hae : ∀ᵐ s ∂volume.restrict (Icc 0 T), ‖u s‖ ≤ C₀ := by
    filter_upwards [hu.ae_mem] with s hs; exact (hC (u s) hs).trans (le_max_left C 0)
  have hint_le : (∫ s in 0..T, ‖u s‖) ≤ T * C₀ := by
    simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      intervalIntegral.integral_mono_ae_restrict hT
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hu.integrableOn.norm)
        intervalIntegrable_const hae
  exact hgr.trans (mul_le_mul_of_nonneg_right hint_le (Real.exp_nonneg _))

end ControlledFlow

/-! ### Stackelberg control partition, cost functionals, and Hamiltonians -/

section StackelbergHamiltonians

variable {p : ℕ}

/-- Stackelberg domain-partitioned control `t ↦ 1_{Ω₁}(t) u₁(t) + 1_{Ω₂}(t) u₂(t)`. -/
noncomputable def splitControl (Ω₁ Ω₂ : Set ℝ) (u₁ u₂ : ℝ → Euc[p]) (t : ℝ) : Euc[p] :=
  Ω₁.indicator u₁ t + Ω₂.indicator u₂ t
theorem splitControl_def (Ω₁ Ω₂ : Set ℝ) (u₁ u₂ : ℝ → Euc[p]) :
    splitControl Ω₁ Ω₂ u₁ u₂ = fun t ↦ Ω₁.indicator u₁ t + Ω₂.indicator u₂ t := rfl
@[simp, grind =] theorem splitControl_apply (Ω₁ Ω₂ : Set ℝ) (u₁ u₂ : ℝ → Euc[p]) (t : ℝ) :
    splitControl Ω₁ Ω₂ u₁ u₂ t = Ω₁.indicator u₁ t + Ω₂.indicator u₂ t := rfl
/-- On `Ω₁`, `splitControl Ω₁ Ω₂ u₁ u₂` evaluates to `u₁` when `Ω₁` and `Ω₂` are disjoint. -/
theorem splitControl_of_mem_left {Ω₁ Ω₂ : Set ℝ} (u₁ u₂ : ℝ → Euc[p]) {t : ℝ}
    (hdisj : Disjoint Ω₁ Ω₂) (ht : t ∈ Ω₁) : splitControl Ω₁ Ω₂ u₁ u₂ t = u₁ t := by
  rw [splitControl_apply, indicator_of_mem ht,
    indicator_of_notMem (Disjoint.notMem_of_mem_left hdisj ht), add_zero]
/-- On `Ω₂`, `splitControl Ω₁ Ω₂ u₁ u₂` evaluates to `u₂` when `Ω₁` and `Ω₂` are disjoint. -/
theorem splitControl_of_mem_right {Ω₁ Ω₂ : Set ℝ} (u₁ u₂ : ℝ → Euc[p]) {t : ℝ}
    (hdisj : Disjoint Ω₁ Ω₂) (ht : t ∈ Ω₂) : splitControl Ω₁ Ω₂ u₁ u₂ t = u₂ t := by
  rw [splitControl_apply, indicator_of_notMem (Disjoint.notMem_of_mem_left hdisj.symm ht),
    indicator_of_mem ht, zero_add]
/-- Admissibility preservation for `splitControl` on disjoint measurable subsets covering `[0, T]`
up to Lebesgue measure zero. -/
theorem isAdmissibleControl_splitControl {T : ℝ} {U : Set Euc[p]} {Ω₁ Ω₂ : Set ℝ}
    {u₁ u₂ : ℝ → Euc[p]} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂)
    (hdisj : Disjoint Ω₁ Ω₂) (hcov : volume (Icc 0 T \ (Ω₁ ∪ Ω₂)) = 0)
    (hu₁ : IsAdmissibleControl T U u₁) (hu₂ : IsAdmissibleControl T U u₂) :
    IsAdmissibleControl T U (splitControl Ω₁ Ω₂ u₁ u₂) := by
  refine ⟨(hu₁.aestronglyMeasurable.indicator hΩ₁).add (hu₂.aestronglyMeasurable.indicator hΩ₂),
    (MemLp.indicator hΩ₁.nullMeasurableSet hu₁.memLp_top).add
      (MemLp.indicator hΩ₂.nullMeasurableSet hu₂.memLp_top), ?_⟩
  have hae_union : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ω₁ ∪ Ω₂ := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
    rwa [show {t : ℝ | ¬ t ∈ Ω₁ ∪ Ω₂} ∩ Icc 0 T = Icc 0 T \ (Ω₁ ∪ Ω₂) by ext t; simp [and_comm]]
  filter_upwards [hae_union, hu₁.ae_mem, hu₂.ae_mem] with t ht h₁ h₂
  rcases ht with ht₁ | ht₂
  · rwa [splitControl_of_mem_left u₁ u₂ hdisj ht₁]
  · rwa [splitControl_of_mem_right u₁ u₂ hdisj ht₂]

/-- Leader trajectory cost functional `∫ t in 0..T, (1 / 2) * ‖θ t‖ ^ 2`. -/
noncomputable def leaderCost (T : ℝ) (θ : ℝ → Euc[p]) : ℝ := ∫ t in 0..T, (1 / 2 : ℝ) * ‖θ t‖ ^ 2
theorem leaderCost_def (T : ℝ) (θ : ℝ → Euc[p]) :
    leaderCost T θ = ∫ t in 0..T, (1 / 2 : ℝ) * ‖θ t‖ ^ 2 := rfl
@[simp, grind =] theorem leaderCost_apply (T : ℝ) (θ : ℝ → Euc[p]) :
    leaderCost T θ = ∫ t in 0..T, 2⁻¹ * ‖θ t‖ ^ 2 := by simp [leaderCost_def]
/-- Reduced leader cost functional evaluated along `controlledTrajectory` of `splitControl`. -/
noncomputable def leaderReducedCost (J₀ : Euc[p] → ℝ) (T : ℝ) (Ω₁ Ω₂ : Set ℝ) (θ₀ : Euc[p])
    (u₁ u₂ : ℝ → Euc[p]) : ℝ :=
  leaderCost T (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂))
theorem leaderReducedCost_def (J₀ : Euc[p] → ℝ) (T : ℝ) (Ω₁ Ω₂ : Set ℝ) (θ₀ : Euc[p])
    (u₁ u₂ : ℝ → Euc[p]) : leaderReducedCost J₀ T Ω₁ Ω₂ θ₀ u₁ u₂ =
      leaderCost T (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂)) := rfl
@[simp, grind =] theorem leaderReducedCost_apply (J₀ : Euc[p] → ℝ) (T : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (θ₀ : Euc[p]) (u₁ u₂ : ℝ → Euc[p]) : leaderReducedCost J₀ T Ω₁ Ω₂ θ₀ u₁ u₂ =
      ∫ t in 0..T, 2⁻¹ * ‖controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂) t‖ ^ 2 := by
  simp [leaderReducedCost_def]
/-- Pre-partition quadratic regularization cost functional. -/
noncomputable def followerCostFull (T α β : ℝ) (θ u : ℝ → Euc[p]) : ℝ :=
  ∫ t in 0..T, ((α / 2) * ‖θ t‖ ^ 2 + (β / 2) * ‖u t‖ ^ 2)
theorem followerCostFull_def (T α β : ℝ) (θ u : ℝ → Euc[p]) :
    followerCostFull T α β θ u = ∫ t in 0..T, ((α / 2) * ‖θ t‖ ^ 2 + (β / 2) * ‖u t‖ ^ 2) := rfl
@[simp, grind =] theorem followerCostFull_apply (T α β : ℝ) (θ u : ℝ → Euc[p]) :
    followerCostFull T α β θ u = ∫ t in 0..T, ((α / 2) * ‖θ t‖ ^ 2 + (β / 2) * ‖u t‖ ^ 2) := rfl
/-- Partitioned follower trajectory-control cost functional. -/
noncomputable def followerCost (T α β : ℝ) (Ω₂ : Set ℝ) (θ u₂ : ℝ → Euc[p]) : ℝ :=
  ∫ t in 0..T, ((α / 2) * ‖θ t‖ ^ 2 + (β / 2) * ‖Ω₂.indicator u₂ t‖ ^ 2)
theorem followerCost_def (T α β : ℝ) (Ω₂ : Set ℝ) (θ u₂ : ℝ → Euc[p]) : followerCost T α β Ω₂ θ u₂ =
    ∫ t in 0..T, ((α / 2) * ‖θ t‖ ^ 2 + (β / 2) * ‖Ω₂.indicator u₂ t‖ ^ 2) := rfl
@[simp, grind =] theorem followerCost_apply (T α β : ℝ) (Ω₂ : Set ℝ) (θ u₂ : ℝ → Euc[p]) :
    followerCost T α β Ω₂ θ u₂ =
      ∫ t in 0..T, ((α / 2) * ‖θ t‖ ^ 2 + (β / 2) * ‖Ω₂.indicator u₂ t‖ ^ 2) := rfl
/-- Reduced follower cost functional evaluated along `controlledTrajectory` of `splitControl`. -/
noncomputable def followerReducedCost (J₀ : Euc[p] → ℝ) (T α β : ℝ) (Ω₁ Ω₂ : Set ℝ) (θ₀ : Euc[p])
    (u₁ u₂ : ℝ → Euc[p]) : ℝ :=
  followerCost T α β Ω₂ (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂)) u₂
theorem followerReducedCost_def (J₀ : Euc[p] → ℝ) (T α β : ℝ) (Ω₁ Ω₂ : Set ℝ) (θ₀ : Euc[p])
    (u₁ u₂ : ℝ → Euc[p]) : followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ u₂ =
      followerCost T α β Ω₂ (controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂)) u₂ := rfl
@[simp, grind =] theorem followerReducedCost_apply (J₀ : Euc[p] → ℝ) (T α β : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (θ₀ : Euc[p]) (u₁ u₂ : ℝ → Euc[p]) : followerReducedCost J₀ T α β Ω₁ Ω₂ θ₀ u₁ u₂ =
      ∫ t in 0..T, ((α / 2) * ‖controlledTrajectory J₀ 0 T θ₀ (splitControl Ω₁ Ω₂ u₁ u₂) t‖ ^ 2 +
        (β / 2) * ‖Ω₂.indicator u₂ t‖ ^ 2) := rfl
/-- Nonnegativity of `leaderCost` for `0 ≤ T`. -/
theorem leaderCost_nonneg {T : ℝ} (θ : ℝ → Euc[p]) (hT : 0 ≤ T) : 0 ≤ leaderCost T θ := by
  rw [leaderCost_def]; exact intervalIntegral.integral_nonneg hT fun _ _ ↦ by positivity
/-- Nonnegativity of `followerCost` for `0 ≤ T`, `0 ≤ α`, and `0 ≤ β`. -/
theorem followerCost_nonneg {T α β : ℝ} (Ω₂ : Set ℝ) (θ u₂ : ℝ → Euc[p])
    (hT : 0 ≤ T) (hα : 0 ≤ α) (hβ : 0 ≤ β) : 0 ≤ followerCost T α β Ω₂ θ u₂ := by
  rw [followerCost_def]; exact intervalIntegral.integral_nonneg hT fun _ _ ↦ by positivity

/-- Pontryagin Hamiltonian `H₂` of the follower's optimal control subproblem. -/
noncomputable def followerHamiltonian (J₀ : Euc[p] → ℝ) (α β : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ v₂ : Euc[p]) : ℝ :=
  inner ℝ (-gradient J₀ θ + Ω₁.indicator u₁ t + Ω₂.indicator (fun _ ↦ v₂) t) p₂ +
    (α / 2) * ‖θ‖ ^ 2 + (β / 2) * ‖Ω₂.indicator (fun _ ↦ v₂) t‖ ^ 2
theorem followerHamiltonian_def (J₀ : Euc[p] → ℝ) (α β : ℝ) (Ω₁ Ω₂ : Set ℝ) (u₁ : ℝ → Euc[p])
    (t : ℝ) (θ p₂ v₂ : Euc[p]) : followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ p₂ v₂ =
      inner ℝ (-gradient J₀ θ + Ω₁.indicator u₁ t + Ω₂.indicator (fun _ ↦ v₂) t) p₂ +
        (α / 2) * ‖θ‖ ^ 2 + (β / 2) * ‖Ω₂.indicator (fun _ ↦ v₂) t‖ ^ 2 := rfl
@[grind =] theorem followerHamiltonian_apply (J₀ : Euc[p] → ℝ) (α β : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ v₂ : Euc[p]) : followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ p₂ v₂ =
      inner ℝ (-gradient J₀ θ + Ω₁.indicator u₁ t + Ω₂.indicator (fun _ ↦ v₂) t) p₂ +
        (α / 2) * ‖θ‖ ^ 2 + (β / 2) * ‖Ω₂.indicator (fun _ ↦ v₂) t‖ ^ 2 := rfl
/-- Evaluating `followerHamiltonian` at `v₂ = u₂ t` recovers `splitControl` and `followerCost`. -/
theorem followerHamiltonian_eval_control (J₀ : Euc[p] → ℝ) (α β : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ u₂ : ℝ → Euc[p]) (t : ℝ) (θ p₂ : Euc[p]) :
    followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ p₂ (u₂ t) =
      inner ℝ (-gradient J₀ θ + splitControl Ω₁ Ω₂ u₁ u₂ t) p₂ +
        (α / 2) * ‖θ‖ ^ 2 + (β / 2) * ‖Ω₂.indicator u₂ t‖ ^ 2 := by
  have hind : Ω₂.indicator (fun _ ↦ u₂ t) t = Ω₂.indicator u₂ t := by
    by_cases ht : t ∈ Ω₂ <;> simp [ht]
  rw [followerHamiltonian_def, hind, splitControl_apply, ← add_assoc (-gradient J₀ θ)]

/-- Pontryagin Hamiltonian `H₁` of the leader's optimal control subproblem. -/
noncomputable def leaderHamiltonian (J₀ : Euc[p] → ℝ) (Ω₁ Ω₂ : Set ℝ) (u₂ : ℝ → Euc[p])
    (t : ℝ) (θ p₁ v₁ : Euc[p]) : ℝ :=
  inner ℝ (-gradient J₀ θ + Ω₁.indicator (fun _ ↦ v₁) t + Ω₂.indicator u₂ t) p₁ +
    (1 / 2 : ℝ) * ‖θ‖ ^ 2
theorem leaderHamiltonian_def (J₀ : Euc[p] → ℝ) (Ω₁ Ω₂ : Set ℝ) (u₂ : ℝ → Euc[p]) (t : ℝ)
    (θ p₁ v₁ : Euc[p]) : leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ p₁ v₁ =
      inner ℝ (-gradient J₀ θ + Ω₁.indicator (fun _ ↦ v₁) t + Ω₂.indicator u₂ t) p₁ +
        (1 / 2 : ℝ) * ‖θ‖ ^ 2 := rfl
@[grind =] theorem leaderHamiltonian_apply (J₀ : Euc[p] → ℝ) (Ω₁ Ω₂ : Set ℝ) (u₂ : ℝ → Euc[p])
    (t : ℝ) (θ p₁ v₁ : Euc[p]) : leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ p₁ v₁ =
      inner ℝ (-gradient J₀ θ + Ω₁.indicator (fun _ ↦ v₁) t + Ω₂.indicator u₂ t) p₁ +
        (1 / 2 : ℝ) * ‖θ‖ ^ 2 := rfl
/-- Evaluating `leaderHamiltonian` along `v₁ = u₁ t` recovers `splitControl` and `leaderCost`. -/
theorem leaderHamiltonian_eval_control (J₀ : Euc[p] → ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ u₂ : ℝ → Euc[p]) (t : ℝ) (θ p₁ : Euc[p]) :
    leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ p₁ (u₁ t) =
      inner ℝ (-gradient J₀ θ + splitControl Ω₁ Ω₂ u₁ u₂ t) p₁ + (1 / 2 : ℝ) * ‖θ‖ ^ 2 := by
  have hind : Ω₁.indicator (fun _ ↦ u₁ t) t = Ω₁.indicator u₁ t := by
    by_cases ht : t ∈ Ω₁ <;> simp [ht]
  rw [leaderHamiltonian_def, hind, splitControl_apply, ← add_assoc (-gradient J₀ θ)]

/-- `HasGradientAt` for `followerHamiltonian` with respect to the costate variable `p₂`. -/
theorem hasGradientAt_followerHamiltonian_costate (J₀ : Euc[p] → ℝ) (α β : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ v₂ : Euc[p]) :
    HasGradientAt (fun q ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ q v₂)
      (-gradient J₀ θ + Ω₁.indicator u₁ t + Ω₂.indicator (fun _ ↦ v₂) t) p₂ := by
  simpa only [followerHamiltonian_def, add_assoc, add_zero] using hasGradientAt_add_fn
    (hasGradientAt_inner_const_left _ p₂) (hasGradientAt_const p₂ _)
/-- Partial gradient of `followerHamiltonian` with respect to the costate variable `p₂`. -/
@[simp] theorem gradient_followerHamiltonian_costate (J₀ : Euc[p] → ℝ) (α β : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ v₂ : Euc[p]) :
    gradient (fun q ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ q v₂) p₂ =
      -gradient J₀ θ + Ω₁.indicator u₁ t + Ω₂.indicator (fun _ ↦ v₂) t :=
  (hasGradientAt_followerHamiltonian_costate J₀ α β Ω₁ Ω₂ u₁ t θ p₂ v₂).gradient

/-- `HasGradientAt` for `followerHamiltonian` with respect to the state variable `θ`. -/
theorem hasGradientAt_followerHamiltonian_state (J₀ : Euc[p] → ℝ) (α β : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ v₂ : Euc[p]) (hJ₀ : DifferentiableAt ℝ (gradient J₀) θ) :
    HasGradientAt (fun x ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t x p₂ v₂)
      (-(fderiv ℝ (gradient J₀) θ).adjoint p₂ + α • θ) θ := by
  simpa only [followerHamiltonian_def, add_assoc, add_zero] using hasGradientAt_add_fn
    (hasGradientAt_add_fn (hasGradientAt_neg_comp_add_inner hJ₀.hasFDerivAt)
      (hasGradientAt_half_mul_norm_sq α θ)) (hasGradientAt_const θ _)
/-- Partial gradient of `followerHamiltonian` with respect to the state variable `θ`. -/
@[simp] theorem gradient_followerHamiltonian_state (J₀ : Euc[p] → ℝ) (α β : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ v₂ : Euc[p]) (hJ₀ : DifferentiableAt ℝ (gradient J₀) θ) :
    gradient (fun x ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t x p₂ v₂) θ =
      -(fderiv ℝ (gradient J₀) θ).adjoint p₂ + α • θ :=
  (hasGradientAt_followerHamiltonian_state J₀ α β Ω₁ Ω₂ u₁ t θ p₂ v₂ hJ₀).gradient

/-- `HasGradientAt` for `followerHamiltonian` with respect to the follower control variable `v₂`. -/
theorem hasGradientAt_followerHamiltonian_control (J₀ : Euc[p] → ℝ) (α β : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ v₂ : Euc[p]) :
    HasGradientAt (fun w ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ p₂ w)
      (Ω₂.indicator (fun _ ↦ p₂ + β • v₂) t) v₂ := by
  have hconst := hasGradientAt_const v₂
    (inner ℝ (-gradient J₀ θ + Ω₁.indicator u₁ t) p₂ + (α / 2) * ‖θ‖ ^ 2)
  by_cases ht : t ∈ Ω₂
  · rw [indicator_of_mem ht]
    have hquad := hasGradientAt_add_fn (hasGradientAt_inner_const_right p₂ v₂)
      (hasGradientAt_half_mul_norm_sq β v₂)
    have hsum : HasGradientAt (fun w ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ p₂ w)
        (0 + (p₂ + β • v₂)) v₂ :=
      (hasGradientAt_add_fn hconst hquad).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        dsimp only; rw [followerHamiltonian_def, indicator_of_mem ht, inner_add_left]; ring)
    simpa only [zero_add] using hsum
  · rw [indicator_of_notMem ht]
    refine hconst.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [followerHamiltonian_def, indicator_of_notMem ht, add_zero, norm_zero]; ring
/-- Partial gradient of `followerHamiltonian` with respect to the follower control variable `v₂`. -/
@[simp] theorem gradient_followerHamiltonian_control (J₀ : Euc[p] → ℝ) (α β : ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₁ : ℝ → Euc[p]) (t : ℝ) (θ p₂ v₂ : Euc[p]) :
    gradient (fun w ↦ followerHamiltonian J₀ α β Ω₁ Ω₂ u₁ t θ p₂ w) v₂ =
      Ω₂.indicator (fun _ ↦ p₂ + β • v₂) t :=
  (hasGradientAt_followerHamiltonian_control J₀ α β Ω₁ Ω₂ u₁ t θ p₂ v₂).gradient

/-- `HasGradientAt` for `leaderHamiltonian` with respect to the costate variable `p₁`. -/
theorem hasGradientAt_leaderHamiltonian_costate (J₀ : Euc[p] → ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) (t : ℝ) (θ p₁ v₁ : Euc[p]) :
    HasGradientAt (fun q ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ q v₁)
      (-gradient J₀ θ + Ω₁.indicator (fun _ ↦ v₁) t + Ω₂.indicator u₂ t) p₁ := by
  simpa only [leaderHamiltonian_def, add_zero] using hasGradientAt_add_fn
    (hasGradientAt_inner_const_left _ p₁) (hasGradientAt_const p₁ _)
/-- Partial gradient of `leaderHamiltonian` with respect to the costate variable `p₁`. -/
@[simp] theorem gradient_leaderHamiltonian_costate (J₀ : Euc[p] → ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) (t : ℝ) (θ p₁ v₁ : Euc[p]) :
    gradient (fun q ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ q v₁) p₁ =
      -gradient J₀ θ + Ω₁.indicator (fun _ ↦ v₁) t + Ω₂.indicator u₂ t :=
  (hasGradientAt_leaderHamiltonian_costate J₀ Ω₁ Ω₂ u₂ t θ p₁ v₁).gradient

/-- `HasGradientAt` for `leaderHamiltonian` with respect to the state variable `θ`. -/
theorem hasGradientAt_leaderHamiltonian_state (J₀ : Euc[p] → ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) (t : ℝ) (θ p₁ v₁ : Euc[p]) (hJ₀ : DifferentiableAt ℝ (gradient J₀) θ) :
    HasGradientAt (fun x ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t x p₁ v₁)
      (-(fderiv ℝ (gradient J₀) θ).adjoint p₁ + θ) θ := by
  simpa only [leaderHamiltonian_def, add_assoc, one_smul] using hasGradientAt_add_fn
    (hasGradientAt_neg_comp_add_inner hJ₀.hasFDerivAt) (hasGradientAt_half_mul_norm_sq 1 θ)
/-- Partial gradient of `leaderHamiltonian` with respect to the state variable `θ`. -/
@[simp] theorem gradient_leaderHamiltonian_state (J₀ : Euc[p] → ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) (t : ℝ) (θ p₁ v₁ : Euc[p]) (hJ₀ : DifferentiableAt ℝ (gradient J₀) θ) :
    gradient (fun x ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t x p₁ v₁) θ =
      -(fderiv ℝ (gradient J₀) θ).adjoint p₁ + θ :=
  (hasGradientAt_leaderHamiltonian_state J₀ Ω₁ Ω₂ u₂ t θ p₁ v₁ hJ₀).gradient

/-- `HasGradientAt` for `leaderHamiltonian` with respect to the leader control variable `v₁`. -/
theorem hasGradientAt_leaderHamiltonian_control (J₀ : Euc[p] → ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) (t : ℝ) (θ p₁ v₁ : Euc[p]) :
    HasGradientAt (fun w ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ p₁ w)
      (Ω₁.indicator (fun _ ↦ p₁) t) v₁ := by
  have hconst := hasGradientAt_const v₁
    (inner ℝ (-gradient J₀ θ + Ω₂.indicator u₂ t) p₁ + (1 / 2 : ℝ) * ‖θ‖ ^ 2)
  by_cases ht : t ∈ Ω₁
  · rw [indicator_of_mem ht]
    have hsum : HasGradientAt (fun w ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ p₁ w) (0 + p₁) v₁ :=
      (hasGradientAt_add_fn hconst (hasGradientAt_inner_const_right p₁ v₁)).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by
          dsimp only
          rw [leaderHamiltonian_def, indicator_of_mem ht, add_right_comm (-gradient J₀ θ),
            inner_add_left]
          ring)
    simpa only [zero_add] using hsum
  · rw [indicator_of_notMem ht]
    refine hconst.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [leaderHamiltonian_def, indicator_of_notMem ht, add_zero]
/-- Partial gradient of `leaderHamiltonian` with respect to the leader control variable `v₁`. -/
@[simp] theorem gradient_leaderHamiltonian_control (J₀ : Euc[p] → ℝ) (Ω₁ Ω₂ : Set ℝ)
    (u₂ : ℝ → Euc[p]) (t : ℝ) (θ p₁ v₁ : Euc[p]) :
    gradient (fun w ↦ leaderHamiltonian J₀ Ω₁ Ω₂ u₂ t θ p₁ w) v₁ =
      Ω₁.indicator (fun _ ↦ p₁) t :=
  (hasGradientAt_leaderHamiltonian_control J₀ Ω₁ Ω₂ u₂ t θ p₁ v₁).gradient

end StackelbergHamiltonians

/-! ### Concrete two-dimensional intended-domain witness -/

section IntendedDomainWitness

/-- Explicit two-sample, two-dimensional training dataset (`p = 2`, `m₁ = 2`). -/
noncomputable def witnessDataset : Fin 2 → Euc[2] × ℝ :=
  ![(EuclideanSpace.single 0 (1 : ℝ), (1 : ℝ)), (EuclideanSpace.single 1 (2 : ℝ), (-1 : ℝ))]
theorem witnessDataset_def : witnessDataset = ![(EuclideanSpace.single 0 (1 : ℝ), (1 : ℝ)),
    (EuclideanSpace.single 1 (2 : ℝ), (-1 : ℝ))] := rfl

/-- Empirical squared-error loss on `EuclideanSpace ℝ (Fin 2)` associated with `witnessDataset`. -/
noncomputable def witnessLoss : Euc[2] → ℝ :=
  empiricalLoss linearHypothesis sqErrorLoss witnessDataset
theorem witnessLoss_def :
    witnessLoss = empiricalLoss linearHypothesis sqErrorLoss witnessDataset := rfl

/-- Unit closed ball `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def witnessControlSet : Set Euc[2] := Metric.closedBall 0 1
theorem witnessControlSet_def : witnessControlSet = Metric.closedBall (0 : Euc[2]) 1 := rfl
/-- Open leader time subdomain `(0, 1 / 2)`. -/
noncomputable def witnessLeaderDomain : Set ℝ := Ioo 0 (1 / 2)
theorem witnessLeaderDomain_def : witnessLeaderDomain = Ioo (0 : ℝ) (1 / 2) := rfl
/-- Open follower time subdomain `(1 / 2, 1)`. -/
noncomputable def witnessFollowerDomain : Set ℝ := Ioo (1 / 2) 1
theorem witnessFollowerDomain_def : witnessFollowerDomain = Ioo (1 / 2 : ℝ) 1 := rfl

/-- Non-degeneracy of `witnessLoss`: its gradient at `0` is nonzero. -/
theorem gradient_witnessLoss_zero_ne_zero : gradient witnessLoss 0 ≠ 0 := by
  intro hzero
  have hval : gradient witnessLoss 0 = empiricalGradOffset witnessDataset := by
    rw [witnessLoss_def, gradient_empiricalLoss_linearSq, map_zero, zero_add]
  rw [hval, empiricalGradOffset_def, witnessDataset_def, Fin.sum_univ_two] at hzero
  have hcoord := congrArg (fun v : Euc[2] ↦ inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) v) hzero
  simp [EuclideanSpace.inner_single_left] at hcoord

/-- Joint intended-domain non-vacuity check in dimension `p = 2` (`m₁ = 2`, `T = 1`, `α = 1`,
`β = 1`) verifying compactness and nonemptiness of `U`, convexity of `velocitySet`, global
existence and uniqueness of controlled-gradient trajectories on `[0, 1]`, open disjoint
a.e.-exhaustive Stackelberg time partitioning, non-degeneracy of `gradient witnessLoss`, and
nonemptiness and boundedness of `reachableSet`. -/
theorem standingAssumptions_witness_p_eq_two :
    IsCompact witnessControlSet ∧ witnessControlSet.Nonempty ∧ (0 : ℝ) < 1 ∧
      (∀ θ : Euc[2], Convex ℝ (velocitySet witnessLoss witnessControlSet θ)) ∧
      (∀ (θ₀ : Euc[2]) (u : ℝ → Euc[2]), IsAdmissibleControl 1 witnessControlSet u →
        ∃ θ, IsControlledTrajectoryOn witnessLoss 0 1 θ₀ u θ ∧
          ∀ θ', IsControlledTrajectoryOn witnessLoss 0 1 θ₀ u θ' → EqOn θ' θ (Icc 0 1)) ∧
      IsOpen witnessLeaderDomain ∧ IsOpen witnessFollowerDomain ∧
      Disjoint witnessLeaderDomain witnessFollowerDomain ∧
      volume (Icc (0 : ℝ) 1 \ (witnessLeaderDomain ∪ witnessFollowerDomain)) = 0 ∧
      gradient witnessLoss 0 ≠ 0 ∧
      (∀ θ₀ : Euc[2], (reachableSet witnessLoss 1 witnessControlSet θ₀).Nonempty ∧
        IsBounded (reachableSet witnessLoss 1 witnessControlSet θ₀)) := by
  have hU_comp : IsCompact witnessControlSet := isCompact_closedBall 0 1
  have hU_ne : witnessControlSet.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hL := lipschitzWith_gradient_empiricalLoss_linearSq witnessDataset
  have hdisj : Disjoint witnessLeaderDomain witnessFollowerDomain :=
    Set.disjoint_left.mpr fun _ ht₁ ht₂ ↦ by linarith [ht₁.2, ht₂.1]
  have hcov : volume (Icc (0 : ℝ) 1 \ (witnessLeaderDomain ∪ witnessFollowerDomain)) = 0 := by
    refine measure_mono_null (t := {0} ∪ ({(1 / 2 : ℝ)} ∪ {1})) (fun t ⟨⟨ht0, ht1⟩, h⟩ ↦ ?_)
      (measure_union_null (measure_singleton 0)
        (measure_union_null (measure_singleton (1 / 2)) (measure_singleton 1)))
    rw [witnessLeaderDomain_def, witnessFollowerDomain_def, mem_union, mem_Ioo, mem_Ioo] at h
    push Not at h
    rcases eq_or_lt_of_le ht0 with rfl | ht0_lt
    · exact Or.inl rfl
    rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
    · exact absurd hlt (not_lt.mpr (h.1 ht0_lt))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (le_antisymm ht1 (h.2 hgt)))
  refine ⟨hU_comp, hU_ne, zero_lt_one,
    fun θ ↦ (convex_velocitySet_iff _ _ θ).mpr (convex_closedBall 0 1),
    fun θ₀ u hu ↦ ⟨controlledTrajectory witnessLoss 0 1 θ₀ u,
      isControlledTrajectoryOn_controlledTrajectory θ₀ zero_le_one hL hu.integrableOn,
      fun _ hθ' ↦
        eqOn_controlledTrajectory_of_isControlledTrajectoryOn zero_le_one hL hu.integrableOn hθ'⟩,
    isOpen_Ioo, isOpen_Ioo, hdisj, hcov, gradient_witnessLoss_zero_ne_zero,
    fun θ₀ ↦ ⟨reachableSet_nonempty witnessLoss 1 θ₀ hU_ne,
      isBounded_reachableSet θ₀ zero_le_one hU_comp hL⟩⟩

end IntendedDomainWitness

end Papers.arxiv_2411_15889
