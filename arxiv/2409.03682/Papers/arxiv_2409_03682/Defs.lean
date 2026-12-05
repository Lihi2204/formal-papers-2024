module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Martin Jaggi, "A New
   First-Order Meta-Learning Algorithm with Convergence Guarantees", arXiv:2409.03682 (v1),
   https://arxiv.org/abs/2409.03682. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong

/-!
# Bi-Level MAML Objectives, Perturbed Solutions, Estimators, and Regularity Assumptions

This module formalizes the core mathematical objects, estimators, and standing assumptions for
First-Order Bi-Level Model-Agnostic Meta-Learning (FO-B-MAML) on a complete real Hilbert space
`H`: vanilla MAML, FO-MAML, and Reptile baselines; proximal inner and test-perturbed inner
objectives; existence and uniqueness of global minimizers for continuous strongly convex
functionals; canonical solution maps `innerSol` and `perturbedSol`; exact and inexact forward and
symmetric perturbation estimators; and standing regularity, strong convexity, task-similarity,
and variance assumptions with proximal convexification (`lam > LHat₁`) and perturbed
well-posedness (`|ν| * L₁ < μ`).

## Main declarations

* `Papers.arxiv_2409_03682.vanillaMAMLTaskObj`, `Papers.arxiv_2409_03682.vanillaMAMLObj`,
  `Papers.arxiv_2409_03682.oneStepGD`, `Papers.arxiv_2409_03682.foMAMLGrad`,
  `Papers.arxiv_2409_03682.reptileGrad`.
* `Papers.arxiv_2409_03682.innerObj`, `Papers.arxiv_2409_03682.perturbedInnerObj`,
  `Papers.arxiv_2409_03682.innerObj_add_smul_eq`,
  `Papers.arxiv_2409_03682.esPerturbation_isMinOn_iff`.
* `Papers.arxiv_2409_03682.existsUnique_isMinOn_of_strongConvexOn_continuous`,
  `Papers.arxiv_2409_03682.isMinOn_quadratic_growth_of_strongConvexOn`,
  `Papers.arxiv_2409_03682.isMinOn_univ_iff_gradient_eq_zero`.
* `Papers.arxiv_2409_03682.innerSol`, `Papers.arxiv_2409_03682.perturbedSol`,
  `Papers.arxiv_2409_03682.perturbedSol_linear_test_eq`,
  `Papers.arxiv_2409_03682.bmamlTaskObj`, `Papers.arxiv_2409_03682.bmamlObj`.
* `Papers.arxiv_2409_03682.forwardApprox`, `Papers.arxiv_2409_03682.symmetricApprox`,
  `Papers.arxiv_2409_03682.IsApproxPerturbedSol`,
  `Papers.arxiv_2409_03682.IsStochasticApproxPerturbedSol`,
  `Papers.arxiv_2409_03682.inexactForwardEst`, `Papers.arxiv_2409_03682.inexactSymmetricEst`,
  `Papers.arxiv_2409_03682.miniBatchGradEst`.
* `Papers.arxiv_2409_03682.TrainRegularity`, `Papers.arxiv_2409_03682.TrainHigherRegularity`,
  `Papers.arxiv_2409_03682.TestRegularity`, `Papers.arxiv_2409_03682.TestHigherRegularity`,
  `Papers.arxiv_2409_03682.IsInnerStronglyConvex`,
  `Papers.arxiv_2409_03682.HasTaskSimilarity`,
  `Papers.arxiv_2409_03682.HasBoundedGradVariance`,
  `Papers.arxiv_2409_03682.outerTaskVariance`,
  `Papers.arxiv_2409_03682.TrainRegularity.isInnerStronglyConvex_of_lt`,
  `Papers.arxiv_2409_03682.perturbedInnerObj_strongConvexOn`.

## Source correspondence

* `arXiv:2409.03682v1`, Section 3.1–3.2 (`eq:MAMLobjective`, `eq:maml_gd`, `eq:FOMAML`,
  `eq:Reptile`): `vanillaMAMLTaskObj`, `vanillaMAMLObj`, `oneStepGD`, `foMAMLGrad`, `reptileGrad`.
* `arXiv:2409.03682v1`, Section 3.3–3.4 (`eq:OuterBMAML`, `eq:InnerBMAML`, `ES_perturbation`):
  `innerObj`, `innerSol`, `bmamlTaskObj`, `bmamlObj`, `esPerturbation_isMinOn_iff`.
* `arXiv:2409.03682v1`, Section 4 (`eq:Perturbed`, `eq:FApprox`, `eq:SApprox`, `eq:ApproxSol`,
  `alg:FOBMAML`): `perturbedInnerObj`, `perturbedSol`, `perturbedSol_linear_test_eq`,
  `forwardApprox`, `symmetricApprox`, `IsApproxPerturbedSol`, `IsStochasticApproxPerturbedSol`,
  `inexactForwardEst`, `inexactSymmetricEst`, `miniBatchGradEst`.
* `arXiv:2409.03682v1`, Section 5.1 & 5.3 (`assumption1`, `assumption1_sym`, `assumption2`,
  `assumption3`, `assumption4`, `assumption5`): `TrainRegularity`, `TrainHigherRegularity`,
  `TestRegularity`, `TestHigherRegularity`, `IsInnerStronglyConvex`,
  `strongConvexOn_add_half_norm_sq_iff_isInnerStronglyConvex`, `HasTaskSimilarity`,
  `HasBoundedGradVariance`, `outerTaskVariance`, `TrainRegularity.isInnerStronglyConvex_of_lt`,
  `perturbedInnerObj_strongConvexOn`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_03682

open Filter Function MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Vanilla MAML, One-Step Gradient Descent, FO-MAML, and Reptile -/

section VanillaMAML
variable {H : Type*}

/-- Per-task vanilla MAML objective `θ ↦ f (alg θ)` evaluating test loss `f` after applying an
inner adaptation map `alg`. -/
def vanillaMAMLTaskObj (f : H → ℝ) (alg : H → H) (θ : H) : ℝ := f (alg θ)
theorem vanillaMAMLTaskObj_def (f : H → ℝ) (alg : H → H) :
    vanillaMAMLTaskObj f alg = fun θ ↦ f (alg θ) := by rfl
@[simp, grind =] theorem vanillaMAMLTaskObj_apply (f : H → ℝ) (alg : H → H) (θ : H) :
    vanillaMAMLTaskObj f alg θ = f (alg θ) := by rfl

/-- Empirical `M`-task vanilla MAML outer objective averaging `vanillaMAMLTaskObj`. -/
noncomputable def vanillaMAMLObj {M : ℕ} (f : Fin M → H → ℝ) (alg : Fin M → H → H) (θ : H) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, vanillaMAMLTaskObj (f i) (alg i) θ
theorem vanillaMAMLObj_def {M : ℕ} (f : Fin M → H → ℝ) (alg : Fin M → H → H) :
    vanillaMAMLObj f alg =
      fun θ ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, vanillaMAMLTaskObj (f i) (alg i) θ := by rfl
@[simp, grind =] theorem vanillaMAMLObj_apply {M : ℕ} (f : Fin M → H → ℝ) (alg : Fin M → H → H)
    (θ : H) : vanillaMAMLObj f alg θ =
      (M : ℝ)⁻¹ * ∑ i : Fin M, vanillaMAMLTaskObj (f i) (alg i) θ := by rfl

end VanillaMAML

section HeuristicFirstOrder
variable {H : Type*}

section Hilbert
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single-step gradient descent inner adaptation map `θ ↦ θ - α • gradient fHat θ`. -/
noncomputable def oneStepGD (fHat : H → ℝ) (α : ℝ) (θ : H) : H := θ - α • gradient fHat θ
theorem oneStepGD_def (fHat : H → ℝ) (α : ℝ) :
    oneStepGD fHat α = fun θ ↦ θ - α • gradient fHat θ := by rfl
@[simp, grind =] theorem oneStepGD_apply (fHat : H → ℝ) (α : ℝ) (θ : H) :
    oneStepGD fHat α θ = θ - α • gradient fHat θ := by rfl

/-- First-Order MAML (FO-MAML) meta-gradient approximation omitting the inner map Jacobian. -/
noncomputable def foMAMLGrad {M : ℕ} (f : Fin M → H → ℝ) (φ : Fin M → H → H) (θ : H) : H :=
  (M : ℝ)⁻¹ • ∑ i : Fin M, gradient (f i) (φ i θ)
theorem foMAMLGrad_def {M : ℕ} (f : Fin M → H → ℝ) (φ : Fin M → H → H) :
    foMAMLGrad f φ = fun θ ↦ (M : ℝ)⁻¹ • ∑ i : Fin M, gradient (f i) (φ i θ) := by rfl
@[simp, grind =] theorem foMAMLGrad_apply {M : ℕ} (f : Fin M → H → ℝ) (φ : Fin M → H → H)
    (θ : H) : foMAMLGrad f φ θ = (M : ℝ)⁻¹ • ∑ i : Fin M, gradient (f i) (φ i θ) := by rfl

end Hilbert

section Module
variable [AddCommGroup H] [Module ℝ H]

/-- Reptile meta-gradient direction averaging `(θ - φ i θ) / (K * α)` across `M` tasks. -/
noncomputable def reptileGrad {M : ℕ} (φ : Fin M → H → H) (K : ℕ) (α : ℝ) (θ : H) : H :=
  (M : ℝ)⁻¹ • ∑ i : Fin M, ((K : ℝ) * α)⁻¹ • (θ - φ i θ)
theorem reptileGrad_def {M : ℕ} (φ : Fin M → H → H) (K : ℕ) (α : ℝ) :
    reptileGrad φ K α = fun θ ↦ (M : ℝ)⁻¹ • ∑ i : Fin M, ((K : ℝ) * α)⁻¹ • (θ - φ i θ) := by rfl
@[simp, grind =] theorem reptileGrad_apply {M : ℕ} (φ : Fin M → H → H) (K : ℕ) (α : ℝ) (θ : H) :
    reptileGrad φ K α θ = (M : ℝ)⁻¹ • ∑ i : Fin M, ((K : ℝ) * α)⁻¹ • (θ - φ i θ) := by rfl

end Module
end HeuristicFirstOrder

/-! ### Proximal Inner and Perturbed Objectives, Gradients, and ES-MAML Perturbation Identity -/

section InnerObjectives
variable {H : Type*} [NormedAddCommGroup H]

/-- Proximal bi-level inner training objective `φ ↦ fHat φ + (lam / 2) * ‖φ - θ‖ ^ 2`. -/
noncomputable def innerObj (fHat : H → ℝ) (lam : ℝ) (θ φ : H) : ℝ :=
  fHat φ + (lam / 2) * ‖φ - θ‖ ^ 2
theorem innerObj_def (fHat : H → ℝ) (lam : ℝ) (θ : H) :
    innerObj fHat lam θ = fun φ ↦ fHat φ + (lam / 2) * ‖φ - θ‖ ^ 2 := by rfl
@[simp, grind =] theorem innerObj_apply (fHat : H → ℝ) (lam : ℝ) (θ φ : H) :
    innerObj fHat lam θ φ = fHat φ + (lam / 2) * ‖φ - θ‖ ^ 2 := by rfl

/-- Perturbed bi-level inner objective `φ ↦ ν * f φ + fHat φ + (lam / 2) * ‖φ - θ‖ ^ 2`. -/
noncomputable def perturbedInnerObj (f fHat : H → ℝ) (lam ν : ℝ) (θ φ : H) : ℝ :=
  ν * f φ + fHat φ + (lam / 2) * ‖φ - θ‖ ^ 2
theorem perturbedInnerObj_def (f fHat : H → ℝ) (lam ν : ℝ) (θ : H) :
    perturbedInnerObj f fHat lam ν θ =
      fun φ ↦ ν * f φ + fHat φ + (lam / 2) * ‖φ - θ‖ ^ 2 := by rfl
@[simp, grind =] theorem perturbedInnerObj_apply (f fHat : H → ℝ) (lam ν : ℝ) (θ φ : H) :
    perturbedInnerObj f fHat lam ν θ φ = ν * f φ + fHat φ + (lam / 2) * ‖φ - θ‖ ^ 2 := by rfl
@[simp, grind =] theorem perturbedInnerObj_zero (f fHat : H → ℝ) (lam : ℝ) (θ : H) :
    perturbedInnerObj f fHat lam 0 θ = innerObj fHat lam θ := by ext φ; simp
/-- Pointwise reduction of `perturbedInnerObj` at `ν = 0` to `innerObj`. -/
theorem perturbedInnerObj_zero_apply (f fHat : H → ℝ) (lam : ℝ) (θ φ : H) :
    perturbedInnerObj f fHat lam 0 θ φ = innerObj fHat lam θ φ := by simp

end InnerObjectives

section InnerIdentities
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Algebraic expansion of `innerObj` under a prior shift `θ + ν • g`, separating the linear
inner perturbation `-ν * lam * ⟪g, φ⟫_ℝ` from terms constant in `φ`. -/
theorem innerObj_add_smul_eq (fHat : H → ℝ) (lam ν : ℝ) (θ g φ : H) :
    innerObj fHat lam (θ + ν • g) φ =
      (-ν * lam * ⟪g, φ⟫_ℝ + fHat φ + (lam / 2) * ‖φ - θ‖ ^ 2) +
        (ν * lam * ⟪g, θ⟫_ℝ + (lam * ν ^ 2 / 2) * ‖g‖ ^ 2) := by
  have hsub : φ - (θ + ν • g) = (φ - θ) - ν • g := sub_add_eq_sub_sub φ θ (ν • g)
  simp only [innerObj_apply, hsub, norm_sub_sq_real, inner_smul_right, inner_sub_left,
    real_inner_comm _ g, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Minimizing `innerObj fHat lam (θ + ν • g)` over `H` is equivalent to minimizing the linearly
perturbed inner objective `φ ↦ -ν * lam * ⟪g, φ⟫_ℝ + fHat φ + (lam / 2) * ‖φ - θ‖ ^ 2`. -/
theorem esPerturbation_isMinOn_iff (fHat : H → ℝ) (lam ν : ℝ) (θ g φStar : H) :
    IsMinOn (innerObj fHat lam (θ + ν • g)) univ φStar ↔
      IsMinOn (fun φ ↦ -ν * lam * ⟪g, φ⟫_ℝ + fHat φ + (lam / 2) * ‖φ - θ‖ ^ 2) univ φStar := by
  simp only [isMinOn_iff, mem_univ, forall_const]
  refine forall_congr' fun φ ↦ ?_
  rw [innerObj_add_smul_eq, innerObj_add_smul_eq, add_le_add_iff_right]

section Complete
variable [CompleteSpace H]

private lemma hasGradientAt_const_mul {g : H → ℝ} {g' : H} (c : ℝ) (φ : H)
    (hg : HasGradientAt g g' φ) : HasGradientAt (fun z : H ↦ c * g z) (c • g') φ := by
  simpa [Function.comp_def] using ((hasDerivAt_id (g φ)).const_mul c).comp_hasGradientAt hg

private lemma hasGradientAt_proximal_term (lam : ℝ) (θ φ : H) :
    HasGradientAt (fun z : H ↦ (lam / 2) * ‖z - θ‖ ^ 2) (lam • (φ - θ)) φ := by
  have hnorm := hasGradientAt_const_mul (lam / 2) φ (TauCeti.hasGradientAt_norm_sq_sub θ φ)
  have hvec : (lam / 2 : ℝ) • (2 : ℝ) • (φ - θ) = lam • (φ - θ) := by rw [smul_smul]; ring_nf
  rwa [hvec] at hnorm

/-- Gradient characterization for `innerObj fHat lam θ` at a point `φ`. -/
theorem hasGradientAt_innerObj {fHat : H → ℝ} {gHat : H} (lam : ℝ) (θ φ : H)
    (hfHat : HasGradientAt fHat gHat φ) :
    HasGradientAt (innerObj fHat lam θ) (gHat + lam • (φ - θ)) φ := by
  rw [innerObj_def, hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hfHat).add
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_proximal_term lam θ φ))

/-- Formula for `gradient (innerObj fHat lam θ) φ` when `fHat` is differentiable at `φ`. -/
theorem gradient_innerObj {fHat : H → ℝ} (lam : ℝ) (θ φ : H) (hfHat : DifferentiableAt ℝ fHat φ) :
    gradient (innerObj fHat lam θ) φ = gradient fHat φ + lam • (φ - θ) :=
  (hasGradientAt_innerObj lam θ φ hfHat.hasGradientAt).gradient

/-- Gradient characterization for `perturbedInnerObj f fHat lam ν θ` at a point `φ`. -/
theorem hasGradientAt_perturbedInnerObj {f fHat : H → ℝ} {gf gHat : H} (lam ν : ℝ) (θ φ : H)
    (hf : HasGradientAt f gf φ) (hfHat : HasGradientAt fHat gHat φ) :
    HasGradientAt (perturbedInnerObj f fHat lam ν θ) (ν • gf + gHat + lam • (φ - θ)) φ := by
  rw [perturbedInnerObj_def, hasGradientAt_iff_hasFDerivAt, map_add, map_add]
  exact ((hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_const_mul ν φ hf)).add
    (hasGradientAt_iff_hasFDerivAt.mp hfHat)).add
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_proximal_term lam θ φ))

/-- Formula for `gradient (perturbedInnerObj f fHat lam ν θ) φ` when `f` and `fHat` are
differentiable at `φ`. -/
theorem gradient_perturbedInnerObj {f fHat : H → ℝ} (lam ν : ℝ) (θ φ : H)
    (hf : DifferentiableAt ℝ f φ) (hfHat : DifferentiableAt ℝ fHat φ) :
    gradient (perturbedInnerObj f fHat lam ν θ) φ =
      ν • gradient f φ + gradient fHat φ + lam • (φ - θ) :=
  (hasGradientAt_perturbedInnerObj lam ν θ φ hf.hasGradientAt hfHat.hasGradientAt).gradient

end Complete
end InnerIdentities

/-! ### Global Minimizers of Strongly Convex Functions on Complete Spaces -/

section StrongConvexMinimization

private lemma convexOn_of_strongConvexOn_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} {μ : ℝ} {ψ : E → ℝ} (hμ : 0 ≤ μ)
    (hconv : StrongConvexOn s μ ψ) : ConvexOn ℝ s ψ :=
  hconv.convexOn fun r ↦ mul_nonneg (div_nonneg hμ zero_le_two) (sq_nonneg r)

private lemma midpoint_le_of_strongConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} {ψ : E → ℝ} (hconv : StrongConvexOn univ μ ψ) (x y : E) :
    ψ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ≤
      (1 / 2) * ψ x + (1 / 2) * ψ y - (μ / 8) * ‖x - y‖ ^ 2 := by
  have ⟨_, hsc⟩ := hconv
  have h := hsc (mem_univ x) (mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h; linarith

private lemma bddBelow_range_of_strongConvexOn_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} {ψ : E → ℝ} (hμ : 0 < μ) (hconv : StrongConvexOn univ μ ψ)
    (hcont : Continuous ψ) : BddBelow (range ψ) := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : E))) 1 zero_lt_one
  set r : ℝ := δ / 2 with hr_def
  have hr_pos : 0 < r := half_pos hδ_pos
  have hball : ∀ z : E, ‖z‖ ≤ r → ψ 0 - 1 ≤ ψ z := fun z hz ↦ by
    have hlt : dist z 0 < δ := by rw [dist_zero_right]; linarith [hr_def]
    linarith [abs_lt.mp (Real.dist_eq (ψ z) (ψ 0) ▸ hδ hlt)]
  have hlin : ∀ z : E, ψ 0 - 1 - ‖z‖ / r ≤ ψ z := fun z ↦ by
    by_cases hz : ‖z‖ ≤ r
    · linarith [hball z hz, div_nonneg (norm_nonneg z) hr_pos.le]
    · push Not at hz
      have hnz : ‖z‖ ≠ 0 := ne_of_gt (hr_pos.trans hz)
      set t : ℝ := r / ‖z‖
      have ht_pos : 0 < t := div_pos hr_pos (hr_pos.trans hz)
      have ht_lt : t < 1 := (div_lt_one (hr_pos.trans hz)).mpr hz
      have ⟨_, hcvx_fn⟩ := convexOn_of_strongConvexOn_nonneg hμ.le hconv
      have hcvx := hcvx_fn (mem_univ (0 : E)) (mem_univ z)
        (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
      simp only [smul_zero, zero_add, smul_eq_mul] at hcvx
      have hnorm_tz : ‖t • z‖ ≤ r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, div_mul_cancel₀ r hnz]
      have hdiv : ψ 0 - ψ z ≤ 1 / t :=
        (le_div_iff₀' ht_pos).mpr (by linarith [hball (t • z) hnorm_tz])
      have hinv : 1 / t = ‖z‖ / r := by simp [t]
      linarith
  refine ⟨ψ 0 - 2 - 1 / (μ * r ^ 2), ?_⟩
  rintro _ ⟨x, rfl⟩
  have hmid := midpoint_le_of_strongConvexOn hconv x 0
  simp only [smul_zero, add_zero, sub_zero] at hmid
  have hlin_half := hlin ((1 / 2 : ℝ) • x)
  have hnorm_half : ‖(1 / 2 : ℝ) • x‖ / r = ‖x‖ / (2 * r) := by
    rw [norm_smul, Real.norm_eq_abs]; norm_num; ring
  rw [hnorm_half] at hlin_half
  have hmr_pos : 0 < μ * r ^ 2 := mul_pos hμ (sq_pos_of_pos hr_pos)
  have hsq : 0 ≤ ((μ * r) * ‖x‖ - 2) ^ 2 / (8 * (μ * r ^ 2)) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have hident : ((μ * r) * ‖x‖ - 2) ^ 2 / (8 * (μ * r ^ 2)) =
      (μ / 8) * ‖x‖ ^ 2 - ‖x‖ / (2 * r) + (1 / 2) * (1 / (μ * r ^ 2)) := by
    field_simp [hmr_pos.ne', hr_pos.ne', hμ.ne']; ring
  linarith

/-- Every continuous `μ`-strongly convex functional (`0 < μ`) on a complete real normed space
admits a unique global minimizer. -/
theorem existsUnique_isMinOn_of_strongConvexOn_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : ℝ} {ψ : E → ℝ} (hμ : 0 < μ)
    (hconv : StrongConvexOn univ μ ψ) (hcont : Continuous ψ) :
    ∃! φStar : E, IsMinOn ψ univ φStar := by
  have hbdd : BddBelow (range ψ) := bddBelow_range_of_strongConvexOn_continuous hμ hconv hcont
  have hne : (range ψ).Nonempty := ⟨ψ 0, 0, rfl⟩
  set m : ℝ := sInf (range ψ)
  have hm_le : ∀ z : E, m ≤ ψ z := fun z ↦ csInf_le hbdd ⟨z, rfl⟩
  have hex : ∀ n : ℕ, ∃ z : E, ψ z < m + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos_n : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right m hpos_n)
    exact ⟨z, hz⟩
  choose u hu using hex
  have hcauchy : CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ ↦ Real.sqrt (8 / (μ * ((N : ℝ) + 1)))) ?_ ?_
    · intro k l N hNk hNl
      have hpos_N : 0 < (N : ℝ) + 1 := by positivity
      have hmid := midpoint_le_of_strongConvexOn hconv (u k) (u l)
      have hm_mid := hm_le ((1 / 2 : ℝ) • u k + (1 / 2 : ℝ) • u l)
      have hk : ψ (u k) ≤ m + 1 / ((N : ℝ) + 1) := by
        have hle : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hNk 1
        exact (hu k).le.trans (add_le_add_right (one_div_le_one_div_of_le hpos_N hle) m)
      have hl : ψ (u l) ≤ m + 1 / ((N : ℝ) + 1) := by
        have hle : (N : ℝ) + 1 ≤ (l : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hNl 1
        exact (hu l).le.trans (add_le_add_right (one_div_le_one_div_of_le hpos_N hle) m)
      have hsq_bound : (μ / 8) * ‖u k - u l‖ ^ 2 ≤ 1 / ((N : ℝ) + 1) := by linarith
      have hnorm_sq : ‖u k - u l‖ ^ 2 ≤ 8 / (μ * ((N : ℝ) + 1)) := by
        rw [le_div_iff₀ (mul_pos hμ hpos_N)]
        have hmul := mul_le_mul_of_nonneg_right hsq_bound
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hpos_N.le)
        have hring : (μ / 8) * ‖u k - u l‖ ^ 2 * (8 * ((N : ℝ) + 1)) =
            ‖u k - u l‖ ^ 2 * (μ * ((N : ℝ) + 1)) := by ring
        have hring2 : 1 / ((N : ℝ) + 1) * (8 * ((N : ℝ) + 1)) = 8 := by field_simp [hpos_N.ne']
        linarith
      rw [dist_eq_norm]; exact Real.le_sqrt_of_sq_le hnorm_sq
    · have h1 : Tendsto (fun N : ℕ ↦ μ * ((N : ℝ) + 1)) atTop atTop :=
        Tendsto.const_mul_atTop hμ (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h0 : Tendsto (fun N : ℕ ↦ 8 / (μ * ((N : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h1.inv_tendsto_atTop
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp h0
  obtain ⟨φStar, hφStar⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hupper : Tendsto (fun n : ℕ ↦ m + 1 / ((n : ℝ) + 1)) atTop (𝓝 m) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := m)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hψ_le_m : ψ φStar ≤ m := le_of_tendsto_of_tendsto ((hcont.tendsto φStar).comp hφStar)
    hupper (Eventually.of_forall fun n ↦ (hu n).le)
  have hmin : IsMinOn ψ univ φStar := by rw [isMinOn_iff]; exact fun y _ ↦ hψ_le_m.trans (hm_le y)
  refine ⟨φStar, hmin, fun φ' hφ' ↦ ?_⟩
  have hmid := midpoint_le_of_strongConvexOn hconv φ' φStar
  have h1 : ψ φStar ≤ ψ ((1 / 2 : ℝ) • φ' + (1 / 2 : ℝ) • φStar) := hmin (mem_univ _)
  have h2 : ψ φStar ≤ ψ φ' := hmin (mem_univ _)
  have h3 : ψ φ' ≤ ψ φStar := hφ' (mem_univ _)
  have hsq_nonpos : ‖φ' - φStar‖ ^ 2 ≤ 0 := by nlinarith
  have hsq_zero : ‖φ' - φStar‖ ^ 2 = 0 := le_antisymm hsq_nonpos (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))

/-- Every differentiable `μ`-strongly convex functional (`0 < μ`) on a complete real normed space
admits a unique global minimizer. -/
theorem existsUnique_isMinOn_of_strongConvexOn_differentiable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : ℝ} {ψ : E → ℝ} (hμ : 0 < μ)
    (hconv : StrongConvexOn univ μ ψ) (hdiff : Differentiable ℝ ψ) :
    ∃! φStar : E, IsMinOn ψ univ φStar :=
  existsUnique_isMinOn_of_strongConvexOn_continuous hμ hconv hdiff.continuous

/-- Quadratic growth of a `μ`-strongly convex functional around any global minimizer on `univ`. -/
theorem isMinOn_quadratic_growth_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : ℝ} {ψ : E → ℝ} {φStar : E} (hconv : StrongConvexOn univ μ ψ)
    (hmin : IsMinOn ψ univ φStar) (y : E) :
    ψ φStar + (μ / 2) * ‖y - φStar‖ ^ 2 ≤ ψ y := by
  by_contra hlt; push Not at hlt
  set δ : ℝ := ψ φStar + (μ / 2) * ‖y - φStar‖ ^ 2 - ψ y with hδ_def
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  set M : ℝ := |μ| * ‖y - φStar‖ ^ 2 + 1 with hM_def
  have hM_pos : 0 < M := by positivity
  set t : ℝ := min (1 / 2) (δ / (2 * M))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ⟨_, hsc⟩ := hconv
  have hcvx := hsc (mem_univ φStar) (mem_univ y)
    (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul, norm_sub_rev φStar y] at hcvx
  have hmin_pt : ψ φStar ≤ ψ ((1 - t) • φStar + t • y) := hmin (mem_univ _)
  have hdiv : (1 - t) * (μ / 2) * ‖y - φStar‖ ^ 2 ≤ ψ y - ψ φStar := by
    have hmul : t * (ψ φStar + (1 - t) * (μ / 2) * ‖y - φStar‖ ^ 2 - ψ y) ≤ 0 := by linarith
    linarith [nonpos_of_mul_nonpos_right hmul ht_pos]
  have herr : t * (μ / 2) * ‖y - φStar‖ ^ 2 ≤ t * (M / 2) := by
    have habs : (μ / 2) * ‖y - φStar‖ ^ 2 ≤ M / 2 := by
      have h1 : (μ / 2) * ‖y - φStar‖ ^ 2 ≤ (|μ| / 2) * ‖y - φStar‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self μ]) (sq_nonneg _)
      linarith [hM_def]
    linarith [mul_le_mul_of_nonneg_left habs ht_pos.le]
  have htM : t * (M / 2) ≤ δ / 4 := by
    have hmul := mul_le_mul_of_nonneg_right
      (min_le_right (1 / 2) (δ / (2 * M))) (half_pos hM_pos).le
    have hsimp : δ / (2 * M) * (M / 2) = δ / 4 := by field_simp [hM_pos.ne']; ring
    linarith
  have hexpand : (1 - t) * (μ / 2) * ‖y - φStar‖ ^ 2 =
      (μ / 2) * ‖y - φStar‖ ^ 2 - t * (μ / 2) * ‖y - φStar‖ ^ 2 := by ring
  linarith [hδ_def, hexpand]

/-- First-order optimality characterization of global minimizers for differentiable convex
functions on a complete real Hilbert space. -/
theorem isMinOn_univ_iff_gradient_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ψ : H → ℝ} (hconv : ConvexOn ℝ univ ψ)
    (hdiff : Differentiable ℝ ψ) (φ : H) :
    IsMinOn ψ univ φ ↔ gradient ψ φ = 0 := by
  refine ⟨fun hmin ↦ TauCeti.gradient_eq_zero_iff.mpr (hmin.isLocalMin univ_mem).fderiv_eq_zero,
    fun hgrad ↦ isMinOn_iff.mpr fun y _ ↦ ?_⟩
  have hsc : StrongConvexOn univ 0 ψ := strongConvexOn_zero.mpr hconv
  have hineq := hsc.add_add_le_of_hasFDerivWithinAt (mem_univ φ) (mem_univ y)
    (hdiff φ).hasFDerivAt.hasFDerivWithinAt
  simpa [TauCeti.gradient_eq_zero_iff.mp hgrad] using hineq

end StrongConvexMinimization

/-! ### Canonical Inner and Perturbed Solution Maps, Outer Objectives, and Estimators -/

section SolutionMapsAndEstimators

private lemma dite_existsUnique_congr {α : Type*} {P Q : α → Prop} (z : α) (hPQ : P = Q) :
    @dite α (∃! x, P x) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ z) =
      @dite α (∃! x, Q x) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ z) := by
  subst hPQ; rfl

section Normed
variable {H : Type*} [NormedAddCommGroup H]

/-- Canonical solution map `θ ↦ φStar(θ)` selecting the unique global minimizer of
`innerObj fHat lam θ` when it exists and `0` otherwise. -/
noncomputable def innerSol (fHat : H → ℝ) (lam : ℝ) (θ : H) : H :=
  @dite H (∃! φ : H, IsMinOn (innerObj fHat lam θ) univ φ) (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)
theorem innerSol_def (fHat : H → ℝ) (lam : ℝ) (θ : H) :
    innerSol fHat lam θ = @dite H (∃! φ : H, IsMinOn (innerObj fHat lam θ) univ φ)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Optimality of `innerSol fHat lam θ` when a unique global minimizer exists. -/
theorem innerSol_isMinOn {fHat : H → ℝ} {lam : ℝ} {θ : H}
    (h : ∃! φ : H, IsMinOn (innerObj fHat lam θ) univ φ) :
    IsMinOn (innerObj fHat lam θ) univ (innerSol fHat lam θ) := by
  simp only [innerSol_def, h, ↓reduceDIte]; exact h.choose_spec.1

/-- Uniqueness characterization of `innerSol fHat lam θ` from `IsMinOn`. -/
theorem innerSol_eq_of_isMinOn {fHat : H → ℝ} {lam : ℝ} {θ φ : H}
    (h : ∃! z : H, IsMinOn (innerObj fHat lam θ) univ z)
    (hφ : IsMinOn (innerObj fHat lam θ) univ φ) : innerSol fHat lam θ = φ :=
  h.unique (innerSol_isMinOn h) hφ

/-- Equivalence between `φ = innerSol fHat lam θ` and global optimality under uniqueness. -/
theorem eq_innerSol_iff_isMinOn {fHat : H → ℝ} {lam : ℝ} {θ φ : H}
    (h : ∃! z : H, IsMinOn (innerObj fHat lam θ) univ z) :
    φ = innerSol fHat lam θ ↔ IsMinOn (innerObj fHat lam θ) univ φ :=
  ⟨fun hEq ↦ hEq ▸ innerSol_isMinOn h, fun hφ ↦ (innerSol_eq_of_isMinOn h hφ).symm⟩

/-- Canonical perturbed solution map `(ν, θ) ↦ φStar_{ν}(θ)` selecting the unique global minimizer
of `perturbedInnerObj f fHat lam ν θ` when it exists and `0` otherwise. -/
noncomputable def perturbedSol (f fHat : H → ℝ) (lam ν : ℝ) (θ : H) : H :=
  @dite H (∃! φ : H, IsMinOn (perturbedInnerObj f fHat lam ν θ) univ φ)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)
theorem perturbedSol_def (f fHat : H → ℝ) (lam ν : ℝ) (θ : H) :
    perturbedSol f fHat lam ν θ =
      @dite H (∃! φ : H, IsMinOn (perturbedInnerObj f fHat lam ν θ) univ φ)
        (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl

/-- Optimality of `perturbedSol f fHat lam ν θ` when a unique global minimizer exists. -/
theorem perturbedSol_isMinOn {f fHat : H → ℝ} {lam ν : ℝ} {θ : H}
    (h : ∃! φ : H, IsMinOn (perturbedInnerObj f fHat lam ν θ) univ φ) :
    IsMinOn (perturbedInnerObj f fHat lam ν θ) univ (perturbedSol f fHat lam ν θ) := by
  simp only [perturbedSol_def, h, ↓reduceDIte]; exact h.choose_spec.1

/-- Uniqueness characterization of `perturbedSol f fHat lam ν θ` from `IsMinOn`. -/
theorem perturbedSol_eq_of_isMinOn {f fHat : H → ℝ} {lam ν : ℝ} {θ φ : H}
    (h : ∃! z : H, IsMinOn (perturbedInnerObj f fHat lam ν θ) univ z)
    (hφ : IsMinOn (perturbedInnerObj f fHat lam ν θ) univ φ) :
    perturbedSol f fHat lam ν θ = φ :=
  h.unique (perturbedSol_isMinOn h) hφ

/-- Equivalence between `φ = perturbedSol f fHat lam ν θ` and global optimality. -/
theorem eq_perturbedSol_iff_isMinOn {f fHat : H → ℝ} {lam ν : ℝ} {θ φ : H}
    (h : ∃! z : H, IsMinOn (perturbedInnerObj f fHat lam ν θ) univ z) :
    φ = perturbedSol f fHat lam ν θ ↔ IsMinOn (perturbedInnerObj f fHat lam ν θ) univ φ :=
  ⟨fun hEq ↦ hEq ▸ perturbedSol_isMinOn h, fun hφ ↦ (perturbedSol_eq_of_isMinOn h hφ).symm⟩

@[simp, grind =] theorem perturbedSol_zero (f fHat : H → ℝ) (lam : ℝ) (θ : H) :
    perturbedSol f fHat lam 0 θ = innerSol fHat lam θ := by
  rw [perturbedSol_def, innerSol_def]; exact dite_existsUnique_congr 0 (by simp)

/-- Per-task Bi-Level MAML (B-MAML) outer objective `θ ↦ f (innerSol fHat lam θ)`. -/
noncomputable def bmamlTaskObj (f fHat : H → ℝ) (lam : ℝ) (θ : H) : ℝ := f (innerSol fHat lam θ)
theorem bmamlTaskObj_def (f fHat : H → ℝ) (lam : ℝ) :
    bmamlTaskObj f fHat lam = fun θ ↦ f (innerSol fHat lam θ) := by rfl
@[simp, grind =] theorem bmamlTaskObj_apply (f fHat : H → ℝ) (lam : ℝ) (θ : H) :
    bmamlTaskObj f fHat lam θ = f (innerSol fHat lam θ) := by rfl

/-- Empirical `M`-task B-MAML outer objective averaging `bmamlTaskObj` across tasks. -/
noncomputable def bmamlObj {M : ℕ} (f fHat : Fin M → H → ℝ) (lam : ℝ) (θ : H) : ℝ :=
  (M : ℝ)⁻¹ * ∑ i : Fin M, bmamlTaskObj (f i) (fHat i) lam θ
theorem bmamlObj_def {M : ℕ} (f fHat : Fin M → H → ℝ) (lam : ℝ) :
    bmamlObj f fHat lam = fun θ ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, bmamlTaskObj (f i) (fHat i) lam θ := by
  rfl
@[simp, grind =] theorem bmamlObj_apply {M : ℕ} (f fHat : Fin M → H → ℝ) (lam : ℝ) (θ : H) :
    bmamlObj f fHat lam θ = (M : ℝ)⁻¹ * ∑ i : Fin M, bmamlTaskObj (f i) (fHat i) lam θ := by rfl

/-- Deterministic `δ`-accuracy condition `‖φTilde - perturbedSol f fHat lam ν θ‖ ≤ δ`. -/
def IsApproxPerturbedSol (f fHat : H → ℝ) (lam ν δ : ℝ) (θ φTilde : H) : Prop :=
  ‖φTilde - perturbedSol f fHat lam ν θ‖ ≤ δ
theorem isApproxPerturbedSol_def (f fHat : H → ℝ) (lam ν δ : ℝ) (θ φTilde : H) :
    IsApproxPerturbedSol f fHat lam ν δ θ φTilde =
      (‖φTilde - perturbedSol f fHat lam ν θ‖ ≤ δ) := by rfl
@[simp, grind =] theorem isApproxPerturbedSol_iff (f fHat : H → ℝ) (lam ν δ : ℝ)
    (θ φTilde : H) : IsApproxPerturbedSol f fHat lam ν δ θ φTilde ↔
      ‖φTilde - perturbedSol f fHat lam ν θ‖ ≤ δ := by rfl

/-- Stochastic `δ`-accuracy condition requiring integrable error bounded in expectation by `δ`. -/
def IsStochasticApproxPerturbedSol {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f fHat : H → ℝ) (lam ν δ : ℝ) (θ : H) (φTilde : Ω → H) : Prop :=
  Integrable (fun ω ↦ ‖φTilde ω - perturbedSol f fHat lam ν θ‖) μ ∧
    (∫ ω, ‖φTilde ω - perturbedSol f fHat lam ν θ‖ ∂μ) ≤ δ
theorem isStochasticApproxPerturbedSol_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f fHat : H → ℝ) (lam ν δ : ℝ) (θ : H) (φTilde : Ω → H) :
    IsStochasticApproxPerturbedSol μ f fHat lam ν δ θ φTilde =
      (Integrable (fun ω ↦ ‖φTilde ω - perturbedSol f fHat lam ν θ‖) μ ∧
        (∫ ω, ‖φTilde ω - perturbedSol f fHat lam ν θ‖ ∂μ) ≤ δ) := by rfl
@[simp, grind =] theorem isStochasticApproxPerturbedSol_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f fHat : H → ℝ) (lam ν δ : ℝ) (θ : H) (φTilde : Ω → H) :
    IsStochasticApproxPerturbedSol μ f fHat lam ν δ θ φTilde ↔
      Integrable (fun ω ↦ ‖φTilde ω - perturbedSol f fHat lam ν θ‖) μ ∧
        (∫ ω, ‖φTilde ω - perturbedSol f fHat lam ν θ‖ ∂μ) ≤ δ := by rfl

end Normed

section InnerProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For an affine test loss `f φ = ⟪gf, φ⟫_ℝ + c` and `lam ≠ 0`, minimizing
`perturbedInnerObj f fHat lam ν θ` is equivalent to minimizing
`innerObj fHat lam (θ - (ν / lam) • gf)`. -/
theorem perturbedInnerObj_linear_test_isMinOn_iff {f fHat : H → ℝ} {gf : H} {c lam ν : ℝ}
    (θ φStar : H) (hf : ∀ φ : H, f φ = ⟪gf, φ⟫_ℝ + c) (hlam : lam ≠ 0) :
    IsMinOn (perturbedInnerObj f fHat lam ν θ) univ φStar ↔
      IsMinOn (innerObj fHat lam (θ - (ν / lam) • gf)) univ φStar := by
  have hshift : θ - (ν / lam) • gf = θ + ν • (-(lam⁻¹ • gf)) := by
    rw [smul_neg, smul_smul, sub_eq_add_neg, div_eq_mul_inv]
  rw [hshift, esPerturbation_isMinOn_iff]
  simp only [isMinOn_iff, mem_univ, forall_const]
  have hlin : ∀ φ : H, -ν * lam * ⟪-(lam⁻¹ • gf), φ⟫_ℝ = ν * ⟪gf, φ⟫_ℝ := fun φ ↦ by
    rw [inner_neg_left, real_inner_smul_left]; field_simp [hlam]
  exact forall_congr' fun φ ↦ by
    simp only [perturbedInnerObj_apply, hf, hlin]; constructor <;> intro h <;> linarith

/-- Linear test-loss shift identity: when `f φ = ⟪gf, φ⟫_ℝ + c` and `lam ≠ 0`, the perturbed
inner solution equals the unperturbed inner solution shifted along `-gf` by `ν / lam`. -/
theorem perturbedSol_linear_test_eq {f fHat : H → ℝ} {gf : H} {c lam ν : ℝ} (θ : H)
    (hf : ∀ φ : H, f φ = ⟪gf, φ⟫_ℝ + c) (hlam : lam ≠ 0) :
    perturbedSol f fHat lam ν θ = innerSol fHat lam (θ - (ν / lam) • gf) := by
  rw [perturbedSol_def, innerSol_def]
  exact dite_existsUnique_congr 0
    (funext fun φ ↦ propext (perturbedInnerObj_linear_test_isMinOn_iff θ φ hf hlam))

/-- Exact forward finite-difference meta-gradient estimator
`-lam • (ν⁻¹ • (perturbedSol f fHat lam ν θ - innerSol fHat lam θ))`. -/
noncomputable def forwardApprox (f fHat : H → ℝ) (lam ν : ℝ) (θ : H) : H :=
  -lam • (ν⁻¹ • (perturbedSol f fHat lam ν θ - innerSol fHat lam θ))
theorem forwardApprox_def (f fHat : H → ℝ) (lam ν : ℝ) :
    forwardApprox f fHat lam ν =
      fun θ ↦ -lam • (ν⁻¹ • (perturbedSol f fHat lam ν θ - innerSol fHat lam θ)) := by rfl
@[simp, grind =] theorem forwardApprox_apply (f fHat : H → ℝ) (lam ν : ℝ) (θ : H) :
    forwardApprox f fHat lam ν θ =
      -lam • (ν⁻¹ • (perturbedSol f fHat lam ν θ - innerSol fHat lam θ)) := by rfl

/-- Exact symmetric finite-difference meta-gradient estimator
`-lam • ((2 * ν)⁻¹ • (perturbedSol f fHat lam ν θ - perturbedSol f fHat lam (-ν) θ))`. -/
noncomputable def symmetricApprox (f fHat : H → ℝ) (lam ν : ℝ) (θ : H) : H :=
  -lam • ((2 * ν)⁻¹ • (perturbedSol f fHat lam ν θ - perturbedSol f fHat lam (-ν) θ))
theorem symmetricApprox_def (f fHat : H → ℝ) (lam ν : ℝ) :
    symmetricApprox f fHat lam ν = fun θ ↦
      -lam • ((2 * ν)⁻¹ •
        (perturbedSol f fHat lam ν θ - perturbedSol f fHat lam (-ν) θ)) := by rfl
@[simp, grind =] theorem symmetricApprox_apply (f fHat : H → ℝ) (lam ν : ℝ) (θ : H) :
    symmetricApprox f fHat lam ν θ =
      -lam • ((2 * ν)⁻¹ •
        (perturbedSol f fHat lam ν θ - perturbedSol f fHat lam (-ν) θ)) := by rfl

/-- Inexact forward finite-difference estimator from approximate solutions `φNu`, `φZero`. -/
noncomputable def inexactForwardEst (lam ν : ℝ) (φNu φZero : H) : H :=
  -lam • (ν⁻¹ • (φNu - φZero))
theorem inexactForwardEst_def (lam ν : ℝ) :
    inexactForwardEst (H := H) lam ν = fun φNu φZero ↦ -lam • (ν⁻¹ • (φNu - φZero)) := by rfl
@[simp, grind =] theorem inexactForwardEst_apply (lam ν : ℝ) (φNu φZero : H) :
    inexactForwardEst lam ν φNu φZero = -lam • (ν⁻¹ • (φNu - φZero)) := by rfl
/-- Evaluating `inexactForwardEst` at exact solutions recovers `forwardApprox`. -/
@[grind =] theorem inexactForwardEst_exact (f fHat : H → ℝ) (lam ν : ℝ) (θ : H) :
    inexactForwardEst lam ν (perturbedSol f fHat lam ν θ) (innerSol fHat lam θ) =
      forwardApprox f fHat lam ν θ := by rfl

/-- Inexact symmetric finite-difference estimator formed from approximate solutions at `±ν`. -/
noncomputable def inexactSymmetricEst (lam ν : ℝ) (φPos φNeg : H) : H :=
  -lam • ((2 * ν)⁻¹ • (φPos - φNeg))
theorem inexactSymmetricEst_def (lam ν : ℝ) :
    inexactSymmetricEst (H := H) lam ν = fun φPos φNeg ↦ -lam • ((2 * ν)⁻¹ • (φPos - φNeg)) := by
  rfl
@[simp, grind =] theorem inexactSymmetricEst_apply (lam ν : ℝ) (φPos φNeg : H) :
    inexactSymmetricEst lam ν φPos φNeg = -lam • ((2 * ν)⁻¹ • (φPos - φNeg)) := by rfl
/-- Evaluating `inexactSymmetricEst` at exact solutions recovers `symmetricApprox`. -/
@[grind =] theorem inexactSymmetricEst_exact (f fHat : H → ℝ) (lam ν : ℝ) (θ : H) :
    inexactSymmetricEst lam ν (perturbedSol f fHat lam ν θ) (perturbedSol f fHat lam (-ν) θ) =
      symmetricApprox f fHat lam ν θ := by rfl

/-- Mini-batch outer meta-gradient estimator averaging `B` task-level gradient estimates. -/
noncomputable def miniBatchGradEst {B : ℕ} (gTask : Fin B → H) : H :=
  (B : ℝ)⁻¹ • ∑ b : Fin B, gTask b
theorem miniBatchGradEst_def {B : ℕ} :
    miniBatchGradEst (H := H) (B := B) = fun gTask ↦ (B : ℝ)⁻¹ • ∑ b : Fin B, gTask b := by rfl
@[simp, grind =] theorem miniBatchGradEst_apply {B : ℕ} (gTask : Fin B → H) :
    miniBatchGradEst gTask = (B : ℝ)⁻¹ • ∑ b : Fin B, gTask b := by rfl

end InnerProduct
end SolutionMapsAndEstimators

/-! ### Standing Regularity, Strong Convexity, Task Similarity, and Variance Assumptions -/

section Assumptions

private lemma norm_fderiv_le_of_lipschitz_real {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖) (x : E) :
    ‖fderiv ℝ g x‖ ≤ L := by
  lift L to NNReal using hL
  exact norm_fderiv_le_of_lipschitz (𝕜 := ℝ)
    (LipschitzWith.of_dist_le_mul fun u v ↦ by simpa [dist_eq_norm] using hlip u v)

private lemma strongConvexOn_neg_of_lipschitz_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {ψ : H → ℝ}
    (hdiff : Differentiable ℝ ψ)
    (hlip : ∀ x y : H, ‖gradient ψ x - gradient ψ y‖ ≤ L * ‖x - y‖) :
    StrongConvexOn univ (-L) ψ := by
  rw [strongConvexOn_iff_convex]
  have hrewrite :
      (fun x : H ↦ ψ x - -L / (2 : ℝ) * ‖x‖ ^ 2) = fun x : H ↦ ψ x + (L / 2) * ‖x‖ ^ 2 := by
    ext x; ring
  rw [hrewrite]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set g : H → ℝ := fun z ↦ ψ z + (L / 2) * ‖z‖ ^ 2
  set γ : ℝ → ℝ := fun t ↦ g (x + t • (y - x))
  have hg_fderiv : ∀ z : H, HasFDerivAt g
      (InnerProductSpace.toDual ℝ H (gradient ψ z + L • z)) z := fun z ↦ by
    have hq : HasGradientAt (fun y : H ↦ (L / 2) * ‖y‖ ^ 2) (L • z) z := by
      simpa using TauCeti.hasGradientAt_mul_norm_sq_add L 0 z
    rw [map_add]
    exact (hasGradientAt_iff_hasFDerivAt.mp (hdiff z).hasGradientAt).add
      (hasGradientAt_iff_hasFDerivAt.mp hq)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ
      ⟪gradient ψ (x + t • (y - x)) + L • (x + t • (y - x)), y - x⟫_ℝ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simpa only [γ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hg_fderiv (x + t • (y - x))).comp_hasDerivAt t hline
  have hγ_mono : Monotone (deriv γ) := fun t₁ t₂ ht ↦ by
    rw [(hγ_deriv t₁).deriv, (hγ_deriv t₂).deriv]
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact le_rfl
    · set z₁ : H := x + t₁ • (y - x); set z₂ : H := x + t₂ • (y - x); set d : ℝ := t₂ - t₁
      have hd_pos : 0 < d := sub_pos.mpr hlt
      have hz_diff : z₂ - z₁ = d • (y - x) := by
        simp [z₁, z₂, d, sub_smul, add_sub_add_left_eq_sub]
      have hyx : y - x = d⁻¹ • (z₂ - z₁) := by rw [hz_diff, inv_smul_smul₀ hd_pos.ne']
      have hinner_nonneg :
          0 ≤ ⟪(gradient ψ z₂ + L • z₂) - (gradient ψ z₁ + L • z₁), z₂ - z₁⟫_ℝ := by
        have hsplit : (gradient ψ z₂ + L • z₂) - (gradient ψ z₁ + L • z₁) =
            (gradient ψ z₂ - gradient ψ z₁) + L • (z₂ - z₁) := by rw [smul_sub]; abel
        rw [hsplit, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hcs : -‖gradient ψ z₂ - gradient ψ z₁‖ * ‖z₂ - z₁‖ ≤
            ⟪gradient ψ z₂ - gradient ψ z₁, z₂ - z₁⟫_ℝ := by
          linarith [abs_real_inner_le_norm (gradient ψ z₂ - gradient ψ z₁) (z₂ - z₁),
            neg_abs_le ⟪gradient ψ z₂ - gradient ψ z₁, z₂ - z₁⟫_ℝ]
        have hlip_mul : -L * ‖z₂ - z₁‖ ^ 2 ≤ -‖gradient ψ z₂ - gradient ψ z₁‖ * ‖z₂ - z₁‖ := by
          nlinarith [mul_le_mul_of_nonneg_right (hlip z₂ z₁) (norm_nonneg (z₂ - z₁))]
        linarith
      have hsub_inner :
          ⟪gradient ψ z₂ + L • z₂, y - x⟫_ℝ - ⟪gradient ψ z₁ + L • z₁, y - x⟫_ℝ =
            d⁻¹ * ⟪(gradient ψ z₂ + L • z₂) - (gradient ψ z₁ + L • z₁), z₂ - z₁⟫_ℝ := by
        rw [← inner_sub_left, hyx, inner_smul_right]
      linarith [mul_nonneg (inv_nonneg.mpr hd_pos.le) hinner_nonneg]
  have hγ_conv : ConvexOn ℝ univ γ :=
    hγ_mono.convexOn_univ_of_deriv fun t ↦ (hγ_deriv t).differentiableAt
  have hpt : x + b • (y - x) = a • x + b • y := by
    rw [eq_sub_of_add_eq hab]; simp [sub_smul, smul_sub]; abel
  simpa [γ, g, hpt, smul_eq_mul] using hγ_conv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab

section StrongConvexityDef
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Strong convexity assumption on the proximal inner objective: `0 < μ` and for every prior `θ`,
`innerObj fHat lam θ` is `μ`-strongly convex on `H`. -/
def IsInnerStronglyConvex (lam μ : ℝ) (fHat : H → ℝ) : Prop :=
  0 < μ ∧ ∀ θ : H, StrongConvexOn univ μ (innerObj fHat lam θ)
theorem isInnerStronglyConvex_def (lam μ : ℝ) (fHat : H → ℝ) :
    IsInnerStronglyConvex lam μ fHat =
      (0 < μ ∧ ∀ θ : H, StrongConvexOn univ μ (innerObj fHat lam θ)) := by rfl
@[simp, grind =] theorem isInnerStronglyConvex_iff (lam μ : ℝ) (fHat : H → ℝ) :
    IsInnerStronglyConvex lam μ fHat ↔
      0 < μ ∧ ∀ θ : H, StrongConvexOn univ μ (innerObj fHat lam θ) := by rfl

end StrongConvexityDef

section InnerStrongConvexEquiv
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma convexOn_univ_affine_inner (a : ℝ) (v : H) (c : ℝ) :
    ConvexOn ℝ univ (fun φ : H ↦ a * ⟪v, φ⟫_ℝ + c) := by
  refine ⟨convex_univ, fun x _ y _ p q _ _ hpq ↦ ?_⟩
  simp only [inner_add_right, inner_smul_right, smul_eq_mul]; linarith [congrArg (· * c) hpq]

/-- Equivalence between `μ`-strong convexity of the unshifted regularized objective
`φ ↦ fHat φ + (lam / 2) * ‖φ‖ ^ 2` (with `0 < μ`) and `IsInnerStronglyConvex lam μ fHat`. -/
theorem strongConvexOn_add_half_norm_sq_iff_isInnerStronglyConvex (lam μ : ℝ) (fHat : H → ℝ) :
    (0 < μ ∧ StrongConvexOn univ μ (fun φ : H ↦ fHat φ + (lam / 2) * ‖φ‖ ^ 2)) ↔
      IsInnerStronglyConvex lam μ fHat := by
  rw [isInnerStronglyConvex_iff]
  refine and_congr_right fun _ ↦ ⟨fun h₀ θ ↦ ?_, fun hall ↦ by simpa [innerObj_def] using hall 0⟩
  rw [strongConvexOn_iff_convex] at h₀ ⊢
  have hshift : (fun φ : H ↦ innerObj fHat lam θ φ - μ / (2 : ℝ) * ‖φ‖ ^ 2) =
      (fun φ : H ↦ fHat φ + (lam / 2) * ‖φ‖ ^ 2 - μ / (2 : ℝ) * ‖φ‖ ^ 2) +
        (fun φ : H ↦ (-lam) * ⟪θ, φ⟫_ℝ + (lam / 2) * ‖θ‖ ^ 2) := by
    ext φ; simp only [Pi.add_apply, innerObj_apply, norm_sub_sq_real, real_inner_comm _ θ]; ring
  rw [hshift]; exact h₀.add (convexOn_univ_affine_inner (-lam) θ ((lam / 2) * ‖θ‖ ^ 2))

end InnerStrongConvexEquiv

/-- Outer mini-batch task-sampling variance parameter `((M - B) / (M * B)) * ζ ^ 2`. -/
noncomputable def outerTaskVariance (M B : ℕ) (ζ : ℝ) : ℝ :=
  (((M : ℝ) - (B : ℝ)) / ((M : ℝ) * (B : ℝ))) * ζ ^ 2
theorem outerTaskVariance_def : outerTaskVariance =
    fun (M B : ℕ) (ζ : ℝ) ↦ (((M : ℝ) - (B : ℝ)) / ((M : ℝ) * (B : ℝ))) * ζ ^ 2 := by rfl
@[simp, grind =] theorem outerTaskVariance_apply (M B : ℕ) (ζ : ℝ) :
    outerTaskVariance M B ζ = (((M : ℝ) - (B : ℝ)) / ((M : ℝ) * (B : ℝ))) * ζ ^ 2 := by rfl

section HilbertAssumptions
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Regularity assumptions on a task training objective `fHat : H → ℝ` for the forward estimator:
`C^2` smoothness, `LHat₁`-Lipschitz gradient, and `LHat₂`-Lipschitz Hessian operator. -/
structure TrainRegularity (LHat₁ LHat₂ : ℝ) (fHat : H → ℝ) : Prop where
  /-- Nonnegativity of the gradient Lipschitz modulus `LHat₁`. -/
  nonneg_LHat₁ : 0 ≤ LHat₁
  /-- Nonnegativity of the Hessian Lipschitz modulus `LHat₂`. -/
  nonneg_LHat₂ : 0 ≤ LHat₂
  /-- Continuous twice-differentiability of the training objective `fHat`. -/
  contDiff_two : ContDiff ℝ 2 fHat
  /-- `LHat₁`-Lipschitz continuity of `gradient fHat`. -/
  lipschitz_grad : ∀ x y : H, ‖gradient fHat x - gradient fHat y‖ ≤ LHat₁ * ‖x - y‖
  /-- `LHat₂`-Lipschitz continuity of the Hilbert-space Hessian `fderiv ℝ (gradient fHat)`. -/
  lipschitz_hessian :
    ∀ x y : H, ‖fderiv ℝ (gradient fHat) x - fderiv ℝ (gradient fHat) y‖ ≤ LHat₂ * ‖x - y‖

@[simp, grind =] theorem trainRegularity_iff (LHat₁ LHat₂ : ℝ) (fHat : H → ℝ) :
    TrainRegularity LHat₁ LHat₂ fHat ↔
      0 ≤ LHat₁ ∧ 0 ≤ LHat₂ ∧ ContDiff ℝ 2 fHat ∧
        (∀ x y : H, ‖gradient fHat x - gradient fHat y‖ ≤ LHat₁ * ‖x - y‖) ∧
        (∀ x y : H,
          ‖fderiv ℝ (gradient fHat) x - fderiv ℝ (gradient fHat) y‖ ≤ LHat₂ * ‖x - y‖) :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Global differentiability of `fHat` under `TrainRegularity`. -/
theorem TrainRegularity.differentiable {LHat₁ LHat₂ : ℝ} {fHat : H → ℝ}
    (h : TrainRegularity LHat₁ LHat₂ fHat) : Differentiable ℝ fHat :=
  h.contDiff_two.differentiable (by decide)

/-- Global differentiability of `gradient fHat` under `TrainRegularity`. -/
theorem TrainRegularity.differentiable_gradient {LHat₁ LHat₂ : ℝ} {fHat : H → ℝ}
    (h : TrainRegularity LHat₁ LHat₂ fHat) : Differentiable ℝ (gradient fHat) :=
  (h.contDiff_two.gradient_right (m := 1) le_rfl).differentiable one_ne_zero

/-- Uniform operator-norm bound `‖fderiv ℝ (gradient fHat) x‖ ≤ LHat₁` on the Hessian. -/
theorem TrainRegularity.norm_hessian_le {LHat₁ LHat₂ : ℝ} {fHat : H → ℝ}
    (h : TrainRegularity LHat₁ LHat₂ fHat) (x : H) : ‖fderiv ℝ (gradient fHat) x‖ ≤ LHat₁ :=
  norm_fderiv_le_of_lipschitz_real h.nonneg_LHat₁ h.lipschitz_grad x

/-- Uniform operator-norm bound `‖fderiv ℝ (fderiv ℝ (gradient fHat)) x‖ ≤ LHat₂`. -/
theorem TrainRegularity.norm_third_deriv_le {LHat₁ LHat₂ : ℝ} {fHat : H → ℝ}
    (h : TrainRegularity LHat₁ LHat₂ fHat) (x : H) :
    ‖fderiv ℝ (fderiv ℝ (gradient fHat)) x‖ ≤ LHat₂ :=
  norm_fderiv_le_of_lipschitz_real h.nonneg_LHat₂ h.lipschitz_hessian x

/-- Higher-order regularity assumptions on `fHat : H → ℝ` for the symmetric estimator:
`TrainRegularity` together with `C^4` smoothness and `LHat₃`-Lipschitz third derivative. -/
structure TrainHigherRegularity (LHat₁ LHat₂ LHat₃ : ℝ) (fHat : H → ℝ) : Prop extends
    TrainRegularity LHat₁ LHat₂ fHat where
  /-- Nonnegativity of the third-derivative Lipschitz modulus `LHat₃`. -/
  nonneg_LHat₃ : 0 ≤ LHat₃
  /-- Continuous four-times differentiability of the training objective `fHat`. -/
  contDiff_four : ContDiff ℝ 4 fHat
  /-- `LHat₃`-Lipschitz continuity of `fderiv ℝ (fderiv ℝ (gradient fHat))`. -/
  lipschitz_third_deriv : ∀ x y : H,
    ‖fderiv ℝ (fderiv ℝ (gradient fHat)) x - fderiv ℝ (fderiv ℝ (gradient fHat)) y‖ ≤
      LHat₃ * ‖x - y‖

@[simp, grind =] theorem trainHigherRegularity_iff (LHat₁ LHat₂ LHat₃ : ℝ) (fHat : H → ℝ) :
    TrainHigherRegularity LHat₁ LHat₂ LHat₃ fHat ↔
      TrainRegularity LHat₁ LHat₂ fHat ∧ 0 ≤ LHat₃ ∧ ContDiff ℝ 4 fHat ∧
        ∀ x y : H,
          ‖fderiv ℝ (fderiv ℝ (gradient fHat)) x - fderiv ℝ (fderiv ℝ (gradient fHat)) y‖ ≤
            LHat₃ * ‖x - y‖ :=
  ⟨fun h ↦ ⟨h.toTrainRegularity, h.nonneg_LHat₃, h.contDiff_four, h.lipschitz_third_deriv⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Uniform operator-norm bound on the fourth derivative operator of `fHat`. -/
theorem TrainHigherRegularity.norm_fourth_deriv_le {LHat₁ LHat₂ LHat₃ : ℝ} {fHat : H → ℝ}
    (h : TrainHigherRegularity LHat₁ LHat₂ LHat₃ fHat) (x : H) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (gradient fHat))) x‖ ≤ LHat₃ :=
  norm_fderiv_le_of_lipschitz_real h.nonneg_LHat₃ h.lipschitz_third_deriv x

/-- Regularity assumptions on a task test objective `f : H → ℝ` for the forward estimator:
differentiability, uniform gradient bound `L₀`, and `L₁`-Lipschitz gradient. -/
structure TestRegularity (L₀ L₁ : ℝ) (f : H → ℝ) : Prop where
  /-- Nonnegativity of the gradient norm bound `L₀`. -/
  nonneg_L₀ : 0 ≤ L₀
  /-- Nonnegativity of the gradient Lipschitz modulus `L₁`. -/
  nonneg_L₁ : 0 ≤ L₁
  /-- Global differentiability of the test objective `f`. -/
  differentiable : Differentiable ℝ f
  /-- Uniform bound `‖gradient f x‖ ≤ L₀` at every point `x : H`. -/
  norm_grad_le : ∀ x : H, ‖gradient f x‖ ≤ L₀
  /-- `L₁`-Lipschitz continuity of `gradient f`. -/
  lipschitz_grad : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L₁ * ‖x - y‖

@[simp, grind =] theorem testRegularity_iff (L₀ L₁ : ℝ) (f : H → ℝ) :
    TestRegularity L₀ L₁ f ↔
      0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ f ∧ (∀ x : H, ‖gradient f x‖ ≤ L₀) ∧
        ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L₁ * ‖x - y‖ :=
  ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Global `L₀`-Lipschitz continuity `|f x - f y| ≤ L₀ * ‖x - y‖` under `TestRegularity`. -/
theorem TestRegularity.abs_sub_le {L₀ L₁ : ℝ} {f : H → ℝ}
    (h : TestRegularity L₀ L₁ f) (x y : H) : |f x - f y| ≤ L₀ * ‖x - y‖ := by
  have hbound : ∀ z ∈ (univ : Set H), ‖fderiv ℝ f z‖ ≤ L₀ := fun z _ ↦ by
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact h.norm_grad_le z
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ h.differentiable z) hbound (mem_univ y) (mem_univ x)

/-- Uniform operator-norm bound `‖fderiv ℝ (gradient f) x‖ ≤ L₁` on the Hessian of `f`. -/
theorem TestRegularity.norm_hessian_le {L₀ L₁ : ℝ} {f : H → ℝ}
    (h : TestRegularity L₀ L₁ f) (x : H) : ‖fderiv ℝ (gradient f) x‖ ≤ L₁ :=
  norm_fderiv_le_of_lipschitz_real h.nonneg_L₁ h.lipschitz_grad x

/-- Higher-order regularity assumptions on `f : H → ℝ` for the symmetric estimator:
`TestRegularity` together with `C^3` smoothness and `L₂`-Lipschitz Hessian operator. -/
structure TestHigherRegularity (L₀ L₁ L₂ : ℝ) (f : H → ℝ) : Prop extends
    TestRegularity L₀ L₁ f where
  /-- Nonnegativity of the Hessian Lipschitz modulus `L₂`. -/
  nonneg_L₂ : 0 ≤ L₂
  /-- Continuous three-times differentiability of the test objective `f`. -/
  contDiff_three : ContDiff ℝ 3 f
  /-- `L₂`-Lipschitz continuity of `fderiv ℝ (gradient f)`. -/
  lipschitz_hessian :
    ∀ x y : H, ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ L₂ * ‖x - y‖

@[simp, grind =] theorem testHigherRegularity_iff (L₀ L₁ L₂ : ℝ) (f : H → ℝ) :
    TestHigherRegularity L₀ L₁ L₂ f ↔
      TestRegularity L₀ L₁ f ∧ 0 ≤ L₂ ∧ ContDiff ℝ 3 f ∧
        ∀ x y : H, ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ L₂ * ‖x - y‖ :=
  ⟨fun h ↦ ⟨h.toTestRegularity, h.nonneg_L₂, h.contDiff_three, h.lipschitz_hessian⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Uniform operator-norm bound `‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ L₂`. -/
theorem TestHigherRegularity.norm_third_deriv_le {L₀ L₁ L₂ : ℝ} {f : H → ℝ}
    (h : TestHigherRegularity L₀ L₁ L₂ f) (x : H) :
    ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ L₂ :=
  norm_fderiv_le_of_lipschitz_real h.nonneg_L₂ h.lipschitz_hessian x

/-- Task-similarity assumption bounding empirical task meta-gradient variance by `ζ ^ 2`. -/
def HasTaskSimilarity {M : ℕ} (f fHat : Fin M → H → ℝ) (lam ζ : ℝ) : Prop :=
  0 ≤ ζ ∧ ∀ θ : H, (M : ℝ)⁻¹ *
    ∑ i : Fin M, ‖gradient (bmamlTaskObj (f i) (fHat i) lam) θ -
      gradient (bmamlObj f fHat lam) θ‖ ^ 2 ≤ ζ ^ 2
theorem hasTaskSimilarity_def {M : ℕ} (f fHat : Fin M → H → ℝ) (lam ζ : ℝ) :
    HasTaskSimilarity f fHat lam ζ = (0 ≤ ζ ∧ ∀ θ : H, (M : ℝ)⁻¹ *
      ∑ i : Fin M, ‖gradient (bmamlTaskObj (f i) (fHat i) lam) θ -
        gradient (bmamlObj f fHat lam) θ‖ ^ 2 ≤ ζ ^ 2) := by rfl
@[simp, grind =] theorem hasTaskSimilarity_iff {M : ℕ} (f fHat : Fin M → H → ℝ) (lam ζ : ℝ) :
    HasTaskSimilarity f fHat lam ζ ↔ 0 ≤ ζ ∧ ∀ θ : H, (M : ℝ)⁻¹ *
      ∑ i : Fin M, ‖gradient (bmamlTaskObj (f i) (fHat i) lam) θ -
        gradient (bmamlObj f fHat lam) θ‖ ^ 2 ≤ ζ ^ 2 := by rfl

/-- Unbiased stochastic gradient oracle assumption with variance uniformly bounded by `σ ^ 2`. -/
def HasBoundedGradVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (h : H → ℝ)
    (gEst : H → Ω → H) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ ∀ x : H, Integrable (gEst x) μ ∧ (∫ ω, gEst x ω ∂μ = gradient h x) ∧
    Integrable (fun ω ↦ ‖gEst x ω - gradient h x‖ ^ 2) μ ∧
    (∫ ω, ‖gEst x ω - gradient h x‖ ^ 2 ∂μ) ≤ σ ^ 2
theorem hasBoundedGradVariance_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (h : H → ℝ)
    (gEst : H → Ω → H) (σ : ℝ) :
    HasBoundedGradVariance μ h gEst σ = (0 ≤ σ ∧ ∀ x : H,
      Integrable (gEst x) μ ∧ (∫ ω, gEst x ω ∂μ = gradient h x) ∧
        Integrable (fun ω ↦ ‖gEst x ω - gradient h x‖ ^ 2) μ ∧
        (∫ ω, ‖gEst x ω - gradient h x‖ ^ 2 ∂μ) ≤ σ ^ 2) := by rfl
@[simp, grind =] theorem hasBoundedGradVariance_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (h : H → ℝ) (gEst : H → Ω → H) (σ : ℝ) :
    HasBoundedGradVariance μ h gEst σ ↔ 0 ≤ σ ∧ ∀ x : H,
      Integrable (gEst x) μ ∧ (∫ ω, gEst x ω ∂μ = gradient h x) ∧
        Integrable (fun ω ↦ ‖gEst x ω - gradient h x‖ ^ 2) μ ∧
        (∫ ω, ‖gEst x ω - gradient h x‖ ^ 2 ∂μ) ≤ σ ^ 2 := by rfl

/-! ### Proximal Convexification and Well-Posedness of Perturbed Inner Problems -/

private lemma strongConvexOn_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {m₁ m₂ : ℝ} {f g : E → ℝ} (hf : StrongConvexOn s m₁ f)
    (hg : StrongConvexOn s m₂ g) : StrongConvexOn s (m₁ + m₂) (fun x ↦ f x + g x) := by
  have hmod : ((fun r : ℝ ↦ m₁ / (2 : ℝ) * r ^ 2) + fun r : ℝ ↦ m₂ / (2 : ℝ) * r ^ 2) =
      fun r : ℝ ↦ (m₁ + m₂) / (2 : ℝ) * r ^ 2 := by ext r; simp only [Pi.add_apply]; ring
  simpa [StrongConvexOn, Pi.add_def, hmod] using UniformConvexOn.add hf hg

/-- Proximal convexification: under `TrainRegularity LHat₁ LHat₂ fHat`, any regularization
strength `lam > LHat₁` makes the inner objective `(lam - LHat₁)`-strongly convex. -/
theorem TrainRegularity.isInnerStronglyConvex_of_lt {LHat₁ LHat₂ lam : ℝ} {fHat : H → ℝ}
    (h : TrainRegularity LHat₁ LHat₂ fHat) (hlam : LHat₁ < lam) :
    IsInnerStronglyConvex lam (lam - LHat₁) fHat := by
  rw [← strongConvexOn_add_half_norm_sq_iff_isInnerStronglyConvex]
  refine ⟨sub_pos.mpr hlam, ?_⟩
  have hfHat := strongConvexOn_neg_of_lipschitz_gradient h.differentiable h.lipschitz_grad
  have hquad : StrongConvexOn univ lam (fun φ : H ↦ (lam / 2) * ‖φ‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]; simpa [sub_self] using convexOn_const (0 : ℝ) convex_univ
  simpa [sub_eq_add_neg, add_comm] using strongConvexOn_add hfHat hquad

/-- Existence and uniqueness of the global minimizer of `innerObj fHat lam θ` under
`IsInnerStronglyConvex` and continuity of `fHat`. -/
theorem IsInnerStronglyConvex.existsUnique_isMinOn_innerObj {lam μ : ℝ} {fHat : H → ℝ}
    (h : IsInnerStronglyConvex lam μ fHat) (hcont : Continuous fHat) (θ : H) :
    ∃! φ : H, IsMinOn (innerObj fHat lam θ) univ φ :=
  existsUnique_isMinOn_of_strongConvexOn_continuous h.1 (h.2 θ)
    (hcont.add (continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2)))

/-- Optimality of `innerSol fHat lam θ` under `IsInnerStronglyConvex` and continuity of `fHat`. -/
theorem IsInnerStronglyConvex.innerSol_isMinOn {lam μ : ℝ} {fHat : H → ℝ}
    (h : IsInnerStronglyConvex lam μ fHat) (hcont : Continuous fHat) (θ : H) :
    IsMinOn (innerObj fHat lam θ) univ (innerSol fHat lam θ) :=
  Papers.arxiv_2409_03682.innerSol_isMinOn (h.existsUnique_isMinOn_innerObj hcont θ)

/-- First-order stationarity equation `gradient fHat (innerSol fHat lam θ) +
lam • (innerSol fHat lam θ - θ) = 0` for the unperturbed inner solution. -/
theorem IsInnerStronglyConvex.gradient_innerSol {lam μ : ℝ} {fHat : H → ℝ}
    (h : IsInnerStronglyConvex lam μ fHat) (hdiff : Differentiable ℝ fHat) (θ : H) :
    gradient fHat (innerSol fHat lam θ) + lam • (innerSol fHat lam θ - θ) = 0 := by
  have hconv := convexOn_of_strongConvexOn_nonneg h.1.le (h.2 θ)
  have hdiff_inner : Differentiable ℝ (innerObj fHat lam θ) := fun φ ↦
    (hasGradientAt_innerObj lam θ φ (hdiff φ).hasGradientAt).differentiableAt
  have hgrad0 := (isMinOn_univ_iff_gradient_eq_zero hconv hdiff_inner
    (innerSol fHat lam θ)).mp (h.innerSol_isMinOn hdiff.continuous θ)
  rwa [gradient_innerObj lam θ (innerSol fHat lam θ) (hdiff _)] at hgrad0

/-- Stationarity characterization of `innerSol fHat lam θ` under `IsInnerStronglyConvex`. -/
theorem IsInnerStronglyConvex.eq_innerSol_iff_stationary {lam μ : ℝ} {fHat : H → ℝ}
    (h : IsInnerStronglyConvex lam μ fHat) (hdiff : Differentiable ℝ fHat) (θ φ : H) :
    φ = innerSol fHat lam θ ↔ gradient fHat φ + lam • (φ - θ) = 0 := by
  have hconv := convexOn_of_strongConvexOn_nonneg h.1.le (h.2 θ)
  have hdiff_inner : Differentiable ℝ (innerObj fHat lam θ) := fun z ↦
    (hasGradientAt_innerObj lam θ z (hdiff z).hasGradientAt).differentiableAt
  rw [eq_innerSol_iff_isMinOn (h.existsUnique_isMinOn_innerObj hdiff.continuous θ),
    isMinOn_univ_iff_gradient_eq_zero hconv hdiff_inner, gradient_innerObj lam θ φ (hdiff φ)]

/-- Perturbed strong convexity: under `IsInnerStronglyConvex lam μ fHat` and
`TestRegularity L₀ L₁ f`, `perturbedInnerObj` is `(μ - |ν| * L₁)`-strongly convex. -/
theorem perturbedInnerObj_strongConvexOn {L₀ L₁ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htest : TestRegularity L₀ L₁ f) (θ : H) :
    StrongConvexOn univ (μ - |ν| * L₁) (perturbedInnerObj f fHat lam ν θ) := by
  have hνf_lip : ∀ x y : H,
      ‖gradient (fun φ : H ↦ ν * f φ) x - gradient (fun φ : H ↦ ν * f φ) y‖ ≤
        (|ν| * L₁) * ‖x - y‖ := fun x y ↦ by
    have hg : ∀ z : H, gradient (fun φ : H ↦ ν * f φ) z = ν • gradient f z := fun z ↦ by
      simpa [Pi.smul_def] using TauCeti.gradient_const_smul (f := f) (x := z) ν
    rw [hg x, hg y, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (htest.lipschitz_grad x y) (abs_nonneg ν)
  have hsum := strongConvexOn_add
    (strongConvexOn_neg_of_lipschitz_gradient (htest.differentiable.const_mul ν) hνf_lip)
    (hinner.2 θ)
  have hfun :
      (fun φ : H ↦ ν * f φ + innerObj fHat lam θ φ) = perturbedInnerObj f fHat lam ν θ := by
    ext φ; simp [innerObj_apply, perturbedInnerObj_apply, add_assoc]
  have hmod : -(|ν| * L₁) + μ = μ - |ν| * L₁ := by ring
  rwa [hfun, hmod] at hsum

/-- Existence and uniqueness of the global minimizer of `perturbedInnerObj f fHat lam ν θ` for
`|ν| * L₁ < μ` (in particular for `ν ∈ (-μ / L₁, μ / L₁)` when `0 < L₁`). -/
theorem existsUnique_isMinOn_perturbedInnerObj {L₀ L₁ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htest : TestRegularity L₀ L₁ f)
    (hcont_fHat : Continuous fHat) (hν : |ν| * L₁ < μ) (θ : H) :
    ∃! φ : H, IsMinOn (perturbedInnerObj f fHat lam ν θ) univ φ :=
  existsUnique_isMinOn_of_strongConvexOn_continuous (sub_pos.mpr hν)
    (perturbedInnerObj_strongConvexOn hinner htest (ν := ν) θ)
    (((continuous_const.mul htest.differentiable.continuous).add hcont_fHat).add
      (continuous_const.mul (((continuous_id.sub continuous_const).norm).pow 2)))

/-- Global optimality of `perturbedSol f fHat lam ν θ` whenever `|ν| * L₁ < μ`. -/
theorem perturbedSol_isMinOn_of_lt {L₀ L₁ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htest : TestRegularity L₀ L₁ f)
    (hcont_fHat : Continuous fHat) (hν : |ν| * L₁ < μ) (θ : H) :
    IsMinOn (perturbedInnerObj f fHat lam ν θ) univ (perturbedSol f fHat lam ν θ) :=
  perturbedSol_isMinOn (existsUnique_isMinOn_perturbedInnerObj hinner htest hcont_fHat hν θ)

/-- First-order stationarity equation `ν • gradient f φStar + gradient fHat φStar +
lam • (φStar - θ) = 0` at `φStar = perturbedSol f fHat lam ν θ` whenever `|ν| * L₁ < μ`. -/
theorem gradient_perturbedInnerObj_perturbedSol {L₀ L₁ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htest : TestRegularity L₀ L₁ f)
    (hdiff_fHat : Differentiable ℝ fHat) (hν : |ν| * L₁ < μ) (θ : H) :
    ν • gradient f (perturbedSol f fHat lam ν θ) +
      gradient fHat (perturbedSol f fHat lam ν θ) +
      lam • (perturbedSol f fHat lam ν θ - θ) = 0 := by
  have hconv := convexOn_of_strongConvexOn_nonneg (sub_pos.mpr hν).le
    (perturbedInnerObj_strongConvexOn hinner htest (ν := ν) θ)
  have hdiff_pert : Differentiable ℝ (perturbedInnerObj f fHat lam ν θ) := fun φ ↦
    (hasGradientAt_perturbedInnerObj lam ν θ φ (htest.differentiable φ).hasGradientAt
      (hdiff_fHat φ).hasGradientAt).differentiableAt
  have hgrad0 := (isMinOn_univ_iff_gradient_eq_zero hconv hdiff_pert
    (perturbedSol f fHat lam ν θ)).mp
    (perturbedSol_isMinOn_of_lt hinner htest hdiff_fHat.continuous hν θ)
  rwa [gradient_perturbedInnerObj lam ν θ _ (htest.differentiable _) (hdiff_fHat _)] at hgrad0

/-- Stationarity characterization `φ = perturbedSol f fHat lam ν θ ↔
ν • gradient f φ + gradient fHat φ + lam • (φ - θ) = 0` whenever `|ν| * L₁ < μ`. -/
theorem eq_perturbedSol_iff_stationary {L₀ L₁ lam μ ν : ℝ} {f fHat : H → ℝ}
    (hinner : IsInnerStronglyConvex lam μ fHat) (htest : TestRegularity L₀ L₁ f)
    (hdiff_fHat : Differentiable ℝ fHat) (hν : |ν| * L₁ < μ) (θ φ : H) :
    φ = perturbedSol f fHat lam ν θ ↔
      ν • gradient f φ + gradient fHat φ + lam • (φ - θ) = 0 := by
  have hconv := convexOn_of_strongConvexOn_nonneg (sub_pos.mpr hν).le
    (perturbedInnerObj_strongConvexOn hinner htest (ν := ν) θ)
  have hdiff_pert : Differentiable ℝ (perturbedInnerObj f fHat lam ν θ) := fun z ↦
    (hasGradientAt_perturbedInnerObj lam ν θ z (htest.differentiable z).hasGradientAt
      (hdiff_fHat z).hasGradientAt).differentiableAt
  rw [eq_perturbedSol_iff_isMinOn
      (existsUnique_isMinOn_perturbedInnerObj hinner htest hdiff_fHat.continuous hν θ),
    isMinOn_univ_iff_gradient_eq_zero hconv hdiff_pert,
    gradient_perturbedInnerObj lam ν θ φ (htest.differentiable φ) (hdiff_fHat φ)]

end HilbertAssumptions
end Assumptions

end Papers.arxiv_2409_03682
