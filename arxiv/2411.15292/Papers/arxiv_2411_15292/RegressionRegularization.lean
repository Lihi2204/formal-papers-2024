module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Eaton, "Influence functions and
   regularity tangents for efficient active learning", arXiv:2411.15292 (v2),
   https://arxiv.org/abs/2411.15292. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Regression Objectives, Bayesian Precision MLE, and Ridge Regularity Tangents

This module formalizes Sections 2.1, 2.2, and the polynomial/ridge regression derivations of
Section 3.3 of Frederik Eaton, *"Influence functions and regularity tangents for efficient active
learning"* (`arXiv:2411.15292v2`).

## Main declarations

* `Papers.arxiv_2411_15292.empiricalRisk`, `Papers.arxiv_2411_15292.olsRisk`,
  `Papers.arxiv_2411_15292.l2RegularizedRisk`, `Papers.arxiv_2411_15292.regularizedObjective`:
  empirical risk and regularized training objectives on `EuclideanSpace ℝ (Fin p)`.
* `Papers.arxiv_2411_15292.gaussianNegLogLik`,
  `Papers.arxiv_2411_15292.mlePrecision_critical_iff`,
  `Papers.arxiv_2411_15292.mlePrecision_le`: Gaussian negative log-likelihood precision objective
  and proof that the inverse variance `1 / (2 * α)` equals the empirical mean squared error `S / n`
  at the unique critical point and global minimizer.
* `Papers.arxiv_2411_15292.reparametrized_stationarity_eq`: invariance of stationary points under
  smooth reparametrization `t ∘ R` of the model complexity measure.
* `Papers.arxiv_2411_15292.ridgeObjective`,
  `Papers.arxiv_2411_15292.hasFDerivAt_ridgeObjective`,
  `Papers.arxiv_2411_15292.ridgeMatrix_posDef`,
  `Papers.arxiv_2411_15292.ridge_stationarity_iff_normal_eq`,
  `Papers.arxiv_2411_15292.ridgeRegularityTangent_eq`: exact gradient, positive-definite
  Hessian `2 (Xᵀ X + s I)`, normal-equation solution, and regularity tangent `-(Xᵀ X + s I)⁻¹ θ*`
  for `L₂`-regularized least squares regression.

## Source correspondence

* `rt-preprint.tex` Section 2.1 (`sec:reg-reg`, lines 213–267): Eqs. (1)–(6).
* `rt-preprint.tex` Section 2.2 (`sec:bayes-cv`, lines 269–514): Gaussian precision MLE, MAP
  objective with log-normalizers, and complexity reparametrization.
* `rt-preprint.tex` Section 3.3 (`sec:obs`, lines 1041–1111): polynomial design matrix `power(x)`,
  ridge regression normal equations, and regularity tangent.
-/

public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2411_15292

section RiskAndRegularization

variable {ι : Type*} [Fintype ι] {p : ℕ}

/-- Unnormalized empirical risk `∑ i, L (z i) θ` of a parameter vector `θ`. -/
noncomputable def unnormalizedRisk {Z : Type*} (L : Z → EuclideanSpace ℝ (Fin p) → ℝ)
    (z : ι → Z) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : ι, L (z i) θ

theorem unnormalizedRisk_def {Z : Type*} (L : Z → EuclideanSpace ℝ (Fin p) → ℝ)
    (z : ι → Z) (θ : EuclideanSpace ℝ (Fin p)) :
    unnormalizedRisk L z θ = ∑ i : ι, L (z i) θ := by
  unfold unnormalizedRisk; rfl

/-- Normalized empirical risk `(1 / n) * ∑ i, L (z i) θ` on `n` observations. -/
noncomputable def empiricalRisk {Z : Type*} {n : ℕ} (L : Z → EuclideanSpace ℝ (Fin p) → ℝ)
    (z : Fin n → Z) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, L (z i) θ

theorem empiricalRisk_def {Z : Type*} {n : ℕ} (L : Z → EuclideanSpace ℝ (Fin p) → ℝ)
    (z : Fin n → Z) (θ : EuclideanSpace ℝ (Fin p)) :
    empiricalRisk L z θ = (n : ℝ)⁻¹ * ∑ i : Fin n, L (z i) θ := by
  unfold empiricalRisk; rfl

/-- Ordinary least squares (OLS) single-sample squared loss `(⟪θ, x⟫ - y) ^ 2`. -/
noncomputable def olsLoss (z : EuclideanSpace ℝ (Fin p) × ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (⟪θ, z.1⟫_ℝ - z.2) ^ 2

@[simp]
theorem olsLoss_apply (x : EuclideanSpace ℝ (Fin p)) (y : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    olsLoss (x, y) θ = (⟪θ, x⟫_ℝ - y) ^ 2 := by
  unfold olsLoss; rfl

/-- Normalized OLS empirical risk `(1 / n) * ∑ i, (⟪θ, x i⟫ - y i) ^ 2`. -/
noncomputable def olsRisk {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  empiricalRisk olsLoss (fun i ↦ (x i, y i)) θ

theorem olsRisk_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    olsRisk x y θ = (n : ℝ)⁻¹ * ∑ i : Fin n, (⟪θ, x i⟫_ℝ - y i) ^ 2 := by
  unfold olsRisk empiricalRisk olsLoss; rfl

/-- Nonlinear least squares empirical risk `(1 / n) * ∑ i, ‖F (x i) θ - y i‖ ^ 2`. -/
noncomputable def nonlinearLeastSquaresRisk {X Y : Type*} [NormedAddCommGroup Y] {n : ℕ}
    (F : X → EuclideanSpace ℝ (Fin p) → Y) (x : Fin n → X) (y : Fin n → Y)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖F (x i) θ - y i‖ ^ 2

theorem nonlinearLeastSquaresRisk_def {X Y : Type*} [NormedAddCommGroup Y] {n : ℕ}
    (F : X → EuclideanSpace ℝ (Fin p) → Y) (x : Fin n → X) (y : Fin n → Y)
    (θ : EuclideanSpace ℝ (Fin p)) :
    nonlinearLeastSquaresRisk F x y θ = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖F (x i) θ - y i‖ ^ 2 := by
  unfold nonlinearLeastSquaresRisk; rfl

/-- Normalized `L₂`-regularized OLS objective `(1 / n) * (∑ i, (⟪θ, x i⟫ - y i)² + s * ‖θ‖²)`. -/
noncomputable def l2RegularizedRisk {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (s : ℝ) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, (⟪θ, x i⟫_ℝ - y i) ^ 2 + s * ‖θ‖ ^ 2)

theorem l2RegularizedRisk_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (s : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    l2RegularizedRisk x y s θ =
      (n : ℝ)⁻¹ * (∑ i : Fin n, (⟪θ, x i⟫_ℝ - y i) ^ 2 + s * ‖θ‖ ^ 2) := by
  unfold l2RegularizedRisk; rfl

/-- Unnormalized regularized training objective `∑ i, L (z i) θ + R s θ`. -/
noncomputable def unnormalizedRegularizedObjective {Z : Type*}
    (L : Z → EuclideanSpace ℝ (Fin p) → ℝ) (R : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (z : ι → Z) (s : ℝ) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  unnormalizedRisk L z θ + R s θ

theorem unnormalizedRegularizedObjective_def {Z : Type*}
    (L : Z → EuclideanSpace ℝ (Fin p) → ℝ) (R : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (z : ι → Z) (s : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    unnormalizedRegularizedObjective L R z s θ = (∑ i : ι, L (z i) θ) + R s θ := by
  unfold unnormalizedRegularizedObjective unnormalizedRisk; rfl

/-- Normalized regularized training objective `(1 / n) * (∑ i, L (z i) θ + R s θ)`. -/
noncomputable def regularizedObjective {Z : Type*} {n : ℕ}
    (L : Z → EuclideanSpace ℝ (Fin p) → ℝ) (R : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (z : Fin n → Z) (s : ℝ) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i : Fin n, L (z i) θ + R s θ)

theorem regularizedObjective_def {Z : Type*} {n : ℕ}
    (L : Z → EuclideanSpace ℝ (Fin p) → ℝ) (R : ℝ → EuclideanSpace ℝ (Fin p) → ℝ)
    (z : Fin n → Z) (s : ℝ) (θ : EuclideanSpace ℝ (Fin p)) :
    regularizedObjective L R z s θ = (n : ℝ)⁻¹ * (∑ i : Fin n, L (z i) θ + R s θ) := by
  unfold regularizedObjective; rfl

end RiskAndRegularization

section BayesianPrecisionAndReparametrization

/-- Single-observation Gaussian normalizing constant `√(π / α)` for precision `2 * α`. -/
noncomputable def gaussianNormConst (α : ℝ) : ℝ :=
  Real.sqrt (Real.pi / α)

theorem gaussianNormConst_def (α : ℝ) :
    gaussianNormConst α = Real.sqrt (Real.pi / α) := by
  unfold gaussianNormConst; rfl

/-- Exact logarithm of the single-observation Gaussian normalizing constant for `α > 0`:
`log √(π / α) = -(1 / 2) * log α + (1 / 2) * log π`. -/
theorem log_gaussianNormConst {α : ℝ} (hα : 0 < α) :
    Real.log (gaussianNormConst α) =
      -((1 / 2 : ℝ) * Real.log α) + (1 / 2 : ℝ) * Real.log Real.pi := by
  rw [gaussianNormConst_def, Real.log_sqrt (div_nonneg Real.pi_pos.le hα.le),
    Real.log_div Real.pi_pos.ne' hα.ne']
  ring

/-- Gaussian negative log-likelihood precision objective `α * S - (n / 2) * log α` for total
squared residual `S` across `n` observations. -/
noncomputable def gaussianNegLogLik (n : ℕ) (S α : ℝ) : ℝ :=
  α * S - ((n : ℝ) / 2) * Real.log α

theorem gaussianNegLogLik_def (n : ℕ) (S α : ℝ) :
    gaussianNegLogLik n S α = α * S - ((n : ℝ) / 2) * Real.log α := by
  unfold gaussianNegLogLik; rfl

/-- Derivative of `α ↦ gaussianNegLogLik n S α` at `α > 0`. -/
theorem hasDerivAt_gaussianNegLogLik (n : ℕ) (S : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (gaussianNegLogLik n S) (S - ((n : ℝ) / 2) * α⁻¹) α := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x * S) S α := by
    simpa using (hasDerivAt_id α).mul_const S
  have h2 : HasDerivAt (fun x : ℝ ↦ ((n : ℝ) / 2) * Real.log x) (((n : ℝ) / 2) * α⁻¹) α :=
    (Real.hasDerivAt_log hα.ne').const_mul ((n : ℝ) / 2)
  exact h1.sub h2

/-- Stationarity equivalence for the Gaussian precision hyperparameter `α > 0`:
`d/dα (α S - (n / 2) log α) = 0` iff the Gaussian variance `1 / (2 α)` equals the empirical mean
squared residual `S / n` (assuming `S > 0` and `n ≥ 1`). -/
theorem mlePrecision_critical_iff {n : ℕ} (hn : 0 < n) {S : ℝ} (hS : 0 < S)
    {α : ℝ} (hα : 0 < α) :
    deriv (gaussianNegLogLik n S) α = 0 ↔ (2 * α)⁻¹ = S / (n : ℝ) := by
  rw [(hasDerivAt_gaussianNegLogLik n S hα).deriv]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hα' : α ≠ 0 := hα.ne'
  have hS' : S ≠ 0 := hS.ne'
  constructor
  · intro h
    have h1 : S = ((n : ℝ) / 2) * α⁻¹ := sub_eq_zero.mp h
    field_simp [hn', hα', hS'] at h1 ⊢
    linarith
  · intro h
    field_simp [hn', hα', hS'] at h ⊢
    linarith

/-- Global optimality of `α* = n / (2 S)` for `gaussianNegLogLik n S` on `(0, ∞)`. -/
theorem mlePrecision_le {n : ℕ} (hn : 0 < n) {S : ℝ} (hS : 0 < S)
    {α : ℝ} (hα : 0 < α) :
    gaussianNegLogLik n S ((n : ℝ) / (2 * S)) ≤ gaussianNegLogLik n S α := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set αStar : ℝ := (n : ℝ) / (2 * S)
  have hαStar : 0 < αStar := by positivity
  have hlog : Real.log (α / αStar) ≤ α / αStar - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hα hαStar)
  rw [Real.log_div hα.ne' hαStar.ne'] at hlog
  have hmul : ((n : ℝ) / 2) * (Real.log α - Real.log αStar) ≤ ((n : ℝ) / 2) * (α / αStar - 1) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hid : ((n : ℝ) / 2) * (α / αStar - 1) = α * S - αStar * S := by
    dsimp [αStar]
    field_simp [hn'.ne', hS.ne']
  unfold gaussianNegLogLik
  linarith

/-- Full MAP objective with log-normalizers for regularized linear least squares:
`α * ∑ i, (⟪θ, x i⟫ - y i)² + α * s * ‖θ‖² - (n / 2) * log α - (p / 2) * log (α * s)`. -/
noncomputable def mapRegularizedObjective {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin p)) (s α : ℝ) : ℝ :=
  α * ∑ i : Fin n, (⟪θ, x i⟫_ℝ - y i) ^ 2 + α * s * ‖θ‖ ^ 2 -
    ((n : ℝ) / 2) * Real.log α - ((p : ℝ) / 2) * Real.log (α * s)

theorem mapRegularizedObjective_def {p n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (y : Fin n → ℝ) (θ : EuclideanSpace ℝ (Fin p)) (s α : ℝ) :
    mapRegularizedObjective x y θ s α =
      α * ∑ i : Fin n, (⟪θ, x i⟫_ℝ - y i) ^ 2 + α * s * ‖θ‖ ^ 2 -
        ((n : ℝ) / 2) * Real.log α - ((p : ℝ) / 2) * Real.log (α * s) := by
  unfold mapRegularizedObjective; rfl

/-- Positive scaling `α > 0` of the data-plus-regularizer objective preserves the optimal `θ`:
`θ*` minimizes `f` iff `θ*` minimizes `θ ↦ α * f θ + c`. -/
theorem isMinOn_scale_add_const_iff {E : Type*} {f : E → ℝ} {θStar : E} {α : ℝ} (hα : 0 < α)
    (c : ℝ) :
    IsMinOn (fun θ ↦ α * f θ + c) Set.univ θStar ↔ IsMinOn f Set.univ θStar := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_true_left]
  constructor
  · intro h θ
    have hθ := h θ
    nlinarith
  · intro h θ
    have hθ := h θ
    nlinarith

/-- Minimizing the full Gaussian MAP objective `mapRegularizedObjective x y · s α` over `θ` is
equivalent to minimizing the normalized `L₂`-regularized empirical risk `l2RegularizedRisk x y s`
whenever `0 < n` and `0 < α`. -/
theorem isMinOn_mapRegularizedObjective_iff {p n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) (y : Fin n → ℝ)
    (θStar : EuclideanSpace ℝ (Fin p)) (s : ℝ) {α : ℝ} (hα : 0 < α) :
    IsMinOn (fun θ ↦ mapRegularizedObjective x y θ s α) Set.univ θStar ↔
      IsMinOn (l2RegularizedRisk x y s) Set.univ θStar := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hscale : 0 < α * (n : ℝ) := mul_pos hα (Nat.cast_pos.mpr hn)
  have heq : (fun θ ↦ mapRegularizedObjective x y θ s α) =
      fun θ ↦ (α * (n : ℝ)) * l2RegularizedRisk x y s θ +
        (-(((n : ℝ) / 2) * Real.log α + ((p : ℝ) / 2) * Real.log (α * s))) := by
    ext θ
    simp only [mapRegularizedObjective_def, l2RegularizedRisk_def]
    field_simp [hn']
    ring
  rw [heq]
  exact isMinOn_scale_add_const_iff hscale _

/-- Reparametrized regularizer `s * t (R θ)` obtained by composing a complexity measure `R` with
a smooth scalar function `t : ℝ → ℝ`. -/
noncomputable def reparametrizedRegularizer {E : Type*} (t : ℝ → ℝ) (R : E → ℝ) (s : ℝ)
    (θ : E) : ℝ :=
  s * t (R θ)

@[simp]
theorem reparametrizedRegularizer_apply {E : Type*} (t : ℝ → ℝ) (R : E → ℝ) (s : ℝ) (θ : E) :
    reparametrizedRegularizer t R s θ = s * t (R θ) := by
  unfold reparametrizedRegularizer; rfl

/-- Chain-rule gradient identity for a reparametrized regularizer `θ ↦ s * t (R θ)` on a Hilbert
space: `∇ (fun θ ↦ s * t (R θ)) θ = (s * deriv t (R θ)) • ∇ R θ`. -/
theorem hasGradientAt_reparametrizedRegularizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {t : ℝ → ℝ} {R : E → ℝ} {θ : E}
    (ht : DifferentiableAt ℝ t (R θ)) (hR : DifferentiableAt ℝ R θ) (s : ℝ) :
    HasGradientAt (reparametrizedRegularizer t R s) ((s * deriv t (R θ)) • gradient R θ) θ := by
  have hcomp : HasFDerivAt (fun x ↦ t (R x)) (deriv t (R θ) • fderiv ℝ R θ) θ :=
    ht.hasDerivAt.comp_hasFDerivAt θ hR.hasFDerivAt
  have hsmul : HasFDerivAt (reparametrizedRegularizer t R s)
      ((s * deriv t (R θ)) • fderiv ℝ R θ) θ := by
    have hsmul' : HasFDerivAt (fun x ↦ s * t (R x)) (s • (deriv t (R θ) • fderiv ℝ R θ)) θ :=
      hcomp.const_mul s
    rwa [← mul_smul] at hsmul'
  have hgradR : fderiv ℝ R θ = InnerProductSpace.toDual ℝ E (gradient R θ) :=
    (hasGradientAt_iff_hasFDerivAt.mp hR.hasGradientAt).fderiv
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, ← hgradR]
  exact hsmul

/-- Gradient formula for `reparametrizedRegularizer t R s`. -/
theorem gradient_reparametrizedRegularizer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {t : ℝ → ℝ} {R : E → ℝ} {θ : E}
    (ht : DifferentiableAt ℝ t (R θ)) (hR : DifferentiableAt ℝ R θ) (s : ℝ) :
    gradient (reparametrizedRegularizer t R s) θ = (s * deriv t (R θ)) • gradient R θ :=
  (hasGradientAt_reparametrizedRegularizer ht hR s).gradient

private theorem hasGradientAt_add_fun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).add (hasGradientAt_iff_hasFDerivAt.mp hg)

/-- Reparametrization stationarity equivalence: `θ*` is a stationary point of
`θ ↦ F θ + s * t (R θ)` iff `θ*` is a stationary point of `θ ↦ F θ + (s * deriv t (R θ*)) * R θ`. -/
theorem reparametrized_stationarity_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F R : E → ℝ} {t : ℝ → ℝ} {θStar : E}
    (hF : DifferentiableAt ℝ F θStar) (hR : DifferentiableAt ℝ R θStar)
    (ht : DifferentiableAt ℝ t (R θStar)) (s : ℝ) :
    gradient (fun θ ↦ F θ + reparametrizedRegularizer t R s θ) θStar = 0 ↔
      gradient (fun θ ↦ F θ + (s * deriv t (R θStar)) * R θ) θStar = 0 := by
  have h1 : gradient (fun θ ↦ F θ + reparametrizedRegularizer t R s θ) θStar =
      gradient F θStar + (s * deriv t (R θStar)) • gradient R θStar :=
    (hasGradientAt_add_fun hF.hasGradientAt
      (hasGradientAt_reparametrizedRegularizer ht hR s)).gradient
  have hR' : HasGradientAt (fun θ ↦ (s * deriv t (R θStar)) * R θ)
      ((s * deriv t (R θStar)) • gradient R θStar) θStar := by
    rw [hasGradientAt_iff_hasFDerivAt, map_smul]
    exact (hasGradientAt_iff_hasFDerivAt.mp hR.hasGradientAt).const_mul (s * deriv t (R θStar))
  have h2 : gradient (fun θ ↦ F θ + (s * deriv t (R θStar)) * R θ) θStar =
      gradient F θStar + (s * deriv t (R θStar)) • gradient R θStar :=
    (hasGradientAt_add_fun hF.hasGradientAt hR').gradient
  rw [h1, h2]

end BayesianPrecisionAndReparametrization

section RidgeAndPolynomialRegression

/-- Polynomial feature map `x ↦ (1, x, x^2, ..., x^{p-1})` in `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def polyFeature (p : ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun j : Fin p ↦ x ^ (j : ℕ))

@[simp]
theorem polyFeature_apply (p : ℕ) (x : ℝ) (j : Fin p) :
    polyFeature p x j = x ^ (j : ℕ) := by
  unfold polyFeature; rfl

/-- Polynomial Vandermonde-style design matrix `X_{i,j} = (x i) ^ j` for sample nodes `x`. -/
def polyDesignMatrix {n : ℕ} (p : ℕ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of (fun i j ↦ (x i) ^ (j : ℕ))

@[simp]
theorem polyDesignMatrix_apply {n : ℕ} (p : ℕ) (x : Fin n → ℝ) (i : Fin n) (j : Fin p) :
    polyDesignMatrix p x i j = (x i) ^ (j : ℕ) := by
  unfold polyDesignMatrix; rfl

/-- Ridge-regularized normal matrix `Xᵀ * X + s • 1` in `Matrix (Fin p) (Fin p) ℝ`. -/
def ridgeMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (s : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Xᵀ * X + s • (1 : Matrix (Fin p) (Fin p) ℝ)

theorem ridgeMatrix_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (s : ℝ) :
    ridgeMatrix X s = Xᵀ * X + s • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  unfold ridgeMatrix; rfl

private theorem dotProduct_transpose_mul_self {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (u v : Fin p → ℝ) :
    dotProduct (X *ᵥ u) (X *ᵥ v) = dotProduct u ((Xᵀ * X) *ᵥ v) := by
  calc
    dotProduct (X *ᵥ u) (X *ᵥ v)
        = dotProduct ((X *ᵥ u) ᵥ* X) v := by
          rw [Matrix.dotProduct_mulVec]
    _ = dotProduct (Xᵀ *ᵥ (X *ᵥ u)) v := by
          rw [← Matrix.mulVec_transpose]
    _ = dotProduct ((Xᵀ * X) *ᵥ u) v := by
          rw [Matrix.mulVec_mulVec]
    _ = dotProduct u ((Xᵀ * X) *ᵥ v) := by
          have hT : (Xᵀ * X)ᵀ = Xᵀ * X := by simp [Matrix.transpose_mul]
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hjk : (Xᵀ * X) k j = (Xᵀ * X) j k := by
            rw [← hT, Matrix.transpose_apply, hT]
          rw [hjk]
          ring

private theorem posSemidef_transpose_mul_self_real {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (Xᵀ * X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · simp [Matrix.IsHermitian, Matrix.transpose_mul]
  · simp only [star_trivial]
    rw [← dotProduct_transpose_mul_self]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

private theorem posDef_smul_one_real (p : ℕ) {s : ℝ} (hs : 0 < s) :
    (s • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    by_cases h : i = j <;> simp [h, eq_comm]
  · obtain ⟨i, hxi⟩ := Finsupp.ne_iff.mp hx
    have hi : i ∈ x.support := Finsupp.mem_support_iff.mpr hxi
    refine Finsupp.sum_pos' (fun j _ ↦ Finsupp.sum_nonneg fun k _ ↦ ?_) ⟨i, hi, ?_⟩
    · by_cases hjk : j = k
      · subst hjk
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, star_trivial]
        nlinarith [sq_nonneg (x j)]
      · simp [hjk]
    · refine Finsupp.sum_pos' (fun k _ ↦ ?_) ⟨i, hi, ?_⟩
      · by_cases hik : i = k
        · subst hik
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, star_trivial]
          nlinarith [sq_nonneg (x i)]
        · simp [hik]
      · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, star_trivial]
        have hsq : x i * s * x i = s * x i ^ 2 := by ring
        rw [hsq]
        exact mul_pos hs (sq_pos_of_ne_zero hxi)

/-- For `s > 0`, the ridge normal matrix `Xᵀ * X + s • 1` is strictly positive definite. -/
theorem ridgeMatrix_posDef {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {s : ℝ} (hs : 0 < s) :
    (ridgeMatrix X s).PosDef :=
  (posDef_smul_one_real p hs).posSemidef_add (posSemidef_transpose_mul_self_real X)

/-- For `s > 0`, the ridge normal matrix `Xᵀ * X + s • 1` is invertible (`IsUnit`). -/
theorem isUnit_ridgeMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {s : ℝ} (hs : 0 < s) :
    IsUnit (ridgeMatrix X s) :=
  (ridgeMatrix_posDef X hs).isUnit

/-- Unnormalized ridge regression objective `∑ i, ((X *ᵥ θ) i - y i) ^ 2 + s * ∑ j, θ j ^ 2`. -/
def ridgeObjective {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (s : ℝ)
    (θ : Fin p → ℝ) : ℝ :=
  ∑ i : Fin n, ((X *ᵥ θ) i - y i) ^ 2 + s * ∑ j : Fin p, θ j ^ 2

theorem ridgeObjective_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (s : ℝ)
    (θ : Fin p → ℝ) :
    ridgeObjective X y s θ =
      ∑ i : Fin n, ((X *ᵥ θ) i - y i) ^ 2 + s * ∑ j : Fin p, θ j ^ 2 := by
  unfold ridgeObjective; rfl

/-- Exact coordinate gradient of `ridgeObjective X y s` at `θ`:
`2 • ((Xᵀ * X + s • 1) *ᵥ θ - Xᵀ *ᵥ y)`. -/
def ridgeGradient {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (s : ℝ)
    (θ : Fin p → ℝ) : Fin p → ℝ :=
  (2 : ℝ) • ((ridgeMatrix X s) *ᵥ θ - Xᵀ *ᵥ y)

theorem ridgeGradient_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (s : ℝ)
    (θ : Fin p → ℝ) :
    ridgeGradient X y s θ = (2 : ℝ) • ((ridgeMatrix X s) *ᵥ θ - Xᵀ *ᵥ y) := by
  unfold ridgeGradient; rfl

private theorem sum_sq_mulVec_sub_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (θ : Fin p → ℝ) :
    ∑ i : Fin n, ((X *ᵥ θ) i - y i) ^ 2 =
      dotProduct θ ((Xᵀ * X) *ᵥ θ) - 2 * dotProduct θ (Xᵀ *ᵥ y) + dotProduct y y := by
  have hquad : ∑ i : Fin n, (X *ᵥ θ) i ^ 2 = dotProduct θ ((Xᵀ * X) *ᵥ θ) := by
    calc
      ∑ i : Fin n, (X *ᵥ θ) i ^ 2 = dotProduct (X *ᵥ θ) (X *ᵥ θ) := by
        simp [dotProduct, sq]
      _ = dotProduct θ ((Xᵀ * X) *ᵥ θ) := dotProduct_transpose_mul_self X θ θ
  have hcross : ∑ i : Fin n, (X *ᵥ θ) i * y i = dotProduct θ (Xᵀ *ᵥ y) := by
    calc
      ∑ i : Fin n, (X *ᵥ θ) i * y i = dotProduct y (X *ᵥ θ) := by
        simp [dotProduct, mul_comm]
      _ = dotProduct (y ᵥ* X) θ := Matrix.dotProduct_mulVec y X θ
      _ = dotProduct (Xᵀ *ᵥ y) θ := by rw [← Matrix.mulVec_transpose]
      _ = dotProduct θ (Xᵀ *ᵥ y) := dotProduct_comm _ _
  calc
    ∑ i : Fin n, ((X *ᵥ θ) i - y i) ^ 2
        = ∑ i : Fin n, ((X *ᵥ θ) i ^ 2 - 2 * ((X *ᵥ θ) i * y i) + y i ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = (∑ i : Fin n, (X *ᵥ θ) i ^ 2) - 2 * (∑ i : Fin n, (X *ᵥ θ) i * y i) +
          ∑ i : Fin n, y i ^ 2 := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = dotProduct θ ((Xᵀ * X) *ᵥ θ) - 2 * dotProduct θ (Xᵀ *ᵥ y) + dotProduct y y := by
          rw [hquad, hcross]
          simp [dotProduct, sq]

/-- Quadratic expansion of `ridgeObjective X y s θ` in terms of `ridgeMatrix X s`. -/
theorem ridgeObjective_eq_quadratic {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (s : ℝ) (θ : Fin p → ℝ) :
    ridgeObjective X y s θ =
      dotProduct θ ((ridgeMatrix X s) *ᵥ θ) - 2 * dotProduct θ (Xᵀ *ᵥ y) + dotProduct y y := by
  rw [ridgeObjective_def, sum_sq_mulVec_sub_eq]
  have hreg : s * ∑ j : Fin p, θ j ^ 2 =
      dotProduct θ ((s • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ θ) := by
    simp [dotProduct, Matrix.smul_mulVec, Finset.mul_sum, sq]
    ring_nf
  rw [hreg, ridgeMatrix_def, Matrix.add_mulVec, dotProduct_add]
  ring

/-- Continuous linear functional `v ↦ dotProduct (ridgeGradient X y s θ) v` representing the
Fréchet derivative of `ridgeObjective X y s` at `θ`. -/
noncomputable def ridgeGradientCLM {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (s : ℝ) (θ : Fin p → ℝ) : (Fin p → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin p,
    (ridgeGradient X y s θ j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j

@[simp]
theorem ridgeGradientCLM_apply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (s : ℝ) (θ v : Fin p → ℝ) :
    ridgeGradientCLM X y s θ v = dotProduct (ridgeGradient X y s θ) v := by
  simp [ridgeGradientCLM, dotProduct]

/-- Directional derivative of `ridgeObjective X y s` at `θ` in direction `v` equals
`dotProduct (ridgeGradient X y s θ) v`. -/
theorem hasFDerivAt_ridgeObjective {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (s : ℝ) (θ : Fin p → ℝ) :
    HasFDerivAt (ridgeObjective X y s) (ridgeGradientCLM X y s θ) θ := by
  have hdata : HasFDerivAt (fun w : Fin p → ℝ ↦ ∑ i : Fin n, ((X *ᵥ w) i - y i) ^ 2)
      (∑ i : Fin n, (2 * ((X *ᵥ θ) i - y i)) •
        (∑ j : Fin p, X i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j)) θ := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hrow : HasFDerivAt (fun w : Fin p → ℝ ↦ (X *ᵥ w) i - y i)
        (∑ j : Fin p, X i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j) θ := by
      have hsum : HasFDerivAt (fun w : Fin p → ℝ ↦ ∑ j : Fin p, X i j * w j)
          (∑ j : Fin p, X i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j) θ :=
        HasFDerivAt.fun_sum fun j _ ↦
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).hasFDerivAt).const_mul
            (X i j)
      simpa [Matrix.mulVec, dotProduct] using hsum.sub_const (y i)
    have hmul : HasFDerivAt (fun w : Fin p → ℝ ↦ ((X *ᵥ w) i - y i) * ((X *ᵥ w) i - y i))
        (((X *ᵥ θ) i - y i) •
            (∑ j : Fin p, X i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j) +
          ((X *ᵥ θ) i - y i) •
            (∑ j : Fin p,
              X i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j)) θ :=
      hrow.mul hrow
    have hsqfn : (fun w : Fin p → ℝ ↦ ((X *ᵥ w) i - y i) ^ 2) =
        fun w : Fin p → ℝ ↦ ((X *ᵥ w) i - y i) * ((X *ᵥ w) i - y i) :=
      funext fun w ↦ sq _
    have hsqderiv : (((X *ᵥ θ) i - y i) •
          (∑ j : Fin p, X i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j) +
        ((X *ᵥ θ) i - y i) •
          (∑ j : Fin p, X i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j)) =
        (2 * ((X *ᵥ θ) i - y i)) •
          (∑ j : Fin p, X i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j) := by
      rw [← add_smul, ← two_mul]
    rw [hsqfn, ← hsqderiv]
    exact hmul
  have hreg : HasFDerivAt (fun w : Fin p → ℝ ↦ s * ∑ j : Fin p, w j ^ 2)
      (s • ∑ j : Fin p, (2 * θ j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j) θ := by
    have hsum : HasFDerivAt (fun w : Fin p → ℝ ↦ ∑ j : Fin p, w j ^ 2)
        (∑ j : Fin p, (2 * θ j) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j) θ := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hp :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j).hasFDerivAt (x := θ)
      have hmul : HasFDerivAt (fun w : Fin p → ℝ ↦ w j * w j)
          (θ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j +
            θ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j) θ :=
        hp.mul hp
      have hsqfn : (fun w : Fin p → ℝ ↦ w j ^ 2) = fun w : Fin p → ℝ ↦ w j * w j :=
        funext fun w ↦ sq _
      have hsqderiv : θ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j +
          θ j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j =
          (2 * θ j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j := by
        rw [← add_smul, ← two_mul]
      rw [hsqfn, ← hsqderiv]
      exact hmul
    exact hsum.const_mul s
  have htot := hdata.add hreg
  have hderiv :
      ((∑ i : Fin n, (2 * ((X *ᵥ θ) i - y i)) •
          (∑ j : Fin p, X i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j)) +
        s • ∑ j : Fin p, (2 * θ j) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ) j) =
      ridgeGradientCLM X y s θ := by
    ext v
    rw [ridgeGradientCLM_apply]
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have h1 : (∑ i : Fin n, (2 * ((X *ᵥ θ) i - y i)) * ∑ j : Fin p, X i j * v j) =
        2 * (dotProduct (X *ᵥ θ) (X *ᵥ v) - dotProduct y (X *ᵥ v)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
    have h2 : dotProduct y (X *ᵥ v) = dotProduct (Xᵀ *ᵥ y) v := by
      calc
        dotProduct y (X *ᵥ v) = dotProduct (y ᵥ* X) v := Matrix.dotProduct_mulVec y X v
        _ = dotProduct (Xᵀ *ᵥ y) v := by rw [← Matrix.mulVec_transpose]
    have h3 : dotProduct θ ((Xᵀ * X) *ᵥ v) = dotProduct ((Xᵀ * X) *ᵥ θ) v := by
      rw [← dotProduct_transpose_mul_self, dotProduct_comm, dotProduct_transpose_mul_self,
        dotProduct_comm]
    have h4 : s * ∑ j : Fin p, 2 * θ j * v j =
        2 * dotProduct ((s • (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ θ) v := by
      simp [dotProduct, Matrix.smul_mulVec, Finset.mul_sum]
      ring
    rw [h1, dotProduct_transpose_mul_self, h2, h3, h4, ridgeGradient_def, ridgeMatrix_def,
      smul_dotProduct, sub_dotProduct, Matrix.add_mulVec, add_dotProduct, smul_eq_mul]
    ring
  rw [hderiv] at htot
  exact htot

/-- Ridge regression normal-equation solution `θ*(s) = (Xᵀ * X + s • 1)⁻¹ *ᵥ (Xᵀ *ᵥ y)`. -/
noncomputable def ridgeNormalSolution {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (s : ℝ) : Fin p → ℝ :=
  (ridgeMatrix X s)⁻¹ *ᵥ (Xᵀ *ᵥ y)

theorem ridgeNormalSolution_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (s : ℝ) :
    ridgeNormalSolution X y s = (ridgeMatrix X s)⁻¹ *ᵥ (Xᵀ *ᵥ y) := by
  unfold ridgeNormalSolution; rfl

/-- Stationarity equivalence for ridge regression (`s > 0`):
`ridgeGradient X y s θ = 0` iff `(Xᵀ * X + s • 1) *ᵥ θ = Xᵀ *ᵥ y` iff
`θ = ridgeNormalSolution X y s`. -/
theorem ridge_stationarity_iff_normal_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {s : ℝ} (hs : 0 < s) (θ : Fin p → ℝ) :
    ridgeGradient X y s θ = 0 ↔ θ = ridgeNormalSolution X y s := by
  have hu : IsUnit (ridgeMatrix X s) := isUnit_ridgeMatrix X hs
  have hdet : IsUnit (ridgeMatrix X s).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [ridgeGradient_def, ridgeNormalSolution_def]
  constructor
  · intro h
    have hsub : (ridgeMatrix X s) *ᵥ θ - Xᵀ *ᵥ y = 0 := by
      ext j
      have hj := congrFun h j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero,
        false_or] at hj
      exact hj
    have hmul : (ridgeMatrix X s) *ᵥ θ = Xᵀ *ᵥ y := sub_eq_zero.mp hsub
    calc
      θ = (1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ θ := (Matrix.one_mulVec θ).symm
      _ = ((ridgeMatrix X s)⁻¹ * ridgeMatrix X s) *ᵥ θ := by
          rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (ridgeMatrix X s)⁻¹ *ᵥ ((ridgeMatrix X s) *ᵥ θ) := by
          rw [Matrix.mulVec_mulVec]
      _ = (ridgeMatrix X s)⁻¹ *ᵥ (Xᵀ *ᵥ y) := by
          rw [hmul]
  · intro h
    subst h
    have hmul : (ridgeMatrix X s) *ᵥ ((ridgeMatrix X s)⁻¹ *ᵥ (Xᵀ *ᵥ y)) = Xᵀ *ᵥ y := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [hmul, sub_self, smul_zero]

/-- Exact ridge regression Hessian `H = 2 • (Xᵀ * X + s • 1)` and complexity gradient
`ρ = (2 : ℝ) • θ`. -/
def ridgeHessian {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (s : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (2 : ℝ) • ridgeMatrix X s

theorem ridgeHessian_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (s : ℝ) :
    ridgeHessian X s = (2 : ℝ) • ridgeMatrix X s := by
  unfold ridgeHessian; rfl

private theorem matrix_inv_smul_real {p : ℕ} {c : ℝ} (hc : c ≠ 0)
    {M : Matrix (Fin p) (Fin p) ℝ} (hu : IsUnit M) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
    Matrix.mul_nonsing_inv _ hdet]

/-- Exact regularity tangent `-H⁻¹ *ᵥ ρ = -(Xᵀ * X + s • 1)⁻¹ *ᵥ θ` for ridge regression
with objective `∑ i, ((X *ᵥ θ) i - y i)² + s * ∑ j, θ j²` and `s > 0`. -/
theorem ridgeRegularityTangent_eq {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) {s : ℝ}
    (hs : 0 < s) (θ : Fin p → ℝ) :
    -((ridgeHessian X s)⁻¹ *ᵥ ((2 : ℝ) • θ)) = -((ridgeMatrix X s)⁻¹ *ᵥ θ) := by
  have hu : IsUnit (ridgeMatrix X s) := isUnit_ridgeMatrix X hs
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  rw [ridgeHessian, matrix_inv_smul_real h2 hu, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, inv_mul_cancel₀ h2, one_smul]

/-- Explicit 1-parameter (`p = 1`, `n = 1`, `X = [[1]]`, `s = 1`, `θ = [1]`) witness showing that
the exact ridge regularity tangent is `-[1/2]` whereas `-(Xᵀ X + s I)⁻¹ (2 θ)` (line 1098 of
`rt-preprint.tex`) evaluates to `-[1]`. -/
theorem ridgeRegularityTangent_factor_two_counterexample :
    let X : Matrix (Fin 1) (Fin 1) ℝ := 1
    let θ : Fin 1 → ℝ := fun _ ↦ 1
    (-((ridgeHessian X 1)⁻¹ *ᵥ ((2 : ℝ) • θ))) 0 = -(1 / 2 : ℝ) ∧
      (-((ridgeMatrix X 1)⁻¹ *ᵥ ((2 : ℝ) • θ))) 0 = -(1 : ℝ) := by
  intro X θ
  have hM : ridgeMatrix X 1 = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [X, ridgeMatrix]
    norm_num
  have hu1 : IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ) := isUnit_one
  have hinvM : (ridgeMatrix X 1)⁻¹ = (2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hM, matrix_inv_smul_real two_ne_zero hu1, inv_one]
  have h4 : (2 : ℝ) * 2 = 4 := by norm_num
  have hinvH : (ridgeHessian X 1)⁻¹ = (4 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [ridgeHessian, hM, smul_smul, h4, matrix_inv_smul_real (by norm_num) hu1, inv_one]
  constructor
  · simp [hinvH, θ, Matrix.smul_mulVec]
    norm_num
  · simp [hinvM, θ, Matrix.smul_mulVec]

end RidgeAndPolynomialRegression

end Papers.arxiv_2411_15292

end
