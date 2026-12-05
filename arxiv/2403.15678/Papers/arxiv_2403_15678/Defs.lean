module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe-André Luneau,
   "Conservative Surrogate Models for Optimization with the Active Subspace Method",
   arXiv:2403.15678 (v1), https://arxiv.org/abs/2403.15678
   (DOI: 10.1080/0305215X.2025.2453542). Original paper copyright (c) 2024
   Philippe-André Luneau, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Constrained Optimization and Active Subspace Geometry

Foundational constrained optimization, conservative surrogate, and active subspace geometric
constructions from Sections 1 and 2.1 of `arXiv:2403.15678v1` (in Lean under standard Lean axioms):

1. **Constrained optimization (`Optimization`)**: feasible sets $\{x \in X \mid G(x) \le 0\}$,
   constrained minimizers, conservative surrogates ($G \le \tilde{G}$ on $X$), feasible-set
   inclusion, and admissibility of surrogate minimizers.
2. **Active subspace geometry and conditional expectation (`ActiveSubspace`)**: weighted measure
   $\mathrm{d}\mu_\rho = \rho\,\mathrm{d}x$, seminorm $\|g\|_{2,\rho}$, continuous and Monte Carlo
   gradient covariance matrices $\Sigma_f$ and $C$, orthogonal block partition $W = [W_1, W_2]$,
   volume-preserving linear isometry `ActiveSubspace.reconstructEquiv`, joint/marginal/conditional
   densities, conditional expectation $f_{\mathrm{AS}}$, the law of total expectation, and the
   Monte Carlo estimator $f_{\mathrm{MC}}$.

## Main declarations

* `Optimization.feasibleSet`, `Optimization.IsConstrainedMinimizer`,
  `Optimization.IsConservativeSurrogate`,
  `Optimization.feasibleSet_subset_of_isConservativeSurrogate`,
  `Optimization.mem_feasibleSet_of_isConstrainedMinimizer_surrogate`.
* `ActiveSubspace.rhoMeasure`, `ActiveSubspace.integral_rhoMeasure_eq`,
  `ActiveSubspace.normL2Rho`, `ActiveSubspace.normL2Rho_add_le`,
  `ActiveSubspace.gradCovMatrix`, `ActiveSubspace.mcGradCovMatrix`.
* `ActiveSubspace.activeMatrix`, `ActiveSubspace.inactiveMatrix`, `ActiveSubspace.activeProj`,
  `ActiveSubspace.inactiveProj`, `ActiveSubspace.reconstruct`, `ActiveSubspace.reconstructEquiv`,
  `ActiveSubspace.measurePreserving_reconstructEquiv`.
* `ActiveSubspace.jointDensity`, `ActiveSubspace.marginalActiveDensity`,
  `ActiveSubspace.condInactiveDensity`, `ActiveSubspace.activeSubspaceFun`,
  `ActiveSubspace.integral_activeSubspaceFun_mul_marginalActiveDensity`,
  `ActiveSubspace.mcEstimator`.

## Source correspondence

* Section 1 (`\label{eq:nlproblem}`, `draft.tex:121-130`): `Optimization.feasibleSet`,
  `Optimization.IsConstrainedMinimizer`, `Optimization.IsConservativeSurrogate`,
  `Optimization.feasibleSet_subset_of_isConservativeSurrogate`,
  `Optimization.mem_feasibleSet_of_isConstrainedMinimizer_surrogate`.
* Section 2.1 (`\label{eq:approxAS}`, `draft.tex:146-182`): `ActiveSubspace.rhoMeasure`,
  `ActiveSubspace.normL2Rho`, `ActiveSubspace.gradCovMatrix`, `ActiveSubspace.mcGradCovMatrix`,
  `ActiveSubspace.activeMatrix`, `ActiveSubspace.inactiveMatrix`, `ActiveSubspace.activeProj`,
  `ActiveSubspace.inactiveProj`, `ActiveSubspace.reconstruct`, `ActiveSubspace.activeDomain`,
  `ActiveSubspace.inactiveDomain`, `ActiveSubspace.jointDensity`,
  `ActiveSubspace.marginalActiveDensity`, `ActiveSubspace.condInactiveDensity`,
  `ActiveSubspace.activeSubspaceFun`,
  `ActiveSubspace.integral_activeSubspaceFun_mul_marginalActiveDensity`,
  `ActiveSubspace.mcEstimator`.
  (Notation note: in `draft.tex:155`, `ActiveSubspace.gradCovMatrix` includes the sampling density
  weight $\rho(x)$ matching the $\rho$-weighted norm on `draft.tex:193`.)
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Matrix Real Topology ENNReal

namespace Papers.arxiv_2403_15678

/-! ### 1. Constrained Optimization and Conservative Surrogates -/

namespace Optimization

section ConstrainedOptimization

variable {α : Type*}

/-- The feasible set $\{x \in X \mid G(x) \le 0\}$ of an inequality-constrained problem on $X$. -/
def feasibleSet (X : Set α) (G : α → ℝ) : Set α := {x ∈ X | G x ≤ 0}

@[grind =] theorem feasibleSet_def (X : Set α) (G : α → ℝ) :
    feasibleSet X G = {x ∈ X | G x ≤ 0} := rfl
@[simp, grind =] theorem mem_feasibleSet_iff {X : Set α} {G : α → ℝ} {x : α} :
    x ∈ feasibleSet X G ↔ x ∈ X ∧ G x ≤ 0 := Iff.rfl

/-- Every feasible point belongs to the ambient design domain $X$. -/
theorem feasibleSet_subset (X : Set α) (G : α → ℝ) : feasibleSet X G ⊆ X := fun _ hx ↦ hx.1

/-- Global minimizer of $F$ over $\{x \in X \mid G(x) \le 0\}$. -/
def IsConstrainedMinimizer (X : Set α) (F G : α → ℝ) (xStar : α) : Prop :=
  xStar ∈ feasibleSet X G ∧ ∀ x ∈ feasibleSet X G, F xStar ≤ F x

theorem isConstrainedMinimizer_def (X : Set α) (F G : α → ℝ) (xStar : α) :
    IsConstrainedMinimizer X F G xStar =
      (xStar ∈ feasibleSet X G ∧ ∀ x ∈ feasibleSet X G, F xStar ≤ F x) := rfl
@[simp, grind =] theorem isConstrainedMinimizer_iff {X : Set α} {F G : α → ℝ} {xStar : α} :
    IsConstrainedMinimizer X F G xStar ↔
      (xStar ∈ X ∧ G xStar ≤ 0) ∧ ∀ x ∈ X, G x ≤ 0 → F xStar ≤ F x := by
  simp [isConstrainedMinimizer_def]

/-- Pointwise conservativeness of a surrogate $\tilde{G}$ for $G$ on $X$:
$G(x) \le \tilde{G}(x)$ for every $x \in X$. -/
def IsConservativeSurrogate (X : Set α) (G Gtilde : α → ℝ) : Prop :=
  ∀ x ∈ X, G x ≤ Gtilde x

theorem isConservativeSurrogate_def (X : Set α) (G Gtilde : α → ℝ) :
    IsConservativeSurrogate X G Gtilde = (∀ x ∈ X, G x ≤ Gtilde x) := rfl
@[grind =] theorem isConservativeSurrogate_iff {X : Set α} {G Gtilde : α → ℝ} :
    IsConservativeSurrogate X G Gtilde ↔ ∀ x ∈ X, G x ≤ Gtilde x := Iff.rfl

/-- Every constraint function is a conservative surrogate for itself on $X$. -/
@[simp, refl] theorem IsConservativeSurrogate.refl (X : Set α) (G : α → ℝ) :
    IsConservativeSurrogate X G G := fun _ _ ↦ le_rfl

/-- Pointwise conservativeness of surrogates on $X$ is transitive. -/
theorem IsConservativeSurrogate.trans {X : Set α} {G₁ G₂ G₃ : α → ℝ}
    (h₁₂ : IsConservativeSurrogate X G₁ G₂) (h₂₃ : IsConservativeSurrogate X G₂ G₃) :
    IsConservativeSurrogate X G₁ G₃ :=
  fun x hx ↦ (h₁₂ x hx).trans (h₂₃ x hx)

/-- **Conservative feasible-set inclusion**: if $\tilde{G}$ is conservative for $G$ on $X$, then
$\{x \in X \mid \tilde{G}(x) \le 0\} \subseteq \{x \in X \mid G(x) \le 0\}$. -/
theorem feasibleSet_subset_of_isConservativeSurrogate {X : Set α} {G Gtilde : α → ℝ}
    (h : IsConservativeSurrogate X G Gtilde) : feasibleSet X Gtilde ⊆ feasibleSet X G :=
  fun x hx ↦ ⟨hx.1, (h x hx.1).trans hx.2⟩

/-- **Admissibility of conservative-surrogate minimizers**: any constrained minimizer of $F$ under
a conservative surrogate $\tilde{G} \le 0$ on $X$ is feasible for $G \le 0$ on $X$. -/
theorem mem_feasibleSet_of_isConstrainedMinimizer_surrogate {X : Set α} {F G Gtilde : α → ℝ}
    {xStar : α} (hCons : IsConservativeSurrogate X G Gtilde)
    (hMin : IsConstrainedMinimizer X F Gtilde xStar) : xStar ∈ feasibleSet X G :=
  feasibleSet_subset_of_isConservativeSurrogate hCons hMin.1

end ConstrainedOptimization

end Optimization

/-! ### 2. Active Subspace Geometry and Conditional Expectation -/

namespace ActiveSubspace

section RhoMeasureAndNorm

variable {D : ℕ}

/-- The measure $\mathrm{d}\mu_\rho = \rho\,\mathrm{d}x$ on $\mathbb{R}^D$ with density $\rho$
with respect to Lebesgue `volume`. -/
noncomputable def rhoMeasure (ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin D)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)

@[grind =] theorem rhoMeasure_def (ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    rhoMeasure ρ = volume.withDensity fun x ↦ ENNReal.ofReal (ρ x) := rfl

/-- When $\rho \ge 0$ everywhere and $\int \rho(x)\,\mathrm{d}x = 1$, `ActiveSubspace.rhoMeasure ρ`
is a probability measure on $\mathbb{R}^D$. -/
theorem isProbabilityMeasure_rhoMeasure {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (h_nonneg : ∀ x, 0 ≤ ρ x) (h_int : ∫ x, ρ x = 1) :
    IsProbabilityMeasure (rhoMeasure ρ) := by
  have hint : Integrable ρ volume := by by_contra hni; linarith [integral_undef hni]
  refine ⟨?_⟩
  rw [rhoMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall h_nonneg), h_int,
    ENNReal.ofReal_one]

/-- Weighted $L^2$ seminorm $\|g\|_{2,\rho} = \sqrt{\int g(x)^2 \rho(x)\,\mathrm{d}x}$. -/
noncomputable def normL2Rho (ρ g : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ := √(∫ x, g x ^ 2 * ρ x)

@[grind =] theorem normL2Rho_def (ρ g : EuclideanSpace ℝ (Fin D) → ℝ) :
    normL2Rho ρ g = √(∫ x, g x ^ 2 * ρ x) := rfl

/-- The $\rho$-weighted $L^2$ seminorm is nonnegative. -/
theorem normL2Rho_nonneg (ρ g : EuclideanSpace ℝ (Fin D) → ℝ) : 0 ≤ normL2Rho ρ g :=
  Real.sqrt_nonneg _

@[simp, grind =] theorem normL2Rho_zero (ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    normL2Rho ρ 0 = 0 := by simp [normL2Rho_def]

@[simp, grind =] theorem normL2Rho_fun_zero (ρ : EuclideanSpace ℝ (Fin D) → ℝ) :
    normL2Rho ρ (fun _ ↦ 0) = 0 := by simp [normL2Rho_def]

@[simp, grind =] theorem normL2Rho_neg (ρ g : EuclideanSpace ℝ (Fin D) → ℝ) :
    normL2Rho ρ (-g) = normL2Rho ρ g := by simp [normL2Rho_def]

@[simp] theorem normL2Rho_fun_neg (ρ g : EuclideanSpace ℝ (Fin D) → ℝ) :
    normL2Rho ρ (fun x ↦ -g x) = normL2Rho ρ g := by simp [normL2Rho_def]

/-- For $\beta \ge 0$ and $\int \rho(x)\,\mathrm{d}x = 1$, `normL2Rho ρ (fun _ ↦ β) = β`. -/
theorem normL2Rho_const {ρ : EuclideanSpace ℝ (Fin D) → ℝ} {β : ℝ}
    (hβ : 0 ≤ β) (h_int : ∫ x, ρ x = 1) : normL2Rho ρ (fun _ ↦ β) = β := by
  rw [normL2Rho_def, integral_const_mul, h_int, mul_one, Real.sqrt_sq hβ]

/-- Integration against `ActiveSubspace.rhoMeasure ρ` equals integration against `ρ x` with
respect to Lebesgue `volume`. -/
theorem integral_rhoMeasure_eq {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_meas : AEStronglyMeasurable ρ volume)
    (g : EuclideanSpace ℝ (Fin D) → ℝ) :
    ∫ x, g x ∂(rhoMeasure ρ) = ∫ x, g x * ρ x := by
  rw [rhoMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    hρ_meas.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hρ_nonneg x), smul_eq_mul, mul_comm]

private theorem integral_sq_rhoMeasure_eq {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_meas : AEStronglyMeasurable ρ volume)
    (g : EuclideanSpace ℝ (Fin D) → ℝ) :
    ∫ x, g x ^ 2 ∂(rhoMeasure ρ) = ∫ x, g x ^ 2 * ρ x := by
  rw [rhoMeasure_def, integral_withDensity_eq_integral_toReal_smul₀
    hρ_meas.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hρ_nonneg x), smul_eq_mul, mul_comm]

/-- Representation of `ActiveSubspace.normL2Rho` as $\sqrt{\int g(x)^2\,\mathrm{d}\mu_\rho(x)}$. -/
theorem normL2Rho_eq_sqrt_integral_rhoMeasure {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_meas : AEStronglyMeasurable ρ volume)
    (g : EuclideanSpace ℝ (Fin D) → ℝ) :
    normL2Rho ρ g = √(∫ x, g x ^ 2 ∂(rhoMeasure ρ)) := by
  rw [normL2Rho_def, integral_sq_rhoMeasure_eq hρ_nonneg hρ_meas]

/-- Identification of `ActiveSubspace.normL2Rho` with `MeasureTheory.lpNorm g 2 (rhoMeasure ρ)`. -/
theorem normL2Rho_eq_lpNorm {ρ g : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_meas : AEStronglyMeasurable ρ volume)
    (hg : MemLp g 2 (rhoMeasure ρ)) : normL2Rho ρ g = lpNorm g 2 (rhoMeasure ρ) := by
  rw [normL2Rho_eq_sqrt_integral_rhoMeasure hρ_nonneg hρ_meas,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hg.aestronglyMeasurable]
  simp [Real.sqrt_eq_rpow]

/-- **Triangle inequality for `ActiveSubspace.normL2Rho` (addition)** on $L^2(\mu_\rho)$. -/
theorem normL2Rho_add_le {ρ g₁ g₂ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_meas : AEStronglyMeasurable ρ volume)
    (hg₁ : MemLp g₁ 2 (rhoMeasure ρ)) (hg₂ : MemLp g₂ 2 (rhoMeasure ρ)) :
    normL2Rho ρ (g₁ + g₂) ≤ normL2Rho ρ g₁ + normL2Rho ρ g₂ := by
  rw [normL2Rho_eq_lpNorm hρ_nonneg hρ_meas (hg₁.add hg₂),
    normL2Rho_eq_lpNorm hρ_nonneg hρ_meas hg₁, normL2Rho_eq_lpNorm hρ_nonneg hρ_meas hg₂]
  exact lpNorm_add_le hg₁ one_le_two

/-- **Triangle inequality for `ActiveSubspace.normL2Rho` (subtraction)** on $L^2(\mu_\rho)$. -/
theorem normL2Rho_sub_le {ρ g₁ g₂ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_meas : AEStronglyMeasurable ρ volume)
    (hg₁ : MemLp g₁ 2 (rhoMeasure ρ)) (hg₂ : MemLp g₂ 2 (rhoMeasure ρ)) :
    normL2Rho ρ (g₁ - g₂) ≤ normL2Rho ρ g₁ + normL2Rho ρ g₂ := by
  rw [normL2Rho_eq_lpNorm hρ_nonneg hρ_meas (hg₁.sub hg₂),
    normL2Rho_eq_lpNorm hρ_nonneg hρ_meas hg₁, normL2Rho_eq_lpNorm hρ_nonneg hρ_meas hg₂]
  exact lpNorm_sub_le hg₁ one_le_two

end RhoMeasureAndNorm

section GradientCovariance

variable {D M : ℕ}

/-- Continuous gradient covariance matrix
$(\Sigma_f)_{ij} = \int \partial_i f(x)\,\partial_j f(x)\,\rho(x)\,\mathrm{d}x$. -/
noncomputable def gradCovMatrix (ρ f : EuclideanSpace ℝ (Fin D) → ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦
    ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) * fderiv ℝ f x (EuclideanSpace.single j 1) * ρ x

theorem gradCovMatrix_def (ρ f : EuclideanSpace ℝ (Fin D) → ℝ) :
    gradCovMatrix ρ f = Matrix.of fun i j ↦
      ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) *
        fderiv ℝ f x (EuclideanSpace.single j 1) * ρ x := rfl
@[simp, grind =] theorem gradCovMatrix_apply (ρ f : EuclideanSpace ℝ (Fin D) → ℝ) (i j : Fin D) :
    gradCovMatrix ρ f i j =
      ∫ x, fderiv ℝ f x (EuclideanSpace.single i 1) *
        fderiv ℝ f x (EuclideanSpace.single j 1) * ρ x := rfl

/-- `ActiveSubspace.gradCovMatrix` is symmetric. -/
theorem isSymm_gradCovMatrix (ρ f : EuclideanSpace ℝ (Fin D) → ℝ) :
    (gradCovMatrix ρ f).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, gradCovMatrix_apply]; congr 1 with x; ring

/-- `ActiveSubspace.gradCovMatrix` is Hermitian. -/
theorem isHermitian_gradCovMatrix (ρ f : EuclideanSpace ℝ (Fin D) → ℝ) :
    (gradCovMatrix ρ f).IsHermitian := by
  ext i j; simpa using congrArg (fun A : Matrix (Fin D) (Fin D) ℝ ↦ A i j)
    (isSymm_gradCovMatrix ρ f).eq

/-- When $\rho \ge 0$ and all coordinate gradient products are integrable,
`ActiveSubspace.gradCovMatrix ρ f` is positive semidefinite. -/
theorem posSemidef_gradCovMatrix {ρ f : EuclideanSpace ℝ (Fin D) → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (hint : ∀ i j : Fin D, Integrable (fun x ↦
      fderiv ℝ f x (EuclideanSpace.single i 1) *
        fderiv ℝ f x (EuclideanSpace.single j 1) * ρ x) volume) :
    (gradCovMatrix ρ f).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_gradCovMatrix ρ f, fun v ↦ ?_⟩
  have hterm : ∀ i j : Fin D, v i * gradCovMatrix ρ f i j * v j =
      ∫ x, v i * v j * (fderiv ℝ f x (EuclideanSpace.single i 1) *
        fderiv ℝ f x (EuclideanSpace.single j 1) * ρ x) := fun i j ↦ by
    rw [gradCovMatrix_apply, ← integral_const_mul, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
  have hsum : star v ⬝ᵥ gradCovMatrix ρ f *ᵥ v =
      ∑ i : Fin D, ∑ j : Fin D, v i * gradCovMatrix ρ f i j * v j := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hsum]
  simp_rw [hterm]
  have hint2 : ∀ i j : Fin D, Integrable (fun x ↦ v i * v j *
      (fderiv ℝ f x (EuclideanSpace.single i 1) *
        fderiv ℝ f x (EuclideanSpace.single j 1) * ρ x)) volume :=
    fun i j ↦ (hint i j).const_mul (v i * v j)
  simp_rw [fun i ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint2 i j).symm]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint2 i j]
  refine integral_nonneg fun x ↦ ?_
  have hsq : (∑ i : Fin D, ∑ j : Fin D, v i * v j *
      (fderiv ℝ f x (EuclideanSpace.single i 1) *
        fderiv ℝ f x (EuclideanSpace.single j 1) * ρ x)) =
      (∑ i : Fin D, v i * fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 * ρ x := by
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq]
  exact mul_nonneg (sq_nonneg _) (hρ x)

/-- Monte Carlo gradient covariance estimator
$C = M^{-1} \sum_{m=1}^M g_m \otimes g_m \in \mathbb{R}^{D \times D}$. -/
noncomputable def mcGradCovMatrix (grads : Fin M → EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, grads m i * grads m j

theorem mcGradCovMatrix_def (grads : Fin M → EuclideanSpace ℝ (Fin D)) :
    mcGradCovMatrix grads =
      Matrix.of fun i j ↦ (M : ℝ)⁻¹ * ∑ m : Fin M, grads m i * grads m j := rfl
@[simp, grind =] theorem mcGradCovMatrix_apply (grads : Fin M → EuclideanSpace ℝ (Fin D))
    (i j : Fin D) :
    mcGradCovMatrix grads i j = (M : ℝ)⁻¹ * ∑ m : Fin M, grads m i * grads m j := rfl

/-- `ActiveSubspace.mcGradCovMatrix` is symmetric. -/
theorem isSymm_mcGradCovMatrix (grads : Fin M → EuclideanSpace ℝ (Fin D)) :
    (mcGradCovMatrix grads).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, mcGradCovMatrix_apply]
  exact congrArg ((M : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- `ActiveSubspace.mcGradCovMatrix` is Hermitian. -/
theorem isHermitian_mcGradCovMatrix (grads : Fin M → EuclideanSpace ℝ (Fin D)) :
    (mcGradCovMatrix grads).IsHermitian := by
  ext i j; simpa using congrArg (fun A : Matrix (Fin D) (Fin D) ℝ ↦ A i j)
    (isSymm_mcGradCovMatrix grads).eq

/-- `ActiveSubspace.mcGradCovMatrix` is unconditionally positive semidefinite. -/
theorem posSemidef_mcGradCovMatrix (grads : Fin M → EuclideanSpace ℝ (Fin D)) :
    (mcGradCovMatrix grads).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_mcGradCovMatrix grads, fun v ↦ ?_⟩
  have heq : star v ⬝ᵥ mcGradCovMatrix grads *ᵥ v =
      (M : ℝ)⁻¹ * ∑ m : Fin M, (∑ i : Fin D, v i * grads m i) ^ 2 := by
    calc
      star v ⬝ᵥ mcGradCovMatrix grads *ᵥ v
        = ∑ i : Fin D, ∑ j : Fin D, ∑ m : Fin M,
            (M : ℝ)⁻¹ * (v i * grads m i * (v j * grads m j)) := by
          simp only [dotProduct, Matrix.mulVec, mcGradCovMatrix_apply, star_trivial,
            Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun m _ ↦ by ring
      _ = ∑ m : Fin M, ∑ i : Fin D, ∑ j : Fin D,
            (M : ℝ)⁻¹ * (v i * grads m i * (v j * grads m j)) := by
          simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun (j : Fin D) (m : Fin M) ↦
              (M : ℝ)⁻¹ * (v _ * grads m _ * (v j * grads m j)))]
          exact Finset.sum_comm
      _ = (M : ℝ)⁻¹ * ∑ m : Fin M, (∑ i : Fin D, v i * grads m i) ^ 2 := by
          simp only [sq, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end GradientCovariance

section BlockPartition

variable {d D : ℕ}

private def finSplitEquiv (hd : d ≤ D) : Fin d ⊕ Fin (D - d) ≃ Fin D where
  toFun
    | Sum.inl j => Fin.castLE hd j
    | Sum.inr k => ⟨d + k.1, by omega⟩
  invFun i := if h : i.1 < d then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - d, by omega⟩
  left_inv
    | Sum.inl j => by simp [j.isLt]
    | Sum.inr k => by
        have hnot : ¬ (d + k.1 < d) := by omega
        simp [hnot]
  right_inv i := by
    by_cases h : i.1 < d
    · simp [h]
    · simp only [h, ↓reduceDIte]; ext; simp only; omega

private theorem sum_fin_split {M : Type*} [AddCommMonoid M] (hd : d ≤ D) (g : Fin D → M) :
    (∑ l : Fin D, g l) =
      (∑ j : Fin d, g (Fin.castLE hd j)) + ∑ k : Fin (D - d), g ⟨d + k.1, by omega⟩ := by
  rw [← (finSplitEquiv hd).sum_comp, Fintype.sum_sum_type]; rfl

/-- Active-subspace column block $W_1 \in \mathbb{R}^{D \times d}$ (first $d$ columns of $W$). -/
def activeMatrix (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin d) ℝ :=
  Matrix.of fun i j ↦ W i (Fin.castLE hd j)

theorem activeMatrix_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ) :
    activeMatrix hd W = Matrix.of fun i j ↦ W i (Fin.castLE hd j) := rfl
@[simp, grind =] theorem activeMatrix_apply (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (i : Fin D) (j : Fin d) : activeMatrix hd W i j = W i (Fin.castLE hd j) := rfl

/-- Inactive column block $W_2 \in \mathbb{R}^{D \times (D - d)}$ (last $D - d$ columns). -/
def inactiveMatrix (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ) : Matrix (Fin D) (Fin (D - d)) ℝ :=
  Matrix.of fun i k ↦ W i ⟨d + k.1, by omega⟩

theorem inactiveMatrix_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ) :
    inactiveMatrix hd W = Matrix.of fun i k ↦ W i ⟨d + k.1, by omega⟩ := rfl
@[simp, grind =] theorem inactiveMatrix_apply (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (i : Fin D) (k : Fin (D - d)) : inactiveMatrix hd W i k = W i ⟨d + k.1, by omega⟩ := rfl

/-- Active-subspace linear projection $W_1^\top : \mathbb{R}^D \to \mathbb{R}^d$. -/
noncomputable def activeProj (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (Matrix.toEuclideanLin (activeMatrix hd W)ᵀ).toContinuousLinearMap

theorem activeProj_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ) :
    activeProj hd W = (Matrix.toEuclideanLin (activeMatrix hd W)ᵀ).toContinuousLinearMap := rfl
@[grind =] theorem activeProj_apply (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    activeProj hd W x = Matrix.toEuclideanLin (activeMatrix hd W)ᵀ x := rfl

/-- Inactive-subspace linear projection $W_2^\top : \mathbb{R}^D \to \mathbb{R}^{D - d}$. -/
noncomputable def inactiveProj (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin (D - d)) :=
  (Matrix.toEuclideanLin (inactiveMatrix hd W)ᵀ).toContinuousLinearMap

theorem inactiveProj_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ) :
    inactiveProj hd W = (Matrix.toEuclideanLin (inactiveMatrix hd W)ᵀ).toContinuousLinearMap := rfl
@[grind =] theorem inactiveProj_apply (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    inactiveProj hd W x = Matrix.toEuclideanLin (inactiveMatrix hd W)ᵀ x := rfl

/-- Full-space reconstruction map $(y, z) \mapsto W_1 y + W_2 z \in \mathbb{R}^D$. -/
noncomputable def reconstruct (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin (D - d))) :
    EuclideanSpace ℝ (Fin D) :=
  Matrix.toEuclideanLin (activeMatrix hd W) y + Matrix.toEuclideanLin (inactiveMatrix hd W) z

@[grind =] theorem reconstruct_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin (D - d))) :
    reconstruct hd W y z =
      Matrix.toEuclideanLin (activeMatrix hd W) y +
        Matrix.toEuclideanLin (inactiveMatrix hd W) z := rfl
@[simp, grind =] theorem reconstruct_zero_zero (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ) :
    reconstruct hd W 0 0 = 0 := by simp [reconstruct_def]

/-- Active domain $\mathcal{Y} = \{W_1^\top x \mid x \in X\} \subseteq \mathbb{R}^d$. -/
noncomputable def activeDomain (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin D))) : Set (EuclideanSpace ℝ (Fin d)) :=
  activeProj hd W '' X

@[grind =] theorem activeDomain_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin D))) : activeDomain hd W X = activeProj hd W '' X := rfl
@[simp, grind =] theorem mem_activeDomain_iff {hd : d ≤ D} {W : Matrix (Fin D) (Fin D) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin D))} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ activeDomain hd W X ↔ ∃ x ∈ X, activeProj hd W x = y := Iff.rfl

/-- Inactive domain $\mathcal{Z} = \{W_2^\top x \mid x \in X\} \subseteq \mathbb{R}^{D - d}$. -/
noncomputable def inactiveDomain (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin D))) : Set (EuclideanSpace ℝ (Fin (D - d))) :=
  inactiveProj hd W '' X

@[grind =] theorem inactiveDomain_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin D))) : inactiveDomain hd W X = inactiveProj hd W '' X := rfl
@[simp, grind =] theorem mem_inactiveDomain_iff {hd : d ≤ D} {W : Matrix (Fin D) (Fin D) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin D))} {z : EuclideanSpace ℝ (Fin (D - d))} :
    z ∈ inactiveDomain hd W X ↔ ∃ x ∈ X, inactiveProj hd W x = z := Iff.rfl

private theorem active_mul_transpose_add_inactive_mul_transpose (hd : d ≤ D)
    {W : Matrix (Fin D) (Fin D) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    activeMatrix hd W * (activeMatrix hd W)ᵀ +
      inactiveMatrix hd W * (inactiveMatrix hd W)ᵀ = 1 := by
  have hWWt : W * Wᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose] using hW.2
  ext i i'
  have hrow := congrArg (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M i i') hWWt
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hrow
  rw [sum_fin_split hd] at hrow
  simpa [Matrix.add_apply, Matrix.mul_apply] using hrow

private theorem transpose_active_mul_active (hd : d ≤ D)
    {W : Matrix (Fin D) (Fin D) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    (activeMatrix hd W)ᵀ * activeMatrix hd W = 1 := by
  have hWtW : Wᵀ * W = 1 := by simpa [Matrix.star_eq_conjTranspose] using hW.1
  ext j₁ j₂
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
    congrArg (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M (Fin.castLE hd j₁) (Fin.castLE hd j₂)) hWtW

private theorem transpose_inactive_mul_inactive (hd : d ≤ D)
    {W : Matrix (Fin D) (Fin D) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    (inactiveMatrix hd W)ᵀ * inactiveMatrix hd W = 1 := by
  have hWtW : Wᵀ * W = 1 := by simpa [Matrix.star_eq_conjTranspose] using hW.1
  ext k₁ k₂
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
    congrArg (fun M : Matrix (Fin D) (Fin D) ℝ ↦
      M ⟨d + k₁.1, by omega⟩ ⟨d + k₂.1, by omega⟩) hWtW

private theorem transpose_active_mul_inactive (hd : d ≤ D)
    {W : Matrix (Fin D) (Fin D) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    (activeMatrix hd W)ᵀ * inactiveMatrix hd W = 0 := by
  have hWtW : Wᵀ * W = 1 := by simpa [Matrix.star_eq_conjTranspose] using hW.1
  ext j k
  have hne : (Fin.castLE hd j : Fin D) ≠ ⟨d + k.1, by omega⟩ := fun heq ↦ by
    have hval := congrArg Fin.val heq; simp only [Fin.val_castLE] at hval; omega
  simpa [Matrix.mul_apply, Matrix.one_apply, hne] using
    congrArg (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M (Fin.castLE hd j) ⟨d + k.1, by omega⟩) hWtW

private theorem transpose_inactive_mul_active (hd : d ≤ D)
    {W : Matrix (Fin D) (Fin D) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    (inactiveMatrix hd W)ᵀ * activeMatrix hd W = 0 := by
  rw [← Matrix.transpose_inj, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_zero, transpose_active_mul_inactive hd hW]

/-- **Orthogonal decomposition identity**: $W_1 (W_1^\top x) + W_2 (W_2^\top x) = x$. -/
@[simp, grind =] theorem reconstruct_proj_eq (hd : d ≤ D) {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    reconstruct hd W (activeProj hd W x) (inactiveProj hd W x) = x := by
  rw [reconstruct_def, activeProj_def, inactiveProj_def]
  change Matrix.toEuclideanLin (activeMatrix hd W) (Matrix.toEuclideanLin (activeMatrix hd W)ᵀ x) +
    Matrix.toEuclideanLin (inactiveMatrix hd W)
      (Matrix.toEuclideanLin (inactiveMatrix hd W)ᵀ x) = x
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    ← Matrix.toLpLin_mul_same, ← LinearMap.add_apply, ← map_add,
    active_mul_transpose_add_inactive_mul_transpose hd hW, Matrix.toLpLin_one, LinearMap.id_apply]

/-- **Active projection of reconstruction**: $W_1^\top (W_1 y + W_2 z) = y$. -/
@[simp, grind =] theorem activeProj_reconstruct (hd : d ≤ D) {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin (D - d))) :
    activeProj hd W (reconstruct hd W y z) = y := by
  rw [activeProj_def, reconstruct_def]
  change Matrix.toEuclideanLin (activeMatrix hd W)ᵀ
    (Matrix.toEuclideanLin (activeMatrix hd W) y +
      Matrix.toEuclideanLin (inactiveMatrix hd W) z) = y
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    ← Matrix.toLpLin_mul_same, transpose_active_mul_active hd hW,
    transpose_active_mul_inactive hd hW]
  simp

/-- **Inactive projection of reconstruction**: $W_2^\top (W_1 y + W_2 z) = z$. -/
@[simp, grind =] theorem inactiveProj_reconstruct (hd : d ≤ D) {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin (D - d))) :
    inactiveProj hd W (reconstruct hd W y z) = z := by
  rw [inactiveProj_def, reconstruct_def]
  change Matrix.toEuclideanLin (inactiveMatrix hd W)ᵀ
    (Matrix.toEuclideanLin (activeMatrix hd W) y +
      Matrix.toEuclideanLin (inactiveMatrix hd W) z) = z
  rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    ← Matrix.toLpLin_mul_same, transpose_inactive_mul_active hd hW,
    transpose_inactive_mul_inactive hd hW]
  simp

private theorem inner_toEuclideanLin_transpose_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    @inner ℝ _ _ (Matrix.toEuclideanLin A u) v = @inner ℝ _ _ u (Matrix.toEuclideanLin Aᵀ v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Pythagorean norm identity**: $\|W_1 y + W_2 z\|^2 = \|y\|^2 + \|z\|^2$ for orthogonal $W$. -/
theorem norm_reconstruct_sq (hd : d ≤ D) {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin (D - d))) :
    ‖reconstruct hd W y z‖ ^ 2 = ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [reconstruct_def, norm_add_sq_real]
  have hy : ‖Matrix.toEuclideanLin (activeMatrix hd W) y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose_left, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, transpose_active_mul_active hd hW, Matrix.toLpLin_one,
      LinearMap.id_apply, real_inner_self_eq_norm_sq]
  have hz : ‖Matrix.toEuclideanLin (inactiveMatrix hd W) z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_transpose_left, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same, transpose_inactive_mul_inactive hd hW, Matrix.toLpLin_one,
      LinearMap.id_apply, real_inner_self_eq_norm_sq]
  have horth : @inner ℝ _ _ (Matrix.toEuclideanLin (activeMatrix hd W) y)
      (Matrix.toEuclideanLin (inactiveMatrix hd W) z) = 0 := by
    rw [inner_toEuclideanLin_transpose_left, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      transpose_active_mul_inactive hd hW, map_zero, LinearMap.zero_apply, inner_zero_right]
  rw [hy, hz, horth]; ring

/-- Orthogonal active projection is norm-nonexpansive: $\|W_1^\top x\| \le \|x\|$. -/
theorem norm_activeProj_le (hd : d ≤ D) {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    ‖activeProj hd W x‖ ≤ ‖x‖ := by
  have hsq : ‖activeProj hd W x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have heq := norm_reconstruct_sq hd hW (activeProj hd W x) (inactiveProj hd W x)
    rw [reconstruct_proj_eq hd hW] at heq
    nlinarith [sq_nonneg ‖inactiveProj hd W x‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)

/-- **Linear isometry equivalence of active-inactive coordinates** between
`WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (D - d)))` and
`EuclideanSpace ℝ (Fin D)` for orthogonal $W$. -/
noncomputable def reconstructEquiv (hd : d ≤ D) {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (D - d))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin D) where
  toFun p := reconstruct hd W p.fst p.snd
  map_add' p q := by simp only [reconstruct_def, WithLp.add_fst, WithLp.add_snd, map_add]; abel
  map_smul' c p := by
    simp only [reconstruct_def, WithLp.smul_fst, WithLp.smul_snd, map_smul, RingHom.id_apply,
      smul_add]
  invFun x := WithLp.toLp 2 (activeProj hd W x, inactiveProj hd W x)
  left_inv p := by
    dsimp only
    rw [activeProj_reconstruct hd hW, inactiveProj_reconstruct hd hW]
    exact WithLp.toLp_ofLp 2 p
  right_inv x := reconstruct_proj_eq hd hW x
  norm_map' p := by
    have hsq : ‖reconstruct hd W p.fst p.snd‖ ^ 2 = ‖p‖ ^ 2 := by
      rw [norm_reconstruct_sq hd hW, WithLp.prod_norm_sq_eq_of_L2]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

@[simp, grind =] theorem reconstructEquiv_apply (hd : d ≤ D) {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (D - d)))) :
    reconstructEquiv hd hW p = reconstruct hd W p.fst p.snd := rfl
@[simp, grind =] theorem reconstructEquiv_symm_apply (hd : d ≤ D) {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    (reconstructEquiv hd hW).symm x = WithLp.toLp 2 (activeProj hd W x, inactiveProj hd W x) := rfl

/-- `ActiveSubspace.reconstructEquiv` preserves Lebesgue `volume`. -/
theorem measurePreserving_reconstructEquiv (hd : d ≤ D) {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) : MeasurePreserving (reconstructEquiv hd hW) :=
  LinearIsometryEquiv.measurePreserving (reconstructEquiv hd hW)

/-- The uncurried reconstruction `(y, z) ↦ reconstruct hd W y z` preserves Lebesgue `volume`. -/
theorem measurePreserving_uncurry_reconstruct (hd : d ≤ D) {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) :
    MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (D - d)) ↦
        reconstruct hd W p.1 p.2) := by
  convert (measurePreserving_reconstructEquiv hd hW).comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin (D - d))))
  simp

end BlockPartition

section ConditionalExpectation

variable {d D N : ℕ}

/-- Joint density $p_{YZ}(y, z) = \rho(W_1 y + W_2 z)$ in active-inactive coordinates. -/
noncomputable def jointDensity (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin (D - d))) : ℝ := ρ (reconstruct hd W y z)

@[grind =] theorem jointDensity_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin (D - d))) : jointDensity hd W ρ y z = ρ (reconstruct hd W y z) := rfl

/-- Marginal active density $p_Y(y) = \int p_{YZ}(y, z)\,\mathrm{d}z$. -/
noncomputable def marginalActiveDensity (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, jointDensity hd W ρ y z

@[grind =] theorem marginalActiveDensity_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    marginalActiveDensity hd W ρ y = ∫ z, jointDensity hd W ρ y z := rfl

/-- Conditional inactive density $p_{Z \mid Y}(z \mid y) = p_{YZ}(y, z) / p_Y(y)$. -/
noncomputable def condInactiveDensity (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin (D - d))) : ℝ :=
  jointDensity hd W ρ y z / marginalActiveDensity hd W ρ y

@[grind =] theorem condInactiveDensity_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (ρ : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin (D - d))) :
    condInactiveDensity hd W ρ y z =
      jointDensity hd W ρ y z / marginalActiveDensity hd W ρ y := rfl

/-- Conditional active-subspace function
$f_{\mathrm{AS}}(y) = \int f(W_1 y + W_2 z) p_{Z \mid Y}(z \mid y)\,\mathrm{d}z$. -/
noncomputable def activeSubspaceFun (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (ρ f : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, f (reconstruct hd W y z) * condInactiveDensity hd W ρ y z

@[grind =] theorem activeSubspaceFun_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (ρ f : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    activeSubspaceFun hd W ρ f y =
      ∫ z, f (reconstruct hd W y z) * condInactiveDensity hd W ρ y z := rfl

/-- **Active-subspace law of total expectation**: for orthogonal $W$, nonnegative integrable
density $\rho$, and $f \cdot \rho$ integrable on $\mathbb{R}^D$,
$\int f_{\mathrm{AS}}(y) p_Y(y)\,\mathrm{d}y = \int f(x)\rho(x)\,\mathrm{d}x$. -/
theorem integral_activeSubspaceFun_mul_marginalActiveDensity (hd : d ≤ D)
    {W : Matrix (Fin D) (Fin D) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    {ρ f : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ_int : Integrable ρ volume) (hfρ_int : Integrable (fun x ↦ f x * ρ x) volume) :
    ∫ y, activeSubspaceFun hd W ρ f y * marginalActiveDensity hd W ρ y = ∫ x, f x * ρ x := by
  let e : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (D - d))) ≃ᵐ
      EuclideanSpace ℝ (Fin D) :=
    (MeasurableEquiv.toLp 2
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (D - d)))).trans
      (reconstructEquiv hd hW).toMeasurableEquiv
  have he_apply : ∀ p, e p = reconstruct hd W p.1 p.2 := fun p ↦ by simp [e]
  have he_mp : MeasurePreserving e volume volume :=
    (measurePreserving_reconstructEquiv hd hW).comp
      (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin (D - d))))
  have hρ_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (D - d)) ↦
      jointDensity hd W ρ p.1 p.2) volume := by
    simpa only [Function.comp_def, he_apply, jointDensity_def] using
      (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hρ_int
  have hfρ_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (D - d)) ↦
      f (reconstruct hd W p.1 p.2) * jointDensity hd W ρ p.1 p.2) volume := by
    simpa only [Function.comp_def, he_apply, jointDensity_def] using
      (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hfρ_int
  have hslice_ae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      Integrable (fun z ↦ jointDensity hd W ρ y z) volume := by
    simpa [Measure.volume_eq_prod] using hρ_prod.prod_right_ae
  have hcongr : (fun y ↦ activeSubspaceFun hd W ρ f y * marginalActiveDensity hd W ρ y) =ᵐ[volume]
      fun y ↦ ∫ z, f (reconstruct hd W y z) * jointDensity hd W ρ y z := by
    filter_upwards [hslice_ae] with y hy_int
    by_cases hpy : marginalActiveDensity hd W ρ y = 0
    · rw [hpy, mul_zero]
      have hnn : (0 : EuclideanSpace ℝ (Fin (D - d)) → ℝ) ≤ fun z ↦ jointDensity hd W ρ y z :=
        fun _ ↦ hρ_nonneg _
      have hzero_ae : (fun z ↦ jointDensity hd W ρ y z) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg hnn hy_int).mp hpy
      have hfzero_ae :
          (fun z ↦ f (reconstruct hd W y z) * jointDensity hd W ρ y z) =ᵐ[volume] 0 := by
        filter_upwards [hzero_ae] with z hz; simp at hz; simp [hz]
      exact (integral_eq_zero_of_ae hfzero_ae).symm
    · rw [activeSubspaceFun_def]
      simp_rw [condInactiveDensity_def, div_eq_mul_inv, ← mul_assoc]
      rw [integral_mul_const, inv_mul_cancel_right₀ hpy]
  rw [integral_congr_ae hcongr]
  have hfub : (∫ y, ∫ z, f (reconstruct hd W y z) * jointDensity hd W ρ y z) =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (D - d)),
        f (reconstruct hd W p.1 p.2) * jointDensity hd W ρ p.1 p.2 := by
    symm; simpa [Measure.volume_eq_prod] using integral_prod _ hfρ_prod
  rw [hfub]
  simpa only [he_apply, jointDensity_def] using
    he_mp.integral_comp e.measurableEmbedding fun x ↦ f x * ρ x

/-- Marginal expectation identity $\int p_Y(y)\,\mathrm{d}y = \int \rho(x)\,\mathrm{d}x$. -/
theorem integral_marginalActiveDensity (hd : d ≤ D)
    {W : Matrix (Fin D) (Fin D) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume) :
    ∫ y, marginalActiveDensity hd W ρ y = ∫ x, ρ x := by
  have h1 := integral_activeSubspaceFun_mul_marginalActiveDensity hd hW (f := fun _ ↦ 1)
    hρ_nonneg hρ_int (by simpa using hρ_int)
  have hcongr : (fun y ↦ marginalActiveDensity hd W ρ y) =
      fun y ↦ activeSubspaceFun hd W ρ (fun _ ↦ 1) y * marginalActiveDensity hd W ρ y := by
    ext y
    by_cases hpy : marginalActiveDensity hd W ρ y = 0
    · simp [hpy]
    · simp only [activeSubspaceFun_def, one_mul, condInactiveDensity_def, div_eq_mul_inv,
        integral_mul_const]
      rw [← marginalActiveDensity_def, inv_mul_cancel_right₀ hpy]
  rw [hcongr]
  simpa using h1

/-- Monte Carlo active-subspace estimator
$f_{\mathrm{MC}}(y) = N^{-1} \sum_{i=1}^N f(W_1 y + W_2 z_i)$. -/
noncomputable def mcEstimator (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (zSamples : Fin N → EuclideanSpace ℝ (Fin (D - d))) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, f (reconstruct hd W y (zSamples i))

@[grind =] theorem mcEstimator_def (hd : d ≤ D) (W : Matrix (Fin D) (Fin D) ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (zSamples : Fin N → EuclideanSpace ℝ (Fin (D - d))) :
    mcEstimator hd W f y zSamples =
      (N : ℝ)⁻¹ * ∑ i : Fin N, f (reconstruct hd W y (zSamples i)) := rfl

end ConditionalExpectation
end ActiveSubspace

end Papers.arxiv_2403_15678
