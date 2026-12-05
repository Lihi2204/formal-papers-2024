module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Fraiman, Leonardo Moreno, Thomas
   Ransford, "A Cramér–Wold theorem for mixtures", arXiv:2410.22038 (arXiv:2410.22038v2),
   https://arxiv.org/abs/2410.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22038.Mixtures
public import Papers.arxiv_2410_22038.SMUniqueness
public import TauCeti.Probability.Distributions.Gaussian.Density

import Papers.arxiv_2410_22038.Identifiability
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Cramér–Wold Theorem for Gaussian Mixtures, Sharpness, and Counterexamples

A nondegenerate Gaussian measure on $\mathbb{R}^d$ with mean $\mu \in \mathbb{R}^d$ and positive
definite covariance matrix $\Sigma \in \mathbb{R}^{d \times d}$ has Lebesgue density
$$
  \frac{1}{\det(2\pi\Sigma)^{1/2}}
  \exp\Bigl(-\frac{1}{2}(x - \mu)^T \Sigma^{-1} (x - \mu)\Bigr),
$$
and a Gaussian mixture is a finite convex combination of such Gaussian measures. This module
formalizes under standard Lean axioms:

1. **Multivariate Gaussian densities, measures, and mixtures**: the explicit density formula
   `multivariateGaussianDensity`, its equivalence with
   `TauCeti.Probability.multivariateGaussianPDFReal` and
   `ProbabilityTheory.multivariateGaussian`, parameter identifiability of nondegenerate Gaussian
   measures (`multivariateGaussian_posDef_injective`), the nondegenerate Gaussian measure family
   `gaussianMeasureFamily d`, and finite Gaussian mixtures `IsGaussianMixtureOfCard` and
   `IsGaussianMixture`.
2. **Characterization of Gaussian Cramér–Wold line systems**: equality of orthogonal line
   projections of multivariate Gaussians in terms of directional means and covariance quadratic
   forms (`projMeasure_lineSubspace_multivariateGaussian_eq_iff`), and the full equivalence
   `isCramerWoldSystem_gaussianMeasureFamily_iff` showing that `{lineSubspace x | x ∈ S}` is a
   Cramér–Wold system for `gaussianMeasureFamily d` if and only if `S` is a symmetric-matrix
   uniqueness set (`IsSMUniquenessSet S`).
3. **Cramér–Wold theorem for Gaussian mixtures**: linear independence of projected Gaussians on
   every nonzero line (`isMeasureLinearIndependent_projMeasure_gaussianMeasureFamily`), the main
   projection-uniqueness theorem `cramerWold_gaussianMixture` for `m`-component Gaussian mixtures
   along any strong sm-uniqueness set of cardinality at least
   `(2 * m - 1) * (d ^ 2 + d - 2) / 2 + 1`, and existence of predetermined finite Cramér–Wold line
   systems of that exact size (`exists_finite_cramerWoldSystem_gaussianMixture`).
4. **Quadratic-$d$ and linear-$m$ lower-bound examples**:
   - `exists_gaussianMeasure_ne_of_encard_lt`: if `S` has strictly fewer than `(d ^ 2 + d) / 2`
     vectors, there exist distinct Gaussian measures agreeing on every line spanned by `S`;
   - `example_four_lines_gaussianMixture_two`: the four-vector strong sm-uniqueness set
     `{(1, 0), (0, 1), (1, 1), (1, -1)}` in $\mathbb{R}^2$ fails to distinguish two distinct
     `2`-component centred Gaussian mixtures with distinct positive-definite covariances;
   - `example_regularPolygon_gaussianMixture`: for every `m ≥ 2`, the `m` edge-bisector directions
     `{(\cos(j\pi/m), \sin(j\pi/m)) : j = 1, \dots, m}` of a regular `(2m)`-gon in $\mathbb{R}^2$
     form a strong sm-uniqueness set that fails to distinguish two distinct `m`-component isotropic
     Gaussian mixtures whose means lie at the alternating vertices of the `(2m)`-gon.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2410.22038»`:
* `multivariateGaussianDensity`, `multivariateGaussianDensity_eq_multivariateGaussianPDFReal`,
  `withDensity_multivariateGaussianDensity_eq`, `integral_multivariateGaussianDensity_eq_one`
* `gaussianMeasureFamily`, `gaussianMeasureFamily_eq_withDensity`,
  `isProbabilityMeasure_of_mem_gaussianMeasureFamily`, `multivariateGaussian_posDef_injective`,
  `isMeasureLinearIndependent_gaussianMeasureFamily`, `isIdentifiable_gaussianMeasureFamily`
* `IsGaussianMixtureOfCard`, `IsGaussianMixture`
* `projMeasure_lineSubspace_multivariateGaussian_eq_iff`,
  `isCramerWoldSystem_gaussianMeasureFamily_iff`,
  `isCramerWoldSystem_gaussianMeasureFamily_stdSMUniquenessSet`
* `isMeasureLinearIndependent_projMeasure_gaussianMeasureFamily`,
  `cramerWold_gaussianMixture`, `exists_finite_cramerWoldSystem_gaussianMixture`
* `exists_gaussianMeasure_ne_of_encard_lt`
* `exampleFourLineSet`, `encard_exampleFourLineSet`,
  `isStrongSMUniquenessSet_exampleFourLineSet`, `example_four_lines_gaussianMixture_two`
* `regularPolygonBisectorVec`, `regularPolygonBisectorSet`,
  `encard_regularPolygonBisectorSet`, `isStrongSMUniquenessSet_regularPolygonBisectorSet`,
  `example_regularPolygon_gaussianMixture`

## Source correspondence

Corresponds to Sections 4.1, 4.2, and 4.5 of `arXiv_R1.tex`
(`arXiv:2410.22038v2`):
* Section 4.1, Equation (3) (`\label{E:density}`, lines 432–440):
  `multivariateGaussianDensity`, `multivariateGaussianDensity_eq_multivariateGaussianPDFReal`,
  `withDensity_multivariateGaussianDensity_eq`, `gaussianMeasureFamily`,
  `gaussianMeasureFamily_eq_withDensity`, `IsGaussianMixtureOfCard`, `IsGaussianMixture`.
* Section 4.2, Gaussian Cramér–Wold characterization (`[FMR23a, Theorems 1 and 2]`, lines 458–471):
  `projMeasure_lineSubspace_multivariateGaussian_eq_iff`,
  `isCramerWoldSystem_gaussianMeasureFamily_iff`,
  `isCramerWoldSystem_gaussianMeasureFamily_stdSMUniquenessSet`.
* Section 4.2, Theorem 4.1 (`\label{T:gaussmixture}`, lines 482–509) and Section 1 (lines 118–123):
  `isMeasureLinearIndependent_projMeasure_gaussianMeasureFamily`,
  `cramerWold_gaussianMixture`, `exists_finite_cramerWoldSystem_gaussianMixture`.
* Section 4.5, Theorem 4.5 on quadratic growth in `d` (lines 626–634):
  `exists_gaussianMeasure_ne_of_encard_lt`.
* Section 4.5, Example 4.6 (`\label{Ex:m=2}`, lines 652–719):
  `exampleFourLineSet`, `encard_exampleFourLineSet`,
  `isStrongSMUniquenessSet_exampleFourLineSet`, `example_four_lines_gaussianMixture_two`.
* Section 4.5, Example 4.7 (`\label{Ex:m>1}`, lines 733–774):
  `regularPolygonBisectorVec`, `regularPolygonBisectorSet`,
  `encard_regularPolygonBisectorSet`, `isStrongSMUniquenessSet_regularPolygonBisectorSet`,
  `example_regularPolygon_gaussianMixture`.
-/

public section

open Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2410_22038

/-! ### 1. Multivariate Gaussian density, Gaussian measure family, and Gaussian mixtures -/

/-- Multivariate normal Lebesgue density
$\det(2\pi\Sigma)^{-1/2}\exp\bigl(-\frac{1}{2}(x - \mu)^T \Sigma^{-1} (x - \mu)\bigr)$ on
`EuclideanSpace ℝ (Fin d)` with mean vector `μ` and covariance matrix `cov`. -/
noncomputable def multivariateGaussianDensity {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / Real.sqrt (((2 * Real.pi) • cov).det)) *
    Real.exp (-(1 / 2 : ℝ) * dotProduct (x - μ).ofLp (cov⁻¹.mulVec (x - μ).ofLp))

/-- Explicit formula for `multivariateGaussianDensity`. -/
theorem multivariateGaussianDensity_def {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianDensity μ cov x =
      (1 / Real.sqrt (((2 * Real.pi) • cov).det)) *
        Real.exp (-(1 / 2 : ℝ) * dotProduct (x - μ).ofLp (cov⁻¹.mulVec (x - μ).ofLp)) := by
  rfl

/-- For any positive-definite covariance matrix `cov`, `multivariateGaussianDensity μ cov` agrees
pointwise with `TauCeti.Probability.multivariateGaussianPDFReal μ cov`. -/
theorem multivariateGaussianDensity_eq_multivariateGaussianPDFReal {d : ℕ}
    (μ : EuclideanSpace ℝ (Fin d)) {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef)
    (x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianDensity μ cov x =
      TauCeti.Probability.multivariateGaussianPDFReal μ cov x := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdet : 0 < cov.det := hcov.det_pos
  have hscale :
      1 / Real.sqrt (((2 * Real.pi) • cov).det) =
        (2 * Real.pi) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * cov.det ^ (-(1 : ℝ) / 2) := by
    rw [Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity), one_div, mul_inv]
    congr 1
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * Real.pi) d,
        ← Real.rpow_mul h2pi.le, ← Real.rpow_neg h2pi.le]
      congr 1
      ring
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdet.le]
      congr 1
      ring
  have hexp :
      -(1 / 2 : ℝ) * dotProduct (x - μ).ofLp (cov⁻¹.mulVec (x - μ).ofLp) =
        -⟪x - μ, cov⁻¹.toEuclideanLin (x - μ)⟫ / 2 := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    ring
  rw [multivariateGaussianDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def,
    hscale, hexp]

/-- For a positive-definite covariance matrix `cov`, `multivariateGaussianDensity μ cov` is
strictly positive everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem multivariateGaussianDensity_pos {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    0 < multivariateGaussianDensity μ cov x := by
  rw [multivariateGaussianDensity_eq_multivariateGaussianPDFReal μ hcov x]
  exact TauCeti.Probability.multivariateGaussianPDFReal_pos hcov.det_pos μ x

/-- Weighting Lebesgue measure on `EuclideanSpace ℝ (Fin d)` by `multivariateGaussianDensity μ cov`
for positive-definite `cov` yields `ProbabilityTheory.multivariateGaussian μ cov`. -/
theorem withDensity_multivariateGaussianDensity_eq {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (multivariateGaussianDensity μ cov x)) =
      ProbabilityTheory.multivariateGaussian μ cov := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hcov μ]
  congr 1
  funext x
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    multivariateGaussianDensity_eq_multivariateGaussianPDFReal μ hcov x]

/-- For positive-definite `cov`, `multivariateGaussianDensity μ cov` integrates to `1` with respect
to Lebesgue measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem integral_multivariateGaussianDensity_eq_one {d : ℕ} (μ : EuclideanSpace ℝ (Fin d))
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) :
    ∫ x, multivariateGaussianDensity μ cov x = 1 := by
  have hmeas : Measurable (multivariateGaussianDensity μ cov) := by
    rw [funext (multivariateGaussianDensity_eq_multivariateGaussianPDFReal μ hcov)]
    exact TauCeti.Probability.measurable_multivariateGaussianPDFReal μ cov
  have hnn : ∀ x, 0 ≤ multivariateGaussianDensity μ cov x :=
    fun x ↦ (multivariateGaussianDensity_pos μ hcov x).le
  have hlint : ∫⁻ x, ENNReal.ofReal (multivariateGaussianDensity μ cov x) = 1 := by
    have hprob :
        (volume.withDensity (fun x ↦ ENNReal.ofReal (multivariateGaussianDensity μ cov x)))
          Set.univ = 1 := by
      rw [withDensity_multivariateGaussianDensity_eq μ hcov]
      exact measure_univ
    simpa [withDensity_apply _ MeasurableSet.univ] using hprob
  have hint : Integrable (multivariateGaussianDensity μ cov) :=
    ⟨hmeas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), hlint]
      exact ENNReal.one_lt_top⟩
  have hofReal : ENNReal.ofReal (∫ x, multivariateGaussianDensity μ cov x) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn), hlint]
  have htoReal := congrArg ENNReal.toReal hofReal
  rwa [ENNReal.toReal_ofReal (integral_nonneg hnn), ENNReal.toReal_one] at htoReal

/-- The family of nondegenerate Gaussian probability measures on `EuclideanSpace ℝ (Fin d)`,
parameterized by mean `μ ∈ ℝ^d` and positive-definite covariance matrix `cov`. -/
def gaussianMeasureFamily (d : ℕ) : Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {P | ∃ (μ : EuclideanSpace ℝ (Fin d)) (cov : Matrix (Fin d) (Fin d) ℝ),
    cov.PosDef ∧ P = ProbabilityTheory.multivariateGaussian μ cov}

/-- Explicit definition of `gaussianMeasureFamily`. -/
theorem gaussianMeasureFamily_def (d : ℕ) :
    gaussianMeasureFamily d =
      {P | ∃ (μ : EuclideanSpace ℝ (Fin d)) (cov : Matrix (Fin d) (Fin d) ℝ),
        cov.PosDef ∧ P = ProbabilityTheory.multivariateGaussian μ cov} := by
  rfl

/-- Membership in `gaussianMeasureFamily d`. -/
@[grind =]
theorem mem_gaussianMeasureFamily_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} :
    P ∈ gaussianMeasureFamily d ↔
      ∃ (μ : EuclideanSpace ℝ (Fin d)) (cov : Matrix (Fin d) (Fin d) ℝ),
        cov.PosDef ∧ P = ProbabilityTheory.multivariateGaussian μ cov := by
  rfl

/-- Characterization of `gaussianMeasureFamily d` via Lebesgue densities of the form
`multivariateGaussianDensity μ cov` with positive-definite `cov`. -/
theorem gaussianMeasureFamily_eq_withDensity {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} :
    P ∈ gaussianMeasureFamily d ↔
      ∃ (μ : EuclideanSpace ℝ (Fin d)) (cov : Matrix (Fin d) (Fin d) ℝ),
        cov.PosDef ∧
          P = volume.withDensity
            (fun x ↦ ENNReal.ofReal (multivariateGaussianDensity μ cov x)) := by
  rw [mem_gaussianMeasureFamily_iff]
  refine exists_congr fun μ ↦ exists_congr fun cov ↦ and_congr_right fun hcov ↦ ?_
  rw [withDensity_multivariateGaussianDensity_eq μ hcov]

/-- Every member of `gaussianMeasureFamily d` is a Borel probability measure. -/
theorem isProbabilityMeasure_of_mem_gaussianMeasureFamily {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (hP : P ∈ gaussianMeasureFamily d) :
    IsProbabilityMeasure P := by
  rcases hP with ⟨μ, cov, _, rfl⟩
  infer_instance

/-- Parameter identifiability of multivariate Gaussian measures with positive-semidefinite
covariance matrices: equality of laws implies equality of means and covariance matrices. -/
theorem multivariateGaussian_posSemidef_injective {d : ℕ}
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} {cov₁ cov₂ : Matrix (Fin d) (Fin d) ℝ}
    (hcov₁ : cov₁.PosSemidef) (hcov₂ : cov₂.PosSemidef)
    (heq : ProbabilityTheory.multivariateGaussian μ₁ cov₁ =
      ProbabilityTheory.multivariateGaussian μ₂ cov₂) :
    μ₁ = μ₂ ∧ cov₁ = cov₂ := by
  refine ⟨?_, ?_⟩
  · ext i
    rw [← TauCeti.Probability.integral_eval_multivariateGaussian μ₁ cov₁ i,
      ← TauCeti.Probability.integral_eval_multivariateGaussian μ₂ cov₂ i, heq]
  · rw [← TauCeti.Probability.covMatrix_multivariateGaussian μ₁ hcov₁,
      ← TauCeti.Probability.covMatrix_multivariateGaussian μ₂ hcov₂, heq]

/-- Parameter identifiability of nondegenerate multivariate Gaussian measures: for positive-definite
`cov₁` and `cov₂`, equality of `multivariateGaussian μ₁ cov₁` and `multivariateGaussian μ₂ cov₂`
implies `μ₁ = μ₂` and `cov₁ = cov₂`. -/
theorem multivariateGaussian_posDef_injective {d : ℕ}
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} {cov₁ cov₂ : Matrix (Fin d) (Fin d) ℝ}
    (hcov₁ : cov₁.PosDef) (hcov₂ : cov₂.PosDef)
    (heq : ProbabilityTheory.multivariateGaussian μ₁ cov₁ =
      ProbabilityTheory.multivariateGaussian μ₂ cov₂) :
    μ₁ = μ₂ ∧ cov₁ = cov₂ :=
  multivariateGaussian_posSemidef_injective hcov₁.posSemidef hcov₂.posSemidef heq

/-- The family `gaussianMeasureFamily d` of nondegenerate Gaussian measures on
`EuclideanSpace ℝ (Fin d)` is linearly independent. -/
theorem isMeasureLinearIndependent_gaussianMeasureFamily (d : ℕ) :
    IsMeasureLinearIndependent (gaussianMeasureFamily d) := by
  refine (isMeasureLinearIndependent_multivariateGaussian_all d).mono ?_
  rintro _ ⟨μ, cov, hcov, rfl⟩
  exact ⟨μ, cov, hcov.posSemidef, rfl⟩

/-- The family `gaussianMeasureFamily d` of nondegenerate Gaussian measures on
`EuclideanSpace ℝ (Fin d)` is identifiable. -/
theorem isIdentifiable_gaussianMeasureFamily (d : ℕ) :
    IsIdentifiable (gaussianMeasureFamily d) :=
  (isIdentifiable_iff_isMeasureLinearIndependent
    (fun _ ↦ isProbabilityMeasure_of_mem_gaussianMeasureFamily)).mpr
    (isMeasureLinearIndependent_gaussianMeasureFamily d)

/-- Predicate stating that `P` is a convex combination of `m` nondegenerate Gaussian measures on
`EuclideanSpace ℝ (Fin d)`. -/
def IsGaussianMixtureOfCard (d m : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsMixtureOfCard (gaussianMeasureFamily d) m P

/-- Explicit unfolding of `IsGaussianMixtureOfCard`. -/
theorem isGaussianMixtureOfCard_def (d m : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) :
    IsGaussianMixtureOfCard d m P = IsMixtureOfCard (gaussianMeasureFamily d) m P := by
  rfl

/-- Logical characterization of `IsGaussianMixtureOfCard`. -/
@[grind =]
theorem isGaussianMixtureOfCard_iff {d m : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} :
    IsGaussianMixtureOfCard d m P ↔ IsMixtureOfCard (gaussianMeasureFamily d) m P := by
  rfl

/-- Predicate stating that `P` is a finite convex combination of nondegenerate Gaussian measures on
`EuclideanSpace ℝ (Fin d)`. -/
def IsGaussianMixture (d : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsMixture (gaussianMeasureFamily d) P

/-- Explicit unfolding of `IsGaussianMixture`. -/
theorem isGaussianMixture_def (d : ℕ) (P : Measure (EuclideanSpace ℝ (Fin d))) :
    IsGaussianMixture d P = IsMixture (gaussianMeasureFamily d) P := by
  rfl

/-- Logical characterization of `IsGaussianMixture`. -/
@[grind =]
theorem isGaussianMixture_iff {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))} :
    IsGaussianMixture d P ↔ IsMixture (gaussianMeasureFamily d) P := by
  rfl

/-- Every `m`-component Gaussian mixture has `1 ≤ m`. -/
theorem IsGaussianMixtureOfCard.one_le {d m : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsGaussianMixtureOfCard d m P) : 1 ≤ m :=
  IsMixtureOfCard.one_le h

/-- Every `m`-component Gaussian mixture is a finite Gaussian mixture. -/
theorem IsGaussianMixtureOfCard.isGaussianMixture {d m : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (h : IsGaussianMixtureOfCard d m P) :
    IsGaussianMixture d P :=
  IsMixtureOfCard.isMixture h

/-- Every `m`-component Gaussian mixture is a Borel probability measure. -/
theorem IsGaussianMixtureOfCard.isProbabilityMeasure {d m : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (h : IsGaussianMixtureOfCard d m P) :
    IsProbabilityMeasure P :=
  IsMixtureOfCard.isProbabilityMeasure
    (fun _ ↦ isProbabilityMeasure_of_mem_gaussianMeasureFamily) h

/-- Every finite Gaussian mixture is a Borel probability measure. -/
theorem IsGaussianMixture.isProbabilityMeasure {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} (h : IsGaussianMixture d P) :
    IsProbabilityMeasure P :=
  IsMixture.isProbabilityMeasure
    (fun _ ↦ isProbabilityMeasure_of_mem_gaussianMeasureFamily) h

/-! ### 2. Gaussian line projections and Cramér–Wold line systems -/

/-- Orthogonal projections of two positive-semidefinite multivariate Gaussians onto `lineSubspace x`
coincide if and only if they have the same directional mean `⟪x, μ₁⟫ = ⟪x, μ₂⟫` and covariance
quadratic form `xᵀ cov₁ x = xᵀ cov₂ x`. -/
theorem projMeasure_lineSubspace_multivariateGaussian_eq_iff {d : ℕ}
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin d)} {cov₁ cov₂ : Matrix (Fin d) (Fin d) ℝ}
    (hcov₁ : cov₁.PosSemidef) (hcov₂ : cov₂.PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) :
    projMeasure (ProbabilityTheory.multivariateGaussian μ₁ cov₁) (lineSubspace x) =
      projMeasure (ProbabilityTheory.multivariateGaussian μ₂ cov₂) (lineSubspace x) ↔
      ⟪x, μ₁⟫ = ⟪x, μ₂⟫ ∧
        dotProduct x.ofLp (cov₁.mulVec x.ofLp) = dotProduct x.ofLp (cov₂.mulVec x.ofLp) := by
  have hcomm : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, x⟫) = fun y ↦ ⟪x, y⟫ :=
    funext fun y ↦ real_inner_comm x y
  rw [projMeasure_lineSubspace_eq_iff_map_inner_eq, hcomm,
    TauCeti.Probability.map_inner_multivariateGaussian μ₁ x hcov₁,
    TauCeti.Probability.map_inner_multivariateGaussian μ₂ x hcov₂,
    ProbabilityTheory.gaussianReal_ext_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
  have hnn₁ : 0 ≤ dotProduct x.ofLp (cov₁.mulVec x.ofLp) := by
    simpa using hcov₁.dotProduct_mulVec_nonneg x.ofLp
  have hnn₂ : 0 ≤ dotProduct x.ofLp (cov₂.mulVec x.ofLp) := by
    simpa using hcov₂.dotProduct_mulVec_nonneg x.ofLp
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hcoe := congrArg NNReal.toReal h
  rwa [Real.coe_toNNReal _ hnn₁, Real.coe_toNNReal _ hnn₂] at hcoe

/-- Small symmetric perturbations of the identity matrix remain positive definite. -/
private lemma exists_pos_posDef_one_add_smul {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) :
    ∃ ε : ℝ, 0 < ε ∧ (1 + ε • A).PosDef := by
  let M : ℝ := ∑ i : Fin d, ∑ j : Fin d, |A i j|
  have hM_nn : 0 ≤ M :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i j)
  let ε : ℝ := 1 / (M + 1)
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε, hε_pos, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    exact Matrix.isSymm_one.add (hA.smul ε)
  · intro v hv
    change 0 < dotProduct v ((1 + ε • A).mulVec v)
    obtain ⟨k, hvk⟩ := Function.ne_iff.mp hv
    have hv_pos : 0 < dotProduct v v := by
      have hk_pos : 0 < v k * v k := mul_self_pos.mpr hvk
      have hk_le : v k * v k ≤ ∑ i : Fin d, v i * v i :=
        Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (v i)) (Finset.mem_univ k)
      exact hk_pos.trans_le hk_le
    have hij_le : ∀ i j : Fin d, |v i| * |v j| ≤ dotProduct v v := by
      intro i j
      have hi : v i * v i ≤ dotProduct v v :=
        Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (v r)) (Finset.mem_univ i)
      have hj : v j * v j ≤ dotProduct v v :=
        Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (v r)) (Finset.mem_univ j)
      have hsq_i : |v i| ^ 2 = v i * v i := by rw [sq_abs, sq]
      have hsq_j : |v j| ^ 2 = v j * v j := by rw [sq_abs, sq]
      nlinarith [sq_nonneg (|v i| - |v j|)]
    have hA_ge : -(M * dotProduct v v) ≤ dotProduct v (A.mulVec v) := by
      have hquad : dotProduct v (A.mulVec v) =
          ∑ i : Fin d, ∑ j : Fin d, A i j * (v i * v j) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hbound : -(M * dotProduct v v) =
          ∑ i : Fin d, ∑ j : Fin d, -(|A i j| * dotProduct v v) := by
        simp [M, Finset.sum_mul, Finset.sum_neg_distrib]
      rw [hquad, hbound]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have habs : |A i j * (v i * v j)| ≤ |A i j| * dotProduct v v := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hij_le i j) (abs_nonneg (A i j))
      linarith [neg_abs_le (A i j * (v i * v j))]
    have hexpand : dotProduct v ((1 + ε • A).mulVec v) =
        dotProduct v v + ε * dotProduct v (A.mulVec v) := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    have hlow : (1 / (M + 1)) * dotProduct v v ≤
        dotProduct v v + ε * dotProduct v (A.mulVec v) := by
      have h1 : dotProduct v v + ε * (-(M * dotProduct v v)) ≤
          dotProduct v v + ε * dotProduct v (A.mulVec v) := by
        linarith [mul_le_mul_of_nonneg_left hA_ge hε_pos.le]
      have h2 : (1 / (M + 1)) * dotProduct v v =
          dotProduct v v + ε * (-(M * dotProduct v v)) := by
        have hM1 : M + 1 ≠ 0 := by positivity
        dsimp only [ε]
        field_simp
        ring
      exact h2 ▸ h1
    rw [hexpand]
    exact (mul_pos hε_pos hv_pos).trans_le hlow

/-- **Characterization of Cramér–Wold line systems for Gaussian measures**: for any set `S` of
vectors in `EuclideanSpace ℝ (Fin d)`, the corresponding collection of spanned subspaces
`lineSubspace '' S` is a Cramér–Wold system for `gaussianMeasureFamily d` if and only if `S` is a
symmetric-matrix uniqueness set (`IsSMUniquenessSet S`). -/
theorem isCramerWoldSystem_gaussianMeasureFamily_iff {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsCramerWoldSystem (gaussianMeasureFamily d) (lineSubspace '' S) ↔
      IsSMUniquenessSet S := by
  rw [isCramerWoldSystem_iff]
  constructor
  · intro hcw
    rw [isSMUniquenessSet_iff]
    intro A hA hzero
    obtain ⟨ε, hε_pos, hcov₂⟩ := exists_pos_posDef_one_add_smul hA
    have hcov₁ : (1 : Matrix (Fin d) (Fin d) ℝ).PosDef := Matrix.PosDef.one
    let P := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1
    let Q := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 + ε • A)
    have hPQ : P = Q := by
      refine hcw ⟨0, 1, hcov₁, rfl⟩ ⟨0, 1 + ε • A, hcov₂, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [projMeasure_lineSubspace_multivariateGaussian_eq_iff hcov₁.posSemidef hcov₂.posSemidef]
      refine ⟨rfl, ?_⟩
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        hzero x hx, mul_zero, add_zero]
    have hcov_eq : (1 : Matrix (Fin d) (Fin d) ℝ) = 1 + ε • A :=
      (multivariateGaussian_posDef_injective hcov₁ hcov₂ hPQ).2
    have hsmul0 : ε • A = 0 := by
      have hsub := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M - 1) hcov_eq.symm
      simpa using hsub
    exact (smul_eq_zero.mp hsmul0).resolve_left hε_pos.ne'
  · intro hS P Q hP hQ hproj
    rcases hP with ⟨μ₁, cov₁, hcov₁, rfl⟩
    rcases hQ with ⟨μ₂, cov₂, hcov₂, rfl⟩
    have hline : ∀ x ∈ S,
        ⟪x, μ₁⟫ = ⟪x, μ₂⟫ ∧
          dotProduct x.ofLp (cov₁.mulVec x.ofLp) = dotProduct x.ofLp (cov₂.mulVec x.ofLp) := by
      intro x hx
      exact (projMeasure_lineSubspace_multivariateGaussian_eq_iff
        hcov₁.posSemidef hcov₂.posSemidef x).mp (hproj (lineSubspace x) ⟨x, hx, rfl⟩)
    have hcov_diff_symm : (cov₁ - cov₂).IsSymm :=
      (Matrix.isHermitian_iff_isSymm.mp hcov₁.isHermitian).sub
        (Matrix.isHermitian_iff_isSymm.mp hcov₂.isHermitian)
    have hcov_eq : cov₁ = cov₂ := by
      refine sub_eq_zero.mp
        (isSMUniquenessSet_iff.mp hS (cov₁ - cov₂) hcov_diff_symm fun x hx ↦ ?_)
      rw [Matrix.sub_mulVec, dotProduct_sub, (hline x hx).2, sub_self]
    have hμ_eq : μ₁ = μ₂ := by
      have hspan : Submodule.span ℝ S = ⊤ := span_eq_top_of_isSMUniquenessSet hS
      let φ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ := (innerSL ℝ (μ₁ - μ₂)).toLinearMap
      have hker : Submodule.span ℝ S ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        intro x hx
        change ⟪μ₁ - μ₂, x⟫ = 0
        rw [real_inner_comm, inner_sub_right, (hline x hx).1, sub_self]
      have hself : ⟪μ₁ - μ₂, μ₁ - μ₂⟫ = 0 := hker (hspan ▸ Submodule.mem_top)
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)
    rw [hμ_eq, hcov_eq]

/-- The `(d ^ 2 + d) / 2` lines spanned by the canonical pairwise-sum set
`stdSMUniquenessSet d = {e_i + e_j | i ≤ j}` form a Cramér–Wold system for
`gaussianMeasureFamily d`. -/
theorem isCramerWoldSystem_gaussianMeasureFamily_stdSMUniquenessSet (d : ℕ) :
    IsCramerWoldSystem (gaussianMeasureFamily d) (lineSubspace '' stdSMUniquenessSet d) :=
  (isCramerWoldSystem_gaussianMeasureFamily_iff (stdSMUniquenessSet d)).mpr
    (isSMUniquenessSet_stdSMUniquenessSet d)

/-! ### 3. Cramér–Wold theorem for Gaussian mixtures -/

/-- Along any nonzero direction `x ≠ 0`, the family of orthogonal projections onto `lineSubspace x`
of all nondegenerate Gaussian measures in `gaussianMeasureFamily d` is linearly independent. -/
theorem isMeasureLinearIndependent_projMeasure_gaussianMeasureFamily {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    IsMeasureLinearIndependent {projMeasure P (lineSubspace x) | P ∈ gaussianMeasureFamily d} := by
  rw [isMeasureLinearIndependent_projMeasure_lineSubspace_iff hx]
  refine isMeasureLinearIndependent_gaussianReal_all.mono ?_
  rintro _ ⟨_, ⟨μ, cov, hcov, rfl⟩, rfl⟩
  have hcomm : (fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, x⟫) = fun y ↦ ⟪x, y⟫ :=
    funext fun y ↦ real_inner_comm x y
  rw [hcomm, TauCeti.Probability.map_inner_multivariateGaussian μ x hcov.posSemidef]
  exact ⟨(⟪x, μ⟫, (⟪x, cov.toEuclideanLin x⟫).toNNReal), rfl⟩

private lemma two_mul_sub_one_mul_symMatrixDim_sub_one {d m : ℕ} (hd : 1 ≤ d) :
    (2 * m - 1) * (symMatrixDim d - 1) = (2 * m - 1) * (d ^ 2 + d - 2) / 2 := by
  have htwo := two_mul_symMatrixDim d
  have hpos := symMatrixDim_pos hd
  have hsub : d ^ 2 + d - 2 = 2 * (symMatrixDim d - 1) := by omega
  rw [hsub]
  have hmul : (2 * m - 1) * (2 * (symMatrixDim d - 1)) =
      ((2 * m - 1) * (symMatrixDim d - 1)) * 2 := by ring
  rw [hmul, Nat.mul_div_cancel _ (by omega)]

/-- **Cramér–Wold theorem for Gaussian mixtures**: let `P` and `Q` each be convex combinations of
`m` nondegenerate Gaussian measures on `EuclideanSpace ℝ (Fin d)`, and let `S` be a strong
symmetric-matrix uniqueness set containing at least `(2 * m - 1) * (d ^ 2 + d - 2) / 2 + 1` vectors.
If `projMeasure P (lineSubspace x) = projMeasure Q (lineSubspace x)` for all `x ∈ S`, then `P = Q`.
-/
theorem cramerWold_gaussianMixture {d m : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    (hP : IsGaussianMixtureOfCard d m P) (hQ : IsGaussianMixtureOfCard d m Q)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsStrongSMUniquenessSet S)
    (hcard : (((2 * m - 1) * (d ^ 2 + d - 2) / 2 + 1 : ℕ) : ENat) ≤ S.encard)
    (hproj : ∀ x ∈ S, projMeasure P (lineSubspace x) = projMeasure Q (lineSubspace x)) :
    P = Q := by
  have hm : 1 ≤ m := hP.one_le
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : IsProbabilityMeasure P := hP.isProbabilityMeasure
    have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
    ext B hB
    rcases Set.eq_empty_or_nonempty B with rfl | ⟨z, hz⟩
    · simp
    · have huniv : B = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim z y ▸ hz
      rw [huniv, measure_univ, measure_univ]
  · have hbound_eq : (2 * m - 1) * (symMatrixDim d - 1) + 1 =
        (2 * m - 1) * (d ^ 2 + d - 2) / 2 + 1 := by
      rw [two_mul_sub_one_mul_symMatrixDim_sub_one hd]
    have hcard_sym : (((2 * m - 1) * (symMatrixDim d - 1) + 1 : ℕ) : ENat) ≤ S.encard := by
      rwa [hbound_eq]
    have hD_le : (symMatrixDim d : ENat) ≤ S.encard := by
      refine le_trans (Nat.cast_le.mpr ?_) hcard_sym
      have hpos : 1 ≤ symMatrixDim d := symMatrixDim_pos hd
      have h2m : 1 ≤ 2 * m - 1 := by omega
      calc
        symMatrixDim d = 1 * (symMatrixDim d - 1) + 1 := by omega
        _ ≤ (2 * m - 1) * (symMatrixDim d - 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ h2m) 1
    have h0_notMem : (0 : EuclideanSpace ℝ (Fin d)) ∉ S :=
      zero_notMem_of_isStrongSMUniquenessSet hd hS hD_le
    refine cramerWold_mixture
      (calP := gaussianMeasureFamily d)
      (calH := lineSubspace '' S)
      (fun _ ↦ isProbabilityMeasure_of_mem_gaussianMeasureFamily)
      hm ?_ ?_ hP hQ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact isMeasureLinearIndependent_projMeasure_gaussianMeasureFamily
        (fun hx0 ↦ h0_notMem (hx0 ▸ hx))
    · intro C hC
      let preC : Fin (2 * m - 1) → Set (EuclideanSpace ℝ (Fin d)) :=
        fun i ↦ lineSubspace ⁻¹' C i
      have hcov : S ⊆ ⋃ i : Fin (2 * m - 1), preC i := by
        intro x hx
        have hmem : lineSubspace x ∈ ⋃ i, C i := by
          rw [(isIndexedPartition_iff.mp hC).2]
          exact ⟨x, hx, rfl⟩
        rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, hi⟩
      obtain ⟨i, hi_sm⟩ := hS.exists_inter_isSMUniquenessSet hd hcard_sym hcov
      refine ⟨i, ?_⟩
      have hcw_sub : IsCramerWoldSystem (gaussianMeasureFamily d)
          (lineSubspace '' (S ∩ preC i)) :=
        (isCramerWoldSystem_gaussianMeasureFamily_iff (S ∩ preC i)).mpr hi_sm
      refine hcw_sub.mono Subset.rfl ?_
      rintro _ ⟨x, ⟨_, hxC⟩, rfl⟩
      exact hxC
    · rintro _ ⟨x, hx, rfl⟩
      exact hproj x hx

/-- For every ambient dimension `d ≥ 1` and component count `m ≥ 1`, there exists a predetermined
finite strong sm-uniqueness set `S ⊆ ℝ^d` of exact cardinality
`(2 * m - 1) * (d ^ 2 + d - 2) / 2 + 1` whose spanned lines form a Cramér–Wold system for all
`m`-component Gaussian mixtures on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_finite_cramerWoldSystem_gaussianMixture {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      S.Finite ∧
      S.encard = (((2 * m - 1) * (d ^ 2 + d - 2) / 2 + 1 : ℕ) : ENat) ∧
      IsStrongSMUniquenessSet S ∧
      IsCramerWoldSystem {P | IsGaussianMixtureOfCard d m P} (lineSubspace '' S) := by
  let k : ℕ := (2 * m - 1) * (d ^ 2 + d - 2) / 2 + 1
  have hk : symMatrixDim d ≤ k := by
    dsimp only [k]
    rw [← two_mul_sub_one_mul_symMatrixDim_sub_one hd]
    have hpos : 1 ≤ symMatrixDim d := symMatrixDim_pos hd
    have h2m : 1 ≤ 2 * m - 1 := by omega
    calc
      symMatrixDim d = 1 * (symMatrixDim d - 1) + 1 := by omega
      _ ≤ (2 * m - 1) * (symMatrixDim d - 1) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ h2m) 1
  obtain ⟨S, hS_fin, hS_card, hS_strong⟩ := exists_strongSMUniquenessSet_encard_eq hd hk
  refine ⟨S, hS_fin, hS_card, hS_strong, isCramerWoldSystem_iff.mpr ?_⟩
  intro P Q hP hQ hproj
  exact cramerWold_gaussianMixture hP hQ hS_strong (le_of_eq hS_card.symm)
    fun x hx ↦ hproj (lineSubspace x) ⟨x, hx, rfl⟩

/-! ### 4. Quadratic-in-`d` sharpness and Section 4.5 mixture counterexamples -/

/-- **Quadratic-in-`d` lower bound for Gaussian Cramér–Wold line systems**: if `S` is any set of
strictly fewer than `(d ^ 2 + d) / 2` vectors in `EuclideanSpace ℝ (Fin d)`, there exist two
distinct nondegenerate Gaussian measures `P, Q ∈ gaussianMeasureFamily d` whose projections onto
`lineSubspace x` agree for every `x ∈ S`. -/
theorem exists_gaussianMeasure_ne_of_encard_lt {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hlt : S.encard < (symMatrixDim d : ENat)) :
    ∃ P ∈ gaussianMeasureFamily d, ∃ Q ∈ gaussianMeasureFamily d,
      (∀ x ∈ S, projMeasure P (lineSubspace x) = projMeasure Q (lineSubspace x)) ∧ P ≠ Q := by
  have hnot_sm : ¬ IsSMUniquenessSet S := not_isSMUniquenessSet_of_encard_lt hlt
  have hnot_cw : ¬ IsCramerWoldSystem (gaussianMeasureFamily d) (lineSubspace '' S) :=
    mt (isCramerWoldSystem_gaussianMeasureFamily_iff S).mp hnot_sm
  rw [isCramerWoldSystem_iff] at hnot_cw
  push Not at hnot_cw
  rcases hnot_cw with ⟨P, Q, hP, hQ, hproj, hne⟩
  exact ⟨P, hP, Q, hQ, fun x hx ↦ hproj (lineSubspace x) ⟨x, hx, rfl⟩, hne⟩

private lemma isFiniteMeasure_ofReal_smul {α : Type*} [MeasurableSpace α] (r : ℝ)
    (ν : Measure α) [IsFiniteMeasure ν] :
    IsFiniteMeasure (ENNReal.ofReal r • ν) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)

private lemma isFiniteMeasure_finset_sum {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (hν : ∀ i ∈ s, IsFiniteMeasure (ν i)) :
    IsFiniteMeasure (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | insert a s ha ih =>
    have : IsFiniteMeasure (ν a) := hν a (Finset.mem_insert_self a s)
    have : IsFiniteMeasure (∑ i ∈ s, ν i) :=
      ih (fun i hi ↦ hν i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert ha]
    infer_instance

/-- Helper deducing inequality of two finite convex mixtures in an identifiable family of
probability measures whenever some positively weighted component of the first mixture never appears
among the components of the second. -/
private lemma sum_ofReal_smul_ne_of_isIdentifiable {α : Type*} [MeasurableSpace α]
    {calP : Set (Measure α)} (hProb : ∀ R ∈ calP, IsProbabilityMeasure R)
    (hIdent : IsIdentifiable calP) {m : ℕ}
    {P_comp Q_comp : Fin m → Measure α} {wP wQ : Fin m → ℝ}
    (hP_mem : ∀ j, P_comp j ∈ calP) (hQ_mem : ∀ j, Q_comp j ∈ calP)
    (hwP_nn : ∀ j, 0 ≤ wP j) (hwQ_nn : ∀ j, 0 ≤ wQ j)
    (hwP_sum : ∑ j, wP j = 1) (hwQ_sum : ∑ j, wQ j = 1)
    {j₀ : Fin m} (hwj₀ : 0 < wP j₀) (hne_comp : ∀ k, P_comp j₀ ≠ Q_comp k) :
    (∑ j, ENNReal.ofReal (wP j) • P_comp j) ≠ (∑ k, ENNReal.ofReal (wQ k) • Q_comp k) := by
  classical
  intro heq
  have hFin : ∀ R ∈ calP, IsFiniteMeasure R := fun R hR ↦ by
    have : IsProbabilityMeasure R := hProb R hR
    infer_instance
  let fP : Measure α →₀ ℝ := ∑ j : Fin m, Finsupp.single (P_comp j) (wP j)
  let fQ : Measure α →₀ ℝ := ∑ k : Fin m, Finsupp.single (Q_comp k) (wQ k)
  have hf_apply : ∀ (comp : Fin m → Measure α) (w : Fin m → ℝ) (R : Measure α),
      (∑ j : Fin m, Finsupp.single (comp j) (w j)) R =
        ∑ j : Fin m, if comp j = R then w j else 0 := by
    intro comp w R
    have hgen : ∀ s : Finset (Fin m),
        (∑ j ∈ s, Finsupp.single (comp j) (w j)) R =
          ∑ j ∈ s, if comp j = R then w j else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih, Finset.sum_insert ha,
          Finsupp.single_apply]
    exact hgen Finset.univ
  have hf_sum : ∀ (comp : Fin m → Measure α) (w : Fin m → ℝ) (g : Measure α → ℝ),
      (∑ j : Fin m, Finsupp.single (comp j) (w j)).sum (fun R c ↦ c * g R) =
        ∑ j : Fin m, w j * g (comp j) := by
    intro comp w g
    have hgen : ∀ s : Finset (Fin m),
        (∑ j ∈ s, Finsupp.single (comp j) (w j)).sum (fun R c ↦ c * g R) =
          ∑ j ∈ s, w j * g (comp j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha,
          Finsupp.sum_add_index' (h := fun R c ↦ c * g R) (fun R ↦ zero_mul (g R))
            (fun R c₁ c₂ ↦ add_mul c₁ c₂ (g R)),
          Finsupp.sum_single_index (zero_mul (g (comp a))), ih, Finset.sum_insert ha]
    exact hgen Finset.univ
  have hf_supp : ∀ (comp : Fin m → Measure α) (w : Fin m → ℝ)
      (hmem : ∀ j, comp j ∈ calP),
      (↑(∑ j : Fin m, Finsupp.single (comp j) (w j)).support : Set (Measure α)) ⊆ calP := by
    intro comp w hmem R hR
    have hne : (∑ j : Fin m, Finsupp.single (comp j) (w j)) R ≠ 0 :=
      Finsupp.mem_support_iff.mp hR
    rw [hf_apply] at hne
    obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    by_cases hRj : comp j = R
    · exact hRj ▸ hmem j
    · simp [hRj] at hj_ne
  have hf_nn : ∀ (comp : Fin m → Measure α) (w : Fin m → ℝ),
      (∀ j, 0 ≤ w j) → ∀ R, 0 ≤ (∑ j : Fin m, Finsupp.single (comp j) (w j)) R := by
    intro comp w hw R
    rw [hf_apply]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact hw j
    · exact le_rfl
  have hf_meas_eq : ∀ (comp : Fin m → Measure α) (w : Fin m → ℝ)
      (hmem : ∀ j, comp j ∈ calP) (hw : ∀ j, 0 ≤ w j),
      (∑ R ∈ (∑ j : Fin m, Finsupp.single (comp j) (w j)).support,
        ENNReal.ofReal ((∑ j : Fin m, Finsupp.single (comp j) (w j)) R) • R) =
        ∑ j : Fin m, ENNReal.ofReal (w j) • comp j := by
    intro comp w hmem hw
    let f := ∑ j : Fin m, Finsupp.single (comp j) (w j)
    let μL : Measure α := ∑ R ∈ f.support, ENNReal.ofReal (f R) • R
    let μR : Measure α := ∑ j : Fin m, ENNReal.ofReal (w j) • comp j
    have : IsFiniteMeasure μL :=
      isFiniteMeasure_finset_sum f.support (fun R ↦ ENNReal.ofReal (f R) • R) fun R hR ↦ by
        have : IsFiniteMeasure R := hFin R (hf_supp comp w hmem hR)
        exact isFiniteMeasure_ofReal_smul (f R) R
    have : IsFiniteMeasure μR :=
      isFiniteMeasure_finset_sum Finset.univ (fun j ↦ ENNReal.ofReal (w j) • comp j) fun j _ ↦ by
        have : IsFiniteMeasure (comp j) := hFin (comp j) (hmem j)
        exact isFiniteMeasure_ofReal_smul (w j) (comp j)
    ext B _
    have hreal : μL.real B = μR.real B := by
      dsimp only [μL, μR]
      rw [measureReal_sum_ofReal_smul f.support (fun R ↦ R) f
          (fun R hR ↦ hFin R (hf_supp comp w hmem hR))
          (fun R _ ↦ hf_nn comp w hw R) B,
        measureReal_sum_ofReal_smul Finset.univ comp w
          (fun j _ ↦ hFin (comp j) (hmem j)) (fun j _ ↦ hw j) B]
      exact hf_sum comp w (fun R ↦ R.real B)
    rw [← ENNReal.ofReal_toReal (measure_ne_top μL B),
      ← ENNReal.ofReal_toReal (measure_ne_top μR B)]
    exact congrArg ENNReal.ofReal hreal
  have hfP_tot : fP.sum (fun _ c ↦ c) = 1 := by
    have h1 := hf_sum P_comp wP (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at h1
    exact h1.trans hwP_sum
  have hfQ_tot : fQ.sum (fun _ c ↦ c) = 1 := by
    have h1 := hf_sum Q_comp wQ (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at h1
    exact h1.trans hwQ_sum
  have hf_eq : fP = fQ := by
    refine isIdentifiable_iff.mp hIdent (hf_supp P_comp wP hP_mem) (hf_supp Q_comp wQ hQ_mem)
      (hf_nn P_comp wP hwP_nn) (hf_nn Q_comp wQ hwQ_nn) hfP_tot hfQ_tot ?_
    rw [hf_meas_eq P_comp wP hP_mem hwP_nn, hf_meas_eq Q_comp wQ hQ_mem hwQ_nn, heq]
  have hj₀_eq : fP (P_comp j₀) = fQ (P_comp j₀) :=
    congrArg (fun f : Measure α →₀ ℝ ↦ f (P_comp j₀)) hf_eq
  have hfQ_zero : fQ (P_comp j₀) = 0 := by
    dsimp only [fQ]
    rw [hf_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : Q_comp k ≠ P_comp j₀ := (hne_comp k).symm
    simp [hne]
  have hfP_pos : 0 < fP (P_comp j₀) := by
    dsimp only [fP]
    rw [hf_apply]
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ (if P_comp j = P_comp j₀ then wP j else 0) := by
      intro j _
      split_ifs
      · exact hwP_nn j
      · exact le_rfl
    have hle := Finset.single_le_sum hterm_nn (Finset.mem_univ j₀)
    simp only [↓reduceIte] at hle
    exact hwj₀.trans_le hle
  linarith

/-- Criterion for positive definiteness of a real symmetric `2 × 2` matrix via Sylvester's leading
minors. -/
private lemma posDef_matrix_fin_two {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    (Matrix.of ![![a, b], ![b, c]]).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    refine Matrix.IsSymm.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp
  · intro v hv
    change 0 < dotProduct v ((Matrix.of ![![a, b], ![b, c]]).mulVec v)
    have hquad : dotProduct v ((Matrix.of ![![a, b], ![b, c]]).mulVec v) =
        a * v 0 ^ 2 + 2 * b * v 0 * v 1 + c * v 1 ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hquad]
    have hid : a * (a * v 0 ^ 2 + 2 * b * v 0 * v 1 + c * v 1 ^ 2) =
        (a * v 0 + b * v 1) ^ 2 + (a * c - b ^ 2) * v 1 ^ 2 := by ring
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro hv0
        apply hv
        ext i
        fin_cases i <;> assumption
      have hv0_sq : 0 < v 0 ^ 2 := sq_pos_of_ne_zero hv0
      rw [hv1]
      nlinarith
    · have hv1_sq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero hv1
      have hprod_pos : 0 < a * (a * v 0 ^ 2 + 2 * b * v 0 * v 1 + c * v 1 ^ 2) := by
        rw [hid]
        nlinarith [sq_nonneg (a * v 0 + b * v 1)]
      nlinarith

/-- The four-vector set `{(1, 0), (0, 1), (1, 1), (1, -1)}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def exampleFourLineSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
   WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1]}

/-- Explicit definition of `exampleFourLineSet`. -/
theorem exampleFourLineSet_def :
    exampleFourLineSet =
      {WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1],
       WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1]} := by
  rfl

/-- `exampleFourLineSet` contains exactly `4` distinct vectors in `ℝ²`. -/
theorem encard_exampleFourLineSet : exampleFourLineSet.encard = 4 := by
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let v₃ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have h01 : v₀ ≠ v₁ := fun h ↦ by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    norm_num [v₀, v₁] at hc
  have h02 : v₀ ≠ v₂ := fun h ↦ by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
    norm_num [v₀, v₂] at hc
  have h03 : v₀ ≠ v₃ := fun h ↦ by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
    norm_num [v₀, v₃] at hc
  have h12 : v₁ ≠ v₂ := fun h ↦ by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    norm_num [v₁, v₂] at hc
  have h13 : v₁ ≠ v₃ := fun h ↦ by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    norm_num [v₁, v₃] at hc
  have h23 : v₂ ≠ v₃ := fun h ↦ by
    have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
    norm_num [v₂, v₃] at hc
  change ({v₀, v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))).encard = 4
  have hn0 : v₀ ∉ ({v₁, v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))) := by simp [h01, h02, h03]
  have hn1 : v₁ ∉ ({v₂, v₃} : Set (EuclideanSpace ℝ (Fin 2))) := by simp [h12, h13]
  have hn2 : v₂ ∉ ({v₃} : Set (EuclideanSpace ℝ (Fin 2))) := by simp [h23]
  rw [encard_insert_of_notMem hn0, encard_insert_of_notMem hn1, encard_insert_of_notMem hn2,
    encard_singleton]
  rfl

/-- `exampleFourLineSet` is a strong symmetric-matrix uniqueness set in `ℝ²`. -/
theorem isStrongSMUniquenessSet_exampleFourLineSet :
    IsStrongSMUniquenessSet exampleFourLineSet := by
  refine isStrongSMUniquenessSet_fin_two_of_pairwise_not_collinear ?_ ?_
  · simp only [exampleFourLineSet_def, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      norm_num at hc
    · have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
      norm_num at hc
    · have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      norm_num at hc
    · have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
      norm_num at hc
  · intro x hx y hy hxy
    simp only [exampleFourLineSet_def, mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact absurd rfl hxy
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact absurd rfl hxy
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact absurd rfl hxy

private lemma projMeasure_zero_gaussian_fin_two_eq {a₁ b₁ c₁ a₂ b₂ c₂ x₀ x₁ : ℝ}
    (hA : (Matrix.of ![![a₁, b₁], ![b₁, c₁]]).PosDef)
    (hB : (Matrix.of ![![a₂, b₂], ![b₂, c₂]]).PosDef)
    (heq : a₁ * x₀ ^ 2 + 2 * b₁ * x₀ * x₁ + c₁ * x₁ ^ 2 =
      a₂ * x₀ ^ 2 + 2 * b₂ * x₀ * x₁ + c₂ * x₁ ^ 2) :
    projMeasure
      (ProbabilityTheory.multivariateGaussian 0 (Matrix.of ![![a₁, b₁], ![b₁, c₁]]))
      (lineSubspace (WithLp.toLp 2 ![x₀, x₁])) =
    projMeasure
      (ProbabilityTheory.multivariateGaussian 0 (Matrix.of ![![a₂, b₂], ![b₂, c₂]]))
      (lineSubspace (WithLp.toLp 2 ![x₀, x₁])) := by
  rw [projMeasure_lineSubspace_multivariateGaussian_eq_iff hA.posSemidef hB.posSemidef]
  refine ⟨rfl, ?_⟩
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination heq

/-- **Four-line counterexample for `2`-component planar Gaussian mixtures**: the `4`-vector set
`exampleFourLineSet` in `ℝ²` is a strong sm-uniqueness set, yet there exist two distinct
`2`-component Gaussian mixtures `P` and `Q` on `ℝ²` whose projections onto `lineSubspace x`
coincide for every `x ∈ exampleFourLineSet` (showing that the bound
`(2 * 2 - 1) * (2 ^ 2 + 2 - 2) / 2 + 1 = 7` cannot be lowered to `4`). -/
theorem example_four_lines_gaussianMixture_two :
    IsStrongSMUniquenessSet exampleFourLineSet ∧
      ∃ P Q : Measure (EuclideanSpace ℝ (Fin 2)),
        IsGaussianMixtureOfCard 2 2 P ∧
        IsGaussianMixtureOfCard 2 2 Q ∧
        (∀ x ∈ exampleFourLineSet,
          projMeasure P (lineSubspace x) = projMeasure Q (lineSubspace x)) ∧
        P ≠ Q := by
  refine ⟨isStrongSMUniquenessSet_exampleFourLineSet, ?_⟩
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 1]]
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, 2]]
  let S₁' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 1]]
  let S₂' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2]]
  have hS₁ : S₁.PosDef := posDef_matrix_fin_two (by norm_num) (by norm_num)
  have hS₂ : S₂.PosDef := posDef_matrix_fin_two (by norm_num) (by norm_num)
  have hS₁' : S₁'.PosDef := posDef_matrix_fin_two (by norm_num) (by norm_num)
  have hS₂' : S₂'.PosDef := posDef_matrix_fin_two (by norm_num) (by norm_num)
  let P₁ : Measure (EuclideanSpace ℝ (Fin 2)) := ProbabilityTheory.multivariateGaussian 0 S₁
  let P₂ : Measure (EuclideanSpace ℝ (Fin 2)) := ProbabilityTheory.multivariateGaussian 0 S₂
  let Q₁ : Measure (EuclideanSpace ℝ (Fin 2)) := ProbabilityTheory.multivariateGaussian 0 S₁'
  let Q₂ : Measure (EuclideanSpace ℝ (Fin 2)) := ProbabilityTheory.multivariateGaussian 0 S₂'
  let w : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let P_comp : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) := ![P₁, P₂]
  let Q_comp : Fin 2 → Measure (EuclideanSpace ℝ (Fin 2)) := ![Q₁, Q₂]
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := ∑ j : Fin 2, ENNReal.ofReal (w j) • P_comp j
  let Q : Measure (EuclideanSpace ℝ (Fin 2)) := ∑ j : Fin 2, ENNReal.ofReal (w j) • Q_comp j
  have hw_nn : ∀ j : Fin 2, 0 ≤ w j := fun _ ↦ by dsimp [w]; norm_num
  have hw_sum : ∑ j : Fin 2, w j = 1 := by simp [w]
  have hP_mem : ∀ j : Fin 2, P_comp j ∈ gaussianMeasureFamily 2 := by
    intro j
    fin_cases j
    · exact ⟨0, S₁, hS₁, rfl⟩
    · exact ⟨0, S₂, hS₂, rfl⟩
  have hQ_mem : ∀ j : Fin 2, Q_comp j ∈ gaussianMeasureFamily 2 := by
    intro j
    fin_cases j
    · exact ⟨0, S₁', hS₁', rfl⟩
    · exact ⟨0, S₂', hS₂', rfl⟩
  refine ⟨P, Q, isGaussianMixtureOfCard_iff.mpr (isMixtureOfCard_iff.mpr
      ⟨P_comp, w, hP_mem, hw_nn, hw_sum, rfl⟩),
    isGaussianMixtureOfCard_iff.mpr (isMixtureOfCard_iff.mpr
      ⟨Q_comp, w, hQ_mem, hw_nn, hw_sum, rfl⟩), ?_, ?_⟩
  · intro x hx
    dsimp only [P, Q, w, P_comp, Q_comp]
    rw [projMeasure_sum, projMeasure_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, projMeasure_smul]
    simp only [exampleFourLineSet_def, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [projMeasure_zero_gaussian_fin_two_eq hS₁ hS₁' (by norm_num),
        projMeasure_zero_gaussian_fin_two_eq hS₂ hS₂' (by norm_num)]
    · rw [projMeasure_zero_gaussian_fin_two_eq hS₁ hS₁' (by norm_num),
        projMeasure_zero_gaussian_fin_two_eq hS₂ hS₂' (by norm_num)]
    · rw [projMeasure_zero_gaussian_fin_two_eq hS₁ hS₂' (by norm_num),
        projMeasure_zero_gaussian_fin_two_eq hS₂ hS₁' (by norm_num), add_comm]
    · rw [projMeasure_zero_gaussian_fin_two_eq hS₁ hS₂' (by norm_num),
        projMeasure_zero_gaussian_fin_two_eq hS₂ hS₁' (by norm_num), add_comm]
  · refine sum_ofReal_smul_ne_of_isIdentifiable
      (fun _ ↦ isProbabilityMeasure_of_mem_gaussianMeasureFamily)
      (isIdentifiable_gaussianMeasureFamily 2) hP_mem hQ_mem hw_nn hw_nn hw_sum hw_sum
      (j₀ := 0) (by dsimp [w]; norm_num) ?_
    intro k
    fin_cases k
    · change P₁ ≠ Q₁
      intro heq
      have hmat := (multivariateGaussian_posDef_injective hS₁ hS₁' heq).2
      have h01 : S₁ 0 1 = S₁' 0 1 := congrFun (congrFun hmat 0) 1
      norm_num [S₁, S₁'] at h01
    · change P₁ ≠ Q₂
      intro heq
      have hmat := (multivariateGaussian_posDef_injective hS₁ hS₂' heq).2
      have h00 : S₁ 0 0 = S₂' 0 0 := congrFun (congrFun hmat 0) 0
      norm_num [S₁, S₂'] at h00

/-- Unit direction vector $(\cos((j + 1)\pi/m), \sin((j + 1)\pi/m)) \in \mathbb{R}^2$ (`j : Fin m`)
representing the `j`-th edge-bisector direction of a centred regular `(2m)`-gon. -/
noncomputable def regularPolygonBisectorVec (m : ℕ) (j : Fin m) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ)),
      Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ))]

/-- Explicit formula for `regularPolygonBisectorVec`. -/
theorem regularPolygonBisectorVec_def (m : ℕ) (j : Fin m) :
    regularPolygonBisectorVec m j =
      WithLp.toLp 2
        ![Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ)),
          Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ))] := by
  rfl

/-- The `m`-element set `{(\cos(j\pi/m), \sin(j\pi/m)) : j = 1, \dots, m}` of regular `(2m)`-gon
edge-bisector vectors in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def regularPolygonBisectorSet (m : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.range (regularPolygonBisectorVec m)

/-- Explicit definition of `regularPolygonBisectorSet`. -/
theorem regularPolygonBisectorSet_def (m : ℕ) :
    regularPolygonBisectorSet m = Set.range (regularPolygonBisectorVec m) := by
  rfl

private lemma det2_regularPolygonBisectorVec_ne_zero {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    regularPolygonBisectorVec m i 0 * regularPolygonBisectorVec m j 1 -
      regularPolygonBisectorVec m i 1 * regularPolygonBisectorVec m j 0 ≠ 0 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i.1) i.2)
  let α : Fin m → ℝ := fun r ↦ ((r.1 + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ)
  have hdet :
      regularPolygonBisectorVec m i 0 * regularPolygonBisectorVec m j 1 -
        regularPolygonBisectorVec m i 1 * regularPolygonBisectorVec m j 0 =
        Real.sin (α j - α i) := by
    simp only [regularPolygonBisectorVec_def, α, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sin_sub]
    ring
  rw [hdet]
  have hlt_sin : ∀ {a b : Fin m}, a.1 < b.1 → 0 < Real.sin (α b - α a) := by
    intro a b hab
    have hdiff_eq : α b - α a = (((b.1 - a.1 : ℕ) : ℝ) * Real.pi) / (m : ℝ) := by
      dsimp only [α]
      have hcast : ((b.1 + 1 : ℕ) : ℝ) - ((a.1 + 1 : ℕ) : ℝ) = ((b.1 - a.1 : ℕ) : ℝ) := by
        push_cast [Nat.le_of_lt hab]
        ring
      rw [← sub_div, ← sub_mul, hcast]
    have hpos : 0 < α b - α a := by
      rw [hdiff_eq]
      have hba : (0 : ℝ) < ((b.1 - a.1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hlt_pi : α b - α a < Real.pi := by
      rw [hdiff_eq, div_lt_iff₀ hm_pos]
      have hba_lt : ((b.1 - a.1 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr (by omega)
      nlinarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact (hlt_sin hlt).ne'
  · have hneg : α j - α i = -(α i - α j) := by ring
    rw [hneg, Real.sin_neg]
    exact neg_ne_zero.mpr (hlt_sin hgt).ne'

/-- `regularPolygonBisectorVec m` is injective for every `m : ℕ`. -/
theorem regularPolygonBisectorVec_injective (m : ℕ) :
    Function.Injective (regularPolygonBisectorVec m) := by
  intro i j hij
  by_contra hne
  refine det2_regularPolygonBisectorVec_ne_zero hne ?_
  rw [hij]
  ring

/-- `regularPolygonBisectorSet m` contains exactly `m` vectors. -/
theorem encard_regularPolygonBisectorSet (m : ℕ) :
    (regularPolygonBisectorSet m).encard = (m : ENat) := by
  rw [regularPolygonBisectorSet_def, (regularPolygonBisectorVec_injective m).encard_range,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- `regularPolygonBisectorSet m` is a strong symmetric-matrix uniqueness set in `ℝ²`. -/
theorem isStrongSMUniquenessSet_regularPolygonBisectorSet (m : ℕ) :
    IsStrongSMUniquenessSet (regularPolygonBisectorSet m) := by
  refine isStrongSMUniquenessSet_fin_two_of_pairwise_not_collinear ?_ ?_
  · rintro ⟨j, hj⟩
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0 ^ 2 + u 1 ^ 2) hj
    simp only [regularPolygonBisectorVec_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.zero_apply] at h0
    rw [Real.cos_sq_add_sin_sq] at h0
    norm_num at h0
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact det2_regularPolygonBisectorVec_ne_zero (fun hij ↦ hne (congrArg _ hij))

private lemma involutive_bisectorReflect {m : ℕ} (k : Fin m) :
    Function.Involutive (fun j : Fin m ↦
      if h : j.1 < k.1 then (⟨k.1 - 1 - j.1, by omega⟩ : Fin m)
      else ⟨k.1 + m - 1 - j.1, by omega⟩) := by
  intro j
  by_cases hjk : j.1 < k.1
  · have hlt2 : k.1 - 1 - j.1 < k.1 := by omega
    simp only [hjk, ↓reduceDIte, hlt2]
    exact Fin.ext (by dsimp; omega)
  · have hge2 : ¬ k.1 + m - 1 - j.1 < k.1 := by omega
    simp only [hjk, ↓reduceDIte, hge2]
    exact Fin.ext (by dsimp; omega)

/-- **Linear-in-`m` lower-bound example via regular `(2m)`-gon bisectors**: for every `m ≥ 2`, the
`m`-element set `regularPolygonBisectorSet m` in `ℝ²` is a strong sm-uniqueness set, yet there exist
two distinct `m`-component Gaussian mixtures `P` and `Q` on `ℝ²` whose projections onto
`lineSubspace x` coincide for every `x ∈ regularPolygonBisectorSet m` (showing that at least `m + 1`
lines are required when `d = 2`). -/
theorem example_regularPolygon_gaussianMixture {m : ℕ} (hm : 2 ≤ m) :
    IsStrongSMUniquenessSet (regularPolygonBisectorSet m) ∧
      ∃ P Q : Measure (EuclideanSpace ℝ (Fin 2)),
        IsGaussianMixtureOfCard 2 m P ∧
        IsGaussianMixtureOfCard 2 m Q ∧
        (∀ x ∈ regularPolygonBisectorSet m,
          projMeasure P (lineSubspace x) = projMeasure Q (lineSubspace x)) ∧
        P ≠ Q := by
  refine ⟨isStrongSMUniquenessSet_regularPolygonBisectorSet m, ?_⟩
  have hm_pos_nat : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  let θ : Fin m → ℝ := fun j ↦ (2 * (((j.1 + 1 : ℕ) : ℝ)) - 1 / 2) * Real.pi / (m : ℝ)
  let φ : Fin m → ℝ := fun j ↦ (2 * (((j.1 + 1 : ℕ) : ℝ)) + 1 / 2) * Real.pi / (m : ℝ)
  let μ : Fin m → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ WithLp.toLp 2 ![Real.cos (θ j), Real.sin (θ j)]
  let μ' : Fin m → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ WithLp.toLp 2 ![Real.cos (φ j), Real.sin (φ j)]
  let cov : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hcov : cov.PosDef := Matrix.PosDef.one
  let P_comp : Fin m → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ ProbabilityTheory.multivariateGaussian (μ j) cov
  let Q_comp : Fin m → Measure (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ ProbabilityTheory.multivariateGaussian (μ' j) cov
  let w : Fin m → ℝ := fun _ ↦ 1 / (m : ℝ)
  let P : Measure (EuclideanSpace ℝ (Fin 2)) := ∑ j : Fin m, ENNReal.ofReal (w j) • P_comp j
  let Q : Measure (EuclideanSpace ℝ (Fin 2)) := ∑ j : Fin m, ENNReal.ofReal (w j) • Q_comp j
  have hw_nn : ∀ j : Fin m, 0 ≤ w j := fun _ ↦ by dsimp [w]; positivity
  have hw_sum : ∑ j : Fin m, w j = 1 := by
    simp [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hm_ne]
  have hP_mem : ∀ j : Fin m, P_comp j ∈ gaussianMeasureFamily 2 :=
    fun j ↦ ⟨μ j, cov, hcov, rfl⟩
  have hQ_mem : ∀ j : Fin m, Q_comp j ∈ gaussianMeasureFamily 2 :=
    fun j ↦ ⟨μ' j, cov, hcov, rfl⟩
  refine ⟨P, Q, isGaussianMixtureOfCard_iff.mpr (isMixtureOfCard_iff.mpr
      ⟨P_comp, w, hP_mem, hw_nn, hw_sum, rfl⟩),
    isGaussianMixtureOfCard_iff.mpr (isMixtureOfCard_iff.mpr
      ⟨Q_comp, w, hQ_mem, hw_nn, hw_sum, rfl⟩), ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    let x := regularPolygonBisectorVec m k
    let α : ℝ := ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ)
    let σ : Equiv.Perm (Fin m) := (involutive_bisectorReflect k).toPerm
    have hinner_unit : ∀ β : ℝ,
        ⟪x, WithLp.toLp 2 ![Real.cos β, Real.sin β]⟫ = Real.cos (β - α) := by
      intro β
      simp only [x, regularPolygonBisectorVec_def, α, PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      rw [Real.cos_sub]
    have hproj_pair : ∀ j : Fin m,
        projMeasure (P_comp j) (lineSubspace x) =
          projMeasure (Q_comp (σ j)) (lineSubspace x) := by
      intro j
      dsimp only [P_comp, Q_comp]
      rw [projMeasure_lineSubspace_multivariateGaussian_eq_iff hcov.posSemidef hcov.posSemidef]
      refine ⟨?_, rfl⟩
      rw [hinner_unit (θ j), hinner_unit (φ (σ j))]
      have hσ_val : (σ j).1 =
          if j.1 < k.1 then k.1 - 1 - j.1 else k.1 + m - 1 - j.1 := by
        dsimp only [σ]
        rw [Function.Involutive.coe_toPerm]
        split_ifs <;> rfl
      by_cases hjk : j.1 < k.1
      · have hnat : (σ j).1 + j.1 + 1 = k.1 := by
          simp only [hjk, ↓reduceIte] at hσ_val
          omega
        have hcast : (((σ j).1 : ℝ) + (j.1 : ℝ) + 1) = (k.1 : ℝ) := by exact_mod_cast hnat
        have hsub_val : ((σ j).1 : ℝ) = (k.1 : ℝ) - (j.1 : ℝ) - 1 := by linarith
        have hangle : φ (σ j) - α = -(θ j - α) := by
          dsimp only [φ, θ, α]
          push_cast
          rw [hsub_val]
          ring
        rw [hangle, Real.cos_neg]
      · have hnat : (σ j).1 + j.1 + 1 = k.1 + m := by
          simp only [hjk, ↓reduceIte] at hσ_val
          omega
        have hcast : (((σ j).1 : ℝ) + (j.1 : ℝ) + 1) = (k.1 : ℝ) + (m : ℝ) := by
          exact_mod_cast hnat
        have hsub_val : ((σ j).1 : ℝ) = (k.1 : ℝ) + (m : ℝ) - (j.1 : ℝ) - 1 := by linarith
        have hangle : φ (σ j) - α = -(θ j - α) + 2 * Real.pi := by
          dsimp only [φ, θ, α]
          push_cast
          rw [hsub_val]
          field_simp [hm_ne]
          ring
        rw [hangle, Real.cos_add_two_pi, Real.cos_neg]
    change projMeasure (∑ j : Fin m, ENNReal.ofReal (w j) • P_comp j) (lineSubspace x) =
      projMeasure (∑ j : Fin m, ENNReal.ofReal (w j) • Q_comp j) (lineSubspace x)
    rw [projMeasure_sum, projMeasure_sum]
    simp_rw [projMeasure_smul, hproj_pair]
    exact Equiv.sum_comp σ
      (fun r : Fin m ↦ ENNReal.ofReal (1 / (m : ℝ)) • projMeasure (Q_comp r) (lineSubspace x))
  · let j₀ : Fin m := ⟨0, hm_pos_nat⟩
    refine sum_ofReal_smul_ne_of_isIdentifiable
      (fun _ ↦ isProbabilityMeasure_of_mem_gaussianMeasureFamily)
      (isIdentifiable_gaussianMeasureFamily 2) hP_mem hQ_mem hw_nn hw_nn hw_sum hw_sum
      (j₀ := j₀) (by dsimp [w]; positivity) ?_
    intro k heq
    have hμ_eq : μ j₀ = μ' k := (multivariateGaussian_posDef_injective hcov hcov heq).1
    have hc0 : Real.cos (θ j₀) = Real.cos (φ k) := by
      simpa [μ, μ'] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hμ_eq
    have hc1 : Real.sin (θ j₀) = Real.sin (φ k) := by
      simpa [μ, μ'] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hμ_eq
    let δ : ℝ := φ k - θ j₀
    have hcos_δ_eq : Real.cos δ = 1 := by
      dsimp only [δ]
      rw [Real.cos_sub, ← hc0, ← hc1]
      linear_combination Real.cos_sq_add_sin_sq (θ j₀)
    have hδ_val : δ = ((2 * (k.1 : ℝ) + 1) * Real.pi) / (m : ℝ) := by
      dsimp only [δ, φ, θ, j₀]
      push_cast
      field_simp [hm_ne]
      ring
    have hδ_half_pos : 0 < δ / 2 := by
      rw [hδ_val]
      positivity
    have hδ_half_lt : δ / 2 < Real.pi := by
      rw [hδ_val, div_div, div_lt_iff₀ (by positivity)]
      have hk_lt : 2 * (k.1 : ℝ) + 1 < 2 * (m : ℝ) := by
        have hk_nat : 2 * k.1 + 1 < 2 * m := by omega
        exact_mod_cast hk_nat
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hδ_half_pos hδ_half_lt
    have hcos_lt : Real.cos δ < 1 := by
      have hid : Real.cos (δ / 2 + δ / 2) = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
        rw [Real.cos_add]
        linear_combination Real.cos_sq_add_sin_sq (δ / 2)
      have hdouble : δ / 2 + δ / 2 = δ := add_halves δ
      rw [hdouble] at hid
      nlinarith [sq_pos_of_pos hsin_pos]
    linarith

end Papers.arxiv_2410_22038
