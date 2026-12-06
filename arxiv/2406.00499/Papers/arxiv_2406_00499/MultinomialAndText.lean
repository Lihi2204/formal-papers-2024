module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioana Rădulescu, Alexandra Băicoianu, Adela
   Mihai, "Conformal Transformation of Kernels: A Geometric Perspective on Text Classification",
   arXiv:2406.00499 (v1), https://arxiv.org/abs/2406.00499v1, DOI:
   https://doi.org/10.22190/FUMI250126019R. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic

/-!
# Multinomial Geometry, Hellinger Distance, and Text Document Representations

This module formalizes the information-geometric and text-representation portions of
*Conformal Transformation of Kernels: A Geometric Perspective on Text Classification*
(Rădulescu, Băicoianu, and Mihai, `arXiv:2406.00499v1`) in Lean with standard axioms, using the
canonical open probability simplex `Convex.probSimplexInt (Fin d)` and squared Hellinger distance
`InformationTheory.hellingerSq`.

## Main declarations

* `Papers.arxiv_2406_00499.coordPartial`: coordinate partial derivative along the $i$-th basis
  direction on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2406_00499.IsProbabilityDensityOn`,
  `Papers.arxiv_2406_00499.StatisticalFamily`,
  `Papers.arxiv_2406_00499.IsStatisticalModelImmersion`: probability densities, statistical
  families, and the statistical-model immersion condition.
* `Papers.arxiv_2406_00499.logLikelihood`, `Papers.arxiv_2406_00499.fisherInfoMatrix`,
  `Papers.arxiv_2406_00499.fisherInfoMatrixSecondDeriv`,
  `Papers.arxiv_2406_00499.posDef_fisherInfoMatrix`,
  `Papers.arxiv_2406_00499.IsStatisticalModelImmersion.posDef_fisherInfoMatrix_of_continuous`,
  `Papers.arxiv_2406_00499.fisherInfoMatrix_eq_fisherInfoMatrixSecondDeriv`,
  `Papers.arxiv_2406_00499.finiteFisherInfoMatrix`,
  `Papers.arxiv_2406_00499.finiteFisherInfoMatrixSecondDeriv`,
  `Papers.arxiv_2406_00499.IsStatisticalModelImmersion.posDef_finiteFisherInfoMatrix`,
  `Papers.arxiv_2406_00499.finiteFisherInfoMatrix_eq_finiteFisherInfoMatrixSecondDeriv`:
  log-likelihood and the first- and second-derivative formulations of the Fisher information
  matrix, together with symmetry, positive semidefiniteness, positive definiteness for statistical
  model immersions, and equivalence of the two formulations on open parameter domains over general
  measure spaces and finite sample spaces.
* `Papers.arxiv_2406_00499.multinomialPMF`,
  `Papers.arxiv_2406_00499.paperPrintedMultinomialExpr`,
  `Papers.arxiv_2406_00499.counterexample_paperPrintedMultinomialExpr`,
  `Papers.arxiv_2406_00499.posSphereRadiusTwo`:
  multinomial probabilities bridged to `TauCeti.Probability.multinomialMeasure`, counterexample to
  the literally printed sum-denominator formula, and the positive orthant $\mathbb{S}^n_{2,+}$ of
  the sphere of radius $2$ paired with `Convex.probSimplexInt (Fin d)`.
* `Papers.arxiv_2406_00499.vecSqrt`, `Papers.arxiv_2406_00499.sqrtInner`,
  `Papers.arxiv_2406_00499.simplexToSphereMap`, `Papers.arxiv_2406_00499.sphereToSimplexMap`,
  `Papers.arxiv_2406_00499.multinomialFisherMetric`,
  `Papers.arxiv_2406_00499.isStatisticalModelImmersion_categorical`,
  `Papers.arxiv_2406_00499.posDef_multinomialFisherMetric`,
  `Papers.arxiv_2406_00499.sphereGeodesicDist`: square-root feature map, Bhattacharyya inner
  product $\sum_i \sqrt{\theta_i \theta'_i}$, diffeomorphism $z_i = 2\sqrt{\theta_i}$ between
  `Convex.probSimplexInt (Fin d)` and $\mathbb{S}^{d-1}_{2,+}$, pullback isometry identity,
  statistical-model immersion and positive definiteness of the multinomial Fisher metric
  $g_{ij}(\theta) = \delta_{ij}/\theta_i$, and spherical geodesic distance
  $d(\theta, \theta') = 2 \arccos(\sum_i \sqrt{\theta_i \theta'_i})$.
* `Papers.arxiv_2406_00499.hellingerGeodesicDist`,
  `Papers.arxiv_2406_00499.hellingerSq_simplexDiscreteMeasure_eq_sq_hellingerGeodesicDist`:
  Hellinger distance $d_H(\theta, \theta') = 2 \sin(d(\theta, \theta') / 4)$, its identification
  with canonical `InformationTheory.hellingerSq`, its Euclidean square-root norm identity
  $d_H(\theta, \theta') = \|\sqrt{\theta} - \sqrt{\theta'}\|_2$, the upper bound
  $d_H(\theta, \theta') \le \frac{1}{2} d(\theta, \theta')$, and the small-distance asymptotic
  limit $\lim_{d \to 0} \frac{2 \sin(d/4)}{d/2} = 1$.
* `Papers.arxiv_2406_00499.smoothedIdf`, `Papers.arxiv_2406_00499.tfidfWeight`,
  `Papers.arxiv_2406_00499.tfidfVec`, `Papers.arxiv_2406_00499.tfSimplexEmbedding`,
  `Papers.arxiv_2406_00499.tfidfSimplexEmbedding`, `Papers.arxiv_2406_00499.tfL2Embedding`,
  `Papers.arxiv_2406_00499.tfidfL2Embedding`: smoothed inverse document frequency, TF-IDF
  weights, $L^1$ probability-simplex embeddings into `Convex.probSimplexInt (Fin d)`, and
  $L^2$-normalized embeddings.
* `Papers.arxiv_2406_00499.errorDecreasePercent`, `Papers.arxiv_2406_00499.precisionScore`,
  `Papers.arxiv_2406_00499.recallScore`, `Papers.arxiv_2406_00499.f1Score`,
  `Papers.arxiv_2406_00499.IsStatisticallySignificant`,
  `Papers.arxiv_2406_00499.IsAccuracyImprovement`,
  `Papers.arxiv_2406_00499.IsEfficiencyImprovement`: experimental evaluation criteria.

## Source correspondence

* Section 2.3 (Eqs. (15)–(23), `main.tex`, lines 216–269): statistical
  models, log-likelihood, Fisher information matrix, multinomial simplex
  `Convex.probSimplexInt (Fin d)`, positive sphere $\mathbb{S}^n_{2,+}$, and geodesic distance.
* Section 3.2 (Eq. (31), `main.tex`, lines 357–359 and 415–419): percentage test-error
  decrease $E_d$ and notations $\sqrt{\bm{x}}$ and $\langle \sqrt{\bm{x}}, \sqrt{\bm{y}} \rangle$.
* Section 4.1 (Eqs. (43)–(46), `main.tex`, lines 536–565): smoothed IDF, TF-IDF,
  and $L^1$/$L^2$ document embeddings.
* Section 4.4 (Eqs. (47)–(48), `main.tex`, lines 598–610) and Section 5
  (`main.tex`, lines 613–617): precision, recall, $F_1$ score, statistical significance
  at $p < 0.05$, and accuracy/efficiency improvement predicates.
* Section 6 (Eq. (49), `main.tex`, lines 830–835): Hellinger distance
  $d_H(\theta, \theta') = 2\sin(d(\theta,\theta')/4)$ and its small-distance relation
  $d_H(\theta, \theta') \approx \frac{1}{2} d(\theta, \theta')$.

## Formalization Notes

* In Section 2.3, Eq. (19) (`main.tex`, lines 248–250), the displayed multinomial formula is
  printed with a sum in the denominator,
  $p(x;\theta) = \frac{m!}{x_1 + x_2 + \cdots + x_{n+1}} \prod_{i=1}^{n+1} \theta_i^{x_i}$,
  instead of the product of factorials $\prod_{i=1}^{n+1} x_i!$, and line 251 writes
  $i = \{1,\dots,n\}$ where the formula indexes $i \in \{1,\dots,n+1\}$. Both the mathematical
  multinomial probability mass function (`multinomialPMF`) and the literally printed expression
  (`paperPrintedMultinomialExpr`) are formalized below, together with a concrete counterexample
  (`counterexample_paperPrintedMultinomialExpr`) showing that `paperPrintedMultinomialExpr` fails
  to sum to $1$.
* Note on Eq. (21) (`main.tex`, lines 256–259): the prose defines $\mathbb{S}^n_{2,+}$ as the
  positive portion of the $n$-dimensional sphere of radius $2$ obtained from
  $z_i = 2\sqrt{\theta_i}$ ($\theta_i > 0$), while the set-builder display writes only
  $\sum_{i=1}^{n+1} z_i^2 = 4$; `posSphereRadiusTwo` includes the explicit positivity condition
  $\forall i, 0 < z_i$ from the surrounding prose so that `simplexToSphereMap` and
  `sphereToSimplexMap` form a genuine bijection between `Convex.probSimplexInt (Fin d)` and
  `posSphereRadiusTwo d`.
-/

public section

namespace Papers.arxiv_2406_00499

open MeasureTheory
open scoped BigOperators Matrix RealInnerProductSpace

/-! ### Coordinate partial derivatives on Euclidean space -/

/-- Coordinate partial derivative of a scalar function on `EuclideanSpace ℝ (Fin d)` along the
$i$-th standard basis direction. -/
@[expose] noncomputable def coordPartial {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) 0
theorem coordPartial_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial f i x = deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) 0 := rfl

/-- Evaluation of `coordPartial` from a `HasDerivAt` certificate along the $i$-th coordinate line
at $t = 0$. -/
theorem HasDerivAt.coordPartial_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin d}
    {x : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (h : HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) c 0) :
    coordPartial f i x = c := h.deriv

private theorem coord_line_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ) = x := by simp

/-- Derivative of the $j$-th coordinate along the $i$-th coordinate line in
`EuclideanSpace ℝ (Fin d)`. -/
theorem hasDerivAt_coord_line {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (x + s • EuclideanSpace.single i (1 : ℝ)) j)
      (if j = i then 1 else 0) t := by
  have hfun : (fun s : ℝ ↦ (x + s • EuclideanSpace.single i (1 : ℝ)) j) =
      fun s : ℝ ↦ x j + s * (if j = i then 1 else 0) := by ext s; simp [EuclideanSpace.single]
  rw [hfun]
  simpa using ((hasDerivAt_id t).mul_const (if j = i then (1 : ℝ) else 0)).const_add (x j)

/-- The coordinate partial derivative of a constant function vanishes. -/
@[simp] theorem coordPartial_const {d : ℕ} (c : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun _ ↦ c) i x = 0 := by simp [coordPartial]

/-- The $i$-th coordinate partial derivative of the $j$-th projection is $\delta_{ji}$. -/
@[simp] theorem coordPartial_coord {d : ℕ} (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) i x = if j = i then 1 else 0 :=
  HasDerivAt.coordPartial_eq (hasDerivAt_coord_line x i j 0)

/-- The $i$-th coordinate partial derivative of the $i$-th coordinate projection is $1$. -/
theorem coordPartial_coord_self {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) i x = 1 := by simp [coordPartial_coord]

/-- Linearity of `coordPartial` under constant scalar multiplication. -/
theorem coordPartial_const_mul {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y ↦ c * f y) i x = c * coordPartial f i x := by
  simp [coordPartial, deriv_const_mul_field]

/-- Additivity of `coordPartial` when both summands are differentiable along the $i$-th coordinate
line at $0$. -/
theorem coordPartial_add {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin d}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) 0)
    (hg : DifferentiableAt ℝ (fun t : ℝ ↦ g (x + t • EuclideanSpace.single i 1)) 0) :
    coordPartial (fun y ↦ f y + g y) i x = coordPartial f i x + coordPartial g i x :=
  HasDerivAt.coordPartial_eq (hf.hasDerivAt.add hg.hasDerivAt)

/-- Product rule for `coordPartial` when both factors are differentiable along the $i$-th
coordinate line at $0$. -/
theorem coordPartial_mul {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ} {i : Fin d}
    {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) 0)
    (hg : DifferentiableAt ℝ (fun t : ℝ ↦ g (x + t • EuclideanSpace.single i 1)) 0) :
    coordPartial (fun y ↦ f y * g y) i x =
      coordPartial f i x * g x + f x * coordPartial g i x := by
  have hf' : HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1))
      (coordPartial f i x) 0 := hf.hasDerivAt
  have hg' : HasDerivAt (fun t : ℝ ↦ g (x + t • EuclideanSpace.single i 1))
      (coordPartial g i x) 0 := hg.hasDerivAt
  have hmul := hf'.mul hg'
  rw [coord_line_zero] at hmul
  exact HasDerivAt.coordPartial_eq (f := fun y ↦ f y * g y) hmul

/-! ### Statistical models, log-likelihood, and Fisher information matrix -/

/-- A function $f : \chi \to \mathbb{R}$ is a probability density with respect to a measure $\mu$
if it is pointwise nonnegative, $\mu$-integrable, and integrates to $1$. -/
@[expose] def IsProbabilityDensityOn {χ : Type*} [MeasurableSpace χ] (μ : Measure χ) (f : χ → ℝ)
    : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f μ ∧ ∫ x, f x ∂μ = 1
theorem isProbabilityDensityOn_iff {χ : Type*} [MeasurableSpace χ] (μ : Measure χ) (f : χ → ℝ) :
    IsProbabilityDensityOn μ f ↔ (∀ x, 0 ≤ f x) ∧ Integrable f μ ∧ ∫ x, f x ∂μ = 1 := Iff.rfl
theorem IsProbabilityDensityOn.nonneg {χ : Type*} [MeasurableSpace χ] {μ : Measure χ} {f : χ → ℝ}
    (hf : IsProbabilityDensityOn μ f) (x : χ) : 0 ≤ f x := hf.1 x
theorem IsProbabilityDensityOn.integrable {χ : Type*} [MeasurableSpace χ] {μ : Measure χ}
    {f : χ → ℝ} (hf : IsProbabilityDensityOn μ f) : Integrable f μ := hf.2.1
theorem IsProbabilityDensityOn.integral_eq_one {χ : Type*} [MeasurableSpace χ] {μ : Measure χ}
    {f : χ → ℝ} (hf : IsProbabilityDensityOn μ f) : ∫ x, f x ∂μ = 1 := hf.2.2

/-- A parameterized family $p : \mathbb{R}^d \to \chi \to \mathbb{R}$ over a parameter domain
$\Theta \subset \mathbb{R}^d$ is a statistical family with respect to $\mu$ if $p_\theta$ is a
probability density on $(\chi, \mu)$ for every $\theta \in \Theta$. -/
@[expose] def StatisticalFamily {d : ℕ} {χ : Type*} [MeasurableSpace χ] (μ : Measure χ)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) : Prop :=
  ∀ θ ∈ Θ, IsProbabilityDensityOn μ (p θ)
theorem statisticalFamily_iff {d : ℕ} {χ : Type*} [MeasurableSpace χ] (μ : Measure χ)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) :
    StatisticalFamily μ Θ p ↔ ∀ θ ∈ Θ, IsProbabilityDensityOn μ (p θ) := Iff.rfl

/-- A statistical family $p$ over $\Theta \subset \mathbb{R}^d$ satisfies the statistical-model
immersion condition if the coordinate partial derivatives $\{\partial_{\theta_i} p_\theta\}_{i=1}^d$
are linearly independent functions on $\chi$ at every $\theta \in \Theta$. -/
@[expose] def IsStatisticalModelImmersion {d : ℕ} {χ : Type*} [MeasurableSpace χ] (μ : Measure χ)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) : Prop :=
  StatisticalFamily μ Θ p ∧ ∀ θ ∈ Θ, ∀ v : EuclideanSpace ℝ (Fin d),
    (∀ x, (∑ i : Fin d, v i * coordPartial (fun θ' ↦ p θ' x) i θ) = 0) → v = 0
theorem isStatisticalModelImmersion_iff {d : ℕ} {χ : Type*} [MeasurableSpace χ] (μ : Measure χ)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) :
    IsStatisticalModelImmersion μ Θ p ↔ StatisticalFamily μ Θ p ∧
      ∀ θ ∈ Θ, ∀ v : EuclideanSpace ℝ (Fin d),
        (∀ x, (∑ i : Fin d, v i * coordPartial (fun θ' ↦ p θ' x) i θ) = 0) → v = 0 := Iff.rfl
theorem IsStatisticalModelImmersion.statisticalFamily {d : ℕ} {χ : Type*} [MeasurableSpace χ]
    {μ : Measure χ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → χ → ℝ} (h : IsStatisticalModelImmersion μ Θ p) :
    StatisticalFamily μ Θ p := h.1

/-- The log-likelihood function $\ell(\theta)(x) = \ln p_\theta(x)$ of a parameterized family. -/
@[expose] noncomputable def logLikelihood {Θ χ : Type*} (p : Θ → χ → ℝ) (θ : Θ) (x : χ) : ℝ :=
  Real.log (p θ x)
theorem logLikelihood_def {Θ χ : Type*} (p : Θ → χ → ℝ) (θ : Θ) (x : χ) :
    logLikelihood p θ x = Real.log (p θ x) := rfl

/-- Exponentiating the log-likelihood recovers $p_\theta(x)$ whenever $p_\theta(x) > 0$. -/
@[simp]
theorem exp_logLikelihood {Θ χ : Type*} (p : Θ → χ → ℝ) (θ : Θ) (x : χ) (hp : 0 < p θ x) :
    Real.exp (logLikelihood p θ x) = p θ x := Real.exp_log hp

/-- Derivative of the log-likelihood along the $i$-th coordinate line. -/
theorem hasDerivAt_logLikelihood_coord_line {d : ℕ} {χ : Type*}
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (x : χ)
    {c : ℝ} (hderiv : HasDerivAt (fun t : ℝ ↦ p (θ + t • EuclideanSpace.single i 1) x) c 0)
    (hne : p θ x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ logLikelihood p (θ + t • EuclideanSpace.single i 1) x)
      (c / p θ x) 0 := by
  have hne0 : p (θ + (0 : ℝ) • EuclideanSpace.single i 1) x ≠ 0 := by simpa using hne
  simpa [logLikelihood] using hderiv.log hne0

/-- Coordinate partial derivative of the log-likelihood:
$\partial_{\theta_i} \ln p_\theta(x) = (\partial_{\theta_i} p_\theta(x)) / p_\theta(x)$ whenever
$p_\theta(x) \ne 0$ and $\theta \mapsto p_\theta(x)$ is differentiable along the $i$-th coordinate
direction at $\theta$. -/
theorem coordPartial_logLikelihood {d : ℕ} {χ : Type*}
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) (x : χ)
    (hdiff : DifferentiableAt ℝ (fun t : ℝ ↦ p (θ + t • EuclideanSpace.single i 1) x) 0)
    (hne : p θ x ≠ 0) :
    coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ =
      coordPartial (fun θ' ↦ p θ' x) i θ / p θ x :=
  HasDerivAt.coordPartial_eq (hasDerivAt_logLikelihood_coord_line p θ i x hdiff.hasDerivAt hne)

/-- The Fisher information matrix
$g_{ij}(\theta) = \mathbf{E}_\theta[\partial_{\theta_i}\ell(\theta)\,
\partial_{\theta_j}\ell(\theta)]$ with respect to a base measure $\mu$ on $\chi$. -/
@[expose] noncomputable def fisherInfoMatrix {d : ℕ} {χ : Type*} [MeasurableSpace χ] (μ : Measure χ)
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ x, p θ x * (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
    coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ) ∂μ
theorem fisherInfoMatrix_def {d : ℕ} {χ : Type*} [MeasurableSpace χ] (μ : Measure χ)
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    fisherInfoMatrix μ p θ = Matrix.of fun i j ↦ ∫ x, p θ x *
      (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
        coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ) ∂μ := rfl
@[simp] theorem fisherInfoMatrix_apply {d : ℕ} {χ : Type*} [MeasurableSpace χ] (μ : Measure χ)
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    fisherInfoMatrix μ p θ i j = ∫ x, p θ x *
      (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
        coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ) ∂μ := rfl

/-- The Fisher information matrix is symmetric under positivity, coordinatewise differentiability,
and integrability. -/
theorem isSymm_fisherInfoMatrix {d : ℕ} {χ : Type*} [MeasurableSpace χ] (μ : Measure χ)
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (_hp : ∀ x : χ, 0 < p θ x)
    (_hdiff : ∀ i : Fin d, ∀ x : χ,
      DifferentiableAt ℝ (fun t : ℝ ↦ p (θ + t • EuclideanSpace.single i 1) x) 0)
    (_hint : ∀ i j : Fin d, Integrable (fun x ↦ p θ x *
      (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
        coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ)) μ) :
    (fisherInfoMatrix μ p θ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, fisherInfoMatrix_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Every diagonal entry of the Fisher information matrix is nonnegative when $p_\theta > 0$,
coordinatewise differentiable, and integrable. -/
theorem fisherInfoMatrix_diag_nonneg {d : ℕ} {χ : Type*} [MeasurableSpace χ] (μ : Measure χ)
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hp : ∀ x : χ, 0 < p θ x)
    (_hdiff : ∀ i : Fin d, ∀ x : χ,
      DifferentiableAt ℝ (fun t : ℝ ↦ p (θ + t • EuclideanSpace.single i 1) x) 0)
    (_hint : ∀ i : Fin d, Integrable (fun x ↦ p θ x *
      (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
        coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ)) μ)
    (i : Fin d) : 0 ≤ fisherInfoMatrix μ p θ i i :=
  integral_nonneg fun x ↦ mul_nonneg (hp x).le (mul_self_nonneg _)

/-- The second-derivative formulation of the Fisher information matrix,
$g_{ij}(\theta) = -\mathbf{E}_\theta[\partial_{\theta_i}\partial_{\theta_j}\ell(\theta)]$, with
respect to a base measure $\mu$. -/
@[expose] noncomputable def fisherInfoMatrixSecondDeriv {d : ℕ} {χ : Type*} [MeasurableSpace χ]
    (μ : Measure χ) (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    -∫ x, p θ x * coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ logLikelihood p θ'' x) j θ') i θ ∂μ
theorem fisherInfoMatrixSecondDeriv_def {d : ℕ} {χ : Type*} [MeasurableSpace χ] (μ : Measure χ)
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    fisherInfoMatrixSecondDeriv μ p θ = Matrix.of fun i j ↦ -∫ x, p θ x *
      coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ logLikelihood p θ'' x) j θ') i θ ∂μ := rfl
@[simp] theorem fisherInfoMatrixSecondDeriv_apply {d : ℕ} {χ : Type*} [MeasurableSpace χ]
    (μ : Measure χ) (p : EuclideanSpace ℝ (Fin d) → χ → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    fisherInfoMatrixSecondDeriv μ p θ i j = -∫ x, p θ x *
      coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ logLikelihood p θ'' x) j θ') i θ ∂μ := rfl

private theorem integrable_sum {ι χ : Type*} [MeasurableSpace χ] {μ : Measure χ}
    (s : Finset ι) {f : ι → χ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum {ι χ : Type*} [MeasurableSpace χ] {μ : Measure χ}
    (s : Finset ι) {f : ι → χ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem dotProduct_mulVec_fisherInfoMatrix {d : ℕ} {χ : Type*} [MeasurableSpace χ]
    (μ : Measure χ) (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (v : Fin d → ℝ)
    (hint : ∀ i j : Fin d, Integrable (fun x ↦ p θ x *
      (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
        coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ)) μ) :
    star v ⬝ᵥ (fisherInfoMatrix μ p θ *ᵥ v) = ∫ x, p θ x *
      (∑ i : Fin d, v i * coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ) ^ 2 ∂μ := by
  let s : Fin d → χ → ℝ := fun i x ↦ coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ
  have hint_ij : ∀ i j : Fin d,
      Integrable (fun x ↦ p θ x * ((v i * s i x) * (v j * s j x))) μ := fun i j ↦ by
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hint i j).const_mul (v i * v j)
  have hint_i : ∀ i : Fin d,
      Integrable (fun x ↦ ∑ j : Fin d, p θ x * ((v i * s i x) * (v j * s j x))) μ :=
    fun i ↦ integrable_sum Finset.univ fun j _ ↦ hint_ij i j
  simp only [dotProduct, Matrix.mulVec, fisherInfoMatrix_apply, Pi.star_apply, star_trivial]
  calc
    ∑ i : Fin d, v i * ∑ j : Fin d, (∫ x, p θ x * (s i x * s j x) ∂μ) * v j
      = ∑ i : Fin d, ∑ j : Fin d, ∫ x, p θ x * ((v i * s i x) * (v j * s j x)) ∂μ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show v i * ((∫ x, p θ x * (s i x * s j x) ∂μ) * v j) =
            (v i * v j) * ∫ x, p θ x * (s i x * s j x) ∂μ by ring, ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
    _ = ∑ i : Fin d, ∫ x, ∑ j : Fin d, p θ x * ((v i * s i x) * (v j * s j x)) ∂μ :=
        Finset.sum_congr rfl fun i _ ↦ (integral_sum Finset.univ fun j _ ↦ hint_ij i j).symm
    _ = ∫ x, ∑ i : Fin d, ∑ j : Fin d, p θ x * ((v i * s i x) * (v j * s j x)) ∂μ :=
        (integral_sum Finset.univ fun i _ ↦ hint_i i).symm
    _ = ∫ x, p θ x * (∑ i : Fin d, v i * s i x) ^ 2 ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The general measure-space Fisher information matrix is positive semidefinite whenever
$p_\theta(x) > 0$, $p$ is coordinatewise differentiable at $\theta$, and the score-product
entries are $\mu$-integrable. -/
theorem posSemidef_fisherInfoMatrix {d : ℕ} {χ : Type*} [MeasurableSpace χ] (μ : Measure χ)
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hp : ∀ x : χ, 0 < p θ x)
    (hdiff : ∀ i : Fin d, ∀ x : χ,
      DifferentiableAt ℝ (fun t : ℝ ↦ p (θ + t • EuclideanSpace.single i 1) x) 0)
    (hint : ∀ i j : Fin d, Integrable (fun x ↦ p θ x *
      (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
        coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ)) μ) :
    (fisherInfoMatrix μ p θ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_fisherInfoMatrix μ p θ hp hdiff hint),
    fun v ↦ ?_⟩
  rw [dotProduct_mulVec_fisherInfoMatrix μ p θ v hint]
  exact integral_nonneg fun x ↦ mul_nonneg (hp x).le (sq_nonneg _)

/-- General measure-space positive definiteness of the Fisher information matrix: whenever
$p_\theta(x) > 0$, $p$ is coordinatewise differentiable at $\theta$, the score products are
$\mu$-integrable, and the coordinate partials $\{\partial_{\theta_i} p_\theta\}_{i=1}^d$ are
$\mu$-a.e. linearly independent, `fisherInfoMatrix μ p θ` is positive definite. -/
theorem posDef_fisherInfoMatrix {d : ℕ} {χ : Type*} [MeasurableSpace χ] (μ : Measure χ)
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hp : ∀ x : χ, 0 < p θ x)
    (hdiff : ∀ i : Fin d, ∀ x : χ,
      DifferentiableAt ℝ (fun t : ℝ ↦ p (θ + t • EuclideanSpace.single i 1) x) 0)
    (hint : ∀ i j : Fin d, Integrable (fun x ↦ p θ x *
      (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
        coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ)) μ)
    (himm : ∀ w : EuclideanSpace ℝ (Fin d),
      (∀ᵐ x ∂μ, (∑ i : Fin d, w i * coordPartial (fun θ' ↦ p θ' x) i θ) = 0) → w = 0) :
    (fisherInfoMatrix μ p θ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_fisherInfoMatrix μ p θ hp hdiff hint)) fun v hv ↦ ?_
  rw [dotProduct_mulVec_fisherInfoMatrix μ p θ v hint]
  let g : χ → ℝ := fun x ↦ p θ x *
    (∑ i : Fin d, v i * coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ) ^ 2
  have hg_nonneg : 0 ≤ g := fun x ↦ mul_nonneg (hp x).le (sq_nonneg _)
  have hg_int : Integrable g μ := by
    have hfun : g = fun x ↦ ∑ i : Fin d, ∑ j : Fin d, p θ x *
        ((v i * coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ) *
          (v j * coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ)) := by
      ext x; simp only [g, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfun]
    refine integrable_sum Finset.univ fun i _ ↦ integrable_sum Finset.univ fun j _ ↦ ?_
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hint i j).const_mul (v i * v j)
  refine lt_of_le_of_ne (integral_nonneg hg_nonneg) (fun heq ↦ ?_)
  have hae : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp heq.symm
  let w : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm v
  have hw : w ≠ 0 := fun hw0 ↦ hv (congrArg (WithLp.equiv 2 (Fin d → ℝ)) hw0)
  refine hw (himm w (hae.mono fun x hx ↦ ?_))
  have hscore0 : (∑ i : Fin d, v i * coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ) = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hx).resolve_left (hp x).ne')
  have hsum_eq : (∑ i : Fin d, w i * coordPartial (fun θ' ↦ p θ' x) i θ) =
      p θ x * (∑ i : Fin d, v i * coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordPartial_logLikelihood p θ i x (hdiff i x) (hp x).ne']
    change v i * coordPartial (fun θ' ↦ p θ' x) i θ =
      p θ x * (v i * (coordPartial (fun θ' ↦ p θ' x) i θ / p θ x))
    field_simp [(hp x).ne']
  rw [hsum_eq, hscore0, mul_zero]

/-- For any statistical model immersion `IsStatisticalModelImmersion μ Θ p` on a topological
sample space with a full-support measure `μ.IsOpenPosMeasure`, continuous coordinate partial
derivatives $\partial_{\theta_i} p_\theta$, strictly positive densities $p_\theta(x) > 0$, and
$\mu$-integrable score products, the general measure-space Fisher information matrix
`fisherInfoMatrix μ p θ` is strictly positive definite. -/
theorem IsStatisticalModelImmersion.posDef_fisherInfoMatrix_of_continuous {d : ℕ} {χ : Type*}
    [MeasurableSpace χ] [TopologicalSpace χ] {μ : Measure χ} [μ.IsOpenPosMeasure]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {p : EuclideanSpace ℝ (Fin d) → χ → ℝ}
    (h : IsStatisticalModelImmersion μ Θ p) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    (hp : ∀ x : χ, 0 < p θ x)
    (hdiff : ∀ i : Fin d, ∀ x : χ,
      DifferentiableAt ℝ (fun t : ℝ ↦ p (θ + t • EuclideanSpace.single i 1) x) 0)
    (hcont : ∀ i : Fin d, Continuous (fun x : χ ↦ coordPartial (fun θ' ↦ p θ' x) i θ))
    (hint : ∀ i j : Fin d, Integrable (fun x ↦ p θ x *
      (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
        coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ)) μ) :
    (fisherInfoMatrix μ p θ).PosDef := by
  refine posDef_fisherInfoMatrix μ p θ hp hdiff hint fun w hw_ae ↦ h.2 θ hθ w fun x ↦ ?_
  have hcont_w : Continuous (fun x' : χ ↦
      ∑ i : Fin d, w i * coordPartial (fun θ' ↦ p θ' x') i θ) := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]; exact (continuous_const.mul (hcont a)).add ih
  by_contra hx0
  have hopen : IsOpen {x' : χ |
      (∑ i : Fin d, w i * coordPartial (fun θ' ↦ p θ' x') i θ) ≠ 0} :=
    isOpen_ne_fun hcont_w continuous_const
  exact (hopen.measure_pos μ ⟨x, hx0⟩).ne' (MeasureTheory.ae_iff.mp hw_ae)

/-- Finite-sample-space Fisher information matrix
$g_{ij}(\theta) = \sum_{x \in \chi} p_\theta(x)\,\partial_{\theta_i}\ell(\theta)(x)\,
\partial_{\theta_j}\ell(\theta)(x)$. -/
@[expose] noncomputable def finiteFisherInfoMatrix {d : ℕ} {χ : Type*} [Fintype χ]
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∑ x : χ, p θ x * (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
    coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ)
@[simp] theorem finiteFisherInfoMatrix_apply {d : ℕ} {χ : Type*} [Fintype χ]
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    finiteFisherInfoMatrix p θ i j = ∑ x : χ, p θ x *
      (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
        coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ) := rfl

/-- Finite-sample-space second-derivative Fisher information matrix
$g_{ij}(\theta) = -\sum_{x \in \chi} p_\theta(x)\,\partial_{\theta_i}\partial_{\theta_j}
\ell(\theta)(x)$. -/
@[expose] noncomputable def finiteFisherInfoMatrixSecondDeriv {d : ℕ} {χ : Type*} [Fintype χ]
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ -∑ x : χ, p θ x *
    coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ logLikelihood p θ'' x) j θ') i θ
@[simp] theorem finiteFisherInfoMatrixSecondDeriv_apply {d : ℕ} {χ : Type*} [Fintype χ]
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    finiteFisherInfoMatrixSecondDeriv p θ i j = -∑ x : χ, p θ x *
      coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ logLikelihood p θ'' x) j θ') i θ := rfl

/-- The finite-sample-space Fisher information matrix is symmetric. -/
theorem isSymm_finiteFisherInfoMatrix {d : ℕ} {χ : Type*} [Fintype χ]
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (_hp : ∀ x : χ, 0 < p θ x)
    (_hdiff : ∀ i : Fin d, ∀ x : χ,
      DifferentiableAt ℝ (fun t : ℝ ↦ p (θ + t • EuclideanSpace.single i 1) x) 0) :
    (finiteFisherInfoMatrix p θ).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, finiteFisherInfoMatrix_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem dotProduct_mulVec_finiteFisherInfoMatrix {d : ℕ} {χ : Type*} [Fintype χ]
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (v : Fin d → ℝ) :
    star v ⬝ᵥ (finiteFisherInfoMatrix p θ *ᵥ v) = ∑ x : χ, p θ x *
      (∑ i : Fin d, v i * coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ) ^ 2 := by
  let s : Fin d → χ → ℝ := fun i x ↦ coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ
  simp only [dotProduct, Matrix.mulVec, finiteFisherInfoMatrix_apply, Pi.star_apply, star_trivial]
  calc
    ∑ i : Fin d, v i * ∑ j : Fin d, (∑ x : χ, p θ x * (s i x * s j x)) * v j
      = ∑ i : Fin d, ∑ j : Fin d, ∑ x : χ, p θ x * ((v i * s i x) * (v j * s j x)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : Fin d, ∑ x : χ, ∑ j : Fin d, p θ x * ((v i * s i x) * (v j * s j x)) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x : χ, ∑ i : Fin d, ∑ j : Fin d, p θ x * ((v i * s i x) * (v j * s j x)) :=
        Finset.sum_comm
    _ = ∑ x : χ, p θ x * (∑ i : Fin d, v i * s i x) ^ 2 := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]

/-- The finite-sample-space Fisher information matrix is positive semidefinite whenever
$p_\theta(x) > 0$ for all $x \in \chi$ and $p$ is coordinatewise differentiable at $\theta$. -/
theorem posSemidef_finiteFisherInfoMatrix {d : ℕ} {χ : Type*} [Fintype χ]
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hp : ∀ x : χ, 0 < p θ x)
    (hdiff : ∀ i : Fin d, ∀ x : χ,
      DifferentiableAt ℝ (fun t : ℝ ↦ p (θ + t • EuclideanSpace.single i 1) x) 0) :
    (finiteFisherInfoMatrix p θ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_finiteFisherInfoMatrix p θ hp hdiff, fun v ↦ ?_⟩
  rw [dotProduct_mulVec_finiteFisherInfoMatrix]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x).le (sq_nonneg _)

/-- For any finite-sample-space statistical model satisfying the immersion condition
`IsStatisticalModelImmersion` with strictly positive probabilities $p_\theta(x) > 0$ and
coordinate-wise differentiability at $\theta \in \Theta$, the Fisher information matrix
`finiteFisherInfoMatrix p θ` is strictly positive definite (a Riemannian metric). -/
theorem IsStatisticalModelImmersion.posDef_finiteFisherInfoMatrix {d : ℕ} {χ : Type*}
    [MeasurableSpace χ] [Fintype χ] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d) → χ → ℝ}
    (h : IsStatisticalModelImmersion (Measure.count : Measure χ) Θ p)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ) (hp : ∀ x : χ, 0 < p θ x)
    (hdiff : ∀ i : Fin d, ∀ x : χ,
      DifferentiableAt ℝ (fun t : ℝ ↦ p (θ + t • EuclideanSpace.single i 1) x) 0) :
    (finiteFisherInfoMatrix p θ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_finiteFisherInfoMatrix p θ hp hdiff)) fun v hv ↦ ?_
  rw [dotProduct_mulVec_finiteFisherInfoMatrix]
  let w : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm v
  have hw : w ≠ 0 := fun hw0 ↦ hv (congrArg (WithLp.equiv 2 (Fin d → ℝ)) hw0)
  have hnotall : ¬ ∀ x : χ, (∑ i : Fin d, w i * coordPartial (fun θ' ↦ p θ' x) i θ) = 0 :=
    fun hall ↦ hw (h.2 θ hθ w hall)
  push Not at hnotall; rcases hnotall with ⟨x₀, hx₀⟩
  refine Finset.sum_pos' (fun x _ ↦ mul_nonneg (hp x).le (sq_nonneg _))
    ⟨x₀, Finset.mem_univ x₀, mul_pos (hp x₀) (sq_pos_of_ne_zero ?_)⟩
  have hscore : (∑ i : Fin d, v i * coordPartial (fun θ' ↦ logLikelihood p θ' x₀) i θ) =
      (∑ i : Fin d, w i * coordPartial (fun θ' ↦ p θ' x₀) i θ) / p θ x₀ := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coordPartial_logLikelihood p θ i x₀ (hdiff i x₀) (hp x₀).ne']
    change v i * (_ / p θ x₀) = v i * _ / p θ x₀; ring
  rw [hscore]; exact div_ne_zero hx₀ (hp x₀).ne'

/-- Pointwise identity relating the product of first log-likelihood derivatives and the second
derivative of the log-likelihood:
$p_\theta(x)\,\partial_{\theta_i}\partial_{\theta_j}\ln p_\theta(x) =
\partial_{\theta_i}\partial_{\theta_j} p_\theta(x) -
p_\theta(x)\,\partial_{\theta_i}\ln p_\theta(x)\,\partial_{\theta_j}\ln p_\theta(x)$. -/
theorem mul_coordPartial_coordPartial_logLikelihood {d : ℕ} {χ : Type*}
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) (x : χ)
    (hp_ne : ∀ᶠ t : ℝ in nhds 0, p (θ + t • EuclideanSpace.single i 1) x ≠ 0)
    (hdiff_j : ∀ᶠ t : ℝ in nhds 0, DifferentiableAt ℝ
      (fun s : ℝ ↦ p (θ + t • EuclideanSpace.single i 1 + s • EuclideanSpace.single j 1) x) 0)
    (hdiff_i : DifferentiableAt ℝ (fun t : ℝ ↦ p (θ + t • EuclideanSpace.single i 1) x) 0)
    (hdiff_ij : DifferentiableAt ℝ
      (fun t : ℝ ↦ coordPartial (fun θ'' ↦ p θ'' x) j (θ + t • EuclideanSpace.single i 1)) 0) :
    p θ x * coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ logLikelihood p θ'' x) j θ') i θ =
      coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ p θ'' x) j θ') i θ - p θ x *
        (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
          coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ) := by
  have hfun : (fun t : ℝ ↦
      coordPartial (fun θ'' ↦ logLikelihood p θ'' x) j (θ + t • EuclideanSpace.single i 1)) =ᶠ[
        nhds 0]
      ((fun t : ℝ ↦ coordPartial (fun θ'' ↦ p θ'' x) j (θ + t • EuclideanSpace.single i 1)) /
        fun t : ℝ ↦ p (θ + t • EuclideanSpace.single i 1) x) :=
    (hp_ne.and hdiff_j).mono fun t ⟨hne_t, hdj_t⟩ ↦
      coordPartial_logLikelihood p (θ + t • EuclideanSpace.single i 1) j x hdj_t hne_t
  have hne0_ev : p (θ + (0 : ℝ) • EuclideanSpace.single i 1) x ≠ 0 := hp_ne.self_of_nhds
  have hne0 : p θ x ≠ 0 := by simpa using hne0_ev
  have hdj0 : DifferentiableAt ℝ (fun s : ℝ ↦ p (θ + s • EuclideanSpace.single j 1) x) 0 := by
    simpa using hdiff_j.self_of_nhds
  have hdiff_i' : HasDerivAt (fun t : ℝ ↦ p (θ + t • EuclideanSpace.single i 1) x)
      (coordPartial (fun θ' ↦ p θ' x) i θ) 0 := hdiff_i.hasDerivAt
  have hdiff_ij' : HasDerivAt
      (fun t : ℝ ↦ coordPartial (fun θ'' ↦ p θ'' x) j (θ + t • EuclideanSpace.single i 1))
      (coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ p θ'' x) j θ') i θ) 0 := hdiff_ij.hasDerivAt
  have hquot := (hdiff_ij'.div hdiff_i' hne0_ev).congr_of_eventuallyEq hfun
  rw [coord_line_zero] at hquot
  have h2 := HasDerivAt.coordPartial_eq
    (f := fun θ' ↦ coordPartial (fun θ'' ↦ logLikelihood p θ'' x) j θ') hquot
  have hlog_i := coordPartial_logLikelihood p θ i x hdiff_i hne0
  have hlog_j := coordPartial_logLikelihood p θ j x hdj0 hne0
  rw [h2, hlog_i, hlog_j]; field_simp [hne0]

private theorem eventually_coord_line_mem_of_isOpen {d : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : IsOpen Θ)
    {θ' : EuclideanSpace ℝ (Fin d)} (hθ' : θ' ∈ Θ) (k : Fin d) :
    ∀ᶠ t : ℝ in nhds 0, θ' + t • EuclideanSpace.single k 1 ∈ Θ := by
  have hcont : Continuous (fun t : ℝ ↦ θ' + t • EuclideanSpace.single k (1 : ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  exact hcont.continuousAt.preimage_mem_nhds (by simpa using hΘ.mem_nhds hθ')

/-- Equivalence of the first-derivative and second-derivative Fisher information matrix formulas
on an open parameter set $\Theta \subseteq \mathbb{R}^d$ over a general measure space $(\chi, \mu)$:
whenever $\theta \in \Theta$, $p_{\theta'}(x) \ne 0$, $\int_\chi p_{\theta'}(x)\,d\mu = 1$, $p$ is
coordinatewise twice differentiable, the score-product and second-derivative terms are
$\mu$-integrable, and differentiation commutes with the $\mu$-integral on first and second
coordinate partials, we have
$\mathbf{E}_\theta[\partial_{\theta_i}\ell(\theta)\,\partial_{\theta_j}\ell(\theta)] =
-\mathbf{E}_\theta[\partial_{\theta_i}\partial_{\theta_j}\ell(\theta)]$. -/
theorem fisherInfoMatrix_eq_fisherInfoMatrixSecondDeriv {d : ℕ} {χ : Type*} [MeasurableSpace χ]
    (μ : Measure χ) {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : IsOpen Θ)
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    (hp_ne : ∀ θ' ∈ Θ, ∀ x : χ, p θ' x ≠ 0)
    (hsum : ∀ θ' ∈ Θ, ∫ x, p θ' x ∂μ = 1)
    (hdiff1 : ∀ θ' ∈ Θ, ∀ k : Fin d, ∀ x : χ,
      DifferentiableAt ℝ (fun t : ℝ ↦ p (θ' + t • EuclideanSpace.single k 1) x) 0)
    (hdiff2 : ∀ i j : Fin d, ∀ x : χ, DifferentiableAt ℝ
      (fun t : ℝ ↦ coordPartial (fun θ'' ↦ p θ'' x) j (θ + t • EuclideanSpace.single i 1)) 0)
    (hint_score : ∀ i j : Fin d, Integrable (fun x ↦ p θ x *
      (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
        coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ)) μ)
    (hint_d2 : ∀ i j : Fin d, Integrable (fun x ↦
      coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ p θ'' x) j θ') i θ) μ)
    (hderiv_int1 : ∀ θ' ∈ Θ, ∀ k : Fin d, HasDerivAt
      (fun t : ℝ ↦ ∫ x, p (θ' + t • EuclideanSpace.single k 1) x ∂μ)
      (∫ x, coordPartial (fun θ'' ↦ p θ'' x) k θ' ∂μ) 0)
    (hderiv_int2 : ∀ i j : Fin d, HasDerivAt
      (fun t : ℝ ↦ ∫ x, coordPartial (fun θ'' ↦ p θ'' x) j
        (θ + t • EuclideanSpace.single i 1) ∂μ)
      (∫ x, coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ p θ'' x) j θ') i θ ∂μ) 0) :
    fisherInfoMatrix μ p θ = fisherInfoMatrixSecondDeriv μ p θ := by
  have hint_d1 : ∀ θ' ∈ Θ, ∀ k : Fin d,
      ∫ x, coordPartial (fun θ'' ↦ p θ'' x) k θ' ∂μ = 0 := fun θ' hθ' k ↦ by
    have hev : (fun t : ℝ ↦ ∫ x, p (θ' + t • EuclideanSpace.single k 1) x ∂μ) =ᶠ[nhds 0]
        fun _ : ℝ ↦ (1 : ℝ) :=
      (eventually_coord_line_mem_of_isOpen hΘ hθ' k).mono fun t ht ↦ hsum _ ht
    exact (hderiv_int1 θ' hθ' k).unique
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev)
  have hint_d2_zero : ∀ i j : Fin d,
      ∫ x, coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ p θ'' x) j θ') i θ ∂μ = 0 :=
    fun i j ↦ by
      have hev : (fun t : ℝ ↦ ∫ x, coordPartial (fun θ'' ↦ p θ'' x) j
            (θ + t • EuclideanSpace.single i 1) ∂μ) =ᶠ[nhds 0] fun _ : ℝ ↦ (0 : ℝ) :=
        (eventually_coord_line_mem_of_isOpen hΘ hθ i).mono fun t ht ↦ hint_d1 _ ht j
      exact (hderiv_int2 i j).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  ext i j; rw [fisherInfoMatrix_apply, fisherInfoMatrixSecondDeriv_apply]
  have hmem_i := eventually_coord_line_mem_of_isOpen hΘ hθ i
  have hpt : ∀ x : χ,
      p θ x * coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ logLikelihood p θ'' x) j θ') i θ =
        coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ p θ'' x) j θ') i θ - p θ x *
          (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
            coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ) := fun x ↦
    mul_coordPartial_coordPartial_logLikelihood p θ i j x
      (hmem_i.mono fun t ht ↦ hp_ne _ ht x) (hmem_i.mono fun t ht ↦ hdiff1 _ ht j x)
      (hdiff1 θ hθ i x) (hdiff2 i j x)
  simp_rw [hpt]
  rw [integral_sub (hint_d2 i j) (hint_score i j), hint_d2_zero i j, zero_sub, neg_neg]

/-- Equivalence of the first-derivative and second-derivative Fisher information matrix formulas
on an open parameter set $\Theta \subseteq \mathbb{R}^d$ over a finite sample space $\chi$:
whenever $\theta \in \Theta$ and for all $\theta' \in \Theta$, $p_{\theta'}(x) \ne 0$,
$\sum_{x \in \chi} p_{\theta'}(x) = 1$, and $p$ is coordinate-wise twice differentiable,
$\sum_x p_\theta(x)\,\partial_{\theta_i}\ell(\theta)(x)\,\partial_{\theta_j}\ell(\theta)(x) =
-\sum_x p_\theta(x)\,\partial_{\theta_i}\partial_{\theta_j}\ell(\theta)(x)$. -/
theorem finiteFisherInfoMatrix_eq_finiteFisherInfoMatrixSecondDeriv {d : ℕ} {χ : Type*} [Fintype χ]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : IsOpen Θ)
    (p : EuclideanSpace ℝ (Fin d) → χ → ℝ) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Θ)
    (hp_ne : ∀ θ' ∈ Θ, ∀ x : χ, p θ' x ≠ 0)
    (hsum : ∀ θ' ∈ Θ, ∑ x : χ, p θ' x = 1)
    (hdiff1 : ∀ θ' ∈ Θ, ∀ k : Fin d, ∀ x : χ,
      DifferentiableAt ℝ (fun t : ℝ ↦ p (θ' + t • EuclideanSpace.single k 1) x) 0)
    (hdiff2 : ∀ i j : Fin d, ∀ x : χ, DifferentiableAt ℝ
      (fun t : ℝ ↦ coordPartial (fun θ'' ↦ p θ'' x) j (θ + t • EuclideanSpace.single i 1)) 0) :
    finiteFisherInfoMatrix p θ = finiteFisherInfoMatrixSecondDeriv p θ := by
  have hsum_d1 : ∀ θ' ∈ Θ, ∀ k : Fin d,
      ∑ x : χ, coordPartial (fun θ'' ↦ p θ'' x) k θ' = 0 := fun θ' hθ' k ↦ by
    have hsum_deriv : HasDerivAt (fun t : ℝ ↦ ∑ x : χ, p (θ' + t • EuclideanSpace.single k 1) x)
        (∑ x : χ, coordPartial (fun θ'' ↦ p θ'' x) k θ') 0 :=
      HasDerivAt.fun_sum fun x _ ↦ (hdiff1 θ' hθ' k x).hasDerivAt
    have hev : (fun t : ℝ ↦ ∑ x : χ, p (θ' + t • EuclideanSpace.single k 1) x) =ᶠ[nhds 0]
        fun _ : ℝ ↦ (1 : ℝ) :=
      (eventually_coord_line_mem_of_isOpen hΘ hθ' k).mono fun t ht ↦ hsum _ ht
    exact hsum_deriv.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev)
  have hsum_d2 : ∀ i j : Fin d,
      ∑ x : χ, coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ p θ'' x) j θ') i θ = 0 := fun i j ↦ by
    have hsum_deriv : HasDerivAt (fun t : ℝ ↦
        ∑ x : χ, coordPartial (fun θ'' ↦ p θ'' x) j (θ + t • EuclideanSpace.single i 1))
        (∑ x : χ, coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ p θ'' x) j θ') i θ) 0 :=
      HasDerivAt.fun_sum fun x _ ↦ (hdiff2 i j x).hasDerivAt
    have hev : (fun t : ℝ ↦
        ∑ x : χ, coordPartial (fun θ'' ↦ p θ'' x) j (θ + t • EuclideanSpace.single i 1)) =ᶠ[
          nhds 0] fun _ : ℝ ↦ (0 : ℝ) :=
      (eventually_coord_line_mem_of_isOpen hΘ hθ i).mono fun t ht ↦ hsum_d1 _ ht j
    exact hsum_deriv.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  ext i j; rw [finiteFisherInfoMatrix_apply, finiteFisherInfoMatrixSecondDeriv_apply]
  have hmem_i := eventually_coord_line_mem_of_isOpen hΘ hθ i
  have hpt : ∀ x : χ,
      p θ x * coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ logLikelihood p θ'' x) j θ') i θ =
        coordPartial (fun θ' ↦ coordPartial (fun θ'' ↦ p θ'' x) j θ') i θ - p θ x *
          (coordPartial (fun θ' ↦ logLikelihood p θ' x) i θ *
            coordPartial (fun θ' ↦ logLikelihood p θ' x) j θ) := fun x ↦
    mul_coordPartial_coordPartial_logLikelihood p θ i j x
      (hmem_i.mono fun t ht ↦ hp_ne _ ht x) (hmem_i.mono fun t ht ↦ hdiff1 _ ht j x)
      (hdiff1 θ hθ i x) (hdiff2 i j x)
  simp_rw [hpt, Finset.sum_sub_distrib, hsum_d2 i j, zero_sub, neg_neg]

/-! ### Multinomial distribution, probability simplex, and positive sphere of radius 2 -/

/-- The multinomial probability mass function
$p(x;\theta) = \frac{m!}{\prod_{i=1}^d x_i!} \prod_{i=1}^d \theta_i^{x_i}$. -/
@[expose] noncomputable def multinomialPMF {d : ℕ} (m : ℕ) (x : Fin d → ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((Nat.factorial m : ℝ) / (∏ i : Fin d, (Nat.factorial (x i) : ℝ))) * ∏ i : Fin d, (θ i) ^ (x i)
theorem multinomialPMF_def {d : ℕ} (m : ℕ) (x : Fin d → ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
    multinomialPMF m x θ = ((Nat.factorial m : ℝ) / (∏ i : Fin d, (Nat.factorial (x i) : ℝ))) *
      ∏ i : Fin d, (θ i) ^ (x i) := rfl

/-- The literal expression $\frac{m!}{\sum_{i=1}^d x_i} \prod_{i=1}^d \theta_i^{x_i}$ as printed
in the source paper's display equation for the multinomial distribution. -/
@[expose] noncomputable def paperPrintedMultinomialExpr {d : ℕ} (m : ℕ) (x : Fin d → ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((Nat.factorial m : ℝ) / (∑ i : Fin d, (x i : ℝ))) * ∏ i : Fin d, (θ i) ^ (x i)
theorem paperPrintedMultinomialExpr_def {d : ℕ} (m : ℕ) (x : Fin d → ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    paperPrintedMultinomialExpr m x θ =
      ((Nat.factorial m : ℝ) / (∑ i : Fin d, (x i : ℝ))) * ∏ i : Fin d, (θ i) ^ (x i) := rfl
theorem multinomialPMF_nonneg {d : ℕ} (m : ℕ) (x : Fin d → ℕ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ∀ i : Fin d, 0 ≤ θ i) : 0 ≤ multinomialPMF m x θ :=
  mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hθ i) _)
theorem multinomialPMF_pos {d : ℕ} (m : ℕ) (x : Fin d → ℕ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ∀ i : Fin d, 0 < θ i) : 0 < multinomialPMF m x θ :=
  mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))
      (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (x i))))
    (Finset.prod_pos fun i _ ↦ pow_pos (hθ i) _)

/-- Characterization of the canonical open probability simplex `Convex.probSimplexInt (Fin d)`:
$\mathcal{P}_{d-1} = \{\theta \in \mathbb{R}^d : \sum_{i=1}^d \theta_i = 1,\ \theta_i > 0\}$. -/
theorem mem_probSimplexInt_fin_iff {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    θ ∈ Convex.probSimplexInt (Fin d) ↔ (∑ i : Fin d, θ i = 1) ∧ ∀ i : Fin d, 0 < θ i := by
  rw [Convex.mem_probSimplexInt_iff, Convex.mem_probSimplex_iff]
  exact ⟨fun ⟨⟨_, hsum⟩, hpos⟩ ↦ ⟨hsum, hpos⟩,
    fun ⟨hsum, hpos⟩ ↦ ⟨⟨fun i ↦ (hpos i).le, hsum⟩, hpos⟩⟩

theorem probSimplexInt_sum_eq_one {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) : ∑ i : Fin d, θ i = 1 :=
  (mem_probSimplexInt_fin_iff θ).mp hθ |>.1
theorem probSimplexInt_coord_pos {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) (i : Fin d) : 0 < θ i :=
  (mem_probSimplexInt_fin_iff θ).mp hθ |>.2 i
theorem probSimplexInt_coord_nonneg {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) (i : Fin d) : 0 ≤ θ i :=
  le_of_lt (probSimplexInt_coord_pos hθ i)
theorem probSimplexInt_coord_ne_zero {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) (i : Fin d) : θ i ≠ 0 :=
  ne_of_gt (probSimplexInt_coord_pos hθ i)
theorem probSimplexInt_coord_le_one {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) (i : Fin d) : θ i ≤ 1 :=
  Convex.coord_le_one_of_mem_probSimplex (Convex.probSimplexInt_subset_probSimplex (Fin d) hθ) i
theorem probSimplexInt_coord_lt_one {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) {i j : Fin d} (hij : i ≠ j) : θ i < 1 := by
  rw [← probSimplexInt_sum_eq_one hθ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  linarith [lt_of_lt_of_le (probSimplexInt_coord_pos hθ j)
    (Finset.single_le_sum (fun k _ ↦ probSimplexInt_coord_nonneg hθ k) hj)]
theorem probSimplexInt_ne_zero {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) : θ ≠ 0 := by
  intro h0; have h1 : (∑ i : Fin d, θ i) = 0 := by simp [h0]
  linarith [probSimplexInt_sum_eq_one hθ]

/-- Coordinatewise `NNReal` probability weights associated with a point in
`Convex.probSimplexInt (Fin d)`. -/
@[expose] noncomputable def simplexNNRealFun {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) : Fin d → NNReal :=
  fun i ↦ ⟨θ i, probSimplexInt_coord_nonneg hθ i⟩

/-- Convert a point $\theta \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$ into an element
of Mathlib's `Convexity.StdSimplex NNReal (Fin d)`. -/
@[expose] noncomputable def simplexToStdSimplexNNReal {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) : Convexity.StdSimplex NNReal (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm (simplexNNRealFun hθ)
  nonneg _ := NNReal.coe_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    have hcoeff : ∀ i : Fin d,
        (Finsupp.equivFunOnFinite.symm (simplexNNRealFun hθ)) i = simplexNNRealFun hθ i := fun i ↦
      congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (simplexNNRealFun hθ)) i
    simp_rw [hcoeff]
    exact NNReal.eq (by rw [NNReal.coe_sum]; exact probSimplexInt_sum_eq_one hθ)

private theorem simplexToStdSimplexNNReal_weights_apply {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) (i : Fin d) :
    (simplexToStdSimplexNNReal hθ).weights i = ⟨θ i, probSimplexInt_coord_nonneg hθ i⟩ := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (simplexNNRealFun hθ)) i

/-- Bridge between `multinomialPMF` and `TauCeti.Probability.multinomialMeasure`: for
$\theta \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$ and any count vector $x$ with
$\sum_i x_i = m$, `multinomialPMF m x θ` equals the singleton measure
`(TauCeti.Probability.multinomialMeasure m (simplexToStdSimplexNNReal hθ)).real {x}`. -/
theorem multinomialPMF_eq_multinomialMeasure_real {d : ℕ} (m : ℕ) {x : Fin d → ℕ}
    (hx : ∑ i : Fin d, x i = m) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) :
    multinomialPMF m x θ =
      (TauCeti.Probability.multinomialMeasure m (simplexToStdSimplexNNReal hθ)).real {x} := by
  simp only [TauCeti.Probability.multinomialMeasure_real_singleton, hx, ↓reduceIte,
    multinomialPMF, simplexToStdSimplexNNReal_weights_apply]
  rfl

/-- Total probability mass of `multinomialPMF m` over `Finset.piAntidiag Finset.univ m` equals
$1$ for every $\theta \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$. -/
theorem sum_multinomialPMF_eq_one {d : ℕ} (m : ℕ) {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) :
    ∑ x ∈ Finset.piAntidiag Finset.univ m, multinomialPMF m x θ = 1 := by
  have hsum := TauCeti.Probability.sum_multinomialWeightReal_eq_one (ι := Fin d) m
    (simplexToStdSimplexNNReal hθ)
  rw [← hsum]
  refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun x hx ↦ ?_
  simp only [Finset.mem_piAntidiag] at hx
  obtain ⟨hxm, _⟩ := hx
  rw [multinomialPMF_eq_multinomialMeasure_real m hxm hθ,
    TauCeti.Probability.multinomialMeasure_real_singleton]
  simp only [hxm, ↓reduceIte, TauCeti.Probability.multinomialWeightReal_def]
  rw [← hxm, ← Nat.multinomial_spec, Nat.cast_mul, Nat.cast_prod]
  have hprod_ne : (∏ i : Fin d, ((x i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (x i))
  field_simp [hprod_ne]

/-- Concrete counterexample on `Convex.probSimplexInt (Fin 2)` showing that the literally printed
sum-denominator expression `paperPrintedMultinomialExpr` differs from `multinomialPMF` and fails to
sum to $1$ over `Finset.piAntidiag Finset.univ 2`: at $m = 2$ and $\theta = (1/2, 1/2)$,
`multinomialPMF 2 ![1, 1] θ = 1 / 2` whereas `paperPrintedMultinomialExpr 2 ![1, 1] θ = 1 / 4`,
and $\sum_{x \in \mathrm{piAntidiag}(\mathrm{univ}, 2)} \mathrm{paperPrintedMultinomialExpr}\ 2\ x\
\theta = 3 / 4 \ne 1$. -/
theorem counterexample_paperPrintedMultinomialExpr :
    let θ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1 / 2, 1 / 2]
    θ ∈ Convex.probSimplexInt (Fin 2) ∧
      multinomialPMF 2 ![1, 1] θ = 1 / 2 ∧
      paperPrintedMultinomialExpr 2 ![1, 1] θ = 1 / 4 ∧
      (∑ x ∈ Finset.piAntidiag Finset.univ 2, paperPrintedMultinomialExpr 2 x θ) = 3 / 4 := by
  intro θ
  have hθ : θ ∈ Convex.probSimplexInt (Fin 2) := by
    rw [mem_probSimplexInt_fin_iff]
    refine ⟨by simp [θ, Fin.sum_univ_two]; norm_num, fun i ↦ by fin_cases i <;> simp [θ]⟩
  have hpmf : multinomialPMF 2 ![1, 1] θ = 1 / 2 := by
    simp [multinomialPMF, θ, Fin.prod_univ_two, Nat.factorial]
  have hprinted : paperPrintedMultinomialExpr 2 ![1, 1] θ = 1 / 4 := by
    simp [paperPrintedMultinomialExpr, θ, Fin.sum_univ_two, Fin.prod_univ_two, Nat.factorial]
    norm_num
  have hsum :
      (∑ x ∈ Finset.piAntidiag Finset.univ 2, paperPrintedMultinomialExpr 2 x θ) = 3 / 4 := by
    have hanti : Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2 =
        {![2, 0], ![1, 1], ![0, 2]} := by
      ext f
      simp only [Finset.mem_piAntidiag, Finset.mem_univ, Fin.sum_univ_two,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hf; have hf0 : f 0 ≤ 2 := by omega
        interval_cases h0 : f 0
        · right; right; ext i; fin_cases i <;> simp [h0]; omega
        · right; left; ext i; fin_cases i <;> simp [h0]; omega
        · left; ext i; fin_cases i <;> simp [h0]; omega
      · rintro (rfl | rfl | rfl) <;> simp
    rw [hanti, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp [paperPrintedMultinomialExpr, θ, Fin.sum_univ_two, Fin.prod_univ_two, Nat.factorial]
      norm_num
    · intro h; simpa using congrFun (Finset.mem_singleton.mp h) 0
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ by simpa using congrFun h 0⟩
  exact ⟨hθ, hpmf, hprinted, hsum⟩

/-- The positive orthant of the sphere of radius $2$ in $\mathbb{R}^d$,
$\mathbb{S}^{d-1}_{2,+} = \{z \in \mathbb{R}^d : \sum_{i=1}^d z_i^2 = 4,\ z_i > 0\}$. -/
@[expose] def posSphereRadiusTwo (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {z | (∑ i : Fin d, (z i) ^ 2 = 4) ∧ ∀ i : Fin d, 0 < z i}
theorem mem_posSphereRadiusTwo_iff {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    z ∈ posSphereRadiusTwo d ↔ (∑ i : Fin d, (z i) ^ 2 = 4) ∧ ∀ i : Fin d, 0 < z i := Iff.rfl
theorem posSphereRadiusTwo.sum_sq_eq_four {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ posSphereRadiusTwo d) : ∑ i : Fin d, (z i) ^ 2 = 4 := hz.1
theorem posSphereRadiusTwo.coord_pos {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ posSphereRadiusTwo d) (i : Fin d) : 0 < z i := hz.2 i
theorem posSphereRadiusTwo.norm_eq_two {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ posSphereRadiusTwo d) : ‖z‖ = 2 := by
  have hsq : ‖z‖ ^ 2 = (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      posSphereRadiusTwo.sum_sq_eq_four hz
  exact (sq_eq_sq₀ (norm_nonneg z) (by positivity)).mp hsq

/-! ### Square-root vector map, Bhattacharyya inner product, and simplex–sphere isometry -/

/-- Coordinatewise square-root map $\sqrt{\bm{x}} = (\sqrt{x_1}, \dots, \sqrt{x_d})$ on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def vecSqrt {d : ℕ} (x : EuclideanSpace ℝ (Fin d))
    : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ Real.sqrt (x i)
@[simp] theorem vecSqrt_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vecSqrt x i = Real.sqrt (x i) := rfl
theorem vecSqrt_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    0 ≤ vecSqrt x i := Real.sqrt_nonneg (x i)

/-- The Bhattacharyya square-root inner product
$\langle \sqrt{\bm{x}}, \sqrt{\bm{y}} \rangle = \sum_{i=1}^d \sqrt{x_i y_i}$. -/
@[expose] noncomputable def sqrtInner {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, Real.sqrt (x i * y i)
theorem sqrtInner_def {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    sqrtInner x y = ∑ i : Fin d, Real.sqrt (x i * y i) := rfl
theorem sqrtInner_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    sqrtInner x y = sqrtInner y x := by simp only [sqrtInner, mul_comm]
theorem sqrtInner_nonneg {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sqrtInner x y := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
theorem inner_vecSqrt_eq_sqrtInner {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, 0 ≤ x i) : ⟪vecSqrt x, vecSqrt y⟫ = sqrtInner x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, sqrtInner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.star_apply, RCLike.star_def, conj_trivial, vecSqrt_apply]
  rw [mul_comm, ← Real.sqrt_mul (hx i)]
theorem norm_vecSqrt_sq_of_mem_probSimplex {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) : ‖vecSqrt θ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  have h : (∑ i : Fin d, ‖vecSqrt θ i‖ ^ 2) = ∑ i : Fin d, θ i :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp [vecSqrt_apply, Real.sq_sqrt (probSimplexInt_coord_nonneg hθ i)]
  rw [h, probSimplexInt_sum_eq_one hθ]
theorem norm_vecSqrt_of_mem_probSimplex {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) : ‖vecSqrt θ‖ = 1 := by
  have hsq : ‖vecSqrt θ‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using norm_vecSqrt_sq_of_mem_probSimplex hθ
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
@[simp] theorem sqrtInner_self_of_mem_probSimplex {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) : sqrtInner θ θ = 1 := by
  rw [← inner_vecSqrt_eq_sqrtInner (probSimplexInt_coord_nonneg hθ), real_inner_self_eq_norm_sq,
    norm_vecSqrt_sq_of_mem_probSimplex hθ]
theorem norm_vecSqrt_sub_sq_of_mem_probSimplex {d : ℕ}
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Convex.probSimplexInt (Fin d))
    (hθ' : θ' ∈ Convex.probSimplexInt (Fin d)) :
    ‖vecSqrt θ - vecSqrt θ'‖ ^ 2 = 2 * (1 - sqrtInner θ θ') := by
  rw [norm_sub_sq_real, norm_vecSqrt_sq_of_mem_probSimplex hθ,
    norm_vecSqrt_sq_of_mem_probSimplex hθ',
    inner_vecSqrt_eq_sqrtInner (probSimplexInt_coord_nonneg hθ)]; ring
theorem sqrtInner_le_one_of_mem_probSimplex {d : ℕ}
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Convex.probSimplexInt (Fin d))
    (hθ' : θ' ∈ Convex.probSimplexInt (Fin d)) :
    sqrtInner θ θ' ≤ 1 := by
  have hnonneg : 0 ≤ ‖vecSqrt θ - vecSqrt θ'‖ ^ 2 := sq_nonneg _
  rw [norm_vecSqrt_sub_sq_of_mem_probSimplex hθ hθ'] at hnonneg; linarith
theorem vecSqrt_injOn_probSimplex {d : ℕ} {θ θ' : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) (hθ' : θ' ∈ Convex.probSimplexInt (Fin d)) :
    vecSqrt θ = vecSqrt θ' ↔ θ = θ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩; ext i
  have hi : Real.sqrt (θ i) = Real.sqrt (θ' i) := by
    simpa [vecSqrt_apply] using congrFun (congrArg (WithLp.equiv 2 (Fin d → ℝ)) h) i
  rw [← Real.sq_sqrt (probSimplexInt_coord_nonneg hθ i),
    ← Real.sq_sqrt (probSimplexInt_coord_nonneg hθ' i), hi]
theorem sqrtInner_eq_one_iff_of_mem_probSimplex {d : ℕ}
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Convex.probSimplexInt (Fin d))
    (hθ' : θ' ∈ Convex.probSimplexInt (Fin d)) :
    sqrtInner θ θ' = 1 ↔ θ = θ' := by
  have h1 : θ = θ' ↔ ‖vecSqrt θ - vecSqrt θ'‖ ^ 2 = 0 := by
    rw [← vecSqrt_injOn_probSimplex hθ hθ', ← sub_eq_zero, ← norm_eq_zero, sq_eq_zero_iff]
  rw [h1, norm_vecSqrt_sub_sq_of_mem_probSimplex hθ hθ']; constructor <;> intro h <;> linarith

/-- The coordinate transformation $z_i = 2\sqrt{\theta_i}$ mapping the probability simplex
`Convex.probSimplexInt (Fin d)` to the positive portion $\mathbb{S}^{d-1}_{2,+}$ of the sphere
of radius $2$. -/
@[expose] noncomputable def simplexToSphereMap {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (2 : ℝ) • vecSqrt θ
@[simp] theorem simplexToSphereMap_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    simplexToSphereMap θ i = 2 * Real.sqrt (θ i) := rfl

/-- The inverse coordinate transformation $\theta_i = z_i^2 / 4$ mapping $\mathbb{S}^{d-1}_{2,+}$
back to `Convex.probSimplexInt (Fin d)`. -/
@[expose] noncomputable def sphereToSimplexMap {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (z i) ^ 2 / 4
@[simp] theorem sphereToSimplexMap_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    sphereToSimplexMap z i = (z i) ^ 2 / 4 := rfl
theorem simplexToSphereMap_mem_posSphereRadiusTwo {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) : simplexToSphereMap θ ∈ posSphereRadiusTwo d := by
  refine ⟨?_, fun i ↦ mul_pos zero_lt_two (Real.sqrt_pos.mpr (probSimplexInt_coord_pos hθ i))⟩
  have h : (∑ i : Fin d, (simplexToSphereMap θ i) ^ 2) = 4 * ∑ i : Fin d, θ i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [simplexToSphereMap_apply, mul_pow, Real.sq_sqrt (probSimplexInt_coord_nonneg hθ i)]; ring
  rw [h, probSimplexInt_sum_eq_one hθ, mul_one]
theorem norm_simplexToSphereMap_of_mem_probSimplex {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) : ‖simplexToSphereMap θ‖ = 2 :=
  posSphereRadiusTwo.norm_eq_two (simplexToSphereMap_mem_posSphereRadiusTwo hθ)
theorem sphereToSimplexMap_mem_probSimplex {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ posSphereRadiusTwo d) : sphereToSimplexMap z ∈ Convex.probSimplexInt (Fin d) := by
  rw [mem_probSimplexInt_fin_iff]
  refine ⟨?_, fun i ↦ div_pos (sq_pos_of_pos (posSphereRadiusTwo.coord_pos hz i)) (by norm_num)⟩
  simp only [sphereToSimplexMap_apply]
  rw [← Finset.sum_div, posSphereRadiusTwo.sum_sq_eq_four hz, div_self (by norm_num)]
@[simp] theorem sphereToSimplexMap_simplexToSphereMap {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : ∀ i : Fin d, 0 ≤ θ i) : sphereToSimplexMap (simplexToSphereMap θ) = θ := by
  ext i
  simp only [sphereToSimplexMap_apply, simplexToSphereMap_apply, mul_pow, Real.sq_sqrt (hθ i)]; ring
@[simp] theorem simplexToSphereMap_sphereToSimplexMap {d : ℕ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ i : Fin d, 0 ≤ z i) : simplexToSphereMap (sphereToSimplexMap z) = z := by
  ext i; simp only [simplexToSphereMap_apply, sphereToSimplexMap_apply]
  rw [Real.sqrt_div (sq_nonneg (z i)), Real.sqrt_sq (hz i),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]; ring
theorem inner_half_simplexToSphereMap {d : ℕ} {θ θ' : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) :
    ⟪(2⁻¹ : ℝ) • simplexToSphereMap θ, (2⁻¹ : ℝ) • simplexToSphereMap θ'⟫ = sqrtInner θ θ' := by
  simp only [simplexToSphereMap, smul_smul]; norm_num
  exact inner_vecSqrt_eq_sqrtInner (probSimplexInt_coord_nonneg hθ)

/-- The multinomial Fisher information metric $g_{ij}(\theta) = \delta_{ij} / \theta_i$ on the
probability simplex `Convex.probSimplexInt (Fin d)` (normalized to unit sample size). -/
@[expose] noncomputable def multinomialFisherMetric {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ if i = j then 1 / θ i else 0
@[simp] theorem multinomialFisherMetric_apply {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    multinomialFisherMetric θ i j = if i = j then 1 / θ i else 0 := rfl

private theorem integrable_count_fin {d : ℕ} (f : Fin d → ℝ) : Integrable f Measure.count :=
  ⟨(measurable_of_finite f).aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp⟩

/-- The categorical / single-trial multinomial family $p_\theta(k) = \theta_k$ on `Fin d` over
`Convex.probSimplexInt (Fin d)` is a statistical model immersion (`IsStatisticalModelImmersion`)
with respect to counting measure. -/
theorem isStatisticalModelImmersion_categorical (d : ℕ) :
    IsStatisticalModelImmersion (Measure.count : Measure (Fin d))
      (Convex.probSimplexInt (Fin d)) (fun θ (k : Fin d) ↦ θ k) := by
  refine ⟨fun θ hθ ↦ ⟨fun k ↦ probSimplexInt_coord_nonneg hθ k,
    integrable_count_fin _, ?_⟩, fun θ _ v hv ↦ ?_⟩
  · rw [integral_fintype]
    · simp [probSimplexInt_sum_eq_one hθ]
    · exact integrable_count_fin _
  · ext i
    have hvi := hv i
    simp only [coordPartial_coord, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at hvi
    exact hvi

/-- The finite-sample-space Fisher information matrix of the categorical / single-trial multinomial
model $p_\theta(k) = \theta_k$ coincides with `multinomialFisherMetric θ`
($g_{ij}(\theta) = \delta_{ij} / \theta_i$). -/
theorem finiteFisherInfoMatrix_categorical_eq_multinomialFisherMetric {d : ℕ}
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Convex.probSimplexInt (Fin d)) :
    finiteFisherInfoMatrix (fun θ' (k : Fin d) ↦ θ' k) θ = multinomialFisherMetric θ := by
  ext i j
  rw [finiteFisherInfoMatrix_apply, multinomialFisherMetric_apply]
  have hlog : ∀ (l : Fin d) (k : Fin d),
      coordPartial (fun θ' ↦ logLikelihood (fun θ'' (m : Fin d) ↦ θ'' m) θ' k) l θ =
        (if k = l then (1 : ℝ) else 0) / θ k := fun l k ↦ by
    rw [coordPartial_logLikelihood _ θ l k (hasDerivAt_coord_line θ l k 0).differentiableAt
      (probSimplexInt_coord_ne_zero hθ k), coordPartial_coord]
  simp_rw [hlog]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, div_mul_div_comm, one_mul]
      have hne : θ i ≠ 0 := probSimplexInt_coord_ne_zero hθ i
      field_simp [hne]
    · intro k _ hki; simp [hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hki]

/-- For every $\theta \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$, the multinomial Fisher
information matrix $g_{ij}(\theta) = \delta_{ij} / \theta_i$ is positive definite, making
`Convex.probSimplexInt (Fin d)` equipped with `multinomialFisherMetric` a Riemannian manifold. -/
theorem posDef_multinomialFisherMetric {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) :
    (multinomialFisherMetric θ).PosDef := by
  have hdiag : multinomialFisherMetric θ = Matrix.diagonal fun i : Fin d ↦ 1 / θ i := by
    ext i j; simp [multinomialFisherMetric_apply, Matrix.diagonal_apply]
  rw [hdiag]
  exact Matrix.PosDef.diagonal fun i ↦ one_div_pos.mpr (probSimplexInt_coord_pos hθ i)

theorem coordPartial_simplexToSphereMap {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) (i k : Fin d) :
    coordPartial (fun θ' ↦ simplexToSphereMap θ' k) i θ =
      if k = i then 1 / Real.sqrt (θ i) else 0 := by
  have hline := hasDerivAt_coord_line θ i k 0
  have hpos : (θ + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) k ≠ 0 := by
    simpa using probSimplexInt_coord_ne_zero hθ k
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt ((θ + t • EuclideanSpace.single i (1 : ℝ)) k))
      ((if k = i then 1 else 0) / (2 * Real.sqrt (θ k))) 0 := by
    simpa using HasDerivAt.sqrt hline hpos
  rw [HasDerivAt.coordPartial_eq (hsqrt.const_mul 2)]
  split_ifs with hki
  · subst hki
    have hsqrt_ne : Real.sqrt (θ k) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (probSimplexInt_coord_pos hθ k))
    field_simp [hsqrt_ne]
  · ring

/-- The pullback of the Euclidean metric on $\mathbb{R}^d$ under $z(\theta) = 2\sqrt{\theta}$ is
the multinomial Fisher metric $g_{ij}(\theta) = \delta_{ij}/\theta_i$, expressing that
$\theta \mapsto z_\theta$ is a Riemannian isometry onto $\mathbb{S}^{d-1}_{2,+}$. -/
theorem sum_coordPartial_simplexToSphereMap_mul {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) (i j : Fin d) :
    (∑ k : Fin d, coordPartial (fun θ' ↦ simplexToSphereMap θ' k) i θ *
      coordPartial (fun θ' ↦ simplexToSphereMap θ' k) j θ) =
      multinomialFisherMetric θ i j := by
  simp_rw [coordPartial_simplexToSphereMap hθ, multinomialFisherMetric_apply]
  by_cases hij : i = j
  · subst hij; rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      calc 1 / Real.sqrt (θ i) * (1 / Real.sqrt (θ i))
          = 1 / (Real.sqrt (θ i) ^ 2) := by ring
        _ = 1 / θ i := by rw [Real.sq_sqrt (probSimplexInt_coord_nonneg hθ i)]
    · intro k _ hki; simp [hki]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k = i <;> simp [hki, hij]

/-! ### Geodesic distance on the sphere and Hellinger distance -/

/-- The geodesic distance $d(\theta, \theta') = 2 \arccos(\sum_{i=1}^d \sqrt{\theta_i \theta'_i})$
on the multinomial statistical manifold equipped with the Fisher metric (isometric to
$\mathbb{S}^{d-1}_{2,+}$). -/
@[expose] noncomputable def sphereGeodesicDist {d : ℕ} (θ θ' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * Real.arccos (sqrtInner θ θ')
theorem sphereGeodesicDist_def {d : ℕ} (θ θ' : EuclideanSpace ℝ (Fin d)) :
    sphereGeodesicDist θ θ' = 2 * Real.arccos (sqrtInner θ θ') := rfl
theorem sphereGeodesicDist_comm {d : ℕ} (θ θ' : EuclideanSpace ℝ (Fin d)) :
    sphereGeodesicDist θ θ' = sphereGeodesicDist θ' θ := by
  simp only [sphereGeodesicDist, sqrtInner_comm]
theorem sphereGeodesicDist_nonneg {d : ℕ} (θ θ' : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sphereGeodesicDist θ θ' := mul_nonneg zero_le_two (Real.arccos_nonneg _)
@[simp] theorem sphereGeodesicDist_self {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) : sphereGeodesicDist θ θ = 0 := by
  simp [sphereGeodesicDist, sqrtInner_self_of_mem_probSimplex hθ]
theorem sphereGeodesicDist_le_pi {d : ℕ} {θ θ' : EuclideanSpace ℝ (Fin d)} :
    sphereGeodesicDist θ θ' ≤ Real.pi := by
  rw [sphereGeodesicDist]; linarith [Real.arccos_le_pi_div_two.mpr (sqrtInner_nonneg θ θ')]
theorem sphereGeodesicDist_eq_zero_iff {d : ℕ} {θ θ' : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) (hθ' : θ' ∈ Convex.probSimplexInt (Fin d)) :
    sphereGeodesicDist θ θ' = 0 ↔ θ = θ' := by
  rw [sphereGeodesicDist, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    Real.arccos_eq_zero, ← sqrtInner_eq_one_iff_of_mem_probSimplex hθ hθ']
  have hle := sqrtInner_le_one_of_mem_probSimplex hθ hθ'
  exact ⟨fun h ↦ le_antisymm hle h, fun h ↦ h.ge⟩

/-- The Hellinger distance $d_H(\theta, \theta') = 2 \sin(d(\theta, \theta') / 4)$ expressed in
terms of the spherical geodesic distance $d(\theta, \theta')$. -/
@[expose] noncomputable def hellingerGeodesicDist {d : ℕ} (θ θ' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * Real.sin (sphereGeodesicDist θ θ' / 4)
theorem hellingerGeodesicDist_def {d : ℕ} (θ θ' : EuclideanSpace ℝ (Fin d)) :
    hellingerGeodesicDist θ θ' = 2 * Real.sin (sphereGeodesicDist θ θ' / 4) := rfl
theorem hellingerGeodesicDist_comm {d : ℕ} (θ θ' : EuclideanSpace ℝ (Fin d)) :
    hellingerGeodesicDist θ θ' = hellingerGeodesicDist θ' θ := by
  simp only [hellingerGeodesicDist, sphereGeodesicDist_comm]
@[simp] theorem hellingerGeodesicDist_self {d : ℕ} {θ : EuclideanSpace ℝ (Fin d)}
    (hθ : θ ∈ Convex.probSimplexInt (Fin d)) : hellingerGeodesicDist θ θ = 0 := by
  simp [hellingerGeodesicDist, sphereGeodesicDist_self hθ]
theorem hellingerGeodesicDist_nonneg {d : ℕ} (θ θ' : EuclideanSpace ℝ (Fin d)) :
    0 ≤ hellingerGeodesicDist θ θ' := by
  rw [hellingerGeodesicDist]
  refine mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · exact div_nonneg (sphereGeodesicDist_nonneg θ θ') (by norm_num)
  · linarith [@sphereGeodesicDist_le_pi d θ θ', Real.pi_nonneg]

/-- Exact identity connecting $d_H(\theta, \theta') = 2 \sin(d(\theta, \theta') / 4)$ and the
Euclidean $L^2$ distance $\|\sqrt{\theta} - \sqrt{\theta'}\|_2$ on the probability simplex. -/
theorem hellingerGeodesicDist_eq_norm_vecSqrt_sub {d : ℕ}
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Convex.probSimplexInt (Fin d))
    (hθ' : θ' ∈ Convex.probSimplexInt (Fin d)) :
    hellingerGeodesicDist θ θ' = ‖vecSqrt θ - vecSqrt θ'‖ := by
  rw [← sq_eq_sq₀ (hellingerGeodesicDist_nonneg θ θ') (norm_nonneg _),
    norm_vecSqrt_sub_sq_of_mem_probSimplex hθ hθ']
  have hdiv : sphereGeodesicDist θ θ' / 4 = Real.arccos (sqrtInner θ θ') / 2 := by
    rw [sphereGeodesicDist]; ring
  have hcos : Real.cos (Real.arccos (sqrtInner θ θ')) = sqrtInner θ θ' :=
    Real.cos_arccos (by linarith [sqrtInner_nonneg θ θ'])
      (sqrtInner_le_one_of_mem_probSimplex hθ hθ')
  have hhalf : Real.sin (Real.arccos (sqrtInner θ θ') / 2) ^ 2 = (1 - sqrtInner θ θ') / 2 := by
    have hcos2 := Real.cos_two_mul' (Real.arccos (sqrtInner θ θ') / 2)
    have h2 : 2 * (Real.arccos (sqrtInner θ θ') / 2) = Real.arccos (sqrtInner θ θ') := by ring
    rw [h2, hcos] at hcos2
    linarith [Real.sin_sq_add_cos_sq (Real.arccos (sqrtInner θ θ') / 2)]
  rw [hellingerGeodesicDist, hdiv, mul_pow, hhalf]; ring

/-- Discrete probability measure on `Fin d` associated with a simplex point
$\theta \in \mathrm{Convex.probSimplexInt}\ (\mathrm{Fin}\ d)$. -/
@[expose] noncomputable def simplexDiscreteMeasure {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    Measure (Fin d) :=
  Measure.count.withDensity fun i ↦ ENNReal.ofReal (θ i)

/-- Bridge between `hellingerGeodesicDist` and the canonical `InformationTheory.hellingerSq`:
on `Convex.probSimplexInt (Fin d)`, `InformationTheory.hellingerSq` between the discrete
measures induced by $\theta$ and $\theta'$ coincides with
$d_H(\theta, \theta')^2 = (2 \sin(d(\theta, \theta') / 4))^2$. -/
theorem hellingerSq_simplexDiscreteMeasure_eq_sq_hellingerGeodesicDist {d : ℕ}
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Convex.probSimplexInt (Fin d))
    (hθ' : θ' ∈ Convex.probSimplexInt (Fin d)) :
    InformationTheory.hellingerSq (simplexDiscreteMeasure θ) (simplexDiscreteMeasure θ') =
      hellingerGeodesicDist θ θ' ^ 2 := by
  have : IsFiniteMeasure (Measure.count.withDensity fun i : Fin d ↦ ENNReal.ofReal (θ i)) := by
    rw [isFiniteMeasure_iff, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp
  have : IsFiniteMeasure (Measure.count.withDensity fun i : Fin d ↦ ENNReal.ofReal (θ' i)) := by
    rw [isFiniteMeasure_iff, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ by simp
  simp only [simplexDiscreteMeasure]
  rw [InformationTheory.hellingerSq_eq_integral_of_ac (withDensity_absolutelyContinuous _ _)
      (withDensity_absolutelyContinuous _ _),
    integral_fintype]
  · have hrn : ∀ i : Fin d, ((Measure.count.withDensity fun k ↦ ENNReal.ofReal (θ k)).rnDeriv
        Measure.count i).toReal = θ i := by
      intro i
      have hae := Measure.rnDeriv_withDensity (Measure.count : Measure (Fin d))
        (f := fun k : Fin d ↦ ENNReal.ofReal (θ k)) (by fun_prop)
      rw [(Measure.ae_count_iff.mp hae) i, ENNReal.toReal_ofReal (probSimplexInt_coord_nonneg hθ i)]
    have hrn' : ∀ i : Fin d, ((Measure.count.withDensity fun k ↦ ENNReal.ofReal (θ' k)).rnDeriv
        Measure.count i).toReal = θ' i := by
      intro i
      have hae := Measure.rnDeriv_withDensity (Measure.count : Measure (Fin d))
        (f := fun k : Fin d ↦ ENNReal.ofReal (θ' k)) (by fun_prop)
      rw [(Measure.ae_count_iff.mp hae) i,
        ENNReal.toReal_ofReal (probSimplexInt_coord_nonneg hθ' i)]
    have hsum :
        (∑ i : Fin d, (Real.sqrt (((Measure.count.withDensity fun k ↦ ENNReal.ofReal (θ k)).rnDeriv
            Measure.count i).toReal) -
          Real.sqrt (((Measure.count.withDensity fun k ↦ ENNReal.ofReal (θ' k)).rnDeriv
            Measure.count i).toReal)) ^ 2) =
        ‖vecSqrt θ - vecSqrt θ'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hrn i, hrn' i]
      simp [Real.norm_eq_abs, sq_abs]
    simpa [hsum] using (congrArg (fun r : ℝ ↦ r ^ 2)
      (hellingerGeodesicDist_eq_norm_vecSqrt_sub hθ hθ')).symm
  · exact integrable_count_fin _

theorem hellingerGeodesicDist_eq_zero_iff {d : ℕ}
    {θ θ' : EuclideanSpace ℝ (Fin d)} (hθ : θ ∈ Convex.probSimplexInt (Fin d))
    (hθ' : θ' ∈ Convex.probSimplexInt (Fin d)) :
    hellingerGeodesicDist θ θ' = 0 ↔ θ = θ' := by
  rw [hellingerGeodesicDist_eq_norm_vecSqrt_sub hθ hθ', norm_eq_zero, sub_eq_zero,
    vecSqrt_injOn_probSimplex hθ hθ']
private theorem real_sin_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.sin u ≤ u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · exact le_of_lt (Real.sin_lt hpos)
theorem hellingerGeodesicDist_le_half_sphereGeodesicDist {d : ℕ}
    (θ θ' : EuclideanSpace ℝ (Fin d)) :
    hellingerGeodesicDist θ θ' ≤ sphereGeodesicDist θ θ' / 2 := by
  rw [hellingerGeodesicDist]
  have hsin := real_sin_le_self_of_nonneg
    (div_nonneg (sphereGeodesicDist_nonneg θ θ') (by norm_num : (0 : ℝ) ≤ 4))
  linarith

/-- Small-distance asymptotic equivalence between $d_H = 2\sin(d/4)$ and $d/2$:
$\lim_{d \to 0,\ d \ne 0} \frac{2\sin(d/4)}{d/2} = 1$. -/
theorem tendsto_two_mul_sin_div_four_div_half :
    Filter.Tendsto (fun d : ℝ ↦ (2 * Real.sin (d / 4)) / (d / 2))
      (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
  have hderiv : HasDerivAt (fun d : ℝ ↦ 2 * Real.sin (d / 4)) (1 / 2) 0 := by
    have h1 : HasDerivAt (fun d : ℝ ↦ d / 4) (1 / 4) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (4 : ℝ)
    convert (h1.sin.const_mul 2) using 1; simp [Real.cos_zero]; ring
  have hslope : Filter.Tendsto (fun d : ℝ ↦ d⁻¹ • (2 * Real.sin (d / 4) - 2 * Real.sin (0 / 4)))
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / 2)) := by
    simpa using hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hmul := hslope.const_mul 2
  have hfun : (fun d : ℝ ↦ 2 * (d⁻¹ • (2 * Real.sin (d / 4) - 2 * Real.sin (0 / 4)))) =
      fun d : ℝ ↦ (2 * Real.sin (d / 4)) / (d / 2) := by
    ext d; simp only [zero_div, Real.sin_zero, mul_zero, sub_zero, smul_eq_mul]; ring
  rw [hfun, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at hmul; exact hmul

/-! ### Text document representations: smoothed IDF, TF-IDF, and $L^1$/$L^2$ embeddings -/

/-- Smoothed inverse document frequency $\mathrm{idf}_w = \ln\frac{N+1}{\mathrm{df}_w+1} + 1$. -/
@[expose] noncomputable def smoothedIdf (N df : ℝ) : ℝ := Real.log ((N + 1) / (df + 1)) + 1
theorem smoothedIdf_def (N df : ℝ) :
    smoothedIdf N df = Real.log ((N + 1) / (df + 1)) + 1 := rfl
theorem one_le_smoothedIdf {N df : ℝ} (hdf : 0 ≤ df) (hN : df ≤ N) : 1 ≤ smoothedIdf N df := by
  rw [smoothedIdf]
  have h1 : 1 ≤ (N + 1) / (df + 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  linarith [Real.log_nonneg h1]
theorem smoothedIdf_pos {N df : ℝ} (hdf : 0 ≤ df) (hN : df ≤ N) : 0 < smoothedIdf N df :=
  lt_of_lt_of_le zero_lt_one (one_le_smoothedIdf hdf hN)

/-- Term frequency–inverse document frequency weight
$\mathrm{tfidf}_w = x_w \cdot \mathrm{idf}_w = x_w (\ln\frac{N + 1}{\mathrm{df}_w + 1} + 1)$. -/
@[expose] noncomputable def tfidfWeight (N df x : ℝ) : ℝ := x * smoothedIdf N df
theorem tfidfWeight_def (N df x : ℝ) : tfidfWeight N df x = x * smoothedIdf N df := rfl
theorem tfidfWeight_nonneg {N df x : ℝ} (hdf : 0 ≤ df) (hN : df ≤ N) (hx : 0 ≤ x) :
    0 ≤ tfidfWeight N df x := mul_nonneg hx (le_of_lt (smoothedIdf_pos hdf hN))
theorem tfidfWeight_pos {N df x : ℝ} (hdf : 0 ≤ df) (hN : df ≤ N) (hx : 0 < x) :
    0 < tfidfWeight N df x := mul_pos hx (smoothedIdf_pos hdf hN)

/-- Coordinatewise TF-IDF feature vector in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def tfidfVec {d : ℕ} (N : ℝ) (df x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ tfidfWeight N (df i) (x i)
@[simp] theorem tfidfVec_apply {d : ℕ} (N : ℝ) (df x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    tfidfVec N df x i = x i * smoothedIdf N (df i) := rfl

/-- The $L^1$-normalized term-frequency simplex embedding
$\hat{\Theta}_{\mathrm{tf}}(\bm{x})_i = \frac{x_i}{\sum_k x_k}$. -/
@[expose] noncomputable def tfSimplexEmbedding {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ x i / ∑ k : Fin d, x k
@[simp] theorem tfSimplexEmbedding_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    tfSimplexEmbedding x i = x i / ∑ k : Fin d, x k := rfl
theorem sum_tfSimplexEmbedding {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hsum : (∑ k : Fin d, x k) ≠ 0) : ∑ i : Fin d, tfSimplexEmbedding x i = 1 := by
  simp only [tfSimplexEmbedding_apply, ← Finset.sum_div]; exact div_self hsum
theorem tfSimplexEmbedding_nonneg {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i : Fin d, 0 ≤ x i) (i : Fin d) : 0 ≤ tfSimplexEmbedding x i :=
  div_nonneg (hx i) (Finset.sum_nonneg fun k _ ↦ hx k)
theorem tfSimplexEmbedding_mem_probSimplex {d : ℕ} [Nonempty (Fin d)]
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin d, 0 < x i) :
    tfSimplexEmbedding x ∈ Convex.probSimplexInt (Fin d) := by
  have hsum_pos : 0 < ∑ k : Fin d, x k := Finset.sum_pos (fun k _ ↦ hx k) Finset.univ_nonempty
  exact (mem_probSimplexInt_fin_iff _).mpr
    ⟨sum_tfSimplexEmbedding (ne_of_gt hsum_pos), fun i ↦ div_pos (hx i) hsum_pos⟩

/-- The $L^1$-normalized TF-IDF simplex embedding
$\hat{\Theta}_{\mathrm{tfidf}}(\bm{x})_i = \frac{x_i \mathrm{idf}_i}{\sum_k x_k \mathrm{idf}_k}$. -/
@[expose] noncomputable def tfidfSimplexEmbedding {d : ℕ} (N : ℝ)
    (df x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
    (x i * smoothedIdf N (df i)) / ∑ k : Fin d, x k * smoothedIdf N (df k)
@[simp] theorem tfidfSimplexEmbedding_apply {d : ℕ} (N : ℝ)
    (df x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    tfidfSimplexEmbedding N df x i =
      (x i * smoothedIdf N (df i)) / ∑ k : Fin d, x k * smoothedIdf N (df k) := rfl
theorem tfidfSimplexEmbedding_eq_tfSimplexEmbedding_tfidfVec {d : ℕ} (N : ℝ)
    (df x : EuclideanSpace ℝ (Fin d)) :
    tfidfSimplexEmbedding N df x = tfSimplexEmbedding (tfidfVec N df x) := rfl
theorem sum_tfidfSimplexEmbedding {d : ℕ} {N : ℝ} {df x : EuclideanSpace ℝ (Fin d)}
    (hsum : (∑ k : Fin d, x k * smoothedIdf N (df k)) ≠ 0) :
    ∑ i : Fin d, tfidfSimplexEmbedding N df x i = 1 := by
  rw [tfidfSimplexEmbedding_eq_tfSimplexEmbedding_tfidfVec]; exact sum_tfSimplexEmbedding hsum
theorem tfidfSimplexEmbedding_nonneg {d : ℕ} {N : ℝ} {df x : EuclideanSpace ℝ (Fin d)}
    (hdf : ∀ i : Fin d, 0 ≤ df i) (hN : ∀ i : Fin d, df i ≤ N)
    (hx : ∀ i : Fin d, 0 ≤ x i) (i : Fin d) : 0 ≤ tfidfSimplexEmbedding N df x i := by
  rw [tfidfSimplexEmbedding_eq_tfSimplexEmbedding_tfidfVec]
  exact tfSimplexEmbedding_nonneg (fun k ↦ tfidfWeight_nonneg (hdf k) (hN k) (hx k)) i
theorem tfidfSimplexEmbedding_mem_probSimplex {d : ℕ} [Nonempty (Fin d)]
    {N : ℝ} {df x : EuclideanSpace ℝ (Fin d)}
    (hdf : ∀ i : Fin d, 0 ≤ df i) (hN : ∀ i : Fin d, df i ≤ N) (hx : ∀ i : Fin d, 0 < x i) :
    tfidfSimplexEmbedding N df x ∈ Convex.probSimplexInt (Fin d) := by
  rw [tfidfSimplexEmbedding_eq_tfSimplexEmbedding_tfidfVec]
  exact tfSimplexEmbedding_mem_probSimplex fun k ↦ tfidfWeight_pos (hdf k) (hN k) (hx k)

/-- The $L^2$-normalized term-frequency representation $\bm{x} / \|\bm{x}\|_2$. -/
@[expose] noncomputable def tfL2Embedding {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (‖x‖⁻¹ : ℝ) • x
/-- The $L^2$-normalized TF-IDF representation
$\mathrm{tfidf}(\bm{x}) / \|\mathrm{tfidf}(\bm{x})\|_2$. -/
@[expose] noncomputable def tfidfL2Embedding {d : ℕ} (N : ℝ) (df x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := (‖tfidfVec N df x‖⁻¹ : ℝ) • tfidfVec N df x
theorem norm_tfL2Embedding_eq_one {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖tfL2Embedding x‖ = 1 := by
  rw [tfL2Embedding, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
theorem norm_tfidfL2Embedding_eq_one {d : ℕ} {N : ℝ} {df x : EuclideanSpace ℝ (Fin d)}
    (h : tfidfVec N df x ≠ 0) : ‖tfidfL2Embedding N df x‖ = 1 := norm_tfL2Embedding_eq_one h

/-! ### Experimental evaluation metrics: error decrease, $F_1$ score, and model improvement -/

/-- Percentage test-error decrease $E_d = \frac{E_o - E_m}{E_o} \cdot 100$ comparing the original
model error $E_o$ and the conformally modified model error $E_m$. -/
@[expose] noncomputable def errorDecreasePercent (E_o E_m : ℝ) : ℝ := ((E_o - E_m) / E_o) * 100
theorem errorDecreasePercent_def (E_o E_m : ℝ) :
    errorDecreasePercent E_o E_m = ((E_o - E_m) / E_o) * 100 := rfl
theorem errorDecreasePercent_pos_iff {E_o E_m : ℝ} (hEo : 0 < E_o) :
    0 < errorDecreasePercent E_o E_m ↔ E_m < E_o := by
  rw [errorDecreasePercent, mul_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 100),
    div_pos_iff_of_pos_right hEo, sub_pos]
theorem errorDecreasePercent_neg_iff {E_o E_m : ℝ} (hEo : 0 < E_o) :
    errorDecreasePercent E_o E_m < 0 ↔ E_o < E_m := by
  rw [errorDecreasePercent]; constructor <;> intro h
  · have hdiv : (E_o - E_m) / E_o < 0 := by linarith
    have hsub : E_o - E_m < 0 := by nlinarith [div_mul_cancel₀ (E_o - E_m) (ne_of_gt hEo)]
    linarith
  · linarith [div_neg_of_neg_of_pos (by linarith : E_o - E_m < 0) hEo]
theorem errorDecreasePercent_eq_zero_iff {E_o E_m : ℝ} (hEo : E_o ≠ 0) :
    errorDecreasePercent E_o E_m = 0 ↔ E_m = E_o := by
  rw [errorDecreasePercent, mul_eq_zero, or_iff_left (by norm_num : (100 : ℝ) ≠ 0),
    div_eq_zero_iff, or_iff_left hEo, sub_eq_zero, eq_comm]

/-- Precision $P = \frac{\mathrm{TP}}{\mathrm{TP} + \mathrm{FP}}$ in binary classification. -/
@[expose] noncomputable def precisionScore (tp fp : ℝ) : ℝ := tp / (tp + fp)
theorem precisionScore_def (tp fp : ℝ) : precisionScore tp fp = tp / (tp + fp) := rfl
/-- Recall $R = \frac{\mathrm{TP}}{\mathrm{TP} + \mathrm{FN}}$ in binary classification. -/
@[expose] noncomputable def recallScore (tp fn : ℝ) : ℝ := tp / (tp + fn)
theorem recallScore_def (tp fn : ℝ) : recallScore tp fn = tp / (tp + fn) := rfl
/-- The $F_1$ score $F_1 = \frac{2 P \cdot R}{P + R}$, the harmonic mean of precision and recall. -/
@[expose] noncomputable def f1Score (P R : ℝ) : ℝ := (2 * P * R) / (P + R)
theorem f1Score_def (P R : ℝ) : f1Score P R = (2 * P * R) / (P + R) := rfl
theorem f1Score_comm (P R : ℝ) : f1Score P R = f1Score R P := by rw [f1Score, f1Score]; ring
@[simp] theorem f1Score_self {P : ℝ} (hP : P ≠ 0) : f1Score P P = P := by
  rw [f1Score]; have h2P : P + P ≠ 0 := fun h ↦ hP (by linarith); field_simp [h2P]; ring
theorem inv_f1Score {P R : ℝ} (hP : P ≠ 0) (hR : R ≠ 0) :
    (f1Score P R)⁻¹ = (P⁻¹ + R⁻¹) / 2 := by rw [f1Score, inv_div]; field_simp [hP, hR]; ring
theorem f1Score_precision_recall_eq {tp fp fn : ℝ}
    (htp : 0 < tp) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    f1Score (precisionScore tp fp) (recallScore tp fn) = (2 * tp) / (2 * tp + fp + fn) := by
  have h1 : 0 < tp + fp := by linarith
  have h2 : 0 < tp + fn := by linarith
  have h3 : 0 < 2 * tp + fp + fn := by linarith
  rw [f1Score, precisionScore, recallScore]; field_simp [h1.ne', h2.ne', h3.ne', htp.ne']; ring
theorem f1Score_mem_Ioc {tp fp fn : ℝ} (htp : 0 < tp) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    f1Score (precisionScore tp fp) (recallScore tp fn) ∈ Set.Ioc 0 1 := by
  rw [f1Score_precision_recall_eq htp hfp hfn, Set.mem_Ioc]
  have hden : 0 < 2 * tp + fp + fn := by linarith
  exact ⟨div_pos (by linarith) hden, (div_le_one hden).mpr (by linarith)⟩
theorem f1Score_eq_one_iff {tp fp fn : ℝ} (htp : 0 < tp) (hfp : 0 ≤ fp) (hfn : 0 ≤ fn) :
    f1Score (precisionScore tp fp) (recallScore tp fn) = 1 ↔ fp = 0 ∧ fn = 0 := by
  rw [f1Score_precision_recall_eq htp hfp hfn,
    div_eq_one_iff_eq (by linarith : 2 * tp + fp + fn ≠ 0)]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by linarith⟩

/-- A paired $t$-test $p$-value indicates a statistically significant change in $F_1$ score at the
$0.05$ significance level when $p < 0.05$. -/
@[expose] def IsStatisticallySignificant (pValue : ℝ) : Prop := pValue < 0.05
@[simp] theorem isStatisticallySignificant_iff (pValue : ℝ) :
    IsStatisticallySignificant pValue ↔ pValue < 0.05 := Iff.rfl
/-- A conformally modified kernel achieves an accuracy improvement over the original kernel when
its $F_1$ score is strictly higher ($F_{1,\mathrm{orig}} < F_{1,\mathrm{mod}}$). -/
@[expose] def IsAccuracyImprovement (f1Orig f1Mod : ℝ) : Prop := f1Orig < f1Mod
@[simp] theorem isAccuracyImprovement_iff (f1Orig f1Mod : ℝ) :
    IsAccuracyImprovement f1Orig f1Mod ↔ f1Orig < f1Mod := Iff.rfl
/-- A conformally modified kernel achieves an efficiency improvement over the original kernel if
either $F_{1,\mathrm{orig}} < F_{1,\mathrm{mod}}$, or $F_{1,\mathrm{mod}} \le F_{1,\mathrm{orig}}$
with $p \ge 0.05$ and $\mathrm{sv}_{\mathrm{mod}} < \mathrm{sv}_{\mathrm{orig}}$. -/
@[expose] def IsEfficiencyImprovement (f1Orig f1Mod pValue : ℝ) (svOrig svMod : ℕ) : Prop :=
  f1Orig < f1Mod ∨ (f1Mod ≤ f1Orig ∧ 0.05 ≤ pValue ∧ svMod < svOrig)
@[simp] theorem isEfficiencyImprovement_iff (f1Orig f1Mod pValue : ℝ) (svOrig svMod : ℕ) :
    IsEfficiencyImprovement f1Orig f1Mod pValue svOrig svMod ↔
      f1Orig < f1Mod ∨ (f1Mod ≤ f1Orig ∧ 0.05 ≤ pValue ∧ svMod < svOrig) := Iff.rfl
theorem IsAccuracyImprovement.isEfficiencyImprovement {f1Orig f1Mod pValue : ℝ}
    {svOrig svMod : ℕ} (h : IsAccuracyImprovement f1Orig f1Mod) :
    IsEfficiencyImprovement f1Orig f1Mod pValue svOrig svMod := Or.inl h
theorem IsEfficiencyImprovement.of_nonSignificant_sv_decrease {f1Orig f1Mod pValue : ℝ}
    {svOrig svMod : ℕ} (hf1 : f1Mod ≤ f1Orig) (hp : ¬ IsStatisticallySignificant pValue)
    (hsv : svMod < svOrig) : IsEfficiencyImprovement f1Orig f1Mod pValue svOrig svMod :=
  Or.inr ⟨hf1, not_lt.mp hp, hsv⟩

end Papers.arxiv_2406_00499
