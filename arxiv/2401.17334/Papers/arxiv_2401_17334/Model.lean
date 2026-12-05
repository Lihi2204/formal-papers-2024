module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Medovikov, Valentyn Panchenko, Artem
   Prokhorov, "Efficient estimation of parameters in marginals in semiparametric multivariate
   models", arXiv:2401.17334 (v1), https://arxiv.org/abs/2401.17334. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Multivariate.Density
public import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Holder

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Semiparametric Copula Model, Score Calculus, and Assumptions A1–A4

Formalizes the semiparametric multivariate copula model and regularity assumptions of Medovikov,
Panchenko, and Prokhorov (`arXiv:2401.17334v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2401.17334».IsMarginalDensityAt`, `Papers.«arxiv-2401.17334».marginalMeasure`,
  `Papers.«arxiv-2401.17334».marginalCDF`, `Papers.«arxiv-2401.17334».cdfTransform`,
  `Papers.«arxiv-2401.17334».jointPDF`, `Papers.«arxiv-2401.17334».jointMeasure`,
  `Papers.«arxiv-2401.17334».logJointPDF`: Sklar joint density factorization and PIT transform.
* `Papers.«arxiv-2401.17334».copulaDensitySpace`, `Papers.«arxiv-2401.17334».copulaModel`,
  `Papers.«arxiv-2401.17334».IsHolderLogCopulaDensity`,
  `Papers.«arxiv-2401.17334».AssumptionA1`, `Papers.«arxiv-2401.17334».AssumptionA2`: copula
  parameter spaces, interior Hölder regularity, and identification/dominance assumptions.
* `Papers.«arxiv-2401.17334».IsScoreDifferentiableAt`,
  `Papers.«arxiv-2401.17334».componentScoreFun`, `Papers.«arxiv-2401.17334».copulaScoreFun`,
  `Papers.«arxiv-2401.17334».directionalScoreFun`,
  `Papers.«arxiv-2401.17334».IsCopulaTangentDensity`,
  `Papers.«arxiv-2401.17334».copulaNuisanceSpace`,
  `Papers.«arxiv-2401.17334».fisherTangentSpace`: directional scores, chain rules, zero-mean
  identities, and the Fisher `Lp ℝ 2` Hilbert space.
* `Papers.«arxiv-2401.17334».AssumptionA3`, `Papers.«arxiv-2401.17334».rieszScoreRep`,
  `Papers.«arxiv-2401.17334».empLogLik`, `Papers.«arxiv-2401.17334».AssumptionA4`: nonsingular
  efficient information, Riesz representer, empirical log-likelihood, and sieve MLE expansion.

## Source correspondence

* `sieve_v2.tex` (`arXiv:2401.17334v1`, Section 1, `\label{eq:density_decomposition}`, lines
  118–126): Sklar joint density factorization (`jointPDF`, `logJointPDF`).
* `sieve_v2.tex` (Section `\label{section::sieve_mle}`, lines 191–197, 318–385, 434–486):
  `copulaDensitySpace`, `AssumptionA1`–`AssumptionA4`, directional scores, and Fisher space.
  See `README.md#formalization-notes` and `SourceErrata` for the `[0, 1]` copula codomain note
  (lines 195–196) and the `(m - 1)`-dimensional slice constraint `IsCopulaTangentDensity`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17334

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Marginal Densities, CDF Transform, and Sklar Joint Density -/

section MarginalsAndSklar

variable {m p : ℕ}

/-- Predicate asserting that `f j β : ℝ → ℝ` is a Lebesgue probability density for every marginal
coordinate `j : Fin m` at parameter `β : EuclideanSpace ℝ (Fin p)`. -/
def IsMarginalDensityAt (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ j : Fin m, Integrable (f j β) volume ∧ (0 ≤ᵐ[volume] f j β) ∧ (∫ x, f j β x = 1)

/-- Definitional unfolding of `IsMarginalDensityAt`. -/
theorem isMarginalDensityAt_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    IsMarginalDensityAt f β =
      (∀ j : Fin m, Integrable (f j β) volume ∧ (0 ≤ᵐ[volume] f j β) ∧ (∫ x, f j β x = 1)) :=
  (rfl)

/-- Unfolding equivalence for `IsMarginalDensityAt`. -/
@[simp, grind =]
theorem isMarginalDensityAt_iff {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} :
    IsMarginalDensityAt f β ↔
      ∀ j : Fin m, Integrable (f j β) volume ∧ (0 ≤ᵐ[volume] f j β) ∧ (∫ x, f j β x = 1) :=
  Iff.rfl

/-- Integrability of each marginal density under `IsMarginalDensityAt`. -/
theorem IsMarginalDensityAt.integrable {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} (hf : IsMarginalDensityAt f β) (j : Fin m) :
    Integrable (f j β) volume := (hf j).1

/-- Almost-everywhere nonnegativity of each marginal density under `IsMarginalDensityAt`. -/
theorem IsMarginalDensityAt.ae_nonneg {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} (hf : IsMarginalDensityAt f β) (j : Fin m) :
    0 ≤ᵐ[volume] f j β := (hf j).2.1

/-- Unit integral normalization of each marginal density under `IsMarginalDensityAt`. -/
theorem IsMarginalDensityAt.integral_eq_one {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} (hf : IsMarginalDensityAt f β) (j : Fin m) :
    ∫ x, f j β x = 1 := (hf j).2.2

/-- The `j`-th marginal Borel measure induced by `f j β` with respect to Lebesgue measure. -/
def marginalMeasure (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (j : Fin m) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (f j β x)

/-- Definitional unfolding of `marginalMeasure`. -/
theorem marginalMeasure_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    marginalMeasure f β = fun j ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f j β x) := (rfl)

/-- Each `marginalMeasure f β j` is a probability measure under `IsMarginalDensityAt f β`. -/
theorem isProbabilityMeasure_marginalMeasure {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} (hf : IsMarginalDensityAt f β) (j : Fin m) :
    IsProbabilityMeasure (marginalMeasure f β j) := by
  refine ⟨?_⟩
  rw [marginalMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hf.integrable j) (hf.ae_nonneg j),
    hf.integral_eq_one j, ENNReal.ofReal_one]

/-- Every `marginalMeasure f β j` is atomless (`NullSingletonClass`). -/
theorem nullSingletonClass_marginalMeasure (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (j : Fin m) :
    NullSingletonClass (marginalMeasure f β j) :=
  ⟨fun x ↦ withDensity_absolutelyContinuous volume _ (measure_singleton x)⟩

/-- The `j`-th marginal cumulative distribution function `F_j(x; β)`. -/
def marginalCDF (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (j : Fin m) (x : ℝ) : ℝ :=
  cdf (marginalMeasure f β j) x

/-- Definitional unfolding of `marginalCDF`. -/
theorem marginalCDF_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (j : Fin m) :
    marginalCDF f β j = cdf (marginalMeasure f β j) := (rfl)

/-- Pointwise evaluation of `marginalCDF`. -/
@[simp, grind =]
theorem marginalCDF_apply (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (j : Fin m) (x : ℝ) :
    marginalCDF f β j x = cdf (marginalMeasure f β j) x := (rfl)

/-- Measurability of `x ↦ marginalCDF f β j x`. -/
theorem measurable_marginalCDF (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (j : Fin m) :
    Measurable (marginalCDF f β j) :=
  (monotone_cdf (marginalMeasure f β j)).measurable

/-- The coordinatewise probability integral transform `y ↦ (F_1(y_1; β), ..., F_m(y_m; β))`. -/
def cdfTransform (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (y : Fin m → ℝ) : Fin m → ℝ :=
  fun j ↦ marginalCDF f β j (y j)

/-- Definitional unfolding of `cdfTransform`. -/
theorem cdfTransform_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    cdfTransform f β = fun y j ↦ marginalCDF f β j (y j) := (rfl)

/-- Coordinate evaluation of `cdfTransform`. -/
@[simp, grind =]
theorem cdfTransform_apply (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (y : Fin m → ℝ) (j : Fin m) :
    cdfTransform f β y j = marginalCDF f β j (y j) := (rfl)

/-- Measurability of `cdfTransform f β`. -/
theorem measurable_cdfTransform (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) :
    Measurable (cdfTransform f β) :=
  measurable_pi_iff.mpr fun j ↦ (measurable_marginalCDF f β j).comp (measurable_pi_apply j)

/-- The Sklar joint probability density `h(y; β, c) = (∏ j, f_j(y_j; β)) * c(F(y; β))`. -/
def jointPDF (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (c : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) : ℝ :=
  ProbabilityTheory.sklarJointPDF (fun j ↦ f j β) c y

/-- Definitional unfolding of `jointPDF`. -/
theorem jointPDF_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (c : (Fin m → ℝ) → ℝ) :
    jointPDF f β c = ProbabilityTheory.sklarJointPDF (fun j ↦ f j β) c := (rfl)

/-- Pointwise evaluation of `jointPDF` in terms of marginal densities and `cdfTransform`. -/
@[simp, grind =]
theorem jointPDF_apply (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (c : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) :
    jointPDF f β c y = (∏ j : Fin m, f j β (y j)) * c (cdfTransform f β y) := by
  rw [jointPDF, ProbabilityTheory.sklarJointPDF_apply]; rfl

/-- The joint Borel measure on `Fin m → ℝ` with Lebesgue density `jointPDF f β c`. -/
def jointMeasure (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (c : (Fin m → ℝ) → ℝ) : Measure (Fin m → ℝ) :=
  ProbabilityTheory.sklarJointMeasure (fun j ↦ f j β) c

/-- Definitional unfolding of `jointMeasure`. -/
theorem jointMeasure_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (c : (Fin m → ℝ) → ℝ) :
    jointMeasure f β c = ProbabilityTheory.sklarJointMeasure (fun j ↦ f j β) c := (rfl)

/-- Identification of `jointMeasure` as a `withDensity` measure with density `jointPDF`. -/
theorem jointMeasure_eq_withDensity (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (c : (Fin m → ℝ) → ℝ) :
    jointMeasure f β c =
      (volume : Measure (Fin m → ℝ)).withDensity (fun y ↦ ENNReal.ofReal (jointPDF f β c y)) :=
  ProbabilityTheory.sklarJointMeasure_def (fun j ↦ f j β) c

/-- The joint log-density `ln h(y; β, c)`. -/
def logJointPDF (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (c : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) : ℝ :=
  Real.log (jointPDF f β c y)

/-- Definitional unfolding of `logJointPDF`. -/
theorem logJointPDF_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (c : (Fin m → ℝ) → ℝ) :
    logJointPDF f β c = fun y ↦ Real.log (jointPDF f β c y) := (rfl)

/-- Pointwise evaluation of `logJointPDF`. -/
@[simp, grind =]
theorem logJointPDF_apply (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (c : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) :
    logJointPDF f β c y = Real.log (jointPDF f β c y) := (rfl)

/-- Lebesgue integrability of `jointPDF f β c`. -/
theorem integrable_jointPDF {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {c : (Fin m → ℝ) → ℝ}
    (hf : IsMarginalDensityAt f β) (hc : ProbabilityTheory.IsMultivariateCopulaDensity m c) :
    Integrable (jointPDF f β c) volume :=
  ProbabilityTheory.integrable_sklarJointPDF
    (fun j ↦ hf.integrable j) (fun j ↦ hf.ae_nonneg j) (fun j ↦ hf.integral_eq_one j) hc

/-- Almost-everywhere Lebesgue nonnegativity of `jointPDF f β c`. -/
theorem ae_nonneg_jointPDF {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {c : (Fin m → ℝ) → ℝ}
    (hf : IsMarginalDensityAt f β) (hc : ProbabilityTheory.IsMultivariateCopulaDensity m c) :
    0 ≤ᵐ[volume] jointPDF f β c :=
  ProbabilityTheory.ae_nonneg_sklarJointPDF
    (fun j ↦ hf.integrable j) (fun j ↦ hf.ae_nonneg j) (fun j ↦ hf.integral_eq_one j) hc

/-- Lebesgue integral normalization `∫ y, jointPDF f β c y = 1`. -/
theorem integral_jointPDF_eq_one {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {c : (Fin m → ℝ) → ℝ}
    (hf : IsMarginalDensityAt f β) (hc : ProbabilityTheory.IsMultivariateCopulaDensity m c) :
    ∫ y, jointPDF f β c y = 1 :=
  ProbabilityTheory.integral_sklarJointPDF_eq_one
    (fun j ↦ hf.integrable j) (fun j ↦ hf.ae_nonneg j) (fun j ↦ hf.integral_eq_one j) hc

/-- `jointMeasure f β c` is a Borel probability measure on `Fin m → ℝ`. -/
theorem isProbabilityMeasure_jointMeasure {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {c : (Fin m → ℝ) → ℝ}
    (hf : IsMarginalDensityAt f β) (hc : ProbabilityTheory.IsMultivariateCopulaDensity m c) :
    IsProbabilityMeasure (jointMeasure f β c) :=
  ProbabilityTheory.isProbabilityMeasure_sklarJointMeasure
    (fun j ↦ hf.integrable j) (fun j ↦ hf.ae_nonneg j) (fun j ↦ hf.integral_eq_one j) hc

/-- The `ℓ`-th coordinate marginal of `jointMeasure f β c` equals `marginalMeasure f β ℓ`. -/
theorem map_eval_jointMeasure {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {c : (Fin m → ℝ) → ℝ}
    (hf : IsMarginalDensityAt f β) (hc : ProbabilityTheory.IsMultivariateCopulaDensity m c)
    (ℓ : Fin m) :
    (jointMeasure f β c).map (fun y ↦ y ℓ) = marginalMeasure f β ℓ :=
  ProbabilityTheory.map_eval_sklarJointMeasure
    (fun j ↦ hf.integrable j) (fun j ↦ hf.ae_nonneg j) (fun j ↦ hf.integral_eq_one j) hc ℓ

/-- Pushing `jointMeasure f β c` forward under `cdfTransform f β` yields `hc.measure`. -/
theorem map_cdfTransform_jointMeasure {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {c : (Fin m → ℝ) → ℝ}
    (hf : IsMarginalDensityAt f β) (hc : ProbabilityTheory.IsMultivariateCopulaDensity m c) :
    (jointMeasure f β c).map (cdfTransform f β) = hc.measure :=
  ProbabilityTheory.map_cdf_sklarJointMeasure
    (fun j ↦ hf.integrable j) (fun j ↦ hf.ae_nonneg j) (fun j ↦ hf.integral_eq_one j) hc

/-- Additive log-density decomposition `logJointPDF f β c y = ∑ log f_j + log c(F(y))`. -/
theorem logJointPDF_eq (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (c : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (hf_pos : ∀ j : Fin m, 0 < f j β (y j)) (hc_pos : 0 < c (cdfTransform f β y)) :
    logJointPDF f β c y =
      (∑ j : Fin m, Real.log (f j β (y j))) + Real.log (c (cdfTransform f β y)) :=
  ProbabilityTheory.log_sklarJointPDF_eq (fun j ↦ f j β) c y hf_pos hc_pos

/-- Absolute continuity of `jointMeasure f β c` with respect to Lebesgue measure. -/
theorem jointMeasure_absolutelyContinuous_volume (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β : EuclideanSpace ℝ (Fin p)) (c : (Fin m → ℝ) → ℝ) :
    jointMeasure f β c ≪ volume := by
  rw [jointMeasure_eq_withDensity]; exact withDensity_absolutelyContinuous volume _

/-- Almost every point under `jointMeasure f β c` maps into `copulaOpenCube (Fin m)`. -/
theorem ae_cdfTransform_mem_copulaOpenCube {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β : EuclideanSpace ℝ (Fin p)} {c : (Fin m → ℝ) → ℝ}
    (hf : IsMarginalDensityAt f β) (hc : ProbabilityTheory.IsMultivariateCopulaDensity m c) :
    ∀ᵐ y ∂jointMeasure f β c, cdfTransform f β y ∈ copulaOpenCube (Fin m) := by
  have hqmp : QuasiMeasurePreserving (cdfTransform f β) (jointMeasure f β c) hc.measure := by
    rw [← map_cdfTransform_jointMeasure hf hc]
    exact (measurable_cdfTransform f β).quasiMeasurePreserving (μ := jointMeasure f β c)
  exact hqmp.ae hc.ae_mem_copulaOpenCube

end MarginalsAndSklar

/-! ### 2. Semiparametric Copula Parameter Space `Γ` and Assumptions A1 & A2 -/

section ParameterSpaceAndA1

variable {m p : ℕ}

/-- The ambient space of `m`-dimensional copula densities on `Fin m → ℝ`. -/
def copulaDensitySpace (m : ℕ) : Set ((Fin m → ℝ) → ℝ) :=
  {c | ProbabilityTheory.IsMultivariateCopulaDensity m c}

/-- Definitional unfolding of `copulaDensitySpace`. -/
theorem copulaDensitySpace_def (m : ℕ) :
    copulaDensitySpace m = {c | ProbabilityTheory.IsMultivariateCopulaDensity m c} := (rfl)

/-- Membership characterization for `copulaDensitySpace`. -/
@[simp, grind =]
theorem mem_copulaDensitySpace_iff {c : (Fin m → ℝ) → ℝ} :
    c ∈ copulaDensitySpace m ↔ ProbabilityTheory.IsMultivariateCopulaDensity m c := Iff.rfl

/-- The semiparametric statistical model of joint distributions parameterized by `(β, c) ∈ B × Γ`.
-/
def copulaModel (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin p))) (Γ : Set ((Fin m → ℝ) → ℝ)) :
    Set (Measure (Fin m → ℝ)) :=
  {Q | ∃ β ∈ B, ∃ c ∈ Γ, IsMarginalDensityAt f β ∧
    ProbabilityTheory.IsMultivariateCopulaDensity m c ∧ Q = jointMeasure f β c}

/-- Definitional unfolding of `copulaModel`. -/
theorem copulaModel_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin p))) (Γ : Set ((Fin m → ℝ) → ℝ)) :
    copulaModel f B Γ =
      {Q | ∃ β ∈ B, ∃ c ∈ Γ, IsMarginalDensityAt f β ∧
        ProbabilityTheory.IsMultivariateCopulaDensity m c ∧ Q = jointMeasure f β c} := (rfl)

/-- Membership characterization for `copulaModel`. -/
@[simp, grind =]
theorem mem_copulaModel_iff {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin p))} {Γ : Set ((Fin m → ℝ) → ℝ)} {Q : Measure (Fin m → ℝ)} :
    Q ∈ copulaModel f B Γ ↔
      ∃ β ∈ B, ∃ c ∈ Γ, IsMarginalDensityAt f β ∧
        ProbabilityTheory.IsMultivariateCopulaDensity m c ∧ Q = jointMeasure f β c :=
  Iff.rfl

/-- Every measure in `copulaModel f B Γ` is a Borel probability measure. -/
theorem copulaModel_subset_probMeasureModel (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin p))) (Γ : Set ((Fin m → ℝ) → ℝ)) :
    copulaModel f B Γ ⊆ MeasureTheory.probMeasureModel (Fin m → ℝ) := by
  rintro Q ⟨_, _, _, _, hf, hc, rfl⟩
  rw [MeasureTheory.mem_probMeasureModel_iff]
  exact isProbabilityMeasure_jointMeasure hf hc

/-- **Assumption A1 (Identification)**: `B` is compact, `β₀ ∈ interior B`, `(β₀, c₀)` is a valid
parameter pair in `B × Γ`, and `(β₀, c₀)` uniquely maximizes expected log-likelihood over `B × Γ`
up to `unitCubeMeasure`-a.e. equality on `c`. -/
def AssumptionA1 (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin p))) (Γ : Set ((Fin m → ℝ) → ℝ))
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) : Prop :=
  IsCompact B ∧ β₀ ∈ interior B ∧ c₀ ∈ Γ ∧ IsMarginalDensityAt f β₀ ∧
    ProbabilityTheory.IsMultivariateCopulaDensity m c₀ ∧
    Integrable (logJointPDF f β₀ c₀) (jointMeasure f β₀ c₀) ∧
    ∀ β ∈ B, ∀ c ∈ Γ, IsMarginalDensityAt f β →
      ProbabilityTheory.IsMultivariateCopulaDensity m c →
      Integrable (logJointPDF f β c) (jointMeasure f β₀ c₀) ∧
        (∫ y, logJointPDF f β c y ∂jointMeasure f β₀ c₀ ≤
          ∫ y, logJointPDF f β₀ c₀ y ∂jointMeasure f β₀ c₀) ∧
        (∫ y, logJointPDF f β₀ c₀ y ∂jointMeasure f β₀ c₀ ≤
          ∫ y, logJointPDF f β c y ∂jointMeasure f β₀ c₀ →
            β = β₀ ∧ c =ᵐ[unitCubeMeasure (Fin m)] c₀)

/-- Unfolding equivalence for `AssumptionA1`. -/
@[simp, grind =]
theorem assumptionA1_iff {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin p))} {Γ : Set ((Fin m → ℝ) → ℝ)}
    {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ} :
    AssumptionA1 f B Γ β₀ c₀ ↔
      IsCompact B ∧ β₀ ∈ interior B ∧ c₀ ∈ Γ ∧ IsMarginalDensityAt f β₀ ∧
        ProbabilityTheory.IsMultivariateCopulaDensity m c₀ ∧
        Integrable (logJointPDF f β₀ c₀) (jointMeasure f β₀ c₀) ∧
        ∀ β ∈ B, ∀ c ∈ Γ, IsMarginalDensityAt f β →
          ProbabilityTheory.IsMultivariateCopulaDensity m c →
          Integrable (logJointPDF f β c) (jointMeasure f β₀ c₀) ∧
            (∫ y, logJointPDF f β c y ∂jointMeasure f β₀ c₀ ≤
              ∫ y, logJointPDF f β₀ c₀ y ∂jointMeasure f β₀ c₀) ∧
            (∫ y, logJointPDF f β₀ c₀ y ∂jointMeasure f β₀ c₀ ≤
              ∫ y, logJointPDF f β c y ∂jointMeasure f β₀ c₀ →
                β = β₀ ∧ c =ᵐ[unitCubeMeasure (Fin m)] c₀) :=
  Iff.rfl

/-- Closed sub-cube `[a, b]^m` inside `(0, 1)^m`. -/
def interiorBox (m : ℕ) (a b : ℝ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Icc a b

/-- Definitional unfolding of `interiorBox`. -/
theorem interiorBox_def (m : ℕ) (a b : ℝ) :
    interiorBox m a b = Set.univ.pi fun _ ↦ Set.Icc a b := (rfl)

/-- Membership characterization for `interiorBox`. -/
@[simp, grind =]
theorem mem_interiorBox_iff {a b : ℝ} {u : Fin m → ℝ} :
    u ∈ interiorBox m a b ↔ ∀ j : Fin m, u j ∈ Set.Icc a b := by
  rw [interiorBox_def, Set.mem_univ_pi]

/-- When `0 < a` and `b < 1`, `interiorBox m a b` lies inside `copulaOpenCube (Fin m)`. -/
theorem interiorBox_subset_copulaOpenCube {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    interiorBox m a b ⊆ copulaOpenCube (Fin m) := fun _ hu ↦
  mem_copulaOpenCube_iff.mpr fun j ↦
    ⟨lt_of_lt_of_le ha (mem_interiorBox_iff.mp hu j).1,
     lt_of_le_of_lt (mem_interiorBox_iff.mp hu j).2 hb⟩

/-- Log-copula density `c = exp(g)` belonging to the interior Hölder class `Λ^r([a, b]^m)` for
every compact sub-cube `[a, b]^m ⊂ (0, 1)^m`. -/
def IsHolderLogCopulaDensity (m : ℕ) (r : ℝ) (c : (Fin m → ℝ) → ℝ) : Prop :=
  ProbabilityTheory.IsMultivariateCopulaDensity m c ∧
    ∃ g : (Fin m → ℝ) → ℝ,
      (∀ u ∈ copulaOpenCube (Fin m), c u = Real.exp (g u)) ∧
      ∀ (a b : ℝ), 0 < a → a < b → b < 1 →
        let K := interiorBox m a b
        let J : ℕ := Nat.ceil r - 1
        ContDiffOn ℝ J g K ∧
          ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal (r - (J : ℝ)))
            (fun x ↦ iteratedFDerivWithin ℝ J g K x) K

/-- Unfolding equivalence for `IsHolderLogCopulaDensity`. -/
@[simp, grind =]
theorem isHolderLogCopulaDensity_iff {r : ℝ} {c : (Fin m → ℝ) → ℝ} :
    IsHolderLogCopulaDensity m r c ↔
      ProbabilityTheory.IsMultivariateCopulaDensity m c ∧
        ∃ g : (Fin m → ℝ) → ℝ,
          (∀ u ∈ copulaOpenCube (Fin m), c u = Real.exp (g u)) ∧
          ∀ (a b : ℝ), 0 < a → a < b → b < 1 →
            let K := interiorBox m a b
            let J : ℕ := Nat.ceil r - 1
            ContDiffOn ℝ J g K ∧
              ∃ C : ℝ≥0, HolderOnWith C (Real.toNNReal (r - (J : ℝ)))
                (fun x ↦ iteratedFDerivWithin ℝ J g K x) K :=
  Iff.rfl

/-- Every Hölder log-copula density is strictly positive a.e. under `unitCubeMeasure (Fin m)`. -/
theorem IsHolderLogCopulaDensity.ae_pos {r : ℝ} {c : (Fin m → ℝ) → ℝ}
    (hc : IsHolderLogCopulaDensity m r c) :
    ∀ᵐ u ∂unitCubeMeasure (Fin m), 0 < c u := by
  obtain ⟨_, g, h_exp, _⟩ := isHolderLogCopulaDensity_iff.mp hc
  filter_upwards [ProbabilityTheory.ae_mem_copulaOpenCube (Fin m)] with u hu
  rw [h_exp u hu]; exact Real.exp_pos (g u)

end ParameterSpaceAndA1

/-! ### 3. Directional Log-Likelihood Score, Assumption A2, and Fisher Hilbert Space -/

section ScoreCalculusAndHilbertSpace

variable {m p : ℕ}

/-- Local positivity and Fréchet differentiability conditions ensuring the log-joint density
`logJointPDF f · c₀ y` admits a chain-rule score derivative at `(β₀, c₀)` at observation `y`. -/
def IsScoreDifferentiableAt (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) : Prop :=
  (∀ j : Fin m, 0 < f j β₀ (y j)) ∧
    0 < c₀ (cdfTransform f β₀ y) ∧
    (∀ j : Fin m, DifferentiableAt ℝ (fun b ↦ f j b (y j)) β₀ ∧
      DifferentiableAt ℝ (fun b ↦ marginalCDF f b j (y j)) β₀) ∧
    DifferentiableAt ℝ c₀ (cdfTransform f β₀ y)

/-- Unfolding equivalence for `IsScoreDifferentiableAt`. -/
@[simp, grind =]
theorem isScoreDifferentiableAt_iff {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ} {y : Fin m → ℝ} :
    IsScoreDifferentiableAt f β₀ c₀ y ↔
      (∀ j : Fin m, 0 < f j β₀ (y j)) ∧
        0 < c₀ (cdfTransform f β₀ y) ∧
        (∀ j : Fin m, DifferentiableAt ℝ (fun b ↦ f j b (y j)) β₀ ∧
          DifferentiableAt ℝ (fun b ↦ marginalCDF f b j (y j)) β₀) ∧
        DifferentiableAt ℝ c₀ (cdfTransform f β₀ y) :=
  Iff.rfl

/-- The `q`-th marginal parameter score component `∂ ln h(y; β₀, c₀) / ∂β_q`. -/
def componentScoreFun (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (q : Fin p) (y : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ (EuclideanSpace.single q 1) +
    ((c₀ (cdfTransform f β₀ y))⁻¹ * fderiv ℝ c₀ (cdfTransform f β₀ y) (Pi.single j 1)) *
      fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ (EuclideanSpace.single q 1))

/-- Definitional unfolding of `componentScoreFun`. -/
theorem componentScoreFun_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (q : Fin p) :
    componentScoreFun f β₀ c₀ q = fun y ↦
      ∑ j : Fin m, (fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ (EuclideanSpace.single q 1) +
        ((c₀ (cdfTransform f β₀ y))⁻¹ * fderiv ℝ c₀ (cdfTransform f β₀ y) (Pi.single j 1)) *
          fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ (EuclideanSpace.single q 1)) := (rfl)

/-- Pointwise evaluation of `componentScoreFun`. -/
@[simp, grind =]
theorem componentScoreFun_apply (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (q : Fin p) (y : Fin m → ℝ) :
    componentScoreFun f β₀ c₀ q y =
      ∑ j : Fin m, (fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ (EuclideanSpace.single q 1) +
        ((c₀ (cdfTransform f β₀ y))⁻¹ * fderiv ℝ c₀ (cdfTransform f β₀ y) (Pi.single j 1)) *
          fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ (EuclideanSpace.single q 1)) := (rfl)

/-- The parametric directional log-likelihood score `(∂ ln h / ∂β')(y) · ν_β`. -/
def parametricScoreFun (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (ν_β : EuclideanSpace ℝ (Fin p))
    (y : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, (fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ ν_β +
    ((c₀ (cdfTransform f β₀ y))⁻¹ * fderiv ℝ c₀ (cdfTransform f β₀ y) (Pi.single j 1)) *
      fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ ν_β)

/-- Definitional unfolding of `parametricScoreFun`. -/
theorem parametricScoreFun_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (ν_β : EuclideanSpace ℝ (Fin p)) :
    parametricScoreFun f β₀ c₀ ν_β = fun y ↦
      ∑ j : Fin m, (fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ ν_β +
        ((c₀ (cdfTransform f β₀ y))⁻¹ * fderiv ℝ c₀ (cdfTransform f β₀ y) (Pi.single j 1)) *
          fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ ν_β) := (rfl)

/-- Pointwise evaluation of `parametricScoreFun`. -/
@[simp, grind =]
theorem parametricScoreFun_apply (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (ν_β : EuclideanSpace ℝ (Fin p))
    (y : Fin m → ℝ) :
    parametricScoreFun f β₀ c₀ ν_β y =
      ∑ j : Fin m, (fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ ν_β +
        ((c₀ (cdfTransform f β₀ y))⁻¹ * fderiv ℝ c₀ (cdfTransform f β₀ y) (Pi.single j 1)) *
          fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ ν_β) := (rfl)

/-- The nonparametric copula directional score `ν_γ(F(y; β₀)) / c₀(F(y; β₀))`. -/
def copulaScoreFun (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (ν_γ : (Fin m → ℝ) → ℝ)
    (y : Fin m → ℝ) : ℝ :=
  (c₀ (cdfTransform f β₀ y))⁻¹ * ν_γ (cdfTransform f β₀ y)

/-- Definitional unfolding of `copulaScoreFun`. -/
theorem copulaScoreFun_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (ν_γ : (Fin m → ℝ) → ℝ) :
    copulaScoreFun f β₀ c₀ ν_γ = fun y ↦
      (c₀ (cdfTransform f β₀ y))⁻¹ * ν_γ (cdfTransform f β₀ y) := (rfl)

/-- Pointwise evaluation of `copulaScoreFun`. -/
@[simp, grind =]
theorem copulaScoreFun_apply (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (ν_γ : (Fin m → ℝ) → ℝ)
    (y : Fin m → ℝ) :
    copulaScoreFun f β₀ c₀ ν_γ y =
      (c₀ (cdfTransform f β₀ y))⁻¹ * ν_γ (cdfTransform f β₀ y) := (rfl)

/-- The full directional log-likelihood score `dot l(θ₀)[ν]`. -/
def directionalScoreFun (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (ν_β : EuclideanSpace ℝ (Fin p))
    (ν_γ : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) : ℝ :=
  parametricScoreFun f β₀ c₀ ν_β y + copulaScoreFun f β₀ c₀ ν_γ y

/-- Definitional unfolding of `directionalScoreFun`. -/
theorem directionalScoreFun_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (ν_β : EuclideanSpace ℝ (Fin p))
    (ν_γ : (Fin m → ℝ) → ℝ) :
    directionalScoreFun f β₀ c₀ ν_β ν_γ = fun y ↦
      parametricScoreFun f β₀ c₀ ν_β y + copulaScoreFun f β₀ c₀ ν_γ y := (rfl)

/-- Pointwise evaluation of `directionalScoreFun`. -/
@[simp, grind =]
theorem directionalScoreFun_apply (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (ν_β : EuclideanSpace ℝ (Fin p))
    (ν_γ : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ) :
    directionalScoreFun f β₀ c₀ ν_β ν_γ y =
      parametricScoreFun f β₀ c₀ ν_β y + copulaScoreFun f β₀ c₀ ν_γ y := (rfl)

/-- **Assumption A2 (Smoothness and local score dominance)**: `r > 1/2`, `c₀` lies in the
interior Hölder log-copula class `Λ^r`, `ln f_j(y; ·)` is `C²` on `B`, and on a neighborhood
`Metric.ball β₀ δ ⊆ B` of valid marginal densities, the log-joint density is a.e. score
differentiable with integrable derivative envelope `bound`. -/
def AssumptionA2 (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin p))) (r : ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
    (c₀ : (Fin m → ℝ) → ℝ) : Prop :=
  (1 / 2 : ℝ) < r ∧
    IsHolderLogCopulaDensity m r c₀ ∧
    (∀ (j : Fin m) (y : ℝ) (β : EuclideanSpace ℝ (Fin p)),
      β ∈ B → ContDiffAt ℝ 2 (fun b ↦ Real.log (f j b y)) β) ∧
    ∃ δ > (0 : ℝ), Metric.ball β₀ δ ⊆ B ∧
      (∀ b ∈ Metric.ball β₀ δ, IsMarginalDensityAt f b) ∧
      ∃ bound : (Fin m → ℝ) → ℝ, Integrable bound (jointMeasure f β₀ c₀) ∧
        ∀ᵐ y ∂jointMeasure f β₀ c₀, ∀ b ∈ Metric.ball β₀ δ,
          IsScoreDifferentiableAt f b c₀ y ∧
            ‖fderiv ℝ (fun b' ↦ logJointPDF f b' c₀ y) b‖ ≤ bound y

/-- Unfolding equivalence for `AssumptionA2`. -/
@[simp, grind =]
theorem assumptionA2_iff {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin p))} {r : ℝ} {β₀ : EuclideanSpace ℝ (Fin p)}
    {c₀ : (Fin m → ℝ) → ℝ} :
    AssumptionA2 f B r β₀ c₀ ↔
      (1 / 2 : ℝ) < r ∧
        IsHolderLogCopulaDensity m r c₀ ∧
        (∀ (j : Fin m) (y : ℝ) (β : EuclideanSpace ℝ (Fin p)),
          β ∈ B → ContDiffAt ℝ 2 (fun b ↦ Real.log (f j b y)) β) ∧
        ∃ δ > (0 : ℝ), Metric.ball β₀ δ ⊆ B ∧
          (∀ b ∈ Metric.ball β₀ δ, IsMarginalDensityAt f b) ∧
          ∃ bound : (Fin m → ℝ) → ℝ, Integrable bound (jointMeasure f β₀ c₀) ∧
            ∀ᵐ y ∂jointMeasure f β₀ c₀, ∀ b ∈ Metric.ball β₀ δ,
              IsScoreDifferentiableAt f b c₀ y ∧
                ‖fderiv ℝ (fun b' ↦ logJointPDF f b' c₀ y) b‖ ≤ bound y :=
  Iff.rfl

private lemma euclideanSpace_eq_sum_single (v : EuclideanSpace ℝ (Fin p)) :
    v = ∑ q : Fin p, v.ofLp q • EuclideanSpace.single q (1 : ℝ) := by
  ext r; simp [Pi.single_apply]

private lemma pi_eq_sum_single (u : Fin m → ℝ) :
    u = ∑ j : Fin m, u j • Pi.single j (1 : ℝ) := by
  ext k; simp [Pi.single_apply]

/-- Linear expansion of `parametricScoreFun` in terms of `componentScoreFun`. -/
theorem parametricScoreFun_eq_sum_componentScoreFun
    (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ) (β₀ : EuclideanSpace ℝ (Fin p))
    (c₀ : (Fin m → ℝ) → ℝ) (ν_β : EuclideanSpace ℝ (Fin p)) (y : Fin m → ℝ) :
    parametricScoreFun f β₀ c₀ ν_β y =
      ∑ q : Fin p, ν_β.ofLp q * componentScoreFun f β₀ c₀ q y := by
  rw [parametricScoreFun_apply]
  have hterm : ∀ j : Fin m,
      fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ ν_β +
          ((c₀ (cdfTransform f β₀ y))⁻¹ * fderiv ℝ c₀ (cdfTransform f β₀ y) (Pi.single j 1)) *
            fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ ν_β =
        ∑ q : Fin p, ν_β.ofLp q *
          (fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ (EuclideanSpace.single q 1) +
            ((c₀ (cdfTransform f β₀ y))⁻¹ * fderiv ℝ c₀ (cdfTransform f β₀ y) (Pi.single j 1)) *
              fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ (EuclideanSpace.single q 1)) := by
    intro j
    conv_lhs => rw [euclideanSpace_eq_sum_single ν_β]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [componentScoreFun_apply, Finset.mul_sum]

/-- Fréchet differentiability of `b ↦ logJointPDF f b c₀ y` at `β₀` under
`IsScoreDifferentiableAt f β₀ c₀ y`. -/
theorem hasFDerivAt_logJointPDF_wrt_beta
    (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (hdiff : IsScoreDifferentiableAt f β₀ c₀ y) :
    HasFDerivAt (fun b ↦ logJointPDF f b c₀ y)
      (∑ j : Fin m, (fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ +
        ((c₀ (cdfTransform f β₀ y))⁻¹ * fderiv ℝ c₀ (cdfTransform f β₀ y) (Pi.single j 1)) •
          fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀)) β₀ := by
  obtain ⟨hf_pos, hc_pos, hmarg, hc_diff⟩ := isScoreDifferentiableAt_iff.mp hdiff
  have hlog_eq : (fun b ↦ logJointPDF f b c₀ y) =ᶠ[𝓝 β₀]
      fun b ↦ (∑ j : Fin m, Real.log (f j b (y j))) + Real.log (c₀ (cdfTransform f b y)) := by
    have hf_ev : ∀ᶠ b in 𝓝 β₀, ∀ j : Fin m, 0 < f j b (y j) :=
      eventually_all.mpr fun j ↦
        (hmarg j).1.continuousAt.eventually (lt_mem_nhds (hf_pos j))
    have hΦ_cont : ContinuousAt (fun b ↦ cdfTransform f b y) β₀ :=
      continuousAt_pi.mpr fun j ↦ (hmarg j).2.continuousAt
    have hc_cont : ContinuousAt (fun b ↦ c₀ (cdfTransform f b y)) β₀ :=
      ContinuousAt.comp_of_eq (f := fun b ↦ cdfTransform f b y) hc_diff.continuousAt hΦ_cont rfl
    filter_upwards [hf_ev, hc_cont.eventually (lt_mem_nhds hc_pos)] with b hfb hcb
    exact logJointPDF_eq f b c₀ y hfb hcb
  have hsum : HasFDerivAt (fun b ↦ ∑ j : Fin m, Real.log (f j b (y j)))
      (∑ j : Fin m, fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀) β₀ :=
    HasFDerivAt.fun_sum fun j _ ↦ ((hmarg j).1.log (hf_pos j).ne').hasFDerivAt
  have hΦ : HasFDerivAt (fun b ↦ cdfTransform f b y)
      (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀) β₀ :=
    hasFDerivAt_pi.mpr fun j ↦ (hmarg j).2.hasFDerivAt
  have hclog := (hc_diff.hasFDerivAt.comp β₀ hΦ).log hc_pos.ne'
  have hL_eq :
      (∑ j : Fin m, fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀) +
        ((c₀ (cdfTransform f β₀ y))⁻¹ •
          ((fderiv ℝ c₀ (cdfTransform f β₀ y)).comp
            (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀))) =
      ∑ j : Fin m, (fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ +
        ((c₀ (cdfTransform f β₀ y))⁻¹ * fderiv ℝ c₀ (cdfTransform f β₀ y) (Pi.single j 1)) •
          fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀) := by
    ext ν_β
    simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    have h_pi : (ContinuousLinearMap.pi fun j ↦
          fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀) ν_β =
        ∑ j : Fin m,
          (fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ ν_β) • Pi.single j (1 : ℝ) := by
      simpa using pi_eq_sum_single
        (fun j ↦ fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ ν_β)
    rw [h_pi, map_sum]
    simp only [map_smul, smul_eq_mul, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← hL_eq]
  exact (hsum.add hclog).congr_of_eventuallyEq hlog_eq

/-- Evaluation of `fderiv ℝ (fun b ↦ logJointPDF f b c₀ y) β₀ ν_β` as `parametricScoreFun`. -/
theorem fderiv_logJointPDF_wrt_beta
    (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) (ν_β : EuclideanSpace ℝ (Fin p))
    (y : Fin m → ℝ) (hdiff : IsScoreDifferentiableAt f β₀ c₀ y) :
    fderiv ℝ (fun b ↦ logJointPDF f b c₀ y) β₀ ν_β = parametricScoreFun f β₀ c₀ ν_β y := by
  rw [(hasFDerivAt_logJointPDF_wrt_beta f β₀ c₀ y hdiff).fderiv]
  simp [parametricScoreFun_apply]

private lemma hasDerivAt_mul_continuousAt {ψ : ℝ → ℝ} (hψ : ContinuousAt ψ 0) :
    HasDerivAt (fun t : ℝ ↦ t * ψ t) (ψ 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hψ.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  simp only [slope_def_field, zero_mul, sub_zero]; field_simp [ht0]

/-- Directional derivative of `t ↦ logJointPDF f (β₀ + t • ν_β) (c₀ + t • ν_γ) y` at `t = 0`. -/
theorem hasDerivAt_logJointPDF_path
    (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (ν_β : EuclideanSpace ℝ (Fin p)) (ν_γ : (Fin m → ℝ) → ℝ) (y : Fin m → ℝ)
    (hdiff : IsScoreDifferentiableAt f β₀ c₀ y)
    (hcont : ContinuousAt ν_γ (cdfTransform f β₀ y)) :
    HasDerivAt
      (fun t : ℝ ↦ logJointPDF f (β₀ + t • ν_β) (fun u ↦ c₀ u + t * ν_γ u) y)
      (directionalScoreFun f β₀ c₀ ν_β ν_γ y) 0 := by
  obtain ⟨hf_pos, hc_pos, hmarg, hc_diff⟩ := isScoreDifferentiableAt_iff.mp hdiff
  have hpath0 : β₀ + (0 : ℝ) • ν_β = β₀ := by simp
  have hpath : HasDerivAt (fun t : ℝ ↦ β₀ + t • ν_β) ν_β 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ν_β).const_add β₀
  have hf_deriv : ∀ j : Fin m, HasDerivAt (fun t : ℝ ↦ f j (β₀ + t • ν_β) (y j))
      (fderiv ℝ (fun b ↦ f j b (y j)) β₀ ν_β) 0 := fun j ↦
    (hmarg j).1.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath hpath0.symm
  have hΦ_deriv : HasDerivAt (fun t : ℝ ↦ cdfTransform f (β₀ + t • ν_β) y)
      (fun j ↦ fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ ν_β) 0 :=
    hasDerivAt_pi.mpr fun j ↦ (hmarg j).2.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath hpath0.symm
  have hΦ_0 : cdfTransform f (β₀ + (0 : ℝ) • ν_β) y = cdfTransform f β₀ y := by simp
  have hcΦ_deriv := hc_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hΦ_deriv hΦ_0.symm
  have hν_cont : ContinuousAt (fun t : ℝ ↦ ν_γ (cdfTransform f (β₀ + t • ν_β) y)) 0 :=
    hcont.comp_of_eq hΦ_deriv.continuousAt hΦ_0
  have htν_deriv : HasDerivAt (fun t : ℝ ↦ t * ν_γ (cdfTransform f (β₀ + t • ν_β) y))
      (ν_γ (cdfTransform f β₀ y)) 0 := by
    simpa [hΦ_0] using hasDerivAt_mul_continuousAt hν_cont
  have hg_deriv : HasDerivAt
      (fun t : ℝ ↦ c₀ (cdfTransform f (β₀ + t • ν_β) y) +
        t * ν_γ (cdfTransform f (β₀ + t • ν_β) y))
      (fderiv ℝ c₀ (cdfTransform f β₀ y)
        (fun j ↦ fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ ν_β) +
          ν_γ (cdfTransform f β₀ y)) 0 :=
    hcΦ_deriv.add htν_deriv
  have hlog_eq : (fun t : ℝ ↦ logJointPDF f (β₀ + t • ν_β) (fun u ↦ c₀ u + t * ν_γ u) y) =ᶠ[𝓝 0]
      fun t ↦ (∑ j : Fin m, Real.log (f j (β₀ + t • ν_β) (y j))) +
        Real.log (c₀ (cdfTransform f (β₀ + t • ν_β) y) +
          t * ν_γ (cdfTransform f (β₀ + t • ν_β) y)) := by
    have hf_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j : Fin m, 0 < f j (β₀ + t • ν_β) (y j) :=
      eventually_all.mpr fun j ↦
        (hf_deriv j).continuousAt.eventually (lt_mem_nhds (by simpa using hf_pos j))
    have hg_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < c₀ (cdfTransform f (β₀ + t • ν_β) y) +
        t * ν_γ (cdfTransform f (β₀ + t • ν_β) y) :=
      hg_deriv.continuousAt.eventually (lt_mem_nhds (by simpa using hc_pos))
    filter_upwards [hf_ev, hg_ev] with t hft hgt
    exact logJointPDF_eq f (β₀ + t • ν_β) (fun u ↦ c₀ u + t * ν_γ u) y hft hgt
  have hsum_deriv : HasDerivAt (fun t : ℝ ↦ ∑ j : Fin m, Real.log (f j (β₀ + t • ν_β) (y j)))
      (∑ j : Fin m, fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ ν_β) 0 :=
    HasDerivAt.fun_sum fun j _ ↦
      ((hmarg j).1.log (hf_pos j).ne').hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath hpath0.symm
  have hg_0 : c₀ (cdfTransform f (β₀ + (0 : ℝ) • ν_β) y) +
      (0 : ℝ) * ν_γ (cdfTransform f (β₀ + (0 : ℝ) • ν_β) y) = c₀ (cdfTransform f β₀ y) := by simp
  have hclog_deriv : HasDerivAt
      (fun t : ℝ ↦ Real.log (c₀ (cdfTransform f (β₀ + t • ν_β) y) +
        t * ν_γ (cdfTransform f (β₀ + t • ν_β) y)))
      ((fderiv ℝ c₀ (cdfTransform f β₀ y)
        (fun j ↦ fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ ν_β) +
          ν_γ (cdfTransform f β₀ y)) / c₀ (cdfTransform f β₀ y)) 0 := by
    simpa only [hg_0] using hg_deriv.log (by rw [hg_0]; exact hc_pos.ne')
  have hval :
      (∑ j : Fin m, fderiv ℝ (fun b ↦ Real.log (f j b (y j))) β₀ ν_β) +
        (fderiv ℝ c₀ (cdfTransform f β₀ y)
          (fun j ↦ fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ ν_β) +
            ν_γ (cdfTransform f β₀ y)) / c₀ (cdfTransform f β₀ y) =
      directionalScoreFun f β₀ c₀ ν_β ν_γ y := by
    rw [pi_eq_sum_single (fun j ↦ fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ ν_β), map_sum]
    simp only [map_smul, smul_eq_mul, directionalScoreFun_apply, parametricScoreFun_apply,
      copulaScoreFun_apply, div_eq_inv_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_add]
    have hswap :
        (∑ j : Fin m, (c₀ (cdfTransform f β₀ y))⁻¹ *
            (fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ ν_β *
              fderiv ℝ c₀ (cdfTransform f β₀ y) (Pi.single j 1))) =
          ∑ j : Fin m, (c₀ (cdfTransform f β₀ y))⁻¹ *
            fderiv ℝ c₀ (cdfTransform f β₀ y) (Pi.single j 1) *
            fderiv ℝ (fun b ↦ marginalCDF f b j (y j)) β₀ ν_β :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap]; ring
  exact ((hsum_deriv.add hclog_deriv).congr_of_eventuallyEq hlog_eq).congr_deriv hval

/-- Under Assumptions A1 and A2, each marginal score component has mean zero under
`jointMeasure f β₀ c₀`. -/
theorem integral_componentScoreFun_eq_zero
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin p))} {Γ : Set ((Fin m → ℝ) → ℝ)} {r : ℝ}
    {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    (hA1 : AssumptionA1 f B Γ β₀ c₀) (hA2 : AssumptionA2 f B r β₀ c₀)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))
    (q : Fin p) :
    ∫ y, componentScoreFun f β₀ c₀ q y ∂jointMeasure f β₀ c₀ = 0 := by
  obtain ⟨_, _, hc₀_Γ, _, hc₀_cop, hlog₀_int, hmax⟩ := assumptionA1_iff.mp hA1
  obtain ⟨_, _, _, δ, hδ_pos, hδ_sub, hδ_marg, bound, hbound_int, hbound_ae⟩ :=
    assumptionA2_iff.mp hA2
  let P₀ := jointMeasure f β₀ c₀
  let e_q : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single q 1
  have he_norm : ‖e_q‖ = 1 := by simp [e_q, PiLp.norm_single]
  have hball_sub : ∀ t ∈ Metric.ball (0 : ℝ) δ, β₀ + t • e_q ∈ Metric.ball β₀ δ := by
    intro t ht
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he_norm, mul_one]
    simpa [Real.norm_eq_abs] using ht
  let F : ℝ → (Fin m → ℝ) → ℝ := fun t y ↦ logJointPDF f (β₀ + t • e_q) c₀ y
  let F' : ℝ → (Fin m → ℝ) → ℝ :=
    fun t y ↦ fderiv ℝ (fun b' ↦ logJointPDF f b' c₀ y) (β₀ + t • e_q) e_q
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) P₀ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
    have hb := hball_sub t ht
    exact (hmax _ (hδ_sub hb) c₀ hc₀_Γ (hδ_marg _ hb) hc₀_cop).1.aestronglyMeasurable
  have hF_int : Integrable (F 0) P₀ := by
    have hF0 : F 0 = logJointPDF f β₀ c₀ := by ext y; simp [F]
    rw [hF0]; exact hlog₀_int
  have hF'_ae_eq : F' 0 =ᵐ[P₀] componentScoreFun f β₀ c₀ q := by
    filter_upwards [hbound_ae] with y hy
    have hdiff := (hy β₀ (Metric.mem_ball_self hδ_pos)).1
    have hfderiv := fderiv_logJointPDF_wrt_beta f β₀ c₀ e_q y hdiff
    have hsum := parametricScoreFun_eq_sum_componentScoreFun f β₀ c₀ e_q y
    simp only [F', zero_smul, add_zero, hfderiv, hsum]
    rw [Finset.sum_eq_single q]
    · simp [e_q]
    · intro r _ hrq; simp [e_q, hrq]
    · intro hq; exact False.elim (hq (Finset.mem_univ q))
  have hF'_meas : AEStronglyMeasurable (F' 0) P₀ :=
    (hf_mem q).aestronglyMeasurable.congr hF'_ae_eq.symm
  have h_bound : ∀ᵐ y ∂P₀, ∀ t ∈ Metric.ball (0 : ℝ) δ, ‖F' t y‖ ≤ bound y := by
    filter_upwards [hbound_ae] with y hy t ht
    have hle := (hy _ (hball_sub t ht)).2
    have hop := (fderiv ℝ (fun b' ↦ logJointPDF f b' c₀ y) (β₀ + t • e_q)).le_opNorm e_q
    rw [he_norm, mul_one] at hop; exact hop.trans hle
  have h_diff : ∀ᵐ y ∂P₀, ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivAt (fun s ↦ F s y) (F' t y) t := by
    filter_upwards [hbound_ae] with y hy t ht
    have hdiff := (hy _ (hball_sub t ht)).1
    have hfd := (hasFDerivAt_logJointPDF_wrt_beta f (β₀ + t • e_q) c₀ y hdiff).differentiableAt
      |>.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ ↦ β₀ + s • e_q) e_q t := by
      simpa using ((hasDerivAt_id t).smul_const e_q).const_add β₀
    exact hfd.comp_hasDerivAt t hline
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) hδ_pos) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have hlocmax : IsLocalMax (fun t : ℝ ↦ ∫ y, F t y ∂P₀) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
    have hb := hball_sub t ht
    simpa [F, P₀] using (hmax _ (hδ_sub hb) c₀ hc₀_Γ (hδ_marg _ hb) hc₀_cop).2.1
  exact (integral_congr_ae hF'_ae_eq).symm.trans (hlocmax.hasDerivAt_eq_zero hderiv)

/-- Copula nuisance tangent condition: `g` is integrable on `[0, 1]^m` with zero conditional
marginal integrals along every coordinate slice. -/
def IsCopulaTangentDensity (m : ℕ) (g : (Fin m → ℝ) → ℝ) : Prop :=
  Integrable g (unitCubeMeasure (Fin m)) ∧
    ∀ ℓ : Fin m, ∀ᵐ t ∂unitUniformMeasure,
      ∫ w, g (splitInsert ℓ t w) ∂unitCubeMeasure {j : Fin m // j ≠ ℓ} = 0

/-- Unfolding equivalence for `IsCopulaTangentDensity`. -/
@[simp, grind =]
theorem isCopulaTangentDensity_iff {g : (Fin m → ℝ) → ℝ} :
    IsCopulaTangentDensity m g ↔
      Integrable g (unitCubeMeasure (Fin m)) ∧
        ∀ ℓ : Fin m, ∀ᵐ t ∂unitUniformMeasure,
          ∫ w, g (splitInsert ℓ t w) ∂unitCubeMeasure {j : Fin m // j ≠ ℓ} = 0 :=
  Iff.rfl

private def equivSplitInsert (ℓ : Fin m) :
    ℝ × ({j : Fin m // j ≠ ℓ} → ℝ) ≃ᵐ (Fin m → ℝ) where
  toFun p := splitInsert ℓ p.1 p.2
  invFun f := (f ℓ, fun j ↦ f j.1)
  left_inv p := Prod.ext (splitInsert_self ℓ p.1 p.2)
    (funext fun j ↦ splitInsert_of_ne ℓ p.1 p.2 j.2)
  right_inv f := funext fun j ↦ by
    rcases eq_or_ne j ℓ with rfl | hj
    · simp
    · simp [splitInsert_of_ne ℓ _ _ hj]
  measurable_toFun := measurable_splitInsert ℓ
  measurable_invFun :=
    (measurable_pi_apply ℓ).prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.1)

private lemma measurePreserving_splitInsert (ℓ : Fin m) :
    MeasurePreserving (equivSplitInsert ℓ)
      (unitUniformMeasure.prod (unitCubeMeasure {j : Fin m // j ≠ ℓ}))
      (unitCubeMeasure (Fin m)) := by
  have hmp0 := TauCeti.measurePreserving_piSplitAt (fun _ : Fin m ↦ unitUniformMeasure) ℓ
  have hmp1 : MeasurePreserving (equivSplitInsert ℓ).symm (unitCubeMeasure (Fin m))
      (unitUniformMeasure.prod (unitCubeMeasure {j : Fin m // j ≠ ℓ})) := by
    refine ⟨(equivSplitInsert ℓ).symm.measurable, ?_⟩
    rw [unitCubeMeasure_eq_pi_unitUniformMeasure (Fin m),
      unitCubeMeasure_eq_pi_unitUniformMeasure {j : Fin m // j ≠ ℓ}]
    exact hmp0.map_eq
  exact hmp1.symm

/-- The zero function satisfies `IsCopulaTangentDensity`. -/
theorem isCopulaTangentDensity_zero (m : ℕ) : IsCopulaTangentDensity m 0 :=
  ⟨integrable_zero _ _ _, fun _ ↦ ae_of_all _ fun _ ↦ by simp⟩

/-- Closure of `IsCopulaTangentDensity` under addition. -/
theorem isCopulaTangentDensity_add {g₁ g₂ : (Fin m → ℝ) → ℝ}
    (hg₁ : IsCopulaTangentDensity m g₁) (hg₂ : IsCopulaTangentDensity m g₂) :
    IsCopulaTangentDensity m (g₁ + g₂) := by
  refine ⟨hg₁.1.add hg₂.1, fun ℓ ↦ ?_⟩
  have hmp := measurePreserving_splitInsert ℓ
  have h1 : Integrable (fun p : ℝ × ({j : Fin m // j ≠ ℓ} → ℝ) ↦ g₁ (splitInsert ℓ p.1 p.2))
      (unitUniformMeasure.prod (unitCubeMeasure {j : Fin m // j ≠ ℓ})) :=
    hmp.integrable_comp_of_integrable hg₁.1
  have h2 : Integrable (fun p : ℝ × ({j : Fin m // j ≠ ℓ} → ℝ) ↦ g₂ (splitInsert ℓ p.1 p.2))
      (unitUniformMeasure.prod (unitCubeMeasure {j : Fin m // j ≠ ℓ})) :=
    hmp.integrable_comp_of_integrable hg₂.1
  filter_upwards [hg₁.2 ℓ, hg₂.2 ℓ, h1.prod_right_ae, h2.prod_right_ae] with t ht1 ht2 hi1 hi2
  change ∫ w, (g₁ (splitInsert ℓ t w) + g₂ (splitInsert ℓ t w))
    ∂unitCubeMeasure {j : Fin m // j ≠ ℓ} = 0
  rw [integral_add hi1 hi2, ht1, ht2, add_zero]

/-- Closure of `IsCopulaTangentDensity` under scalar multiplication. -/
theorem isCopulaTangentDensity_smul (a : ℝ) {g : (Fin m → ℝ) → ℝ}
    (hg : IsCopulaTangentDensity m g) :
    IsCopulaTangentDensity m (a • g) := by
  refine ⟨hg.1.smul a, fun ℓ ↦ ?_⟩
  filter_upwards [hg.2 ℓ] with t ht
  change ∫ w, a • g (splitInsert ℓ t w) ∂unitCubeMeasure {j : Fin m // j ≠ ℓ} = 0
  rw [integral_smul, ht, smul_zero]

/-- Closure of `IsCopulaTangentDensity` under negation. -/
theorem isCopulaTangentDensity_neg {g : (Fin m → ℝ) → ℝ}
    (hg : IsCopulaTangentDensity m g) :
    IsCopulaTangentDensity m (-g) := by
  simpa only [neg_one_smul] using isCopulaTangentDensity_smul (-1 : ℝ) hg

/-- Difference of two multivariate copula densities lies in `IsCopulaTangentDensity`. -/
theorem isCopulaTangentDensity_sub {c₁ c₂ : (Fin m → ℝ) → ℝ}
    (hc₁ : ProbabilityTheory.IsMultivariateCopulaDensity m c₁)
    (hc₂ : ProbabilityTheory.IsMultivariateCopulaDensity m c₂) :
    IsCopulaTangentDensity m (fun u ↦ c₁ u - c₂ u) := by
  refine ⟨hc₁.integrable.sub hc₂.integrable, fun ℓ ↦ ?_⟩
  have hmp := measurePreserving_splitInsert ℓ
  have h1 : Integrable (fun p : ℝ × ({j : Fin m // j ≠ ℓ} → ℝ) ↦ c₁ (splitInsert ℓ p.1 p.2))
      (unitUniformMeasure.prod (unitCubeMeasure {j : Fin m // j ≠ ℓ})) :=
    hmp.integrable_comp_of_integrable hc₁.integrable
  have h2 : Integrable (fun p : ℝ × ({j : Fin m // j ≠ ℓ} → ℝ) ↦ c₂ (splitInsert ℓ p.1 p.2))
      (unitUniformMeasure.prod (unitCubeMeasure {j : Fin m // j ≠ ℓ})) :=
    hmp.integrable_comp_of_integrable hc₂.integrable
  filter_upwards [hc₁.ae_marginal_integral_eq_one ℓ, hc₂.ae_marginal_integral_eq_one ℓ,
    h1.prod_right_ae, h2.prod_right_ae] with t ht1 ht2 hi1 hi2
  rw [integral_sub hi1 hi2, ht1, ht2, sub_self]

/-- Any `IsCopulaTangentDensity` on `[0, 1]^m` (`m ≥ 1`) integrates to `0` over
`unitCubeMeasure (Fin m)`. -/
theorem integral_eq_zero_of_isCopulaTangentDensity [NeZero m] {g : (Fin m → ℝ) → ℝ}
    (hg : IsCopulaTangentDensity m g) :
    ∫ u, g u ∂unitCubeMeasure (Fin m) = 0 := by
  let ℓ₀ : Fin m := ⟨0, NeZero.pos m⟩
  have hmp := measurePreserving_splitInsert ℓ₀
  have hint_prod : Integrable (fun p : ℝ × ({j : Fin m // j ≠ ℓ₀} → ℝ) ↦
      g (splitInsert ℓ₀ p.1 p.2))
      (unitUniformMeasure.prod (unitCubeMeasure {j : Fin m // j ≠ ℓ₀})) :=
    hmp.integrable_comp_of_integrable hg.1
  rw [← hmp.integral_comp' g]
  change ∫ p : ℝ × ({j : Fin m // j ≠ ℓ₀} → ℝ), g (splitInsert ℓ₀ p.1 p.2)
    ∂(unitUniformMeasure.prod (unitCubeMeasure {j : Fin m // j ≠ ℓ₀})) = 0
  rw [integral_prod _ hint_prod]
  exact integral_eq_zero_of_ae (hg.2 ℓ₀)

/-- The `q`-th parametric score component embedded in `Lp ℝ 2 (jointMeasure f β₀ c₀)`. -/
def targetScoreLp (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))
    (q : Fin p) : Lp ℝ 2 (jointMeasure f β₀ c₀) :=
  (hf_mem q).toLp (componentScoreFun f β₀ c₀ q)

/-- Definitional unfolding of `targetScoreLp`. -/
theorem targetScoreLp_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)) :
    targetScoreLp f β₀ c₀ hf_mem = fun q ↦ (hf_mem q).toLp (componentScoreFun f β₀ c₀ q) := (rfl)

/-- Almost-everywhere representative of `targetScoreLp`. -/
theorem targetScoreLp_coeFn (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))
    (q : Fin p) :
    targetScoreLp f β₀ c₀ hf_mem q =ᵐ[jointMeasure f β₀ c₀] componentScoreFun f β₀ c₀ q :=
  (hf_mem q).coeFn_toLp

/-- Submodule of `Lp ℝ 2 (jointMeasure f β₀ c₀)` generated by copula tangent scores
`copulaScoreFun f β₀ c₀ g` for `IsCopulaTangentDensity m g`. -/
def copulaTangentSubmodule (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) :
    Submodule ℝ (Lp ℝ 2 (jointMeasure f β₀ c₀)) where
  carrier := {ξ | ∃ (g : (Fin m → ℝ) → ℝ) (_ : IsCopulaTangentDensity m g)
    (h : MemLp (copulaScoreFun f β₀ c₀ g) 2 (jointMeasure f β₀ c₀)),
    ξ = h.toLp (copulaScoreFun f β₀ c₀ g)}
  zero_mem' := by
    have h0 : copulaScoreFun f β₀ c₀ 0 = 0 := by ext y; simp [copulaScoreFun_apply]
    have hmem : MemLp (copulaScoreFun f β₀ c₀ 0) 2 (jointMeasure f β₀ c₀) := by
      rw [h0]; exact MemLp.zero
    refine ⟨0, isCopulaTangentDensity_zero m, hmem, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 (jointMeasure f β₀ c₀), hmem.coeFn_toLp] with y hz h1
    rw [hz, h1, h0]
  add_mem' {ξ₁ ξ₂} hξ₁ hξ₂ := by
    rcases hξ₁ with ⟨g₁, hg₁, hm₁, rfl⟩
    rcases hξ₂ with ⟨g₂, hg₂, hm₂, rfl⟩
    have hadd_eq : copulaScoreFun f β₀ c₀ (g₁ + g₂) =
        copulaScoreFun f β₀ c₀ g₁ + copulaScoreFun f β₀ c₀ g₂ := by
      ext y; simp only [copulaScoreFun_apply, Pi.add_apply, mul_add]
    have hm : MemLp (copulaScoreFun f β₀ c₀ (g₁ + g₂)) 2 (jointMeasure f β₀ c₀) := by
      rw [hadd_eq]; exact hm₁.add hm₂
    refine ⟨g₁ + g₂, isCopulaTangentDensity_add hg₁ hg₂, hm, Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_add (hm₁.toLp _) (hm₂.toLp _), hm₁.coeFn_toLp, hm₂.coeFn_toLp,
      hm.coeFn_toLp] with y ha h1 h2 h12
    rw [ha, Pi.add_apply, h1, h2, h12, hadd_eq, Pi.add_apply]
  smul_mem' a {ξ} hξ := by
    rcases hξ with ⟨g, hg, hm, rfl⟩
    have hsmul_eq : copulaScoreFun f β₀ c₀ (a • g) = a • copulaScoreFun f β₀ c₀ g := by
      ext y; simp only [copulaScoreFun_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hm' : MemLp (copulaScoreFun f β₀ c₀ (a • g)) 2 (jointMeasure f β₀ c₀) := by
      rw [hsmul_eq]; exact hm.const_smul a
    refine ⟨a • g, isCopulaTangentDensity_smul a hg, hm', Lp.ext ?_⟩
    filter_upwards [Lp.coeFn_smul a (hm.toLp _), hm.coeFn_toLp, hm'.coeFn_toLp] with y hs h1 h12
    rw [hs, Pi.smul_apply, h1, h12, hsmul_eq, Pi.smul_apply]

/-- Membership characterization for `copulaTangentSubmodule`. -/
@[simp, grind =]
theorem mem_copulaTangentSubmodule_iff {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    {ξ : Lp ℝ 2 (jointMeasure f β₀ c₀)} :
    ξ ∈ copulaTangentSubmodule f β₀ c₀ ↔
      ∃ (g : (Fin m → ℝ) → ℝ) (_ : IsCopulaTangentDensity m g)
        (h : MemLp (copulaScoreFun f β₀ c₀ g) 2 (jointMeasure f β₀ c₀)),
        ξ = h.toLp (copulaScoreFun f β₀ c₀ g) := Iff.rfl

/-- The closed copula nuisance tangent space in `Lp ℝ 2 (jointMeasure f β₀ c₀)`. -/
def copulaNuisanceSpace (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) :
    Submodule ℝ (Lp ℝ 2 (jointMeasure f β₀ c₀)) :=
  Submodule.topologicalClosure (copulaTangentSubmodule f β₀ c₀)

/-- Definitional unfolding of `copulaNuisanceSpace`. -/
theorem copulaNuisanceSpace_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) :
    copulaNuisanceSpace f β₀ c₀ =
      Submodule.topologicalClosure (copulaTangentSubmodule f β₀ c₀) := (rfl)

/-- `copulaNuisanceSpace` is a closed subspace of `Lp ℝ 2 (jointMeasure f β₀ c₀)`. -/
theorem isClosed_copulaNuisanceSpace (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) :
    IsClosed (copulaNuisanceSpace f β₀ c₀ : Set (Lp ℝ 2 (jointMeasure f β₀ c₀))) :=
  Submodule.isClosed_topologicalClosure _

/-- `copulaNuisanceSpace` is complete as a closed Hilbert subspace. -/
instance instCompleteSpaceCopulaNuisanceSpace (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) :
    CompleteSpace (copulaNuisanceSpace f β₀ c₀) :=
  (isClosed_copulaNuisanceSpace f β₀ c₀).completeSpace_coe

/-- `copulaNuisanceSpace` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionCopulaNuisanceSpace
    (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) :
    (copulaNuisanceSpace f β₀ c₀).HasOrthogonalProjection :=
  inferInstance

/-- The full Fisher tangent space `span(range targetScoreLp) ⊔ copulaNuisanceSpace` closure in
`Lp ℝ 2 (jointMeasure f β₀ c₀)`. -/
def fisherTangentSpace (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)) :
    Submodule ℝ (Lp ℝ 2 (jointMeasure f β₀ c₀)) :=
  Submodule.topologicalClosure
    (Submodule.span ℝ (Set.range (targetScoreLp f β₀ c₀ hf_mem)) ⊔ copulaNuisanceSpace f β₀ c₀)

/-- Definitional unfolding of `fisherTangentSpace`. -/
theorem fisherTangentSpace_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)) :
    fisherTangentSpace f β₀ c₀ hf_mem =
      Submodule.topologicalClosure
        (Submodule.span ℝ (Set.range (targetScoreLp f β₀ c₀ hf_mem)) ⊔
          copulaNuisanceSpace f β₀ c₀) := (rfl)

/-- `fisherTangentSpace` is a closed subspace of `Lp ℝ 2 (jointMeasure f β₀ c₀)`. -/
theorem isClosed_fisherTangentSpace (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)) :
    IsClosed (fisherTangentSpace f β₀ c₀ hf_mem : Set (Lp ℝ 2 (jointMeasure f β₀ c₀))) :=
  Submodule.isClosed_topologicalClosure _

/-- `fisherTangentSpace` is complete as a closed Hilbert subspace. -/
instance instCompleteSpaceFisherTangentSpace (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)) :
    CompleteSpace (fisherTangentSpace f β₀ c₀ hf_mem) :=
  (isClosed_fisherTangentSpace f β₀ c₀ hf_mem).completeSpace_coe

/-- `fisherTangentSpace` admits an orthogonal projection. -/
instance instHasOrthogonalProjectionFisherTangentSpace
    (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)) :
    (fisherTangentSpace f β₀ c₀ hf_mem).HasOrthogonalProjection :=
  inferInstance

/-- When `m ≥ 1`, `f` gives marginal densities at `β₀`, and `c₀ > 0` a.e. on `[0, 1]^m`, every
element of `copulaNuisanceSpace f β₀ c₀` has mean zero under `jointMeasure f β₀ c₀`. -/
theorem copulaNuisanceSpace_le_zeroMeanL2 [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    (hf : IsMarginalDensityAt f β₀) (hc₀ : ProbabilityTheory.IsMultivariateCopulaDensity m c₀)
    (hc₀_pos : ∀ᵐ u ∂unitCubeMeasure (Fin m), 0 < c₀ u)
    [IsFiniteMeasure (jointMeasure f β₀ c₀)] :
    copulaNuisanceSpace f β₀ c₀ ≤ MeasureTheory.zeroMeanL2 (jointMeasure f β₀ c₀) := by
  refine Submodule.topologicalClosure_minimal _ ?_
    (MeasureTheory.isClosed_zeroMeanL2 (jointMeasure f β₀ c₀))
  rintro ξ hξ
  obtain ⟨g, hg, hm, rfl⟩ := mem_copulaTangentSubmodule_iff.mp hξ
  rw [MeasureTheory.mem_zeroMeanL2_iff, integral_congr_ae hm.coeFn_toLp]
  have hmeas_u : AEStronglyMeasurable (fun u ↦ (c₀ u)⁻¹ * g u) (unitCubeMeasure (Fin m)) :=
    (hc₀.integrable.aemeasurable.inv.mul hg.1.aemeasurable).aestronglyMeasurable
  have hac : hc₀.measure ≪ unitCubeMeasure (Fin m) := by
    rw [ProbabilityTheory.IsMultivariateCopulaDensity.measure_def]
    exact withDensity_absolutelyContinuous _ _
  have hmeas_c : AEStronglyMeasurable (fun u ↦ (c₀ u)⁻¹ * g u) hc₀.measure :=
    hmeas_u.mono_ac hac
  calc ∫ y, copulaScoreFun f β₀ c₀ g y ∂jointMeasure f β₀ c₀
      = ∫ u, (c₀ u)⁻¹ * g u ∂((jointMeasure f β₀ c₀).map (cdfTransform f β₀)) :=
        (integral_map (measurable_cdfTransform f β₀).aemeasurable
          (map_cdfTransform_jointMeasure hf hc₀ ▸ hmeas_c)).symm
    _ = ∫ u, (c₀ u)⁻¹ * g u ∂hc₀.measure := by rw [map_cdfTransform_jointMeasure hf hc₀]
    _ = ∫ u, c₀ u * ((c₀ u)⁻¹ * g u) ∂unitCubeMeasure (Fin m) := hc₀.integral_measure _
    _ = ∫ u, g u ∂unitCubeMeasure (Fin m) := by
        refine integral_congr_ae ?_
        filter_upwards [hc₀_pos] with u hu
        rw [← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
    _ = 0 := integral_eq_zero_of_isCopulaTangentDensity hg

/-- Every `targetScoreLp f β₀ c₀ hf_mem q` lies in `zeroMeanL2 (jointMeasure f β₀ c₀)` under
Assumptions A1 and A2. -/
theorem targetScoreLp_mem_zeroMeanL2
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin p))} {Γ : Set ((Fin m → ℝ) → ℝ)} {r : ℝ}
    {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    (hA1 : AssumptionA1 f B Γ β₀ c₀) (hA2 : AssumptionA2 f B r β₀ c₀)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))
    [IsFiniteMeasure (jointMeasure f β₀ c₀)] (q : Fin p) :
    targetScoreLp f β₀ c₀ hf_mem q ∈ MeasureTheory.zeroMeanL2 (jointMeasure f β₀ c₀) := by
  rw [MeasureTheory.mem_zeroMeanL2_iff, integral_congr_ae (targetScoreLp_coeFn f β₀ c₀ hf_mem q)]
  exact integral_componentScoreFun_eq_zero hA1 hA2 hf_mem q

/-- The Fisher information inner product on `Lp ℝ 2 (jointMeasure f β₀ c₀)`. -/
def fisherInner (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (ξ₁ ξ₂ : Lp ℝ 2 (jointMeasure f β₀ c₀)) : ℝ :=
  ⟪ξ₁, ξ₂⟫_ℝ

/-- Definitional unfolding of `fisherInner`. -/
theorem fisherInner_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) :
    fisherInner f β₀ c₀ = fun ξ₁ ξ₂ ↦ ⟪ξ₁, ξ₂⟫_ℝ := (rfl)

/-- Pointwise evaluation of `fisherInner`. -/
@[simp, grind =]
theorem fisherInner_apply (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (ξ₁ ξ₂ : Lp ℝ 2 (jointMeasure f β₀ c₀)) :
    fisherInner f β₀ c₀ ξ₁ ξ₂ = ⟪ξ₁, ξ₂⟫_ℝ := (rfl)

/-- The Fisher information norm on `Lp ℝ 2 (jointMeasure f β₀ c₀)`. -/
def fisherNorm (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (ξ : Lp ℝ 2 (jointMeasure f β₀ c₀)) : ℝ :=
  ‖ξ‖

/-- Definitional unfolding of `fisherNorm`. -/
theorem fisherNorm_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ) :
    fisherNorm f β₀ c₀ = fun ξ ↦ ‖ξ‖ := (rfl)

/-- Pointwise evaluation of `fisherNorm`. -/
@[simp, grind =]
theorem fisherNorm_apply (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (ξ : Lp ℝ 2 (jointMeasure f β₀ c₀)) :
    fisherNorm f β₀ c₀ ξ = ‖ξ‖ := (rfl)

/-- Integral formula for `fisherInner` under `jointMeasure f β₀ c₀`. -/
theorem fisherInner_eq_integral (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (ξ₁ ξ₂ : Lp ℝ 2 (jointMeasure f β₀ c₀)) :
    fisherInner f β₀ c₀ ξ₁ ξ₂ = ∫ y, ξ₁ y * ξ₂ y ∂jointMeasure f β₀ c₀ := by
  rw [fisherInner_apply, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm])

/-- Squared Fisher norm identity `fisherNorm f β₀ c₀ ξ ^ 2 = ∫ y, ξ y ^ 2 ∂jointMeasure f β₀ c₀`.
-/
theorem fisherNorm_sq_eq (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (ξ : Lp ℝ 2 (jointMeasure f β₀ c₀)) :
    fisherNorm f β₀ c₀ ξ ^ 2 = ∫ y, ξ y ^ 2 ∂jointMeasure f β₀ c₀ := by
  rw [fisherNorm_apply, ← real_inner_self_eq_norm_sq, ← fisherInner_apply f β₀ c₀,
    fisherInner_eq_integral]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sq])

end ScoreCalculusAndHilbertSpace

/-! ### 4. Assumptions A3 and A4 -/

section AssumptionsA3A4

variable {m p : ℕ}

/-- **Assumption A3 (Nonsingular efficient information)**: the efficient Fisher information matrix
`efficientInfoMatrix P₀ (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem)` is strictly
positive definite. -/
def AssumptionA3 (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)) : Prop :=
  (MeasureTheory.efficientInfoMatrix (jointMeasure f β₀ c₀)
    (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem)).PosDef

/-- Unfolding equivalence for `AssumptionA3`. -/
@[simp, grind =]
theorem assumptionA3_iff {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    {hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)} :
    AssumptionA3 f β₀ c₀ hf_mem ↔
      (MeasureTheory.efficientInfoMatrix (jointMeasure f β₀ c₀)
        (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem)).PosDef := Iff.rfl

/-- The Riesz representer `ν*` of `β ↦ ⟪v, β⟫` in the Fisher tangent space, expressed via
`MeasureTheory.partitionedCanonicalGradient`. -/
def rieszScoreRep (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))
    (v : EuclideanSpace ℝ (Fin p)) : Lp ℝ 2 (jointMeasure f β₀ c₀) :=
  ∑ q : Fin p, v.ofLp q •
    MeasureTheory.partitionedCanonicalGradient (jointMeasure f β₀ c₀)
      (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem) q

/-- Definitional unfolding of `rieszScoreRep`. -/
theorem rieszScoreRep_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)) :
    rieszScoreRep f β₀ c₀ hf_mem = fun v ↦
      ∑ q : Fin p, v.ofLp q •
        MeasureTheory.partitionedCanonicalGradient (jointMeasure f β₀ c₀)
          (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem) q := (rfl)

/-- Pointwise evaluation of `rieszScoreRep`. -/
@[simp, grind =]
theorem rieszScoreRep_apply (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))
    (v : EuclideanSpace ℝ (Fin p)) :
    rieszScoreRep f β₀ c₀ hf_mem v =
      ∑ q : Fin p, v.ofLp q •
        MeasureTheory.partitionedCanonicalGradient (jointMeasure f β₀ c₀)
          (copulaNuisanceSpace f β₀ c₀) (targetScoreLp f β₀ c₀ hf_mem) q := (rfl)

/-- The Riesz representer `rieszScoreRep f β₀ c₀ hf_mem v` lies in `fisherTangentSpace`. -/
theorem rieszScoreRep_mem_fisherTangentSpace
    (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))
    (v : EuclideanSpace ℝ (Fin p)) :
    rieszScoreRep f β₀ c₀ hf_mem v ∈ fisherTangentSpace f β₀ c₀ hf_mem := by
  rw [rieszScoreRep_apply]
  refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
  rw [MeasureTheory.partitionedCanonicalGradient_apply]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  rw [MeasureTheory.efficientScore_apply, fisherTangentSpace_def]
  refine Submodule.le_topologicalClosure _ ?_
  refine Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩)) ?_
  exact Submodule.mem_sup_right (Submodule.starProjection_apply_mem _ _)

/-- The empirical average log-likelihood `(1/N) ∑_{i=1}^N ln h(Y_i; β, c)`. -/
def empLogLik (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (N : ℕ) (Y : Fin N → Fin m → ℝ) (β : EuclideanSpace ℝ (Fin p)) (c : (Fin m → ℝ) → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, logJointPDF f β c (Y i)

/-- Definitional unfolding of `empLogLik`. -/
theorem empLogLik_def (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ) (N : ℕ) :
    empLogLik f N = fun Y β c ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, logJointPDF f β c (Y i) := (rfl)

/-- Pointwise evaluation of `empLogLik`. -/
@[simp, grind =]
theorem empLogLik_apply (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (N : ℕ) (Y : Fin N → Fin m → ℝ) (β : EuclideanSpace ℝ (Fin p)) (c : (Fin m → ℝ) → ℝ) :
    empLogLik f N Y β c = (N : ℝ)⁻¹ * ∑ i : Fin N, logJointPDF f β c (Y i) := (rfl)

/-- **Assumption A4 (Sieve MLE rate, Riesz projection approximation, and quadratic Taylor
expansion)**: for i.i.d. observations `Y N i ~ P₀ := jointMeasure f β₀ c₀` and estimator
`(βHat, cHat)` with score-embedded discrepancy `thetaDiffLp N ω`, (A) `‖thetaDiffLp N‖ = O_P(δ N)`
with `N^{1/2} δ N^w → 0` (`w > 1`); (B) every Riesz representer `rieszScoreRep f β₀ c₀ hf_mem v`
is approximated by sieve directions `(projβ N, projγ N)` at rate `o(N^{-1/2} (δ N)⁻¹)`; and
(C) along perturbations `± ε N (projβ N, projγ N)` (`N^{1/2} ε N → 0`), the sieve MLE satisfies
near-optimality and quadratic log-likelihood expansion up to `o_P(N^{-1/2} ε N)`. -/
def AssumptionA4 {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ)
    (β₀ : EuclideanSpace ℝ (Fin p)) (c₀ : (Fin m → ℝ) → ℝ)
    (hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀))
    (P : ∀ N, Measure (Ω N)) (Y : ∀ N, Fin N → Ω N → Fin m → ℝ)
    (βHat : ∀ N, Ω N → EuclideanSpace ℝ (Fin p))
    (cHat : ∀ N, Ω N → (Fin m → ℝ) → ℝ) (δ : ℕ → ℝ) : Prop :=
  (∀ N, ProbabilityTheory.iIndepFun (Y N) (P N)) ∧
    (∀ N (i : Fin N), ProbabilityTheory.HasLaw (Y N i) (jointMeasure f β₀ c₀) (P N)) ∧
    (∀ N, AEMeasurable (βHat N) (P N)) ∧
    (∀ (N : ℕ) (ω : Ω N), ProbabilityTheory.IsMultivariateCopulaDensity m (cHat N ω)) ∧
    ∃ hcHat_mem : ∀ (N : ℕ) (ω : Ω N),
        MemLp (copulaScoreFun f β₀ c₀ (fun u ↦ cHat N ω u - c₀ u)) 2 (jointMeasure f β₀ c₀),
      let thetaDiffLp : ∀ N, Ω N → Lp ℝ 2 (jointMeasure f β₀ c₀) := fun N ω ↦
        (∑ q : Fin p, (βHat N ω - β₀).ofLp q • targetScoreLp f β₀ c₀ hf_mem q) +
          (hcHat_mem N ω).toLp (copulaScoreFun f β₀ c₀ (fun u ↦ cHat N ω u - c₀ u))
      (∀ N, AEMeasurable (fun ω ↦ ‖thetaDiffLp N ω‖) (P N)) ∧
        (∃ w > (1 : ℝ), (∀ N, 0 < δ N) ∧
          Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) * δ N ^ w) atTop (𝓝 0) ∧
          ∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ᶠ N in atTop,
            (P N).real {ω | M * δ N ≤ ‖thetaDiffLp N ω‖} < ε) ∧
        ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧
          Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) * ε N) atTop (𝓝 0) ∧
          ∀ v : EuclideanSpace ℝ (Fin p),
            ∃ (projβ : ℕ → EuclideanSpace ℝ (Fin p)) (projγ : ℕ → (Fin m → ℝ) → ℝ),
              (∀ N, IsCopulaTangentDensity m (projγ N)) ∧
              ∃ hproj_mem : ∀ N,
                  MemLp (copulaScoreFun f β₀ c₀ (projγ N)) 2 (jointMeasure f β₀ c₀),
                let projScore : ℕ → Lp ℝ 2 (jointMeasure f β₀ c₀) := fun N ↦
                  (∑ q : Fin p, (projβ N).ofLp q • targetScoreLp f β₀ c₀ hf_mem q) +
                    (hproj_mem N).toLp (copulaScoreFun f β₀ c₀ (projγ N))
                Tendsto (fun N : ℕ ↦ ‖projScore N - rieszScoreRep f β₀ c₀ hf_mem v‖) atTop (𝓝 0) ∧
                  Tendsto
                    (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) * δ N *
                      ‖projScore N - rieszScoreRep f β₀ c₀ hf_mem v‖) atTop (𝓝 0) ∧
                  ∃ (remOpt : ∀ N, Ω N → ℝ) (remTaylor : ∀ N, ℝ → Ω N → ℝ),
                    (∀ N, AEMeasurable (remOpt N) (P N)) ∧
                    (∀ N s, s ∈ ({1, -1} : Set ℝ) → AEMeasurable (remTaylor N s) (P N)) ∧
                    (∀ N (ω : Ω N) (s : ℝ), s ∈ ({1, -1} : Set ℝ) →
                      empLogLik f N (fun i ↦ Y N i ω) (βHat N ω) (cHat N ω) ≥
                        empLogLik f N (fun i ↦ Y N i ω) (βHat N ω + (s * ε N) • projβ N)
                          (fun u ↦ cHat N ω u + (s * ε N) * projγ N u) - remOpt N ω) ∧
                    (∀ η > (0 : ℝ), Tendsto (fun N : ℕ ↦
                      (P N).real {ω | η ≤ |(N : ℝ) ^ (1 / 2 : ℝ) * (ε N)⁻¹ * remOpt N ω|})
                      atTop (𝓝 0)) ∧
                    (∀ N (ω : Ω N) (s : ℝ), s ∈ ({1, -1} : Set ℝ) →
                      empLogLik f N (fun i ↦ Y N i ω) (βHat N ω) (cHat N ω) -
                        empLogLik f N (fun i ↦ Y N i ω) (βHat N ω + (s * ε N) • projβ N)
                          (fun u ↦ cHat N ω u + (s * ε N) * projγ N u) =
                      -(s * ε N) * ((N : ℝ)⁻¹ * ∑ i : Fin N,
                          directionalScoreFun f β₀ c₀ (projβ N) (projγ N) (Y N i ω)) +
                        (s * ε N) * ⟪thetaDiffLp N ω, projScore N⟫_ℝ +
                        (1 / 2 : ℝ) * (ε N) ^ 2 * ‖projScore N‖ ^ 2 + remTaylor N s ω) ∧
                    (∀ s ∈ ({1, -1} : Set ℝ), ∀ η > (0 : ℝ), Tendsto (fun N : ℕ ↦
                      (P N).real {ω | η ≤ |(N : ℝ) ^ (1 / 2 : ℝ) * (ε N)⁻¹ * remTaylor N s ω|})
                      atTop (𝓝 0))

/-- Unfolding equivalence for `AssumptionA4`. -/
@[simp, grind =]
theorem assumptionA4_iff {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {f : Fin m → EuclideanSpace ℝ (Fin p) → ℝ → ℝ}
    {β₀ : EuclideanSpace ℝ (Fin p)} {c₀ : (Fin m → ℝ) → ℝ}
    {hf_mem : ∀ q : Fin p, MemLp (componentScoreFun f β₀ c₀ q) 2 (jointMeasure f β₀ c₀)}
    {P : ∀ N, Measure (Ω N)} {Y : ∀ N, Fin N → Ω N → Fin m → ℝ}
    {βHat : ∀ N, Ω N → EuclideanSpace ℝ (Fin p)}
    {cHat : ∀ N, Ω N → (Fin m → ℝ) → ℝ} {δ : ℕ → ℝ} :
    AssumptionA4 f β₀ c₀ hf_mem P Y βHat cHat δ ↔
      (∀ N, ProbabilityTheory.iIndepFun (Y N) (P N)) ∧
        (∀ N (i : Fin N), ProbabilityTheory.HasLaw (Y N i) (jointMeasure f β₀ c₀) (P N)) ∧
        (∀ N, AEMeasurable (βHat N) (P N)) ∧
        (∀ (N : ℕ) (ω : Ω N), ProbabilityTheory.IsMultivariateCopulaDensity m (cHat N ω)) ∧
        ∃ hcHat_mem : ∀ (N : ℕ) (ω : Ω N),
            MemLp (copulaScoreFun f β₀ c₀ (fun u ↦ cHat N ω u - c₀ u)) 2 (jointMeasure f β₀ c₀),
          let thetaDiffLp : ∀ N, Ω N → Lp ℝ 2 (jointMeasure f β₀ c₀) := fun N ω ↦
            (∑ q : Fin p, (βHat N ω - β₀).ofLp q • targetScoreLp f β₀ c₀ hf_mem q) +
              (hcHat_mem N ω).toLp (copulaScoreFun f β₀ c₀ (fun u ↦ cHat N ω u - c₀ u))
          (∀ N, AEMeasurable (fun ω ↦ ‖thetaDiffLp N ω‖) (P N)) ∧
            (∃ w > (1 : ℝ), (∀ N, 0 < δ N) ∧
              Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) * δ N ^ w) atTop (𝓝 0) ∧
              ∀ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ᶠ N in atTop,
                (P N).real {ω | M * δ N ≤ ‖thetaDiffLp N ω‖} < ε) ∧
            ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧
              Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) * ε N) atTop (𝓝 0) ∧
              ∀ v : EuclideanSpace ℝ (Fin p),
                ∃ (projβ : ℕ → EuclideanSpace ℝ (Fin p)) (projγ : ℕ → (Fin m → ℝ) → ℝ),
                  (∀ N, IsCopulaTangentDensity m (projγ N)) ∧
                  ∃ hproj_mem : ∀ N,
                      MemLp (copulaScoreFun f β₀ c₀ (projγ N)) 2 (jointMeasure f β₀ c₀),
                    let projScore : ℕ → Lp ℝ 2 (jointMeasure f β₀ c₀) := fun N ↦
                      (∑ q : Fin p, (projβ N).ofLp q • targetScoreLp f β₀ c₀ hf_mem q) +
                        (hproj_mem N).toLp (copulaScoreFun f β₀ c₀ (projγ N))
                    Tendsto (fun N : ℕ ↦ ‖projScore N - rieszScoreRep f β₀ c₀ hf_mem v‖) atTop
                        (𝓝 0) ∧
                      Tendsto
                        (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) * δ N *
                          ‖projScore N - rieszScoreRep f β₀ c₀ hf_mem v‖) atTop (𝓝 0) ∧
                      ∃ (remOpt : ∀ N, Ω N → ℝ) (remTaylor : ∀ N, ℝ → Ω N → ℝ),
                        (∀ N, AEMeasurable (remOpt N) (P N)) ∧
                        (∀ N s, s ∈ ({1, -1} : Set ℝ) → AEMeasurable (remTaylor N s) (P N)) ∧
                        (∀ N (ω : Ω N) (s : ℝ), s ∈ ({1, -1} : Set ℝ) →
                          empLogLik f N (fun i ↦ Y N i ω) (βHat N ω) (cHat N ω) ≥
                            empLogLik f N (fun i ↦ Y N i ω) (βHat N ω + (s * ε N) • projβ N)
                              (fun u ↦ cHat N ω u + (s * ε N) * projγ N u) - remOpt N ω) ∧
                        (∀ η > (0 : ℝ), Tendsto (fun N : ℕ ↦
                          (P N).real {ω | η ≤ |(N : ℝ) ^ (1 / 2 : ℝ) * (ε N)⁻¹ * remOpt N ω|})
                          atTop (𝓝 0)) ∧
                        (∀ N (ω : Ω N) (s : ℝ), s ∈ ({1, -1} : Set ℝ) →
                          empLogLik f N (fun i ↦ Y N i ω) (βHat N ω) (cHat N ω) -
                            empLogLik f N (fun i ↦ Y N i ω) (βHat N ω + (s * ε N) • projβ N)
                              (fun u ↦ cHat N ω u + (s * ε N) * projγ N u) =
                          -(s * ε N) * ((N : ℝ)⁻¹ * ∑ i : Fin N,
                              directionalScoreFun f β₀ c₀ (projβ N) (projγ N) (Y N i ω)) +
                            (s * ε N) * ⟪thetaDiffLp N ω, projScore N⟫_ℝ +
                            (1 / 2 : ℝ) * (ε N) ^ 2 * ‖projScore N‖ ^ 2 + remTaylor N s ω) ∧
                        (∀ s ∈ ({1, -1} : Set ℝ), ∀ η > (0 : ℝ), Tendsto (fun N : ℕ ↦
                          (P N).real
                            {ω | η ≤ |(N : ℝ) ^ (1 / 2 : ℝ) * (ε N)⁻¹ * remTaylor N s ω|})
                          atTop (𝓝 0)) := Iff.rfl

end AssumptionsA3A4

end Papers.arxiv_2401_17334

end
