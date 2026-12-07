module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Makogin, Evgeny Spodarev, "A short
   memory condition for infinitely divisible random fields", arXiv:2407.09205 (v2),
   https://arxiv.org/abs/2407.09205. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.NegativeDefinite
public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.Moments.QuadrantCovariance
public import PaperLib.Probability.StochasticProcess.MeasurableField

/-!
# Definitions for Short-Range Dependence of Infinitely Divisible Random Fields

Core definitions and elementary bounds from Sections 1–3 of Vitalii Makogin and Evgeny Spodarev,
*A short memory condition for infinitely divisible random fields* (`arXiv:2407.09205v2`).

## Main declarations

* `Papers.arxiv_2407_09205.IsMeasurableStationaryField`: jointly measurable,
  translation-stationary real-valued random fields on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2407_09205.levelSetCovThresholdAvg`,
  `Papers.arxiv_2407_09205.IsShortRangeDependent`,
  `Papers.arxiv_2407_09205.IsLongRangeDependent`: level-set indicator covariance threshold
  average, short-range dependence (SRD), and long-range dependence (LRD).
* `Papers.arxiv_2407_09205.levyExponent`, `Papers.arxiv_2407_09205.IsLambdaIntegrable`,
  `Papers.arxiv_2407_09205.IsIDMovingAverage`: Lévy exponent $K(s)$, Rajput–Rosiński
  $\Lambda$-integrability, and infinitely divisible moving average random fields.
* `Papers.arxiv_2407_09205.sigmaSq`, `Papers.arxiv_2407_09205.sigma`,
  `Papers.arxiv_2407_09205.rho`, `Papers.arxiv_2407_09205.rhoTilde`,
  `Papers.arxiv_2407_09205.sublevelSet`, `Papers.arxiv_2407_09205.superlevelSet`: scale
  functional $\sigma_f^2(s)$, spectral correlation $\rho_t(s_1, s_2)$, supremum correlation
  $\tilde{\rho}_t$, and level sets $A_{\tilde{\rho}}$, $A_{\tilde{\rho}}^c$.

## Source correspondence

* `main.tex` (`arXiv:2407.09205v2`):
  * Section 1, Definition 1 — `IsMeasurableStationaryField`,
    `levelSetCovThresholdAvg`, `IsShortRangeDependent`, `IsLongRangeDependent`.
  * Section 2, Definition 2 — `IsLambdaIntegrable`.
  * Section 2, Eq. (1) and Lévy–Khintchine characteristic function displays —
    `levyExponent`, `IsIDMovingAverage`.
  * Section 3 — `sigmaSq`, `sigma`, `rho`, `rhoTilde`, `sublevelSet`, `superlevelSet`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_09205

/-! ### Measurable stationary random fields and short-range dependence -/

section SRD

/-- A real-valued random field `{X(t), t ∈ ℝ^d}` on `(Ω, P)` is a **measurable stationary random
field** if `P` is a probability measure, `(t, ω) ↦ X t ω` is jointly measurable, and all
finite-dimensional distributions are invariant under spatial translations `t ↦ t + h`. -/
def IsMeasurableStationaryField {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ Measurable (Function.uncurry X) ∧
    ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d)),
      Measure.map (fun ω (i : Fin n) ↦ X (t i + h) ω) P =
        Measure.map (fun ω (i : Fin n) ↦ X (t i) ω) P

/-- Definitional unfolding of `IsMeasurableStationaryField`. -/
theorem isMeasurableStationaryField_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) :
    IsMeasurableStationaryField P X =
      (IsProbabilityMeasure P ∧ Measurable (Function.uncurry X) ∧
        ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d)),
          Measure.map (fun ω (i : Fin n) ↦ X (t i + h) ω) P =
            Measure.map (fun ω (i : Fin n) ↦ X (t i) ω) P) := by
  unfold IsMeasurableStationaryField; rfl

/-- Joint measurability of `Function.uncurry X` for a measurable stationary random field. -/
theorem IsMeasurableStationaryField.measurable_uncurry {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hX : IsMeasurableStationaryField P X) : Measurable (Function.uncurry X) :=
  (isMeasurableStationaryField_def P X ▸ hX).2.1

/-- Sectionwise measurability of `X t` for a measurable stationary random field. -/
theorem IsMeasurableStationaryField.measurable_eval {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hX : IsMeasurableStationaryField P X) (t : EuclideanSpace ℝ (Fin d)) :
    Measurable (X t) :=
  hX.measurable_uncurry.comp measurable_prodMk_left

/-- Double threshold integral of absolute level-set indicator covariances at lag `t ∈ ℝ^d`:
`∫ u, ∫ v, |cov[1_{u < X t}, 1_{v < X 0}; P]| ∂μ ∂μ`. -/
noncomputable def levelSetCovThresholdAvg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (μ : Measure ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u, ∫ v, |cov[Set.indicator {ω | u < X t ω} 1,
    Set.indicator {ω | v < X 0 ω} 1; P]| ∂μ ∂μ

/-- Definitional unfolding of `levelSetCovThresholdAvg`. -/
theorem levelSetCovThresholdAvg_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (μ : Measure ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    levelSetCovThresholdAvg P X μ t =
      ∫ u, ∫ v, |cov[Set.indicator {ω | u < X t ω} 1,
        Set.indicator {ω | v < X 0 ω} 1; P]| ∂μ ∂μ := by
  unfold levelSetCovThresholdAvg; rfl

/-- Pointwise nonnegativity of `levelSetCovThresholdAvg`. -/
theorem levelSetCovThresholdAvg_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (μ : Measure ℝ)
    (t : EuclideanSpace ℝ (Fin d)) :
    0 ≤ levelSetCovThresholdAvg P X μ t := by
  rw [levelSetCovThresholdAvg_def]
  exact integral_abs_cov_indicator_gt_nonneg 0 t

/-- Uniform upper bound `levelSetCovThresholdAvg P X μ t ≤ 1` for any probability measure `μ`. -/
theorem levelSetCovThresholdAvg_le_one {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hX : Measurable (Function.uncurry X))
    (t : EuclideanSpace ℝ (Fin d)) :
    levelSetCovThresholdAvg P X μ t ≤ 1 := by
  rw [levelSetCovThresholdAvg_def]
  exact integral_abs_cov_indicator_le_one hX 0 t

/-- Borel measurability of `t ↦ levelSetCovThresholdAvg P X μ t` on `ℝ^d`. -/
theorem measurable_levelSetCovThresholdAvg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [SFinite μ]
    {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hX : Measurable (Function.uncurry X)) :
    Measurable (levelSetCovThresholdAvg P X μ) := by
  rw [show levelSetCovThresholdAvg P X μ = fun t ↦
      ∫ u, ∫ v, |cov[Set.indicator {ω | u < X t ω} 1,
        Set.indicator {ω | v < X 0 ω} 1; P]| ∂μ ∂μ from
    funext fun t ↦ levelSetCovThresholdAvg_def P X μ t]
  exact measurable_integral_abs_cov_indicator_gt hX 0

/-- A measurable stationary random field `X = {X(t), t ∈ ℝ^d}` is **short range dependent (SRD)**
if for every probability measure `μ` on `ℝ`, the spatial integral
`∫ t, ∫ u, ∫ v, |cov[1_{u < X t}, 1_{v < X 0}; P]| ∂μ ∂μ dt` is finite. -/
def IsShortRangeDependent {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) : Prop :=
  IsMeasurableStationaryField P X ∧
    ∀ (μ : Measure ℝ), IsProbabilityMeasure μ →
      Integrable (levelSetCovThresholdAvg P X μ) volume

/-- Definitional unfolding of `IsShortRangeDependent`. -/
theorem isShortRangeDependent_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) :
    IsShortRangeDependent P X =
      (IsMeasurableStationaryField P X ∧
        ∀ (μ : Measure ℝ), IsProbabilityMeasure μ →
          Integrable (levelSetCovThresholdAvg P X μ) volume) := by
  unfold IsShortRangeDependent; rfl

/-- A measurable stationary random field `X = {X(t), t ∈ ℝ^d}` is **long range dependent (LRD)**
if for some probability measure `μ` on `ℝ`, the spatial integral
`∫⁻ t, ENNReal.ofReal (levelSetCovThresholdAvg P X μ t) ∂volume` is infinite. -/
def IsLongRangeDependent {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) : Prop :=
  IsMeasurableStationaryField P X ∧
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      ∫⁻ t : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (levelSetCovThresholdAvg P X μ t) = ∞

/-- Definitional unfolding of `IsLongRangeDependent`. -/
theorem isLongRangeDependent_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) :
    IsLongRangeDependent P X =
      (IsMeasurableStationaryField P X ∧
        ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
          ∫⁻ t : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (levelSetCovThresholdAvg P X μ t) = ∞) := by
  unfold IsLongRangeDependent; rfl

/-- Equivalence between `IsLongRangeDependent` and failure of Lebesgue integrability of
`levelSetCovThresholdAvg P X μ` for some probability measure `μ` on `ℝ`. -/
theorem isLongRangeDependent_iff_exists_not_integrable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} :
    IsLongRangeDependent P X ↔
      IsMeasurableStationaryField P X ∧
        ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
          ¬ Integrable (levelSetCovThresholdAvg P X μ) volume := by
  rw [isLongRangeDependent_def]
  refine and_congr_right fun hX ↦ exists_congr fun μ ↦ and_congr_right fun hμ ↦ ?_
  have : IsProbabilityMeasure P := (isMeasurableStationaryField_def P X ▸ hX).1
  have : IsProbabilityMeasure μ := hμ
  have hmeas := measurable_levelSetCovThresholdAvg (P := P) (μ := μ) hX.measurable_uncurry
  have hnn := levelSetCovThresholdAvg_nonneg P X μ
  have hl_eq : (∫⁻ t : EuclideanSpace ℝ (Fin d), ‖levelSetCovThresholdAvg P X μ t‖ₑ) =
      ∫⁻ t : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (levelSetCovThresholdAvg P X μ t) :=
    lintegral_congr fun t ↦ Real.eNorm_eq_ofReal (hnn t)
  constructor
  · intro htop hint
    have hlt : (∫⁻ t : EuclideanSpace ℝ (Fin d), ‖levelSetCovThresholdAvg P X μ t‖ₑ) < ∞ := hint.2
    rw [hl_eq, htop] at hlt
    exact lt_irrefl ∞ hlt
  · intro hnot
    by_contra hne
    exact hnot ⟨hmeas.aestronglyMeasurable, by
      change (∫⁻ t : EuclideanSpace ℝ (Fin d), ‖levelSetCovThresholdAvg P X μ t‖ₑ) < ∞
      rw [hl_eq]
      exact lt_top_iff_ne_top.mpr hne⟩

/-- For any measurable stationary random field `X`, long-range dependence holds if and only if
short-range dependence fails. -/
theorem IsMeasurableStationaryField.isLongRangeDependent_iff_not_isShortRangeDependent
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ} (hX : IsMeasurableStationaryField P X) :
    IsLongRangeDependent P X ↔ ¬ IsShortRangeDependent P X := by
  rw [isLongRangeDependent_iff_exists_not_integrable, isShortRangeDependent_def]
  simp [hX, not_forall]

end SRD

/-! ### Lévy exponent, `Λ`-integrability, and ID moving average fields -/

section IDMovingAverage

/-- The Lévy–Khintchine cumulant exponent `K(s)` associated with Lévy characteristics
`(a₀, b₀, ν₀)` on `ℝ`:
`K(s) = -i s a₀ + (1/2) s² b₀ - ∫ (exp(i s y) - 1 - i s y 1_{[-1, 1]}(y)) ν₀(dy)`. -/
noncomputable def levyExponent (a₀ b₀ : ℝ) (ν₀ : Measure ℝ) (s : ℝ) : ℂ :=
  -(Complex.I * ((s * a₀ : ℝ) : ℂ)) + (((1 / 2 : ℝ) * s ^ 2 * b₀ : ℝ) : ℂ) -
    ∫ y : ℝ, (Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) - 1 -
      Complex.I * ((s * y : ℝ) : ℂ) *
        (((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y : ℝ) : ℂ)) ∂ν₀

/-- Definitional expansion of `levyExponent`. -/
theorem levyExponent_def (a₀ b₀ : ℝ) (ν₀ : Measure ℝ) (s : ℝ) :
    levyExponent a₀ b₀ ν₀ s =
      -(Complex.I * ((s * a₀ : ℝ) : ℂ)) + (((1 / 2 : ℝ) * s ^ 2 * b₀ : ℝ) : ℂ) -
        ∫ y : ℝ, (Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) - 1 -
          Complex.I * ((s * y : ℝ) : ℂ) *
            (((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y : ℝ) : ℂ)) ∂ν₀ := by
  unfold levyExponent; rfl

/-- Evaluation of `levyExponent` at `s = 0`. -/
@[simp]
theorem levyExponent_zero (a₀ b₀ : ℝ) (ν₀ : Measure ℝ) :
    levyExponent a₀ b₀ ν₀ 0 = 0 := by
  simp [levyExponent_def]

/-- A measurable function `f : ℝ^d → ℝ` is **`Λ`-integrable** with respect to Lévy
characteristics `(a₀, b₀, ν₀)` if the three Rajput–Rosiński integrability conditions hold:
1. `∫ |f(x)| |a₀ + ∫ (1_{[-1, 1]}(y f(x)) - 1_{[-1, 1]}(y)) y ν₀(dy)| dx < ∞`,
2. `b₀² ∫ f(x)² dx < ∞`,
3. `∫ ∫ min(1, y² f(x)²) ν₀(dy) dx < ∞`. -/
def IsLambdaIntegrable {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Measurable f ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      |f x| * |a₀ + ∫ y : ℝ,
        ((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) (y * f x) -
          (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y) * y ∂ν₀|) volume ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ b₀ ^ 2 * (f x) ^ 2) volume ∧
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ∫ y : ℝ, min (1 : ℝ) (y ^ 2 * (f x) ^ 2) ∂ν₀) volume

/-- Definitional unfolding of `IsLambdaIntegrable`. -/
theorem isLambdaIntegrable_def {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLambdaIntegrable a₀ b₀ ν₀ f =
      (Measurable f ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          |f x| * |a₀ + ∫ y : ℝ,
            ((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) (y * f x) -
              (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) y) * y ∂ν₀|) volume ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ b₀ ^ 2 * (f x) ^ 2) volume ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          ∫ y : ℝ, min (1 : ℝ) (y ^ 2 * (f x) ^ 2) ∂ν₀) volume) := by
  unfold IsLambdaIntegrable; rfl

/-- A measurable stationary random field `{X(t), t ∈ ℝ^d}` on `(Ω, P)` is an **infinitely
divisible (ID) moving average random field** `X(t) = ∫ f(t - x) Λ(dx)` with Lévy
characteristics `(a₀, b₀, ν₀)` and `Λ`-integrable kernel `f` if `ν₀` is a Lévy measure,
`0 ≤ b₀`, `f` is `Λ`-integrable, and every finite linear combination `∑ j, s j * X (t j)` has
characteristic function `exp(-∫ K(∑ j, s j * f(t j - x)) dx)`. -/
def IsIDMovingAverage {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (a₀ b₀ : ℝ) (ν₀ : Measure ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsMeasurableStationaryField P X ∧
    IsLevyMeasure ν₀ ∧ 0 ≤ b₀ ∧
    IsLambdaIntegrable a₀ b₀ ν₀ f ∧
    ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)) (s : Fin n → ℝ),
      (∫ ω, Complex.exp (Complex.I * ((∑ j, s j * X (t j) ω : ℝ) : ℂ)) ∂P) =
        Complex.exp (-∫ x : EuclideanSpace ℝ (Fin d),
          levyExponent a₀ b₀ ν₀ (∑ j, s j * f (t j - x)))

/-- Definitional unfolding of `IsIDMovingAverage`. -/
theorem isIDMovingAverage_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ)
    (a₀ b₀ : ℝ) (ν₀ : Measure ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsIDMovingAverage P X a₀ b₀ ν₀ f =
      (IsMeasurableStationaryField P X ∧
        IsLevyMeasure ν₀ ∧ 0 ≤ b₀ ∧
        IsLambdaIntegrable a₀ b₀ ν₀ f ∧
        ∀ (n : ℕ) (t : Fin n → EuclideanSpace ℝ (Fin d)) (s : Fin n → ℝ),
          (∫ ω, Complex.exp (Complex.I * ((∑ j, s j * X (t j) ω : ℝ) : ℂ)) ∂P) =
            Complex.exp (-∫ x : EuclideanSpace ℝ (Fin d),
              levyExponent a₀ b₀ ν₀ (∑ j, s j * f (t j - x)))) := by
  unfold IsIDMovingAverage; rfl

/-- Single-point characteristic function of an ID moving average field:
`𝔼[exp(i s X(t))] = exp(-∫ K(s f(t - x)) dx)`. -/
theorem IsIDMovingAverage.charFun_eval {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {a₀ b₀ : ℝ} {ν₀ : Measure ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : IsIDMovingAverage P X a₀ b₀ ν₀ f) (t : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    (∫ ω, Complex.exp (Complex.I * ((s * X t ω : ℝ) : ℂ)) ∂P) =
      Complex.exp (-∫ x : EuclideanSpace ℝ (Fin d), levyExponent a₀ b₀ ν₀ (s * f (t - x))) := by
  have h := (isIDMovingAverage_def P X a₀ b₀ ν₀ f ▸ hX).2.2.2.2 1 (fun _ ↦ t) (fun _ ↦ s)
  simpa using h

/-- Bivariate characteristic function of `(X(t), X(0))` for an ID moving average field:
`𝔼[exp(i (s₁ X(t) + s₂ X(0)))] = exp(-∫ K(s₁ f(t - x) + s₂ f(-x)) dx)`. -/
theorem IsIDMovingAverage.charFun_pair {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {a₀ b₀ : ℝ} {ν₀ : Measure ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : IsIDMovingAverage P X a₀ b₀ ν₀ f)
    (t : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) :
    (∫ ω, Complex.exp (Complex.I * ((s₁ * X t ω + s₂ * X 0 ω : ℝ) : ℂ)) ∂P) =
      Complex.exp (-∫ x : EuclideanSpace ℝ (Fin d),
        levyExponent a₀ b₀ ν₀ (s₁ * f (t - x) + s₂ * f (-x))) := by
  have h := (isIDMovingAverage_def P X a₀ b₀ ν₀ f ▸ hX).2.2.2.2 2 ![t, 0] ![s₁, s₂]
  simpa [Fin.sum_univ_two, zero_sub] using h

/-- Exact formula for `charFunDiff P (X t) (X 0) s₁ s₂` on an ID moving average field. -/
theorem IsIDMovingAverage.charFunDiff_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    {a₀ b₀ : ℝ} {ν₀ : Measure ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hX : IsIDMovingAverage P X a₀ b₀ ν₀ f)
    (t : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) :
    charFunDiff P (X t) (X 0) s₁ s₂ =
      Complex.exp (-∫ x : EuclideanSpace ℝ (Fin d),
          levyExponent a₀ b₀ ν₀ (s₁ * f (t - x) + s₂ * f (-x))) -
        Complex.exp (-(∫ x : EuclideanSpace ℝ (Fin d),
            levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))) +
          (-∫ x : EuclideanSpace ℝ (Fin d),
            levyExponent a₀ b₀ ν₀ (s₂ * f (-x)))) := by
  rw [charFunDiff_def, hX.charFun_pair t s₁ s₂, hX.charFun_eval t s₁, hX.charFun_eval 0 s₂,
    Complex.exp_add]
  simp only [zero_sub]

end IDMovingAverage

/-! ### Spectral scale functional `σ_f`, correlation `ρ_t`, and level sets -/

section SpectralCorrelation

/-- The squared scale functional `σ_f²(s) := ∫ Re{K(s f(-x))} dx` for `s ∈ ℝ`. -/
noncomputable def sigmaSq {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), (levyExponent a₀ b₀ ν₀ (s * f (-x))).re

/-- Definitional expansion of `sigmaSq`. -/
theorem sigmaSq_def {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    sigmaSq a₀ b₀ ν₀ f s =
      ∫ x : EuclideanSpace ℝ (Fin d), (levyExponent a₀ b₀ ν₀ (s * f (-x))).re := by
  unfold sigmaSq; rfl

/-- Evaluation of `sigmaSq` at `s = 0`. -/
@[simp]
theorem sigmaSq_zero {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    sigmaSq a₀ b₀ ν₀ f 0 = 0 := by
  simp [sigmaSq_def]

/-- The scale functional `σ_f(s) := √(σ_f²(s)) ≥ 0` for `s ∈ ℝ`. -/
noncomputable def sigma {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) : ℝ :=
  Real.sqrt (sigmaSq a₀ b₀ ν₀ f s)

/-- Definitional expansion of `sigma`. -/
theorem sigma_def {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    sigma a₀ b₀ ν₀ f s = Real.sqrt (sigmaSq a₀ b₀ ν₀ f s) := by
  unfold sigma; rfl

/-- Nonnegativity of `sigma`. -/
theorem sigma_nonneg {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ) :
    0 ≤ sigma a₀ b₀ ν₀ f s := by
  rw [sigma_def]; exact Real.sqrt_nonneg _

/-- Evaluation of `sigma` at `s = 0`. -/
@[simp]
theorem sigma_zero {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    sigma a₀ b₀ ν₀ f 0 = 0 := by
  simp [sigma_def]

/-- The normalized spectral correlation functional
`ρ_t(s₁, s₂) := (σ_f(s₁) σ_f(s₂))⁻¹ ∫ √(Re{K(s₁ f(t - x))} Re{K(s₂ f(-x))}) dx`.
Takes value `0` by division convention whenever `σ_f(s₁) = 0` or `σ_f(s₂) = 0`. -/
noncomputable def rho {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) : ℝ :=
  (sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂)⁻¹ *
    ∫ x : EuclideanSpace ℝ (Fin d),
      Real.sqrt ((levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re *
        (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re)

/-- Definitional expansion of `rho`. -/
theorem rho_def {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) :
    rho a₀ b₀ ν₀ f t s₁ s₂ =
      (sigma a₀ b₀ ν₀ f s₁ * sigma a₀ b₀ ν₀ f s₂)⁻¹ *
        ∫ x : EuclideanSpace ℝ (Fin d),
          Real.sqrt ((levyExponent a₀ b₀ ν₀ (s₁ * f (t - x))).re *
            (levyExponent a₀ b₀ ν₀ (s₂ * f (-x))).re) := by
  unfold rho; rfl

/-- Evaluation of `rho` when `s₁ = 0`. -/
@[simp]
theorem rho_zero_left {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d)) (s₂ : ℝ) :
    rho a₀ b₀ ν₀ f t 0 s₂ = 0 := by
  simp [rho_def]

/-- Evaluation of `rho` when `s₂ = 0`. -/
@[simp]
theorem rho_zero_right {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d)) (s₁ : ℝ) :
    rho a₀ b₀ ν₀ f t s₁ 0 = 0 := by
  simp [rho_def]

/-- Pointwise nonnegativity of `rho`. -/
theorem rho_nonneg {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) :
    0 ≤ rho a₀ b₀ ν₀ f t s₁ s₂ := by
  rw [rho_def]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (sigma_nonneg _ _ _ _ _) (sigma_nonneg _ _ _ _ _)))
    (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)

/-- The supremum spectral correlation `ρ̃_t := sup_{(s₁, s₂) ∈ ℝ²} ρ_t(s₁, s₂)`. -/
noncomputable def rhoTilde {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨆ p : ℝ × ℝ, rho a₀ b₀ ν₀ f t p.1 p.2

/-- Definitional expansion of `rhoTilde`. -/
theorem rhoTilde_def {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    rhoTilde a₀ b₀ ν₀ f t = ⨆ p : ℝ × ℝ, rho a₀ b₀ ν₀ f t p.1 p.2 := by
  unfold rhoTilde; rfl

/-- The sublevel set `A_{ρ̃} = {t ∈ ℝ^d : ρ̃_t ≤ r}`. -/
def sublevelSet {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {t : EuclideanSpace ℝ (Fin d) | rhoTilde a₀ b₀ ν₀ f t ≤ r}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    sublevelSet a₀ b₀ ν₀ f r = {t : EuclideanSpace ℝ (Fin d) | rhoTilde a₀ b₀ ν₀ f t ≤ r} := by
  unfold sublevelSet; rfl

/-- The superlevel set `A_{ρ̃}^c = {t ∈ ℝ^d : r < ρ̃_t}`. -/
def superlevelSet {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {t : EuclideanSpace ℝ (Fin d) | r < rhoTilde a₀ b₀ ν₀ f t}

/-- Definitional unfolding of `superlevelSet`. -/
theorem superlevelSet_def {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    superlevelSet a₀ b₀ ν₀ f r = {t : EuclideanSpace ℝ (Fin d) | r < rhoTilde a₀ b₀ ν₀ f t} := by
  unfold superlevelSet; rfl

/-- `superlevelSet` is the set-theoretic complement of `sublevelSet`. -/
@[simp]
theorem compl_sublevelSet {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    (sublevelSet a₀ b₀ ν₀ f r)ᶜ = superlevelSet a₀ b₀ ν₀ f r := by
  ext t
  simp [sublevelSet_def, superlevelSet_def]

/-- `sublevelSet` is the set-theoretic complement of `superlevelSet`. -/
@[simp]
theorem compl_superlevelSet {d : ℕ} (a₀ b₀ : ℝ) (ν₀ : Measure ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ) :
    (superlevelSet a₀ b₀ ν₀ f r)ᶜ = sublevelSet a₀ b₀ ν₀ f r := by
  ext t
  simp [sublevelSet_def, superlevelSet_def]

end SpectralCorrelation

end Papers.arxiv_2407_09205
