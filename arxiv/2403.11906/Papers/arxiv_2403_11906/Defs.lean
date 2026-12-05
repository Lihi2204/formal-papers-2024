module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashot V. Kakosyan, Lev B. Klebanov, "On an
   arithmetical property of moments and cumulants", arXiv:2403.11906,
   https://arxiv.org/abs/2403.11906. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_11906/README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import PaperLib.Probability.Moments.CumulantSeries
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shared Definitions and Canonical Distributions for `arxiv-2403.11906`

This module provides shared predicates, moment and cumulant quotient sets, and canonical
probability distributions (positive and negative exponential, two-sided exponential mixtures with
an atom at zero, the standard Laplace distribution, iterated Laplace convolution densities, and the
compound Poisson(1) distribution with Laplace(1) jumps) used across the formalization of
arXiv:2403.11906 under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_11906

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-! ### Core predicates and quotient sets -/

/-- A measure on `ℝ` is non-degenerate if it is not a Dirac point mass. -/
def IsNonDegenerate (μ : Measure ℝ) : Prop :=
  ∀ c : ℝ, μ ≠ Measure.dirac c

/-- Definitional equation for `IsNonDegenerate`. -/
theorem isNonDegenerate_def (μ : Measure ℝ) :
    IsNonDegenerate μ = ∀ c : ℝ, μ ≠ Measure.dirac c := by
  rfl

/-- Characterization of non-degeneracy as differing from every Dirac measure. -/
@[simp]
theorem isNonDegenerate_iff (μ : Measure ℝ) :
    IsNonDegenerate μ ↔ ∀ c : ℝ, μ ≠ Measure.dirac c :=
  Iff.rfl

/-- Construct `IsNonDegenerate` from differing from every Dirac measure. -/
theorem isNonDegenerate_of_ne_dirac {μ : Measure ℝ} (h : ∀ c : ℝ, μ ≠ Measure.dirac c) :
    IsNonDegenerate μ :=
  h

/-- A measure on `ℝ` has all finite moments if every monomial `x ↦ x ^ k` is integrable. -/
def HasAllFiniteMoments (μ : Measure ℝ) : Prop :=
  ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ

/-- Definitional equation for `HasAllFiniteMoments`. -/
theorem hasAllFiniteMoments_def (μ : Measure ℝ) :
    HasAllFiniteMoments μ = ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ := by
  rfl

/-- Characterization of having all finite moments. -/
@[simp]
theorem hasAllFiniteMoments_iff (μ : Measure ℝ) :
    HasAllFiniteMoments μ ↔ ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ :=
  Iff.rfl

/-- The set of normalized moments `μ_k / k!` for `k : ℕ`. -/
noncomputable def momentQuotSet (μ : Measure ℝ) : Set ℝ :=
  Set.range (fun k : ℕ ↦ ProbabilityTheory.moment id k μ / (k.factorial : ℝ))

/-- Definitional equation for `momentQuotSet`. -/
theorem momentQuotSet_def (μ : Measure ℝ) :
    momentQuotSet μ =
      Set.range (fun k : ℕ ↦ ProbabilityTheory.moment id k μ / (k.factorial : ℝ)) := by
  rfl

/-- Membership characterization for `momentQuotSet`. -/
@[simp]
theorem mem_momentQuotSet_iff (μ : Measure ℝ) (y : ℝ) :
    y ∈ momentQuotSet μ ↔ ∃ k : ℕ, ProbabilityTheory.moment id k μ / (k.factorial : ℝ) = y :=
  Iff.rfl

/-- `momentQuotSet` expressed directly in terms of monomial integrals. -/
theorem momentQuotSet_eq_range_integral (μ : Measure ℝ) :
    momentQuotSet μ = Set.range (fun k : ℕ ↦ (∫ x : ℝ, x ^ k ∂μ) / (k.factorial : ℝ)) := by
  rfl

/-- The set of normalized cumulants `κ_k / k!` for `k : ℕ`. -/
noncomputable def cumulantQuotSet (μ : Measure ℝ) : Set ℝ :=
  Set.range (fun k : ℕ ↦ ProbabilityTheory.cumulant id k μ / (k.factorial : ℝ))

/-- Definitional equation for `cumulantQuotSet`. -/
theorem cumulantQuotSet_def (μ : Measure ℝ) :
    cumulantQuotSet μ =
      Set.range (fun k : ℕ ↦ ProbabilityTheory.cumulant id k μ / (k.factorial : ℝ)) := by
  rfl

/-- Membership characterization for `cumulantQuotSet`. -/
@[simp]
theorem mem_cumulantQuotSet_iff (μ : Measure ℝ) (y : ℝ) :
    y ∈ cumulantQuotSet μ ↔
      ∃ k : ℕ, ProbabilityTheory.cumulant id k μ / (k.factorial : ℝ) = y :=
  Iff.rfl

/-- A measure has characteristic function analytic in a disk of radius `r > 0` around zero. -/
def IsAnalyticCharFunAtZero (μ : Measure ℝ) (r : ℝ) : Prop :=
  0 < r ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧
    ∀ t : ℝ, |t| < r → F (t : ℂ) = MeasureTheory.charFun μ t

/-- Definitional equation for `IsAnalyticCharFunAtZero`. -/
theorem isAnalyticCharFunAtZero_def (μ : Measure ℝ) (r : ℝ) :
    IsAnalyticCharFunAtZero μ r =
      (0 < r ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧
        ∀ t : ℝ, |t| < r → F (t : ℂ) = MeasureTheory.charFun μ t) := by
  rfl

/-- Characterization of `IsAnalyticCharFunAtZero`. -/
@[simp]
theorem isAnalyticCharFunAtZero_iff (μ : Measure ℝ) (r : ℝ) :
    IsAnalyticCharFunAtZero μ r ↔
      0 < r ∧ ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (Metric.ball 0 r) ∧
        ∀ t : ℝ, |t| < r → F (t : ℂ) = MeasureTheory.charFun μ t :=
  Iff.rfl

/-! ### Positive and negative standard exponential distributions -/

/-- The standard exponential distribution on `(0, ∞)` with rate `1`. -/
noncomputable def expPosMeasure : Measure ℝ :=
  ProbabilityTheory.expMeasure 1

/-- Definitional equation for `expPosMeasure`. -/
theorem expPosMeasure_def : expPosMeasure = ProbabilityTheory.expMeasure 1 := by
  rfl

/-- `expPosMeasure` is a probability measure. -/
instance isProbabilityMeasure_expPosMeasure : IsProbabilityMeasure expPosMeasure :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure (by positivity : (0 : ℝ) < 1)

/-- Characteristic function of `expPosMeasure`. -/
theorem charFun_expPosMeasure (t : ℝ) :
    charFun expPosMeasure t = 1 / (1 - Complex.I * t) := by
  rw [expPosMeasure_def, TauCeti.Probability.charFun_expMeasure (by positivity : (0 : ℝ) < 1)]
  simp

/-- Every monomial is integrable against `expPosMeasure`. -/
theorem integrable_pow_expPosMeasure (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) expPosMeasure :=
  TauCeti.Probability.integrable_pow_expMeasure (by positivity : (0 : ℝ) < 1) k

/-- The `k`-th moment of `expPosMeasure` is `k!`. -/
theorem moment_expPosMeasure (k : ℕ) :
    ProbabilityTheory.moment id k expPosMeasure = (k.factorial : ℝ) := by
  change ∫ x : ℝ, x ^ k ∂ProbabilityTheory.expMeasure 1 = (k.factorial : ℝ)
  rw [TauCeti.Probability.integral_pow_expMeasure (by positivity : (0 : ℝ) < 1) k]
  simp

private theorem expPosMeasure_singleton (c : ℝ) : expPosMeasure {c} = 0 := by
  rw [expPosMeasure_def]
  have : NullSingletonClass (ProbabilityTheory.expMeasure 1) :=
    TauCeti.Probability.nullSingletonClass_expMeasure 1
  exact measure_singleton c

/-- `expPosMeasure` assigns measure zero to `{0}`. -/
theorem expPosMeasure_singleton_zero : expPosMeasure {0} = 0 :=
  expPosMeasure_singleton 0

/-- `expPosMeasure` assigns measure one to `(0, ∞)`. -/
theorem expPosMeasure_Ioi_zero : expPosMeasure (Set.Ioi 0) = 1 := by
  rw [expPosMeasure_def, TauCeti.Probability.measure_Ioi_expMeasure (by positivity : (0 : ℝ) < 1) 0]
  simp

/-- `expPosMeasure` assigns measure zero to `(-∞, 0)`. -/
theorem expPosMeasure_Iio_zero : expPosMeasure (Set.Iio 0) = 0 := by
  have hpos : ∀ᵐ x ∂expPosMeasure, 0 < x := TauCeti.Probability.ae_pos_expMeasure 1
  have hzero : expPosMeasure {x : ℝ | ¬ 0 < x} = 0 := ae_iff.mp hpos
  exact measure_mono_null (fun x hx ↦ not_lt.mpr (le_of_lt hx)) hzero

/-- `expPosMeasure` is non-degenerate. -/
theorem isNonDegenerate_expPosMeasure : IsNonDegenerate expPosMeasure := by
  intro c hc
  have h0 : expPosMeasure {c} = 0 := expPosMeasure_singleton c
  rw [hc, Measure.dirac_apply' c (measurableSet_singleton c), Set.indicator_of_mem (rfl : c ∈ {c}),
    Pi.one_apply] at h0
  exact zero_ne_one h0.symm

/-- The reflected standard exponential distribution on `(-∞, 0)` with rate `1`. -/
noncomputable def expNegMeasure : Measure ℝ :=
  (ProbabilityTheory.expMeasure 1).map Neg.neg

/-- Definitional equation for `expNegMeasure`. -/
theorem expNegMeasure_def : expNegMeasure = (ProbabilityTheory.expMeasure 1).map Neg.neg := by
  rfl

/-- `expNegMeasure` is a probability measure. -/
instance isProbabilityMeasure_expNegMeasure : IsProbabilityMeasure expNegMeasure := by
  constructor
  rw [expNegMeasure_def, Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ,
    ← expPosMeasure_def]
  exact measure_univ

/-- Characteristic function of `expNegMeasure`. -/
theorem charFun_expNegMeasure (t : ℝ) :
    charFun expNegMeasure t = 1 / (1 + Complex.I * t) := by
  rw [charFun_apply_real]
  change ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂(expPosMeasure.map Neg.neg) = _
  rw [integral_map measurable_neg.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (expPosMeasure.map Neg.neg))]
  have hEq :
      (fun x : ℝ ↦ Complex.exp ((t : ℂ) * ((-x : ℝ) : ℂ) * Complex.I)) =
        fun x : ℝ ↦ Complex.exp (((-t : ℝ) : ℂ) * (x : ℂ) * Complex.I) := by
    ext x
    congr 1
    push_cast
    ring
  rw [hEq, ← charFun_apply_real, charFun_expPosMeasure (-t)]
  push_cast
  ring_nf

/-- Every monomial is integrable against `expNegMeasure`. -/
theorem integrable_pow_expNegMeasure (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) expNegMeasure := by
  change Integrable (fun x : ℝ ↦ x ^ k) (expPosMeasure.map Neg.neg)
  rw [integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
  have hEq : (fun x : ℝ ↦ (-x) ^ k) = fun x : ℝ ↦ (-1 : ℝ) ^ k * x ^ k := by
    ext x
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [show (fun x : ℝ ↦ x ^ k) ∘ Neg.neg = fun x : ℝ ↦ (-x) ^ k from rfl, hEq]
  exact (integrable_pow_expPosMeasure k).const_mul _

/-- The `k`-th moment of `expNegMeasure` is `(-1)^k k!`. -/
theorem moment_expNegMeasure (k : ℕ) :
    ProbabilityTheory.moment id k expNegMeasure = (-1 : ℝ) ^ k * (k.factorial : ℝ) := by
  change ∫ x : ℝ, x ^ k ∂(expPosMeasure.map Neg.neg) = (-1 : ℝ) ^ k * (k.factorial : ℝ)
  rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
  have hEq : (fun x : ℝ ↦ (-x) ^ k) = fun x : ℝ ↦ (-1 : ℝ) ^ k * x ^ k := by
    ext x
    rw [neg_eq_neg_one_mul, mul_pow]
  rw [hEq, integral_const_mul, ← moment_expPosMeasure k]
  rfl

private theorem expNegMeasure_singleton (c : ℝ) : expNegMeasure {c} = 0 := by
  change (expPosMeasure.map Neg.neg) {c} = 0
  rw [Measure.map_apply measurable_neg (measurableSet_singleton c)]
  have hpre : Neg.neg ⁻¹' ({c} : Set ℝ) = {-c} := by
    ext x
    simp
  rw [hpre]
  exact expPosMeasure_singleton (-c)

/-- `expNegMeasure` assigns measure zero to `{0}`. -/
theorem expNegMeasure_singleton_zero : expNegMeasure {0} = 0 :=
  expNegMeasure_singleton 0

/-- `expNegMeasure` assigns measure zero to `(0, ∞)`. -/
theorem expNegMeasure_Ioi_zero : expNegMeasure (Set.Ioi 0) = 0 := by
  change (expPosMeasure.map Neg.neg) (Set.Ioi 0) = 0
  rw [Measure.map_apply measurable_neg measurableSet_Ioi]
  have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
    ext x
    simp
  rw [hpre]
  exact expPosMeasure_Iio_zero

/-- `expNegMeasure` assigns measure one to `(-∞, 0)`. -/
theorem expNegMeasure_Iio_zero : expNegMeasure (Set.Iio 0) = 1 := by
  change (expPosMeasure.map Neg.neg) (Set.Iio 0) = 1
  rw [Measure.map_apply measurable_neg measurableSet_Iio]
  have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 := by
    ext x
    simp
  rw [hpre]
  exact expPosMeasure_Ioi_zero

/-- `expNegMeasure` is non-degenerate. -/
theorem isNonDegenerate_expNegMeasure : IsNonDegenerate expNegMeasure := by
  intro c hc
  have h0 : expNegMeasure {c} = 0 := expNegMeasure_singleton c
  rw [hc, Measure.dirac_apply' c (measurableSet_singleton c), Set.indicator_of_mem (rfl : c ∈ {c}),
    Pi.one_apply] at h0
  exact zero_ne_one h0.symm

/-! ### Exponential mixtures with an atom at zero and the Laplace distribution -/

/-- Three-component mixture of a point mass at `0`, `expNegMeasure`, and `expPosMeasure` with
weights `b`, `(1 - a - b) / 2`, and `(1 + a - b) / 2`. -/
noncomputable def expMixtureMeasure (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal b • Measure.dirac 0 +
    ENNReal.ofReal ((1 - a - b) / 2) • expNegMeasure +
    ENNReal.ofReal ((1 + a - b) / 2) • expPosMeasure

/-- Definitional equation for `expMixtureMeasure`. -/
theorem expMixtureMeasure_def (a b : ℝ) :
    expMixtureMeasure a b =
      ENNReal.ofReal b • Measure.dirac 0 +
        ENNReal.ofReal ((1 - a - b) / 2) • expNegMeasure +
        ENNReal.ofReal ((1 + a - b) / 2) • expPosMeasure := by
  rfl

/-- `expMixtureMeasure a b` is a probability measure whenever all three weights are nonnegative. -/
theorem isProbabilityMeasure_expMixtureMeasure {a b : ℝ} (hb : 0 ≤ b)
    (hm : 0 ≤ (1 - a - b) / 2) (hp : 0 ≤ (1 + a - b) / 2) :
    IsProbabilityMeasure (expMixtureMeasure a b) := by
  constructor
  rw [expMixtureMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hb hm, ← ENNReal.ofReal_add (add_nonneg hb hm) hp]
  have hsum : b + (1 - a - b) / 2 + (1 + a - b) / 2 = 1 := by ring
  rw [hsum, ENNReal.ofReal_one]

private theorem integrable_charFunKernel (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ := by
  refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ ?_)
  have hre : (((t : ℂ) * (x : ℂ) * Complex.I).re) = 0 := by simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- Characteristic function of `expMixtureMeasure a b`. -/
theorem charFun_expMixtureMeasure {a b : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ (1 - a - b) / 2)
    (hp : 0 ≤ (1 + a - b) / 2) (t : ℝ) :
    charFun (expMixtureMeasure a b) t =
      (1 + Complex.I * (a : ℂ) * (t : ℂ) + (b : ℂ) * (t : ℂ) ^ 2) / (1 + (t : ℂ) ^ 2) := by
  rw [charFun_apply_real, expMixtureMeasure_def]
  have h1 : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (ENNReal.ofReal b • Measure.dirac 0) :=
    (integrable_charFunKernel (Measure.dirac 0) t).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (ENNReal.ofReal ((1 - a - b) / 2) • expNegMeasure) :=
    (integrable_charFunKernel expNegMeasure t).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (ENNReal.ofReal ((1 + a - b) / 2) • expPosMeasure) :=
    (integrable_charFunKernel expPosMeasure t).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal hm, ENNReal.toReal_ofReal hp,
    integral_dirac, ← charFun_apply_real, ← charFun_apply_real,
    charFun_expNegMeasure, charFun_expPosMeasure]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Complex.real_smul]
  have hden1 : (1 : ℂ) + Complex.I * (t : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
  have hden2 : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
    intro h
    have hre := congr_arg Complex.re h
    simp at hre
  have hden3 : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
  push_cast
  field_simp [hden1, hden2, hden3]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Every monomial is integrable against `expMixtureMeasure a b`. -/
theorem integrable_pow_expMixtureMeasure (a b : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (expMixtureMeasure a b) := by
  rw [expMixtureMeasure_def]
  have h1 : Integrable (fun x : ℝ ↦ x ^ k) (ENNReal.ofReal b • Measure.dirac 0) :=
    (integrable_dirac (f := fun x : ℝ ↦ x ^ k) (a := (0 : ℝ)) (by simp)).smul_measure
      ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x : ℝ ↦ x ^ k) (ENNReal.ofReal ((1 - a - b) / 2) • expNegMeasure) :=
    (integrable_pow_expNegMeasure k).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable (fun x : ℝ ↦ x ^ k) (ENNReal.ofReal ((1 + a - b) / 2) • expPosMeasure) :=
    (integrable_pow_expPosMeasure k).smul_measure ENNReal.ofReal_ne_top
  exact (h1.add_measure h2).add_measure h3

private theorem moment_expMixtureMeasure_pos {a b : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ (1 - a - b) / 2)
    (hp : 0 ≤ (1 + a - b) / 2) {m : ℕ} (hm_pos : 0 < m) :
    ProbabilityTheory.moment id m (expMixtureMeasure a b) =
      (((1 - a - b) / 2) * (-1 : ℝ) ^ m + (1 + a - b) / 2) * (m.factorial : ℝ) := by
  change ∫ x : ℝ, x ^ m ∂(expMixtureMeasure a b) = _
  rw [expMixtureMeasure_def]
  have h1 : Integrable (fun x : ℝ ↦ x ^ m) (ENNReal.ofReal b • Measure.dirac 0) :=
    (integrable_dirac (f := fun x : ℝ ↦ x ^ m) (a := (0 : ℝ)) (by simp)).smul_measure
      ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x : ℝ ↦ x ^ m) (ENNReal.ofReal ((1 - a - b) / 2) • expNegMeasure) :=
    (integrable_pow_expNegMeasure m).smul_measure ENNReal.ofReal_ne_top
  have h3 : Integrable (fun x : ℝ ↦ x ^ m) (ENNReal.ofReal ((1 + a - b) / 2) • expPosMeasure) :=
    (integrable_pow_expPosMeasure m).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal hm, ENNReal.toReal_ofReal hp,
    integral_dirac, zero_pow (Nat.ne_of_gt hm_pos)]
  have hneg : ∫ x : ℝ, x ^ m ∂expNegMeasure = (-1 : ℝ) ^ m * (m.factorial : ℝ) :=
    moment_expNegMeasure m
  have hpos : ∫ x : ℝ, x ^ m ∂expPosMeasure = (m.factorial : ℝ) :=
    moment_expPosMeasure m
  rw [hneg, hpos]
  simp only [smul_eq_mul, mul_zero, zero_add]
  ring

/-- Normalized odd moments of `expMixtureMeasure a b` are all equal to `a`. -/
theorem moment_expMixtureMeasure_odd {a b : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ (1 - a - b) / 2)
    (hp : 0 ≤ (1 + a - b) / 2) (k : ℕ) :
    ProbabilityTheory.moment id (2 * k + 1) (expMixtureMeasure a b) /
      ((2 * k + 1).factorial : ℝ) = a := by
  rw [moment_expMixtureMeasure_pos hb hm hp (Nat.succ_pos _)]
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  have hfac : ((2 * k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hpow]
  field_simp [hfac]
  ring

/-- Normalized positive even moments of `expMixtureMeasure a b` are all equal to `1 - b`. -/
theorem moment_expMixtureMeasure_even {a b : ℝ} (hb : 0 ≤ b) (hm : 0 ≤ (1 - a - b) / 2)
    (hp : 0 ≤ (1 + a - b) / 2) (k : ℕ) :
    ProbabilityTheory.moment id (2 * (k + 1)) (expMixtureMeasure a b) /
      ((2 * (k + 1)).factorial : ℝ) = 1 - b := by
  rw [moment_expMixtureMeasure_pos hb hm hp (by omega)]
  have hpow : (-1 : ℝ) ^ (2 * (k + 1)) = 1 := by
    rw [pow_mul]
    norm_num
  have hfac : ((2 * (k + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hpow]
  field_simp [hfac]
  ring

/-- `expMixtureMeasure a b` is non-degenerate whenever `b < 1`. -/
theorem isNonDegenerate_expMixtureMeasure {a b : ℝ} (hb1 : b < 1) :
    IsNonDegenerate (expMixtureMeasure a b) := by
  intro c hc
  have hpos_sing : expPosMeasure {c} = 0 := expPosMeasure_singleton c
  have hneg_sing : expNegMeasure {c} = 0 := expNegMeasure_singleton c
  have hdirac : (Measure.dirac c) {c} = 1 := by
    rw [Measure.dirac_apply' c (measurableSet_singleton c),
      Set.indicator_of_mem (rfl : c ∈ {c}), Pi.one_apply]
  have heval : expMixtureMeasure a b {c} = 1 := by
    rw [hc, hdirac]
  rw [expMixtureMeasure_def] at heval
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hneg_sing, hpos_sing, mul_zero, add_zero] at heval
  by_cases hc0 : c = 0
  · subst hc0
    rw [hdirac, mul_one] at heval
    have hlt : ENNReal.ofReal b < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hb1
    exact ne_of_lt hlt heval
  · have hzero : (Measure.dirac (0 : ℝ)) {c} = 0 := by
      rw [Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton c),
        Set.indicator_of_notMem (by simp [Ne.symm hc0])]
    rw [hzero, mul_zero] at heval
    exact zero_ne_one heval

/-- The standard symmetric Laplace distribution with density `(1 / 2) * exp (-|x|)`. -/
noncomputable def laplaceMeasure : Measure ℝ :=
  expMixtureMeasure 0 0

/-- Definitional equation for `laplaceMeasure`. -/
theorem laplaceMeasure_def : laplaceMeasure = expMixtureMeasure 0 0 := by
  rfl

/-- `laplaceMeasure` is a probability measure. -/
instance isProbabilityMeasure_laplaceMeasure : IsProbabilityMeasure laplaceMeasure :=
  isProbabilityMeasure_expMixtureMeasure (by norm_num) (by norm_num) (by norm_num)

/-- Characteristic function of `laplaceMeasure`. -/
theorem charFun_laplaceMeasure (t : ℝ) :
    charFun laplaceMeasure t = 1 / (1 + (t : ℂ) ^ 2) := by
  rw [laplaceMeasure_def, charFun_expMixtureMeasure (by norm_num) (by norm_num) (by norm_num)]
  simp

private theorem expNegMeasure_eq_withDensity :
    expNegMeasure = volume.withDensity (fun x : ℝ ↦ exponentialPDF 1 (-x)) := by
  ext s hs
  rw [expNegMeasure_def, Measure.map_apply measurable_neg hs,
    TauCeti.Probability.expMeasure_eq_withDensity 1,
    withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hsymm :=
    hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ ↦ exponentialPDF 1 (-x)) s
  simpa [MeasurableEquiv.neg_apply, neg_neg] using hsymm

/-- `laplaceMeasure` equals Lebesgue measure with density `(1 / 2) * exp (-|x|)`. -/
theorem laplaceMeasure_eq_withDensity :
    laplaceMeasure =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-|x|))) := by
  rw [laplaceMeasure_def, expMixtureMeasure_def]
  simp only [ENNReal.ofReal_zero, zero_smul, zero_add, sub_zero, add_zero]
  have hpos : expPosMeasure = volume.withDensity (exponentialPDF 1) :=
    TauCeti.Probability.expMeasure_eq_withDensity 1
  rw [expNegMeasure_eq_withDensity, hpos]
  have hmeas1 : Measurable (fun x : ℝ ↦ exponentialPDF 1 (-x)) :=
    (ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)).comp measurable_neg
  have hmeas2 : Measurable (exponentialPDF 1) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  rw [← withDensity_smul (ENNReal.ofReal (1 / 2)) hmeas1,
    ← withDensity_smul (ENNReal.ofReal (1 / 2)) hmeas2,
    ← withDensity_add_left (hmeas1.const_smul _)]
  refine withDensity_congr_ae ?_
  have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hae] with x hx
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [exponentialPDF_of_nonneg (by linarith : 0 ≤ -x), exponentialPDF_of_neg hlt, mul_zero,
      add_zero, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_neg hlt]
    congr 1
    ring_nf
  · rw [exponentialPDF_of_neg (by linarith : -x < 0), exponentialPDF_of_nonneg (le_of_lt hgt),
      mul_zero, zero_add, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_pos hgt]
    congr 1
    ring_nf

/-! ### Iterated Laplace convolution densities and compound Poisson(1) with Laplace(1) jumps -/

/-- The `(n + 1)`-fold self-convolution density of the standard Laplace distribution. -/
noncomputable def laplaceIterDensity : ℕ → ℝ → ℝ
  | 0, x => (1 / 2 : ℝ) * Real.exp (-|x|)
  | n + 1, x => ∫ y : ℝ, laplaceIterDensity n (x - y) * ((1 / 2 : ℝ) * Real.exp (-|y|))

/-- Base case of `laplaceIterDensity`. -/
@[simp]
theorem laplaceIterDensity_zero (x : ℝ) :
    laplaceIterDensity 0 x = (1 / 2 : ℝ) * Real.exp (-|x|) := by
  rfl

/-- Recursive step of `laplaceIterDensity`. -/
@[simp]
theorem laplaceIterDensity_succ (n : ℕ) (x : ℝ) :
    laplaceIterDensity (n + 1) x =
      ∫ y : ℝ, laplaceIterDensity n (x - y) * ((1 / 2 : ℝ) * Real.exp (-|y|)) := by
  rfl

private theorem continuous_laplaceIterDensity_zero : Continuous (laplaceIterDensity 0) := by
  change Continuous (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-|x|))
  fun_prop

private theorem laplaceIterDensity_zero_nonneg (x : ℝ) : 0 ≤ laplaceIterDensity 0 x := by
  rw [laplaceIterDensity_zero]
  positivity

private theorem laplaceIterDensity_zero_le_half (x : ℝ) : laplaceIterDensity 0 x ≤ 1 / 2 := by
  rw [laplaceIterDensity_zero]
  have hexp : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])
  linarith

private theorem lintegral_laplaceIterDensity_zero :
    ∫⁻ x : ℝ, ENNReal.ofReal (laplaceIterDensity 0 x) ∂volume = 1 := by
  have h := congr_arg (fun μ : Measure ℝ ↦ μ Set.univ) laplaceMeasure_eq_withDensity
  simpa [withDensity_apply, Measure.restrict_univ, laplaceIterDensity_zero] using h.symm

private theorem integrable_laplaceIterDensity_zero :
    Integrable (laplaceIterDensity 0) volume := by
  refine ⟨continuous_laplaceIterDensity_zero.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall laplaceIterDensity_zero_nonneg)]
  rw [lintegral_laplaceIterDensity_zero]
  exact ENNReal.one_lt_top

private theorem integral_laplaceIterDensity_zero :
    ∫ x : ℝ, laplaceIterDensity 0 x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall laplaceIterDensity_zero_nonneg)
    continuous_laplaceIterDensity_zero.aestronglyMeasurable,
    lintegral_laplaceIterDensity_zero]
  simp

private theorem fourier_laplaceIterDensity_zero (t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (laplaceIterDensity 0 x : ℂ) =
      1 / (1 + (t : ℂ) ^ 2) := by
  have hcf := charFun_laplaceMeasure t
  rw [charFun_apply_real, laplaceMeasure_eq_withDensity] at hcf
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-|x|))) :=
    ENNReal.measurable_ofReal.comp continuous_laplaceIterDensity_zero.measurable
  have hlt : ∀ᵐ x ∂volume, ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-|x|)) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt] at hcf
  rw [← hcf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [laplaceIterDensity_zero, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  ring_nf

private theorem harnack_lower_laplaceIterDensity_zero (x u : ℝ) :
    Real.exp (-|u|) * laplaceIterDensity 0 x ≤ laplaceIterDensity 0 (x - u) := by
  rw [laplaceIterDensity_zero, laplaceIterDensity_zero]
  have htri : |x - u| ≤ |x| + |u| := abs_sub x u
  have hexp : Real.exp (-|u| + -|x|) ≤ Real.exp (-|x - u|) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [Real.exp_add] at hexp
  nlinarith

private structure IterProps (n : ℕ) : Prop where
  nonneg : ∀ x : ℝ, 0 ≤ laplaceIterDensity n x
  le_half : ∀ x : ℝ, laplaceIterDensity n x ≤ 1 / 2
  continuous : Continuous (laplaceIterDensity n)
  integrable : Integrable (laplaceIterDensity n) volume
  integral_eq_one : ∫ x : ℝ, laplaceIterDensity n x = 1
  harnack_lower : ∀ x u : ℝ,
    Real.exp (-|u|) * laplaceIterDensity n x ≤ laplaceIterDensity n (x - u)
  fourier : ∀ t : ℝ,
    ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (laplaceIterDensity n x : ℂ) =
      1 / (1 + (t : ℂ) ^ 2) ^ (n + 1)

private theorem iterProps_all (n : ℕ) : IterProps n := by
  induction n with
  | zero =>
    refine ⟨laplaceIterDensity_zero_nonneg, laplaceIterDensity_zero_le_half,
      continuous_laplaceIterDensity_zero, integrable_laplaceIterDensity_zero,
      integral_laplaceIterDensity_zero, harnack_lower_laplaceIterDensity_zero, ?_⟩
    intro t
    simpa using fourier_laplaceIterDensity_zero t
  | succ n ih =>
    have hbound_int : Integrable (fun y : ℝ ↦ (1 / 2 : ℝ) * laplaceIterDensity 0 y) volume :=
      integrable_laplaceIterDensity_zero.const_mul (1 / 2)
    have hslice_int : ∀ x : ℝ,
        Integrable (fun y : ℝ ↦ laplaceIterDensity n (x - y) * laplaceIterDensity 0 y) volume := by
      intro x
      refine hbound_int.mono'
        ((ih.continuous.comp (continuous_const.sub continuous_id)).mul
          continuous_laplaceIterDensity_zero).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (ih.nonneg _) (laplaceIterDensity_zero_nonneg _))]
      exact mul_le_mul_of_nonneg_right (ih.le_half _) (laplaceIterDensity_zero_nonneg _)
    have hnonneg : ∀ x : ℝ, 0 ≤ laplaceIterDensity (n + 1) x := by
      intro x
      rw [laplaceIterDensity_succ]
      exact integral_nonneg fun y ↦ mul_nonneg (ih.nonneg _) (laplaceIterDensity_zero_nonneg _)
    have hle_half : ∀ x : ℝ, laplaceIterDensity (n + 1) x ≤ 1 / 2 := by
      intro x
      rw [laplaceIterDensity_succ]
      calc
        ∫ y : ℝ, laplaceIterDensity n (x - y) * ((1 / 2 : ℝ) * Real.exp (-|y|))
            ≤ ∫ y : ℝ, (1 / 2 : ℝ) * laplaceIterDensity 0 y := by
              refine integral_mono (hslice_int x) hbound_int fun y ↦ ?_
              exact mul_le_mul_of_nonneg_right (ih.le_half _) (laplaceIterDensity_zero_nonneg _)
        _ = (1 / 2 : ℝ) * ∫ y : ℝ, laplaceIterDensity 0 y := integral_const_mul _ _
        _ = 1 / 2 := by rw [integral_laplaceIterDensity_zero, mul_one]
    have hcont : Continuous (laplaceIterDensity (n + 1)) := by
      refine continuous_of_dominated (bound := fun y : ℝ ↦ (1 / 2 : ℝ) * laplaceIterDensity 0 y)
        (fun x ↦ ((ih.continuous.comp (continuous_const.sub continuous_id)).mul
          continuous_laplaceIterDensity_zero).aestronglyMeasurable)
        (fun x ↦ Filter.Eventually.of_forall fun y ↦ ?_) hbound_int
        (Filter.Eventually.of_forall fun y ↦
          (ih.continuous.comp (continuous_id.sub continuous_const)).mul continuous_const)
      rw [Real.norm_eq_abs, ← laplaceIterDensity_zero y,
        abs_of_nonneg (mul_nonneg (ih.nonneg _) (laplaceIterDensity_zero_nonneg _))]
      exact mul_le_mul_of_nonneg_right (ih.le_half _) (laplaceIterDensity_zero_nonneg _)
    have hprod_int : Integrable
        (fun p : ℝ × ℝ ↦ laplaceIterDensity n (p.1 - p.2) * laplaceIterDensity 0 p.2)
        (volume.prod volume) := by
      rw [integrable_prod_iff'
        (by
          have h1 : Continuous (fun p : ℝ × ℝ ↦ laplaceIterDensity n (p.1 - p.2)) :=
            ih.continuous.comp (continuous_fst.sub continuous_snd)
          have h2 : Continuous (fun p : ℝ × ℝ ↦ laplaceIterDensity 0 p.2) :=
            continuous_laplaceIterDensity_zero.comp continuous_snd
          exact (h1.mul h2).aestronglyMeasurable)]
      refine ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
      · exact (ih.integrable.comp_sub_right y).mul_const (laplaceIterDensity 0 y)
      · have hEq :
            (fun y : ℝ ↦ ∫ x : ℝ, ‖laplaceIterDensity n (x - y) * laplaceIterDensity 0 y‖) =
              laplaceIterDensity 0 := by
          ext y
          have hnorm :
              (fun x : ℝ ↦ ‖laplaceIterDensity n (x - y) * laplaceIterDensity 0 y‖) =
                fun x : ℝ ↦ laplaceIterDensity n (x - y) * laplaceIterDensity 0 y := by
            ext x
            rw [Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (ih.nonneg _) (laplaceIterDensity_zero_nonneg _))]
          rw [hnorm, integral_mul_const, integral_sub_right_eq_self, ih.integral_eq_one, one_mul]
        rw [hEq]
        exact integrable_laplaceIterDensity_zero
    have hint : Integrable (laplaceIterDensity (n + 1)) volume := hprod_int.integral_prod_left
    have hint_one : ∫ x : ℝ, laplaceIterDensity (n + 1) x = 1 := by
      change ∫ x : ℝ, ∫ y : ℝ, laplaceIterDensity n (x - y) * laplaceIterDensity 0 y = 1
      rw [integral_integral_swap hprod_int]
      have hinner :
          (fun y : ℝ ↦ ∫ x : ℝ, laplaceIterDensity n (x - y) * laplaceIterDensity 0 y) =
            laplaceIterDensity 0 := by
        ext y
        rw [integral_mul_const, integral_sub_right_eq_self, ih.integral_eq_one, one_mul]
      rw [hinner, integral_laplaceIterDensity_zero]
    have hharnack : ∀ x u : ℝ,
        Real.exp (-|u|) * laplaceIterDensity (n + 1) x ≤ laplaceIterDensity (n + 1) (x - u) := by
      intro x u
      rw [laplaceIterDensity_succ, laplaceIterDensity_succ, ← integral_const_mul]
      refine integral_mono ((hslice_int x).const_mul _) (hslice_int (x - u)) fun y ↦ ?_
      have hstep := ih.harnack_lower (x - y) u
      have hsub : x - y - u = x - u - y := by ring
      rw [hsub] at hstep
      have hmul := mul_le_mul_of_nonneg_right hstep (laplaceIterDensity_zero_nonneg y)
      simpa [mul_assoc] using hmul
    have hfourier : ∀ t : ℝ,
        ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
          (laplaceIterDensity (n + 1) x : ℂ) = 1 / (1 + (t : ℂ) ^ 2) ^ (n + 2) := by
      intro t
      have hK_int : Integrable
          (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ)) *
            ((laplaceIterDensity n (p.1 - p.2) * laplaceIterDensity 0 p.2 : ℝ) : ℂ))
          (volume.prod volume) := by
        refine hprod_int.norm.mono' ?_ (Filter.Eventually.of_forall fun p ↦ ?_)
        · have h1 : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (p.1 : ℂ))) :=
            Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))
          have h2 : Continuous (fun p : ℝ × ℝ ↦
              ((laplaceIterDensity n (p.1 - p.2) * laplaceIterDensity 0 p.2 : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp
              ((ih.continuous.comp (continuous_fst.sub continuous_snd)).mul
                (continuous_laplaceIterDensity_zero.comp continuous_snd))
          exact (h1.mul h2).aestronglyMeasurable
        · have hre : (Complex.I * (t : ℂ) * (p.1 : ℂ)).re = 0 := by simp
          rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul, Complex.norm_real]
      have hrewrite :
          ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
            (laplaceIterDensity (n + 1) x : ℂ) =
          ∫ x : ℝ, ∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
            ((laplaceIterDensity n (x - y) * laplaceIterDensity 0 y : ℝ) : ℂ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [laplaceIterDensity_succ]
        change Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
            Complex.ofRealCLM (∫ y : ℝ, laplaceIterDensity n (x - y) * laplaceIterDensity 0 y) = _
        rw [← Complex.ofRealCLM.integral_comp_comm (hslice_int x), ← integral_const_mul]
        rfl
      rw [hrewrite, integral_integral_swap hK_int]
      have hinner : ∀ y : ℝ,
          ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
            ((laplaceIterDensity n (x - y) * laplaceIterDensity 0 y : ℝ) : ℂ) =
          (∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
            (laplaceIterDensity n x : ℂ)) *
            (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * (laplaceIterDensity 0 y : ℂ)) := by
        intro y
        have hshift := integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
            ((laplaceIterDensity n (x - y) * laplaceIterDensity 0 y : ℝ) : ℂ)) y
        rw [← hshift]
        have hfact :
            (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((x + y : ℝ) : ℂ)) *
              ((laplaceIterDensity n (x + y - y) * laplaceIterDensity 0 y : ℝ) : ℂ)) =
            fun x : ℝ ↦ (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
              (laplaceIterDensity n x : ℂ)) *
              (Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * (laplaceIterDensity 0 y : ℂ)) := by
          ext x
          rw [add_sub_cancel_right, Complex.ofReal_add, Complex.ofReal_mul, mul_add,
            Complex.exp_add]
          ring
        rw [hfact, integral_mul_const]
      simp_rw [hinner]
      rw [integral_const_mul, ih.fourier t, fourier_laplaceIterDensity_zero t,
        one_div_mul_one_div, ← pow_succ]
    exact ⟨hnonneg, hle_half, hcont, hint, hint_one, hharnack, hfourier⟩

/-- Nonnegativity of `laplaceIterDensity`. -/
theorem laplaceIterDensity_nonneg (n : ℕ) (x : ℝ) : 0 ≤ laplaceIterDensity n x :=
  (iterProps_all n).nonneg x

/-- Uniform upper bound `1 / 2` on `laplaceIterDensity`. -/
theorem laplaceIterDensity_le_half (n : ℕ) (x : ℝ) : laplaceIterDensity n x ≤ 1 / 2 :=
  (iterProps_all n).le_half x

/-- Continuity of `laplaceIterDensity n`. -/
theorem continuous_laplaceIterDensity (n : ℕ) : Continuous (laplaceIterDensity n) :=
  (iterProps_all n).continuous

/-- Measurability of `laplaceIterDensity n`. -/
theorem measurable_laplaceIterDensity (n : ℕ) : Measurable (laplaceIterDensity n) :=
  (continuous_laplaceIterDensity n).measurable

/-- Integrability of `laplaceIterDensity n` against Lebesgue measure. -/
theorem integrable_laplaceIterDensity (n : ℕ) : Integrable (laplaceIterDensity n) volume :=
  (iterProps_all n).integrable

/-- `laplaceIterDensity n` integrates to `1`. -/
theorem integral_laplaceIterDensity (n : ℕ) : ∫ x : ℝ, laplaceIterDensity n x = 1 :=
  (iterProps_all n).integral_eq_one

/-- Lower Harnack inequality for `laplaceIterDensity`. -/
theorem harnack_lower_laplaceIterDensity (n : ℕ) (x u : ℝ) :
    Real.exp (-|u|) * laplaceIterDensity n x ≤ laplaceIterDensity n (x - u) :=
  (iterProps_all n).harnack_lower x u

/-- Upper Harnack inequality for `laplaceIterDensity`. -/
theorem harnack_upper_laplaceIterDensity (n : ℕ) (x u : ℝ) :
    laplaceIterDensity n (x - u) ≤ Real.exp |u| * laplaceIterDensity n x := by
  have h := harnack_lower_laplaceIterDensity n (x - u) (-u)
  rw [abs_neg, sub_neg_eq_add, sub_add_cancel] at h
  have hpos : 0 < Real.exp |u| := Real.exp_pos |u|
  have hmul := mul_le_mul_of_nonneg_left h hpos.le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- Fourier transform of `laplaceIterDensity n`. -/
theorem fourier_laplaceIterDensity (n : ℕ) (t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (laplaceIterDensity n x : ℂ) =
      1 / (1 + (t : ℂ) ^ 2) ^ (n + 1) :=
  (iterProps_all n).fourier t

/-- The continuous density component of the compound Poisson(1) distribution with Laplace(1)
jumps. -/
noncomputable def cpLaplaceDensity (x : ℝ) : ℝ :=
  ∑' n : ℕ, Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x

/-- Definitional equation for `cpLaplaceDensity`. -/
theorem cpLaplaceDensity_def :
    cpLaplaceDensity = fun x : ℝ ↦
      ∑' n : ℕ, Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x := by
  rfl

/-- Evaluation formula for `cpLaplaceDensity`. -/
@[simp]
theorem cpLaplaceDensity_apply (x : ℝ) :
    cpLaplaceDensity x =
      ∑' n : ℕ, Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x := by
  rfl

private theorem hasSum_inv_factorial_succ :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1).factorial : ℝ)) (Real.exp 1 - 1) := by
  have hexp : HasSum (fun n : ℕ ↦ (1 : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp 1) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  have h0 : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n.factorial : ℝ)) (Real.exp 1) := by
    simpa using hexp
  have hshift := (hasSum_nat_add_iff' 1).mpr h0
  simpa [Finset.sum_range_one] using hshift

private theorem hasSum_poisson_weights :
    HasSum (fun n : ℕ ↦ Real.exp (-1) / ((n + 1).factorial : ℝ)) (1 - Real.exp (-1)) := by
  have h := hasSum_inv_factorial_succ.mul_left (Real.exp (-1))
  have hval : Real.exp (-1) * (Real.exp 1 - 1) = 1 - Real.exp (-1) := by
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hval] at h
  simpa [div_eq_mul_inv, mul_assoc] using h

private theorem summable_cpLaplaceDensity_term (x : ℝ) :
    Summable (fun n : ℕ ↦ Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    (hasSum_poisson_weights.summable.mul_right (1 / 2 : ℝ))
  · exact mul_nonneg (div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))
      (laplaceIterDensity_nonneg n x)
  · exact mul_le_mul_of_nonneg_left (laplaceIterDensity_le_half n x)
      (div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))

/-- Continuity of `cpLaplaceDensity`. -/
theorem continuous_cpLaplaceDensity : Continuous cpLaplaceDensity := by
  refine continuous_tsum
    (fun n ↦ continuous_const.mul (continuous_laplaceIterDensity n))
    (hasSum_poisson_weights.summable.mul_right (1 / 2 : ℝ))
    (fun n x ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))
      (laplaceIterDensity_nonneg n x))]
  exact mul_le_mul_of_nonneg_left (laplaceIterDensity_le_half n x)
    (div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))

/-- Measurability of `cpLaplaceDensity`. -/
theorem measurable_cpLaplaceDensity : Measurable cpLaplaceDensity :=
  continuous_cpLaplaceDensity.measurable

/-- Explicit exponential lower bound on `cpLaplaceDensity`. -/
theorem cpLaplaceDensity_ge_exp_mul_laplace (x : ℝ) :
    Real.exp (-1) * ((1 / 2 : ℝ) * Real.exp (-|x|)) ≤ cpLaplaceDensity x := by
  rw [cpLaplaceDensity_apply]
  have hle := (summable_cpLaplaceDensity_term x).le_tsum 0 (fun n _ ↦
    mul_nonneg (div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))
      (laplaceIterDensity_nonneg n x))
  simpa [laplaceIterDensity_zero] using hle

/-- Strict positivity of `cpLaplaceDensity`. -/
theorem cpLaplaceDensity_pos (x : ℝ) : 0 < cpLaplaceDensity x := by
  have hpos : 0 < Real.exp (-1) * ((1 / 2 : ℝ) * Real.exp (-|x|)) := by positivity
  exact lt_of_lt_of_le hpos (cpLaplaceDensity_ge_exp_mul_laplace x)

/-- Lower Harnack inequality for `cpLaplaceDensity`. -/
theorem harnack_lower_cpLaplaceDensity (x u : ℝ) :
    Real.exp (-|u|) * cpLaplaceDensity x ≤ cpLaplaceDensity (x - u) := by
  rw [cpLaplaceDensity_apply, cpLaplaceDensity_apply, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_)
    ((summable_cpLaplaceDensity_term x).mul_left _)
    (summable_cpLaplaceDensity_term (x - u))
  have hw : 0 ≤ Real.exp (-1) / ((n + 1).factorial : ℝ) :=
    div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _)
  have hstep := mul_le_mul_of_nonneg_left (harnack_lower_laplaceIterDensity n x u) hw
  linarith [hstep]

/-- Upper Harnack inequality for `cpLaplaceDensity`. -/
theorem harnack_upper_cpLaplaceDensity (x u : ℝ) :
    cpLaplaceDensity (x - u) ≤ Real.exp |u| * cpLaplaceDensity x := by
  have h := harnack_lower_cpLaplaceDensity (x - u) (-u)
  rw [abs_neg, sub_neg_eq_add, sub_add_cancel] at h
  have hpos : 0 < Real.exp |u| := Real.exp_pos |u|
  have hmul := mul_le_mul_of_nonneg_left h hpos.le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  exact hmul

/-- `cpLaplaceDensity` is integrable against Lebesgue measure. -/
theorem integrable_cpLaplaceDensity : Integrable cpLaplaceDensity volume := by
  refine ⟨continuous_cpLaplaceDensity.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun x ↦ (cpLaplaceDensity_pos x).le)]
  have hEq :
      (fun x : ℝ ↦ ENNReal.ofReal (cpLaplaceDensity x)) =
        fun x : ℝ ↦ ∑' n : ℕ, ENNReal.ofReal
          (Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x) := by
    ext x
    rw [cpLaplaceDensity_apply, ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))
        (laplaceIterDensity_nonneg n x))
      (summable_cpLaplaceDensity_term x)]
  have hmeas_n : ∀ n : ℕ, AEMeasurable
      (fun x : ℝ ↦ ENNReal.ofReal
        (Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x)) volume := fun n ↦
    (ENNReal.measurable_ofReal.comp
      (continuous_const.mul (continuous_laplaceIterDensity n)).measurable).aemeasurable
  rw [hEq, lintegral_tsum hmeas_n]
  have hterm : ∀ n : ℕ,
      ∫⁻ x : ℝ, ENNReal.ofReal
        (Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x) ∂volume =
        ENNReal.ofReal (Real.exp (-1) / ((n + 1).factorial : ℝ)) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_laplaceIterDensity n).const_mul _)
      (Filter.Eventually.of_forall fun x ↦
        mul_nonneg (div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))
          (laplaceIterDensity_nonneg n x)),
      integral_const_mul, integral_laplaceIterDensity n, mul_one]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))
    hasSum_poisson_weights.summable]
  exact ENNReal.ofReal_lt_top

/-- The integral of `cpLaplaceDensity` over `ℝ` is `1 - exp (-1)`. -/
theorem integral_cpLaplaceDensity : ∫ x : ℝ, cpLaplaceDensity x = 1 - Real.exp (-1) := by
  have hterm_int : ∀ n : ℕ,
      Integrable (fun x : ℝ ↦
        Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x) volume :=
    fun n ↦ (integrable_laplaceIterDensity n).const_mul _
  have hterm_norm : ∀ n : ℕ,
      ∫ x : ℝ, ‖Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x‖ =
        Real.exp (-1) / ((n + 1).factorial : ℝ) := by
    intro n
    have hEq :
        (fun x : ℝ ↦ ‖Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x‖) =
          fun x : ℝ ↦ Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x := by
      ext x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))
        (laplaceIterDensity_nonneg n x))]
    rw [hEq, integral_const_mul, integral_laplaceIterDensity n, mul_one]
  have hsum : Summable (fun n : ℕ ↦
      ∫ x : ℝ, ‖Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x‖) := by
    rw [show (fun n : ℕ ↦
        ∫ x : ℝ, ‖Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x‖) =
        fun n : ℕ ↦ Real.exp (-1) / ((n + 1).factorial : ℝ) from funext hterm_norm]
    exact hasSum_poisson_weights.summable
  rw [show ∫ x : ℝ, cpLaplaceDensity x =
      ∫ x : ℝ, ∑' n : ℕ, Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x from rfl,
    ← integral_tsum_of_summable_integral_norm hterm_int hsum]
  simp_rw [integral_const_mul, integral_laplaceIterDensity, mul_one]
  exact hasSum_poisson_weights.tsum_eq

/-- Fourier transform of `cpLaplaceDensity`. -/
theorem fourier_cpLaplaceDensity (t : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (cpLaplaceDensity x : ℂ) =
      Complex.exp (1 / (1 + (t : ℂ) ^ 2) - 1) - Complex.exp (-1) := by
  let F : ℕ → ℝ → ℂ := fun n x ↦
    Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) *
      ((Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x : ℝ) : ℂ)
  have hpoint :
      (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (cpLaplaceDensity x : ℂ)) =
        fun x : ℝ ↦ ∑' n : ℕ, F n x := by
    ext x
    rw [cpLaplaceDensity_apply, Complex.ofReal_tsum, ← tsum_mul_left]
  have hnorm_eq : ∀ n x,
      ‖F n x‖ = Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x := by
    intro n x
    have hre : (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp
    have hnn : 0 ≤ Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x :=
      mul_nonneg (div_nonneg (Real.exp_nonneg _) (Nat.cast_nonneg _))
        (laplaceIterDensity_nonneg n x)
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hnn]
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := by
    intro n
    refine ((integrable_laplaceIterDensity n).const_mul _).mono' ?_
      (Filter.Eventually.of_forall fun x ↦ by rw [hnorm_eq n x])
    have h1 : Continuous (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have h2 : Continuous (fun x : ℝ ↦
        ((Real.exp (-1) / ((n + 1).factorial : ℝ) * laplaceIterDensity n x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.mul (continuous_laplaceIterDensity n))
    exact (h1.mul h2).aestronglyMeasurable
  have hF_sum : Summable (fun n : ℕ ↦ ∫ x : ℝ, ‖F n x‖) := by
    have hval : (fun n : ℕ ↦ ∫ x : ℝ, ‖F n x‖) =
        fun n : ℕ ↦ Real.exp (-1) / ((n + 1).factorial : ℝ) := by
      ext n
      simp_rw [hnorm_eq n]
      rw [integral_const_mul, integral_laplaceIterDensity n, mul_one]
    rw [hval]
    exact hasSum_poisson_weights.summable
  rw [hpoint, ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm : ∀ n : ℕ,
      ∫ x : ℝ, F n x =
        Complex.exp (-1) * ((1 / (1 + (t : ℂ) ^ 2)) ^ (n + 1) / ((n + 1).factorial : ℂ)) := by
    intro n
    have hEq : F n = fun x : ℝ ↦ (Complex.exp (-1) / ((n + 1).factorial : ℂ)) *
        (Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (laplaceIterDensity n x : ℂ)) := by
      ext x
      dsimp only [F]
      push_cast
      ring
    rw [hEq, integral_const_mul, fourier_laplaceIterDensity n t, one_div_pow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  set z : ℂ := 1 / (1 + (t : ℂ) ^ 2)
  have hexp : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
    simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp z
  have hshift : HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1).factorial : ℂ)) (Complex.exp z - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hexp
  rw [hshift.tsum_eq, mul_sub, mul_one, ← Complex.exp_add, show (-1 : ℂ) + z = z - 1 by ring]

/-- The compound Poisson(1) probability distribution with standard Laplace(1) jumps. -/
noncomputable def cpLaplaceMeasure : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-1)) • Measure.dirac 0 +
    volume.withDensity (fun x ↦ ENNReal.ofReal (cpLaplaceDensity x))

/-- Definitional equation for `cpLaplaceMeasure`. -/
theorem cpLaplaceMeasure_def :
    cpLaplaceMeasure =
      ENNReal.ofReal (Real.exp (-1)) • Measure.dirac 0 +
        volume.withDensity (fun x ↦ ENNReal.ofReal (cpLaplaceDensity x)) := by
  rfl

/-- `cpLaplaceMeasure` is a probability measure. -/
instance isProbabilityMeasure_cpLaplaceMeasure : IsProbabilityMeasure cpLaplaceMeasure := by
  constructor
  rw [cpLaplaceMeasure_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_cpLaplaceDensity
    (Filter.Eventually.of_forall fun x ↦ (cpLaplaceDensity_pos x).le),
    integral_cpLaplaceDensity, ← ENNReal.ofReal_add (Real.exp_nonneg _)
    (by linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)])]
  norm_num

/-- Characteristic function of `cpLaplaceMeasure`. -/
theorem charFun_cpLaplaceMeasure (t : ℝ) :
    charFun cpLaplaceMeasure t = Complex.exp (1 / (1 + (t : ℂ) ^ 2) - 1) := by
  rw [charFun_apply_real, cpLaplaceMeasure_def]
  have hfin : IsFiniteMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (cpLaplaceDensity x))) :=
    by
      constructor
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal integrable_cpLaplaceDensity
          (Filter.Eventually.of_forall fun x ↦ (cpLaplaceDensity_pos x).le)]
      exact ENNReal.ofReal_lt_top
  have h1 : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (ENNReal.ofReal (Real.exp (-1)) • Measure.dirac 0) :=
    (integrable_charFunKernel (Measure.dirac 0) t).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (volume.withDensity (fun x ↦ ENNReal.ofReal (cpLaplaceDensity x))) :=
    integrable_charFunKernel _ t
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (cpLaplaceDensity x)) :=
    ENNReal.measurable_ofReal.comp measurable_cpLaplaceDensity
  rw [integral_add_measure h1 h2, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), integral_dirac,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hrew :
      ∫ x : ℝ, (ENNReal.ofReal (cpLaplaceDensity x)).toReal •
        Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
      ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (cpLaplaceDensity x : ℂ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (cpLaplaceDensity_pos x).le, Complex.real_smul]
    ring_nf
  rw [hrew, fourier_cpLaplaceDensity t]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, Complex.real_smul, mul_one,
    Complex.ofReal_exp]
  push_cast
  ring

/-- `cpLaplaceMeasure` is non-degenerate. -/
theorem isNonDegenerate_cpLaplaceMeasure : IsNonDegenerate cpLaplaceMeasure := by
  intro c hc
  have hdirac : (Measure.dirac c) {c} = 1 := by
    rw [Measure.dirac_apply' c (measurableSet_singleton c),
      Set.indicator_of_mem (rfl : c ∈ {c}), Pi.one_apply]
  have heval : cpLaplaceMeasure {c} = 1 := by
    rw [hc, hdirac]
  rw [cpLaplaceMeasure_def] at heval
  have hdens :
      (volume.withDensity (fun x ↦ ENNReal.ofReal (cpLaplaceDensity x))) {c} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton c)]
    simp
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hdens, add_zero] at heval
  by_cases hc0 : c = 0
  · subst hc0
    rw [hdirac, mul_one] at heval
    have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hlt : ENNReal.ofReal (Real.exp (-1)) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hexp_lt
    exact ne_of_lt hlt heval
  · have hzero : (Measure.dirac (0 : ℝ)) {c} = 0 := by
      rw [Measure.dirac_apply' (0 : ℝ) (measurableSet_singleton c),
        Set.indicator_of_notMem (by simp [Ne.symm hc0])]
    rw [hzero, mul_zero] at heval
    exact zero_ne_one heval

end Papers.arxiv_2403_11906
