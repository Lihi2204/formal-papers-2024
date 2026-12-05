module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonwoo Kang, Heehyun Park, "Accelerated
   Evaluation of Ollivier-Ricci Curvature Lower Bounds: Bridging Theory and Computation",
   arXiv:2405.13302 (v1), https://arxiv.org/abs/2405.13302v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphCurvature.OllivierRicci
public import PaperLib.Combinatorics.Hypergraph.Metric
public import PaperLib.Probability.Coupling.PathCoupling
public import Mathlib.InformationTheory.Hamming
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic

/-!
# Definitions and Lower-Bound Formulas for Ollivier–Ricci Curvature on Integer Metric Spaces

Core definitions, canonical carrier bridges, and closed-form Wasserstein / Ollivier–Ricci
curvature lower-bound formulas for discrete metric spaces with integer-valued distances,
following Kang and Park (`arXiv:2405.13302v1`).

## Main declarations

- `Papers.arxiv_2405_13302.IsIntegerMetric`: predicate characterizing metric spaces whose
  distance function takes natural-number values (`∀ x y, ∃ n : ℕ, dist x y = n`), together with
  instances/proofs for connected simple graphs (`SimpleGraph.WithGraphMetric`),
  `IntLattice n` (`Fin n → ℤ` under the `ℓ¹` metric), and Hamming spaces
  `Hamming (fun _ : Fin n ↦ α)`.
- `Papers.arxiv_2405_13302.IsUnitBallSupported`,
  `Papers.arxiv_2405_13302.IsFinitelySupported`, `Papers.arxiv_2405_13302.localKernel`,
  `Papers.arxiv_2405_13302.ollivierCurvature_localKernel_eq`: local probability measure
  support conditions and bridge to `ProbabilityTheory.ollivierCurvature`.
- `Papers.arxiv_2405_13302.jostLiuGeneralWassersteinBound`,
  `Papers.arxiv_2405_13302.jostLiuGeneralCurvatureBound`: closed-form upper bound on `W₁`
  and lower bound on `κ(x, y)` on integer metric spaces.
- `Papers.arxiv_2405_13302.lazyMeasure`, `Papers.arxiv_2405_13302.lazinessParam`,
  `Papers.arxiv_2405_13302.nonLazyComponent`,
  `Papers.arxiv_2405_13302.fastWassersteinBound`,
  `Papers.arxiv_2405_13302.fastCurvatureBound`: lazy local measures
  and laziness-decomposed curvature bounds.

## Source correspondence

- `\label{section:intmetrics}` (`main.tex`, lines 108–115):
  `IsIntegerMetric` and canonical examples (`WithGraphMetric`, `IntLattice`, `Hamming`).
- `\label{eq:orc}` (`main.tex`, lines 132–138): `localKernel` and
  `ollivierCurvature_localKernel_eq` via `ProbabilityTheory.ollivierCurvature`.
- `\label{thm:general}` (`main.tex`, lines 191–202): `jostLiuGeneralWassersteinBound`,
  `jostLiuGeneralCurvatureBound`.
- `\label{thm:alphacurv}` (`main.tex`, lines 208–216): `lazyMeasure`.
- `\label{thm:main}` (`main.tex`, lines 230–242): `lazinessParam`, `nonLazyComponent`,
  `fastWassersteinBound`, `fastCurvatureBound`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the sum-range discrepancy
in Algorithm 1.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2405_13302

/-! ### 1. Metric Spaces on Integers -/

section IntegerMetric

/-- A metric space `(X, d)` is a *metric space on integers* if
every pairwise distance `dist x y` is a natural number. -/
def IsIntegerMetric (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ n : ℕ, dist x y = (n : ℝ)

/-- Definitional unfolding for `IsIntegerMetric`. -/
lemma isIntegerMetric_def (X : Type*) [MetricSpace X] :
    IsIntegerMetric X ↔ ∀ x y : X, ∃ n : ℕ, dist x y = (n : ℝ) :=
  Iff.rfl

section General

variable {X : Type*} [MetricSpace X]

/-- Extract the natural-number distance witness for two points in an integer metric space. -/
noncomputable def IsIntegerMetric.natDist (h : IsIntegerMetric X) (x y : X) : ℕ :=
  (h x y).choose

/-- In an integer metric space, `dist x y` equals `(h.natDist x y : ℝ)`. -/
theorem IsIntegerMetric.dist_eq_natDist (h : IsIntegerMetric X) (x y : X) :
    dist x y = (h.natDist x y : ℝ) :=
  (h x y).choose_spec

/-- Distinct points in an integer metric space have distance at least `1`. -/
theorem IsIntegerMetric.one_le_dist_of_ne (h : IsIntegerMetric X) {x y : X} (hne : x ≠ y) :
    (1 : ℝ) ≤ dist x y := by
  rw [h.dist_eq_natDist]
  have hpos : 0 < h.natDist x y := by
    by_contra h0
    have hz : h.natDist x y = 0 := Nat.eq_zero_of_not_pos h0
    have hd0 : dist x y = 0 := by rw [h.dist_eq_natDist, hz, Nat.cast_zero]
    exact hne (dist_eq_zero.1 hd0)
  exact_mod_cast hpos

/-- Every point at distance `≤ 1` from `x` in an integer metric space either equals `x` or has
distance `1` from `x`. -/
theorem IsIntegerMetric.eq_or_dist_eq_one_of_dist_le_one (h : IsIntegerMetric X) {x z : X}
    (hz : dist x z ≤ 1) : z = x ∨ dist x z = 1 := by
  by_cases hzx : z = x
  · exact Or.inl hzx
  · exact Or.inr (le_antisymm hz (h.one_le_dist_of_ne (Ne.symm hzx)))

end General

/-- Every Hamming space `Hamming (fun _ : Fin n ↦ α)` is a metric space on integers. -/
theorem isIntegerMetric_hamming (n : ℕ) (α : Type*) [DecidableEq α] :
    IsIntegerMetric (Hamming (fun _ : Fin n ↦ α)) := by
  intro x y
  refine ⟨hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y), ?_⟩
  simp [Hamming.dist_eq_hammingDist]

/-- The `n`-dimensional integer lattice `ℤⁿ` equipped with the `ℓ¹` metric
`d(x, y) = ∑ i, |x_i - y_i|`. -/
@[ext]
structure IntLattice (n : ℕ) where
  /-- Coordinate vector in `Fin n → ℤ`. -/
  toFun : Fin n → ℤ

/-- Canonical `MetricSpace` instance on `IntLattice n` via the `ℓ¹` distance. -/
noncomputable instance instMetricSpaceIntLattice (n : ℕ) : MetricSpace (IntLattice n) where
  dist x y := ∑ i : Fin n, ((x.toFun i - y.toFun i).natAbs : ℝ)
  dist_self x := by simp
  dist_comm x y := Finset.sum_congr rfl fun i _ ↦ by
    congr 1; omega
  dist_triangle x y z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htri : (x.toFun i - z.toFun i).natAbs ≤
        (x.toFun i - y.toFun i).natAbs + (y.toFun i - z.toFun i).natAbs := by
      have h1 := abs_sub_le (x.toFun i) (y.toFun i) (z.toFun i)
      omega
    exact_mod_cast htri
  eq_of_dist_eq_zero {x y} h := by
    ext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        (0 : ℝ) ≤ ((x.toFun j - y.toFun j).natAbs : ℝ) :=
      fun j _ ↦ by positivity
    have hi0 : ((x.toFun i - y.toFun i).natAbs : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 h i (Finset.mem_univ i)
    have hnat0 : (x.toFun i - y.toFun i).natAbs = 0 := Nat.cast_eq_zero.1 hi0
    exact sub_eq_zero.1 (Int.natAbs_eq_zero.1 hnat0)

/-- `IntLattice n` is a metric space on integers. -/
theorem isIntegerMetric_intLattice (n : ℕ) : IsIntegerMetric (IntLattice n) := by
  intro x y
  refine ⟨∑ i : Fin n, (x.toFun i - y.toFun i).natAbs, ?_⟩
  change ∑ i : Fin n, ((x.toFun i - y.toFun i).natAbs : ℝ) =
    ((∑ i : Fin n, (x.toFun i - y.toFun i).natAbs : ℕ) : ℝ)
  rw [Nat.cast_sum]

/-- Connected simple graphs equipped with shortest-path distance (`SimpleGraph.WithGraphDist`)
form a metric space on integers. -/
theorem isIntegerMetric_withGraphDist {V : Type*} (G : SimpleGraph V) [Fact G.Connected] :
    IsIntegerMetric G.WithGraphDist := by
  intro x y
  refine ⟨G.dist x.toVert y.toVert, ?_⟩
  rfl

end IntegerMetric

/-! ### 2. Local Probability Measures and Ollivier–Ricci Curvature -/

section LocalMeasures

/-- A family of local measures `μ : X → Measure X` is *supported on closed unit balls* if
`μ x {z} = 0` whenever `1 < dist x z`. -/
def IsUnitBallSupported {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : X → Measure X) :
    Prop :=
  ∀ x z : X, 1 < dist x z → μ x {z} = 0

/-- Definitional unfolding for `IsUnitBallSupported`. -/
lemma isUnitBallSupported_def {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : X → Measure X) :
    IsUnitBallSupported μ ↔ ∀ x z : X, 1 < dist x z → μ x {z} = 0 :=
  Iff.rfl

/-- A family of local measures `μ : X → Measure X` is *finitely supported* if each `μ x`
concentrates outside a finite set `S : Finset X` with zero mass. -/
def IsFinitelySupported {X : Type*} [MeasurableSpace X] (μ : X → Measure X) : Prop :=
  ∀ x : X, ∃ S : Finset X, μ x (S : Set X)ᶜ = 0

/-- Definitional unfolding for `IsFinitelySupported`. -/
lemma isFinitelySupported_def {X : Type*} [MeasurableSpace X] (μ : X → Measure X) :
    IsFinitelySupported μ ↔ ∀ x : X, ∃ S : Finset X, μ x (S : Set X)ᶜ = 0 :=
  Iff.rfl

/-- Package a discrete local measure family `μ : X → Measure X` as a `ProbabilityTheory.Kernel`. -/
def localKernel {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (μ : X → Measure X) : Kernel X X :=
  Kernel.mk μ Measurable.of_discrete

/-- Application of `localKernel μ` at `x` returns `μ x`. -/
@[simp, grind =]
theorem localKernel_apply {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (μ : X → Measure X) (x : X) : localKernel μ x = μ x :=
  rfl

/-- When each `μ x` is a probability measure, `localKernel μ` is a Markov kernel. -/
instance instIsMarkovKernelLocalKernel {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (μ : X → Measure X) [∀ x, IsProbabilityMeasure (μ x)] :
    IsMarkovKernel (localKernel μ) where
  isProbabilityMeasure x := inferInstanceAs (IsProbabilityMeasure (μ x))

/-- Ollivier–Ricci curvature of `localKernel μ` between `x` and `y`. -/
theorem ollivierCurvature_localKernel_eq {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : X → Measure X) (x y : X) :
    ollivierCurvature (localKernel μ) x y =
      1 - (TauCeti.wassersteinEDist 1 (μ x) (μ y)).toReal / dist x y := by
  rw [ollivierCurvature_def, localKernel_apply, localKernel_apply]

/-- Across an adjacent pair `dist x y = 1`, `κ(x, y) = 1 - W₁(μ x, μ y).toReal`. -/
theorem ollivierCurvature_localKernel_of_dist_eq_one {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (μ : X → Measure X) {x y : X}
    (hxy : dist x y = 1) :
    ollivierCurvature (localKernel μ) x y =
      1 - (TauCeti.wassersteinEDist 1 (μ x) (μ y)).toReal := by
  rw [ollivierCurvature_localKernel_eq, hxy, div_one]

/-- Positive part `(r)_+ = max r 0` as used in `\label{thm:general}` and `\label{thm:main}`. -/
def posPart (r : ℝ) : ℝ := max r 0

/-- Definitional unfolding for `posPart`. -/
lemma posPart_def (r : ℝ) : posPart r = max r 0 := rfl

/-- `posPart r` is always nonnegative. -/
@[simp]
theorem posPart_nonneg (r : ℝ) : 0 ≤ posPart r :=
  le_max_right r 0

/-- `posPart r = r` when `0 ≤ r`. -/
theorem posPart_of_nonneg {r : ℝ} (hr : 0 ≤ r) : posPart r = r :=
  max_eq_left hr

/-- `posPart r = 0` when `r ≤ 0`. -/
theorem posPart_of_nonpos {r : ℝ} (hr : r ≤ 0) : posPart r = 0 :=
  max_eq_right hr

end LocalMeasures

/-! ### 3. Closed-Form Wasserstein Upper Bounds and Curvature Lower Bounds -/

section Bounds

/-- Closed-form upper bound on `W₁(μ x, μ y)` from Theorem 1 over a
finite set `C` of common neighbors (`dist x z = 1 ∧ dist y z = 1`). -/
noncomputable def jostLiuGeneralWassersteinBound {X : Type*} [MeasurableSpace X]
    (μ : X → Measure X) (C : Finset X) (x y : X) : ℝ :=
  let sMax := ∑ z ∈ C, max (μ x {z}).toReal (μ y {z}).toReal
  let sMin := ∑ z ∈ C, min (μ x {z}).toReal (μ y {z}).toReal
  1 + (posPart (1 - (μ x {y}).toReal - (μ y {x}).toReal - sMax) +
    posPart (1 - (μ x {y}).toReal - (μ y {x}).toReal - sMin) - sMin)

/-- Definitional equation for `jostLiuGeneralWassersteinBound`. -/
lemma jostLiuGeneralWassersteinBound_def {X : Type*} [MeasurableSpace X]
    (μ : X → Measure X) (C : Finset X) (x y : X) :
    jostLiuGeneralWassersteinBound μ C x y =
      1 + (posPart (1 - (μ x {y}).toReal - (μ y {x}).toReal -
          ∑ z ∈ C, max (μ x {z}).toReal (μ y {z}).toReal) +
        posPart (1 - (μ x {y}).toReal - (μ y {x}).toReal -
          ∑ z ∈ C, min (μ x {z}).toReal (μ y {z}).toReal) -
        ∑ z ∈ C, min (μ x {z}).toReal (μ y {z}).toReal) :=
  rfl

/-- Closed-form lower bound on `κ(x, y)` from Theorem 1 over a finite set
`C` of common neighbors. -/
noncomputable def jostLiuGeneralCurvatureBound {X : Type*} [MeasurableSpace X]
    (μ : X → Measure X) (C : Finset X) (x y : X) : ℝ :=
  1 - jostLiuGeneralWassersteinBound μ C x y

/-- Definitional equation for `jostLiuGeneralCurvatureBound`. -/
lemma jostLiuGeneralCurvatureBound_def {X : Type*} [MeasurableSpace X]
    (μ : X → Measure X) (C : Finset X) (x y : X) :
    jostLiuGeneralCurvatureBound μ C x y =
      -posPart (1 - (μ x {y}).toReal - (μ y {x}).toReal -
          ∑ z ∈ C, max (μ x {z}).toReal (μ y {z}).toReal) -
        posPart (1 - (μ x {y}).toReal - (μ y {x}).toReal -
          ∑ z ∈ C, min (μ x {z}).toReal (μ y {z}).toReal) +
        ∑ z ∈ C, min (μ x {z}).toReal (μ y {z}).toReal := by
  rw [jostLiuGeneralCurvatureBound, jostLiuGeneralWassersteinBound_def]
  ring

/-- The `α`-lazy modification `μ_x^α = α δ_x + (1 - α) μ_x`. -/
noncomputable def lazyMeasure {X : Type*} [MeasurableSpace X]
    (α : ℝ) (μ : X → Measure X) (x : X) : Measure X :=
  ENNReal.ofReal α • Measure.dirac x + ENNReal.ofReal (1 - α) • μ x

/-- Definitional equation for `lazyMeasure`. -/
lemma lazyMeasure_def {X : Type*} [MeasurableSpace X]
    (α : ℝ) (μ : X → Measure X) (x : X) :
    lazyMeasure α μ x = ENNReal.ofReal α • Measure.dirac x + ENNReal.ofReal (1 - α) • μ x :=
  rfl

/-- Evaluation of `lazyMeasure α μ x` on a singleton `{z}`. -/
@[simp, grind =]
theorem lazyMeasure_singleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (α : ℝ) (μ : X → Measure X) (x z : X) :
    lazyMeasure α μ x {z} =
      ENNReal.ofReal α * Measure.dirac x {z} + ENNReal.ofReal (1 - α) * μ x {z} := by
  simp [lazyMeasure_def]

/-- For `α ∈ [0, 1]` and a probability measure `μ x`, `lazyMeasure α μ x` is a probability
measure. -/
theorem isProbabilityMeasure_lazyMeasure {X : Type*} [MeasurableSpace X] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (μ : X → Measure X) (x : X) [IsProbabilityMeasure (μ x)] :
    IsProbabilityMeasure (lazyMeasure α μ x) := by
  refine ⟨?_⟩
  rw [lazyMeasure_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hα0 (sub_nonneg.2 hα1), add_sub_cancel, ENNReal.ofReal_one]

/-- Shared laziness parameter `α = min (μ x {x}).toReal (μ y {y}).toReal`. -/
noncomputable def lazinessParam {X : Type*} [MeasurableSpace X]
    (μ : X → Measure X) (x y : X) : ℝ :=
  min (μ x {x}).toReal (μ y {y}).toReal

/-- Definitional equation for `lazinessParam`. -/
lemma lazinessParam_def {X : Type*} [MeasurableSpace X]
    (μ : X → Measure X) (x y : X) :
    lazinessParam μ x y = min (μ x {x}).toReal (μ y {y}).toReal :=
  rfl

/-- Renormalized residual measure `ν_x = (1 - α)⁻¹ (μ_x - α δ_x)` after removing laziness `α`. -/
noncomputable def nonLazyComponent {X : Type*} [MeasurableSpace X]
    (α : ℝ) (μ : X → Measure X) (x : X) : Measure X :=
  Measure.sum fun z : X ↦
    (ENNReal.ofReal ((1 - α)⁻¹) * (μ x {z} - ENNReal.ofReal α * Measure.dirac x {z})) •
      Measure.dirac z

/-- Definitional equation for `nonLazyComponent`. -/
lemma nonLazyComponent_def {X : Type*} [MeasurableSpace X]
    (α : ℝ) (μ : X → Measure X) (x : X) :
    nonLazyComponent α μ x =
      Measure.sum fun z : X ↦
        (ENNReal.ofReal ((1 - α)⁻¹) * (μ x {z} - ENNReal.ofReal α * Measure.dirac x {z})) •
          Measure.dirac z :=
  rfl

/-- Evaluation of `nonLazyComponent α μ x` on a singleton `{z}`. -/
@[simp, grind =]
theorem nonLazyComponent_singleton {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (α : ℝ) (μ : X → Measure X) (x z : X) :
    nonLazyComponent α μ x {z} =
      ENNReal.ofReal ((1 - α)⁻¹) * (μ x {z} - ENNReal.ofReal α * Measure.dirac x {z}) := by
  classical
  rw [nonLazyComponent_def, Measure.sum_apply _ (measurableSet_singleton z), tsum_eq_single z]
  · simp
  · intro b hb
    simp [hb]

/-- Fast `O(n)` upper bound on `W₁(μ x, μ y)` from Theorem 3 and corrected
Algorithm 1. -/
noncomputable def fastWassersteinBound {X : Type*} [MeasurableSpace X]
    (μ : X → Measure X) (C : Finset X) (x y : X) : ℝ :=
  let α := lazinessParam μ x y
  let ν := nonLazyComponent α μ
  α + (1 - α) * jostLiuGeneralWassersteinBound ν C x y

/-- Definitional equation for `fastWassersteinBound`. -/
lemma fastWassersteinBound_def {X : Type*} [MeasurableSpace X]
    (μ : X → Measure X) (C : Finset X) (x y : X) :
    fastWassersteinBound μ C x y =
      lazinessParam μ x y +
        (1 - lazinessParam μ x y) *
          jostLiuGeneralWassersteinBound (nonLazyComponent (lazinessParam μ x y) μ) C x y :=
  rfl

/-- Fast `O(n)` lower bound on `κ(x, y)` from Theorem 3. -/
noncomputable def fastCurvatureBound {X : Type*} [MeasurableSpace X]
    (μ : X → Measure X) (C : Finset X) (x y : X) : ℝ :=
  let α := lazinessParam μ x y
  let ν := nonLazyComponent α μ
  (1 - α) * jostLiuGeneralCurvatureBound ν C x y

/-- Definitional equation for `fastCurvatureBound`. -/
lemma fastCurvatureBound_def {X : Type*} [MeasurableSpace X]
    (μ : X → Measure X) (C : Finset X) (x y : X) :
    fastCurvatureBound μ C x y =
      (1 - lazinessParam μ x y) *
        jostLiuGeneralCurvatureBound (nonLazyComponent (lazinessParam μ x y) μ) C x y :=
  rfl

/-- Relation `fastCurvatureBound = 1 - fastWassersteinBound`. -/
theorem fastCurvatureBound_eq_one_sub {X : Type*} [MeasurableSpace X]
    (μ : X → Measure X) (C : Finset X) (x y : X) :
    fastCurvatureBound μ C x y = 1 - fastWassersteinBound μ C x y := by
  rw [fastCurvatureBound_def, fastWassersteinBound_def, jostLiuGeneralCurvatureBound]
  ring

end Bounds

end Papers.arxiv_2405_13302
