module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Jameson Graber, Brady Zimmerman, "A
   Model Problem for First Order Mean Field Games with Discrete Initial Data", arXiv:2405.01424,
   https://arxiv.org/abs/2405.01424, DOI: https://doi.org/10.2140/involve.2026.19.121. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
public import TauCeti.MeasureTheory.Measure.WithDensity

import TauCeti.Probability.Density

/-!
# Definitions and Interval Geometry for First-Order Mean Field Games with Discrete Initial Data

Core definitions, equilibrium predicates, parabola envelope constructions, effective-domain
interval geometry, and parabola intersection identities for the static density-penalized
first-order mean field game with discrete initial data of P. Jameson Graber and Brady Zimmerman
(*A Model Problem for First Order Mean Field Games with Discrete Initial Data*,
`arXiv:2405.01424v2`, Involve 19 (2026), 121–143), proved under standard Lean axioms.

1. **Continuous probability densities and quadratic-plus-density cost functional**:
   `IsContinuousPdf`, `costJ`, `minCost`, and `minimizerSet`, with density-measure bridges and
   compactness/attainment of `minimizerSet`.
2. **Nash equilibrium couplings**: `IsEquilibriumPair` and `IsNashEquilibrium`, with density
   uniqueness and support optimality.
3. **Bubble parabolas, envelope density, active sets, and mass map**:
   `bubbleParabola`, `bubbleDensity`, `bubbleSet`, `bubbleMass`, and `bubbleMassMap`, including
   uniform Lipschitz bounds in `C`, compact support, integrability, convexity, compactness, and
   the interval trichotomy.
4. **Interval endpoints, effective domain, and parabola intersections**:
   `bubbleLeft`, `bubbleRight`, `bubbleLength`, `bubbleDomain`, `parabolaIntersection`,
   `bubbleRightFormula`, `bubbleLeftFormula`, and `bubbleLengthFormula`, including positive-mass /
   positive-length equivalence, interior positivity and disjointness, Lebesgue-null pairwise
   intersections, and integral decomposition `∫ y, bubbleDensity x C y = ∑ j, bubbleMass x C j`.

## Main declarations

- `Papers.«arxiv-2405.01424».IsContinuousPdf`,
  `Papers.«arxiv-2405.01424».IsContinuousPdf.isProbabilityMeasure_withDensity`,
  `Papers.«arxiv-2405.01424».IsContinuousPdf.withDensity_apply`,
  `Papers.«arxiv-2405.01424».IsContinuousPdf.measureReal_withDensity_apply`,
  `Papers.«arxiv-2405.01424».IsContinuousPdf.support_withDensity`,
  `Papers.«arxiv-2405.01424».IsContinuousPdf.closure_pos_eq_tsupport`,
  `Papers.«arxiv-2405.01424».IsContinuousPdf.eq_of_withDensity_eq`.
- `Papers.«arxiv-2405.01424».costJ`, `Papers.«arxiv-2405.01424».minCost`,
  `Papers.«arxiv-2405.01424».minimizerSet`, `Papers.«arxiv-2405.01424».bddBelow_range_costJ`,
  `Papers.«arxiv-2405.01424».minimizerSet_nonempty`, `Papers.«arxiv-2405.01424».minCost_le_costJ`,
  `Papers.«arxiv-2405.01424».zero_le_minCost`,
  `Papers.«arxiv-2405.01424».mem_minimizerSet_iff_costJ_eq_minCost`,
  `Papers.«arxiv-2405.01424».isClosed_minimizerSet`,
  `Papers.«arxiv-2405.01424».isCompact_minimizerSet`.
- `Papers.«arxiv-2405.01424».IsEquilibriumPair`,
  `Papers.«arxiv-2405.01424».IsEquilibriumPair.eq_density`,
  `Papers.«arxiv-2405.01424».IsEquilibriumPair.support_subset_minimizerSet`,
  `Papers.«arxiv-2405.01424».IsNashEquilibrium`.
- `Papers.«arxiv-2405.01424».bubbleParabola`,
  `Papers.«arxiv-2405.01424».bubbleParabola_sub_bubbleParabola`,
  `Papers.«arxiv-2405.01424».bubbleDensity`, `Papers.«arxiv-2405.01424».continuous_bubbleDensity`,
  `Papers.«arxiv-2405.01424».integrable_bubbleDensity`,
  `Papers.«arxiv-2405.01424».abs_bubbleDensity_sub_le`,
  `Papers.«arxiv-2405.01424».bubbleSet`, `Papers.«arxiv-2405.01424».convex_bubbleSet`,
  `Papers.«arxiv-2405.01424».isClosed_bubbleSet`, `Papers.«arxiv-2405.01424».isCompact_bubbleSet`,
  `Papers.«arxiv-2405.01424».measurableSet_bubbleSet`,
  `Papers.«arxiv-2405.01424».bubbleSet_eq_empty_or_singleton_or_Icc`,
  `Papers.«arxiv-2405.01424».bubbleMass`, `Papers.«arxiv-2405.01424».bubbleMassMap`.
- `Papers.«arxiv-2405.01424».bubbleLeft`, `Papers.«arxiv-2405.01424».bubbleRight`,
  `Papers.«arxiv-2405.01424».bubbleLength`, `Papers.«arxiv-2405.01424».bubbleSet_eq_Icc`,
  `Papers.«arxiv-2405.01424».bubbleLength_eq_sub`, `Papers.«arxiv-2405.01424».bubbleDomain`,
  `Papers.«arxiv-2405.01424».bubbleLeft_lt_bubbleRight_of_bubbleMass_pos`,
  `Papers.«arxiv-2405.01424».bubbleMass_pos_iff_bubbleLength_pos`,
  `Papers.«arxiv-2405.01424».exists_Icc_eq_bubbleSet_of_mem_bubbleDomain`,
  `Papers.«arxiv-2405.01424».mem_bubbleDomain_iff_bubbleLength_pos`,
  `Papers.«arxiv-2405.01424».parabolaIntersection`,
  `Papers.«arxiv-2405.01424».parabolaIntersection_weighted_add`,
  `Papers.«arxiv-2405.01424».bubbleParabola_sub_eq_mul_sub_parabolaIntersection`,
  `Papers.«arxiv-2405.01424».bubbleParabola_pos_of_mem_interior_bubbleSet`,
  `Papers.«arxiv-2405.01424».notMem_bubbleSet_of_mem_interior_bubbleSet`,
  `Papers.«arxiv-2405.01424».volume_bubbleSet_inter_eq_zero`,
  `Papers.«arxiv-2405.01424».integral_bubbleDensity_eq_sum_bubbleMass`,
  `Papers.«arxiv-2405.01424».isContinuousPdf_bubbleDensity`,
  `Papers.«arxiv-2405.01424».bubbleRightFormula`,
  `Papers.«arxiv-2405.01424».bubbleLeftFormula`,
  `Papers.«arxiv-2405.01424».bubbleLengthFormula`.

## Source correspondence

- `GraberZimmerman7-24-2024.tex` (`arXiv:2405.01424v2`):
  - Section 1 (`\label{eq:cost J}`, Nash equilibrium definition): `IsContinuousPdf`, `costJ`,
    `minCost`, `minimizerSet`, `IsEquilibriumPair`, `IsNashEquilibrium`.
  - Section 2 (Definition 2.1, `\label{def:F(C)}`, `\label{problem statement}`):
    `IsContinuousPdf.closure_pos_eq_tsupport`, `bubbleParabola`, `bubbleDensity`, `bubbleSet`,
    `bubbleMass`, `bubbleMassMap`.
  - Section 3.1 (`\label{lem:Ej is interval}`, `\label{Ej}`, `\label{eq:fi-fj}`, `\label{G}`,
    `\label{cor:Ej interval}`, `\label{gamma}`, `\label{lem:alphajformula}`,
    `\label{eq:alphajbetaj}`, `\label{cor:length of Ej}`): `bubbleParabola_sub_bubbleParabola`,
    `convex_bubbleSet`, `isCompact_bubbleSet`, `bubbleSet_eq_empty_or_singleton_or_Icc`,
    `bubbleLeft`, `bubbleRight`, `bubbleLength`, `bubbleDomain`,
    `exists_Icc_eq_bubbleSet_of_mem_bubbleDomain`, `parabolaIntersection`,
    `bubbleParabola_sub_eq_mul_sub_parabolaIntersection`, `bubbleRightFormula`,
    `bubbleLeftFormula`, `bubbleLengthFormula`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2405_01424

/-! ### 1. Continuous probability densities and the cost functional -/

section ContinuousPdfAndCost

/-- A real-valued function `f : ℝ → ℝ` is a continuous probability density on `ℝ` if it is
continuous, everywhere nonnegative, Lebesgue integrable, and integrates to `1`. -/
def IsContinuousPdf (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ (∀ y, 0 ≤ f y) ∧ Integrable f volume ∧ ∫ y, f y = 1

theorem isContinuousPdf_def (f : ℝ → ℝ) :
    IsContinuousPdf f = (Continuous f ∧ (∀ y, 0 ≤ f y) ∧ Integrable f volume ∧ ∫ y, f y = 1) := by
  rfl

@[simp, grind =]
theorem isContinuousPdf_iff (f : ℝ → ℝ) :
    IsContinuousPdf f ↔ Continuous f ∧ (∀ y, 0 ≤ f y) ∧ Integrable f volume ∧ ∫ y, f y = 1 := by
  rfl

theorem IsContinuousPdf.continuous {f : ℝ → ℝ} (hf : IsContinuousPdf f) : Continuous f := by
  exact hf.1

theorem IsContinuousPdf.nonneg {f : ℝ → ℝ} (hf : IsContinuousPdf f) (y : ℝ) : 0 ≤ f y := by
  exact hf.2.1 y

theorem IsContinuousPdf.integrable {f : ℝ → ℝ} (hf : IsContinuousPdf f) : Integrable f volume := by
  exact hf.2.2.1

theorem IsContinuousPdf.integral_eq_one {f : ℝ → ℝ} (hf : IsContinuousPdf f) : ∫ y, f y = 1 := by
  exact hf.2.2.2

/-- Weighting Lebesgue measure on `ℝ` by a continuous probability density yields a probability
measure. -/
theorem IsContinuousPdf.isProbabilityMeasure_withDensity {f : ℝ → ℝ} (hf : IsContinuousPdf f) :
    IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (Filter.Eventually.of_forall hf.nonneg),
    hf.integral_eq_one, ENNReal.ofReal_one]

/-- Evaluation of `volume.withDensity (ENNReal.ofReal ∘ f)` on a measurable set `B`. -/
theorem IsContinuousPdf.withDensity_apply {f : ℝ → ℝ} (hf : IsContinuousPdf f) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) B = ENNReal.ofReal (∫ y in B, f y) := by
  rw [MeasureTheory.withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable.integrableOn
      (Filter.Eventually.of_forall hf.nonneg)]

/-- Evaluation of `(volume.withDensity (ENNReal.ofReal ∘ f)).real` on a measurable set `B`. -/
theorem IsContinuousPdf.measureReal_withDensity_apply {f : ℝ → ℝ} (hf : IsContinuousPdf f)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (f y)).real B = ∫ y in B, f y := by
  rw [Measure.real_def, hf.withDensity_apply hB,
    ENNReal.toReal_ofReal (setIntegral_nonneg hB fun y _ ↦ hf.nonneg y)]

/-- Support of Lebesgue measure weighted by a continuous probability density equals `tsupport f`. -/
theorem IsContinuousPdf.support_withDensity {f : ℝ → ℝ} (hf : IsContinuousPdf f) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (f y)).support = tsupport f :=
  Measure.support_withDensity_ofReal hf.continuous hf.nonneg

/-- For a continuous probability density `f`, the closure of `{y | 0 < f y}` equals `tsupport f`. -/
theorem IsContinuousPdf.closure_pos_eq_tsupport {f : ℝ → ℝ} (hf : IsContinuousPdf f) :
    closure {y | 0 < f y} = tsupport f := by
  have heq : {y | 0 < f y} = Function.support f := by
    ext y
    simp only [Set.mem_ofPred_eq, Function.mem_support]
    exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hf.nonneg y) hne.symm⟩
  rw [heq, tsupport]

/-- Two continuous probability densities inducing the same Lebesgue-weighted measure are equal. -/
theorem IsContinuousPdf.eq_of_withDensity_eq {f g : ℝ → ℝ} (hf : IsContinuousPdf f)
    (hg : IsContinuousPdf g)
    (h : (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) =
      volume.withDensity fun y ↦ ENNReal.ofReal (g y)) : f = g :=
  MeasureTheory.continuous_eq_of_withDensity_ofReal_eq hf.continuous hg.continuous
    hf.nonneg hg.nonneg h

/-- Quadratic-plus-density cost `J(x₀, y, f) = (x₀ - y)^2 + f(y)` from `x₀` to `y` against `f`. -/
def costJ (x₀ y : ℝ) (f : ℝ → ℝ) : ℝ := (x₀ - y) ^ 2 + f y

theorem costJ_def (x₀ y : ℝ) (f : ℝ → ℝ) : costJ x₀ y f = (x₀ - y) ^ 2 + f y := by rfl

@[simp, grind =]
theorem costJ_apply (x₀ y : ℝ) (f : ℝ → ℝ) : costJ x₀ y f = (x₀ - y) ^ 2 + f y := by rfl

/-- Infimal cost `inf_{y ∈ ℝ} J(x₀, y, f)` achievable from initial position `x₀` against `f`. -/
def minCost (x₀ : ℝ) (f : ℝ → ℝ) : ℝ := sInf (Set.range fun y ↦ costJ x₀ y f)

theorem minCost_def (x₀ : ℝ) (f : ℝ → ℝ) :
    minCost x₀ f = sInf (Set.range fun y ↦ costJ x₀ y f) := by rfl

/-- Set `argmin_{y ∈ ℝ} J(x₀, y, f)` of global minimizers of `costJ x₀ · f`. -/
def minimizerSet (x₀ : ℝ) (f : ℝ → ℝ) : Set ℝ := {y | ∀ z, costJ x₀ y f ≤ costJ x₀ z f}

theorem minimizerSet_def (x₀ : ℝ) (f : ℝ → ℝ) :
    minimizerSet x₀ f = {y | ∀ z, costJ x₀ y f ≤ costJ x₀ z f} := by rfl

@[simp, grind =]
theorem mem_minimizerSet_iff {x₀ y : ℝ} {f : ℝ → ℝ} :
    y ∈ minimizerSet x₀ f ↔ ∀ z, costJ x₀ y f ≤ costJ x₀ z f := by rfl

/-- For any nonnegative `f`, the range of `costJ x₀ · f` is bounded below by `0`. -/
theorem bddBelow_range_costJ (x₀ : ℝ) {f : ℝ → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y) :
    BddBelow (Set.range fun y ↦ costJ x₀ y f) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact add_nonneg (sq_nonneg _) (hf_nonneg y)⟩

/-- Every global minimizer of `costJ x₀ · f` for nonnegative `f` lies in
`[x₀ - √(f x₀), x₀ + √(f x₀)]`. -/
theorem minimizerSet_subset_Icc (x₀ : ℝ) {f : ℝ → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y) :
    minimizerSet x₀ f ⊆ Set.Icc (x₀ - √(f x₀)) (x₀ + √(f x₀)) := by
  intro y hy
  have hle : (y - x₀) ^ 2 ≤ f x₀ := by
    have h0 := hy x₀
    simp only [costJ_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add] at h0
    linarith [hf_nonneg y, show (y - x₀) ^ 2 = (x₀ - y) ^ 2 by ring]
  have habs : |y - x₀| ≤ √(f x₀) := Real.sqrt_sq_eq_abs (y - x₀) ▸ Real.sqrt_le_sqrt hle
  rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩

/-- For continuous nonnegative `f`, `costJ x₀ · f` attains its global minimum on `ℝ`. -/
theorem minimizerSet_nonempty (x₀ : ℝ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ y, 0 ≤ f y) : (minimizerSet x₀ f).Nonempty := by
  let K : Set ℝ := Set.Icc (x₀ - √(f x₀ + 1)) (x₀ + √(f x₀ + 1))
  have hrad : 0 ≤ √(f x₀ + 1) := Real.sqrt_nonneg _
  have hx₀K : x₀ ∈ K := ⟨by linarith, by linarith⟩
  have hcost_cont : Continuous fun y ↦ costJ x₀ y f := by
    change Continuous fun y ↦ (x₀ - y) ^ 2 + f y; fun_prop
  obtain ⟨y₀, -, hy₀min⟩ := isCompact_Icc.exists_isMinOn ⟨x₀, hx₀K⟩ hcost_cont.continuousOn
  refine ⟨y₀, fun z ↦ ?_⟩
  by_cases hzK : z ∈ K
  · exact hy₀min hzK
  · have hy₀_le : (x₀ - y₀) ^ 2 + f y₀ ≤ f x₀ := by
      simpa [costJ_apply] using (hy₀min hx₀K : costJ x₀ y₀ f ≤ costJ x₀ x₀ f)
    have hgt : √(f x₀ + 1) < |z - x₀| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hzK
      rcases hzK with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hsq : f x₀ + 1 < (x₀ - z) ^ 2 := by
      have h1 : √(f x₀ + 1) ^ 2 < |z - x₀| ^ 2 := pow_lt_pow_left₀ hgt hrad two_ne_zero
      rw [Real.sq_sqrt (by linarith [hf_nonneg x₀]), sq_abs] at h1
      linarith [show (z - x₀) ^ 2 = (x₀ - z) ^ 2 by ring]
    simp only [costJ_apply]; linarith [hf_nonneg z]

/-- For nonnegative `f`, `minCost x₀ f` bounds `costJ x₀ y f` from below. -/
theorem minCost_le_costJ (x₀ y : ℝ) {f : ℝ → ℝ} (hf_nonneg : ∀ z, 0 ≤ f z) :
    minCost x₀ f ≤ costJ x₀ y f :=
  csInf_le (bddBelow_range_costJ x₀ hf_nonneg) ⟨y, rfl⟩

/-- For nonnegative `f`, `minCost x₀ f` is nonnegative. -/
theorem zero_le_minCost (x₀ : ℝ) {f : ℝ → ℝ} (hf_nonneg : ∀ y, 0 ≤ f y) : 0 ≤ minCost x₀ f :=
  le_csInf (Set.range_nonempty _) (by
    rintro _ ⟨y, rfl⟩; exact add_nonneg (sq_nonneg _) (hf_nonneg y))

/-- For nonnegative `f`, `y ∈ minimizerSet x₀ f` if and only if `costJ x₀ y f = minCost x₀ f`. -/
theorem mem_minimizerSet_iff_costJ_eq_minCost {x₀ y : ℝ} {f : ℝ → ℝ} (hf_nonneg : ∀ z, 0 ≤ f z) :
    y ∈ minimizerSet x₀ f ↔ costJ x₀ y f = minCost x₀ f := by
  rw [mem_minimizerSet_iff]
  refine ⟨fun hy ↦ le_antisymm ?_ (minCost_le_costJ x₀ y hf_nonneg), fun hy z ↦ ?_⟩
  · rw [minCost_def]; exact le_csInf (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hy z)
  · rw [hy]; exact minCost_le_costJ x₀ z hf_nonneg

/-- At any `y ∈ minimizerSet x₀ f` for nonnegative `f`, `costJ x₀ y f = minCost x₀ f`. -/
theorem costJ_eq_minCost_of_mem_minimizerSet {x₀ y : ℝ} {f : ℝ → ℝ} (hf_nonneg : ∀ z, 0 ≤ f z)
    (hy : y ∈ minimizerSet x₀ f) : costJ x₀ y f = minCost x₀ f :=
  (mem_minimizerSet_iff_costJ_eq_minCost hf_nonneg).mp hy

/-- For continuous `f`, `minimizerSet x₀ f` is closed. -/
theorem isClosed_minimizerSet (x₀ : ℝ) {f : ℝ → ℝ} (hf_cont : Continuous f) :
    IsClosed (minimizerSet x₀ f) := by
  have heq : minimizerSet x₀ f = ⋂ z : ℝ, {y | (x₀ - y) ^ 2 + f y ≤ (x₀ - z) ^ 2 + f z} := by
    ext y; simp
  rw [heq]; exact isClosed_iInter fun z ↦ isClosed_le (by fun_prop) continuous_const

/-- For continuous nonnegative `f`, `minimizerSet x₀ f` is compact. -/
theorem isCompact_minimizerSet (x₀ : ℝ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ y, 0 ≤ f y) : IsCompact (minimizerSet x₀ f) :=
  isCompact_Icc.of_isClosed_subset (isClosed_minimizerSet x₀ hf_cont)
    (minimizerSet_subset_Icc x₀ hf_nonneg)

end ContinuousPdfAndCost

/-! ### 2. Nash equilibrium couplings -/

section NashEquilibrium

variable {n : ℕ}

/-- Equilibrium coupling-density pair `(π, f)` for initial positions `x` and weights `a`: `f` is a
continuous pdf, `π` couples `MeasureTheory.finiteProbMeasure x a.ofLp` to
`volume.withDensity (ENNReal.ofReal ∘ f)`, and `∀ᵐ p ∂π, p.2 ∈ minimizerSet p.1 f`. -/
def IsEquilibriumPair (x : Fin n → ℝ) (a : EuclideanSpace ℝ (Fin n)) (π : Measure (ℝ × ℝ))
    (f : ℝ → ℝ) : Prop :=
  IsContinuousPdf f ∧
    TauCeti.IsCoupling π (MeasureTheory.finiteProbMeasure x a.ofLp)
      (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) ∧
    ∀ᵐ p ∂π, p.2 ∈ minimizerSet p.1 f

theorem isEquilibriumPair_def (x : Fin n → ℝ) (a : EuclideanSpace ℝ (Fin n)) (π : Measure (ℝ × ℝ))
    (f : ℝ → ℝ) :
    IsEquilibriumPair x a π f =
      (IsContinuousPdf f ∧
        TauCeti.IsCoupling π (MeasureTheory.finiteProbMeasure x a.ofLp)
          (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) ∧
        ∀ᵐ p ∂π, p.2 ∈ minimizerSet p.1 f) := by rfl

@[simp, grind =]
theorem isEquilibriumPair_iff {x : Fin n → ℝ} {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)}
    {f : ℝ → ℝ} :
    IsEquilibriumPair x a π f ↔
      IsContinuousPdf f ∧
        TauCeti.IsCoupling π (MeasureTheory.finiteProbMeasure x a.ofLp)
          (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) ∧
        ∀ᵐ p ∂π, p.2 ∈ minimizerSet p.1 f := by rfl

theorem IsEquilibriumPair.isContinuousPdf {x : Fin n → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ} (h : IsEquilibriumPair x a π f) : IsContinuousPdf f := by
  exact h.1

theorem IsEquilibriumPair.isCoupling {x : Fin n → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ} (h : IsEquilibriumPair x a π f) :
    TauCeti.IsCoupling π (MeasureTheory.finiteProbMeasure x a.ofLp)
      (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) := by exact h.2.1

theorem IsEquilibriumPair.ae_mem_minimizerSet {x : Fin n → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ} (h : IsEquilibriumPair x a π f) :
    ∀ᵐ p ∂π, p.2 ∈ minimizerSet p.1 f := by exact h.2.2

/-- A coupling measure `π` uniquely determines its continuous equilibrium density `f`. -/
theorem IsEquilibriumPair.eq_density {x : Fin n → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    {π : Measure (ℝ × ℝ)} {f₁ f₂ : ℝ → ℝ} (h₁ : IsEquilibriumPair x a π f₁)
    (h₂ : IsEquilibriumPair x a π f₂) : f₁ = f₂ :=
  h₁.isContinuousPdf.eq_of_withDensity_eq h₂.isContinuousPdf
    (h₁.isCoupling.snd_eq.symm.trans h₂.isCoupling.snd_eq)

/-- Every point `p ∈ π.support` of an equilibrium coupling satisfies `p.2 ∈ minimizerSet p.1 f`. -/
theorem IsEquilibriumPair.support_subset_minimizerSet {x : Fin n → ℝ}
    {a : EuclideanSpace ℝ (Fin n)} {π : Measure (ℝ × ℝ)} {f : ℝ → ℝ}
    (h : IsEquilibriumPair x a π f) {p : ℝ × ℝ} (hp : p ∈ π.support) :
    p.2 ∈ minimizerSet p.1 f := by
  have hf_cont : Continuous f := h.isContinuousPdf.continuous
  have hclosed : IsClosed {q : ℝ × ℝ | q.2 ∈ minimizerSet q.1 f} := by
    have heq : {q : ℝ × ℝ | q.2 ∈ minimizerSet q.1 f} =
        ⋂ z : ℝ, {q : ℝ × ℝ | (q.1 - q.2) ^ 2 + f q.2 ≤ (q.1 - z) ^ 2 + f z} := by ext q; simp
    rw [heq]; exact isClosed_iInter fun z ↦ isClosed_le (by fun_prop) (by fun_prop)
  exact Measure.support_subset_of_isClosed hclosed h.ae_mem_minimizerSet hp

/-- Nash equilibrium predicate on `π : Measure (ℝ × ℝ)` for initial positions `x` and weights `a`.
-/
def IsNashEquilibrium (x : Fin n → ℝ) (a : EuclideanSpace ℝ (Fin n)) (π : Measure (ℝ × ℝ)) : Prop :=
  ∃ f, IsEquilibriumPair x a π f

theorem isNashEquilibrium_def (x : Fin n → ℝ) (a : EuclideanSpace ℝ (Fin n))
    (π : Measure (ℝ × ℝ)) : IsNashEquilibrium x a π = (∃ f, IsEquilibriumPair x a π f) := by rfl

@[simp, grind =]
theorem isNashEquilibrium_iff {x : Fin n → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    {π : Measure (ℝ × ℝ)} : IsNashEquilibrium x a π ↔ ∃ f, IsEquilibriumPair x a π f := by rfl

end NashEquilibrium

/-! ### 3. Bubble parabolas, envelope density, active sets, and the mass map -/

section BubbleEnvelope

variable {n : ℕ}

/-- The `j`-th inverted parabola `f_j^{(C)}(y) = C_j - (y - x_j)^2` centered at `x j`. -/
def bubbleParabola (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) (y : ℝ) : ℝ :=
  C j - (y - x j) ^ 2

theorem bubbleParabola_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) (y : ℝ) :
    bubbleParabola x C j y = C j - (y - x j) ^ 2 := by rfl

@[simp, grind =]
theorem bubbleParabola_apply (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) (y : ℝ) :
    bubbleParabola x C j y = C j - (y - x j) ^ 2 := by rfl

/-- Every parabola `bubbleParabola x C j` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_bubbleParabola (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    Continuous (bubbleParabola x C j) := by
  change Continuous fun y ↦ C j - (y - x j) ^ 2; fun_prop

/-- Affine difference identity `f_i(y) - f_j(y) = C_i - C_j + 2 (x_i - x_j) (y - (x_i + x_j)/2)`. -/
theorem bubbleParabola_sub_bubbleParabola (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) (y : ℝ) :
    bubbleParabola x C i y - bubbleParabola x C j y =
      C i - C j + 2 * (x i - x j) * (y - (x i + x j) / 2) := by
  simp only [bubbleParabola_apply]; ring

/-- Nonnegative upper envelope density `f^{(C)}(y) = max {0, f_1^{(C)}(y), ..., f_n^{(C)}(y)}`. -/
def bubbleDensity (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (y : ℝ) : ℝ :=
  (insert (0 : ℝ) (Finset.univ.image fun j ↦ bubbleParabola x C j y)).max'
    (Finset.insert_nonempty _ _)

theorem bubbleDensity_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    bubbleDensity x C y =
      (insert (0 : ℝ) (Finset.univ.image fun j ↦ bubbleParabola x C j y)).max'
        (Finset.insert_nonempty _ _) := by rfl

/-- The envelope density `bubbleDensity x C` is everywhere nonnegative. -/
theorem zero_le_bubbleDensity (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    0 ≤ bubbleDensity x C y := by
  exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

/-- Every individual parabola `bubbleParabola x C j` is bounded above by `bubbleDensity x C`. -/
theorem bubbleParabola_le_bubbleDensity (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n)
    (y : ℝ) : bubbleParabola x C j y ≤ bubbleDensity x C y := by
  exact Finset.le_max' _ (bubbleParabola x C j y)
    (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun i ↦ bubbleParabola x C i y) (Finset.mem_univ j)))

@[simp, grind =]
theorem bubbleDensity_le_iff {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {y M : ℝ} :
    bubbleDensity x C y ≤ M ↔ 0 ≤ M ∧ ∀ j, bubbleParabola x C j y ≤ M := by
  rw [bubbleDensity_def, Finset.max'_le_iff]; simp

@[simp, grind =]
theorem lt_bubbleDensity_iff {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {y M : ℝ} :
    M < bubbleDensity x C y ↔ M < 0 ∨ ∃ j, M < bubbleParabola x C j y := by
  rw [← not_le, bubbleDensity_le_iff, not_and_or, not_le]; push Not; rfl

/-- At every `y`, `bubbleDensity x C y` equals `0` or `bubbleParabola x C j y` for some `j`. -/
theorem bubbleDensity_eq_zero_or_exists (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    bubbleDensity x C y = 0 ∨ ∃ j, bubbleDensity x C y = bubbleParabola x C j y := by
  have hmem := Finset.max'_mem
    (insert (0 : ℝ) (Finset.univ.image fun j ↦ bubbleParabola x C j y))
    (Finset.insert_nonempty _ _)
  rw [← bubbleDensity_def, Finset.mem_insert, Finset.mem_image] at hmem
  rcases hmem with h0 | ⟨j, -, hj⟩
  · exact Or.inl h0
  · exact Or.inr ⟨j, hj.symm⟩

/-- The envelope density `bubbleDensity x C` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_bubbleDensity (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) :
    Continuous (bubbleDensity x C) := by
  suffices ∀ s : Finset (Fin n), Continuous fun y ↦
      (insert (0 : ℝ) (s.image fun j ↦ bubbleParabola x C j y)).max'
        (Finset.insert_nonempty _ _) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
      have heq : (fun y : ℝ ↦ (insert (0 : ℝ) ((∅ : Finset (Fin n)).image
          fun j ↦ bubbleParabola x C j y)).max' (Finset.insert_nonempty _ _)) = fun _ ↦ 0 := by
        ext y; simp
      rw [heq]; exact continuous_const
  | @insert j t hj ih =>
      have heq : (fun y : ℝ ↦
          (insert (0 : ℝ) ((insert j t).image fun i ↦ bubbleParabola x C i y)).max'
            (Finset.insert_nonempty _ _)) =
          fun y ↦ max (bubbleParabola x C j y)
            ((insert (0 : ℝ) (t.image fun i ↦ bubbleParabola x C i y)).max'
              (Finset.insert_nonempty _ _)) := by
        ext y
        refine le_antisymm (Finset.max'_le _ _ _ fun z hz ↦ ?_)
          (max_le ?_ (Finset.max'_le _ _ _ fun z hz ↦ ?_))
        · simp only [Finset.image_insert, Finset.mem_insert] at hz
          rcases hz with rfl | rfl | hz
          · exact le_max_of_le_right (Finset.le_max' _ 0 (Finset.mem_insert_self _ _))
          · exact le_max_left _ _
          · exact le_max_of_le_right (Finset.le_max' _ z (Finset.mem_insert_of_mem hz))
        · exact Finset.le_max' _ (bubbleParabola x C j y)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem
              (fun i ↦ bubbleParabola x C i y) (Finset.mem_insert_self _ _)))
        · simp only [Finset.mem_insert] at hz
          rcases hz with rfl | hz
          · exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)
          · exact Finset.le_max' _ z (Finset.mem_insert_of_mem
              (Finset.image_subset_image (Finset.subset_insert j t) hz))
      rw [heq]; exact (continuous_bubbleParabola x C j).max ih

/-- Uniform `ℓ^∞`-to-`L^∞` non-expansiveness of `bubbleDensity x` in `C`. -/
theorem abs_bubbleDensity_sub_le (x : Fin n → ℝ) (C₁ C₂ : EuclideanSpace ℝ (Fin n)) (y : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hC : ∀ j, |C₁ j - C₂ j| ≤ δ) :
    |bubbleDensity x C₁ y - bubbleDensity x C₂ y| ≤ δ := by
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add'.mpr ?_, sub_le_iff_le_add'.mpr ?_⟩
  · rw [bubbleDensity_le_iff]
    refine ⟨add_nonneg (zero_le_bubbleDensity x C₂ y) hδ, fun j ↦ ?_⟩
    have hj : C₁ j - C₂ j ≤ δ := (le_abs_self _).trans (hC j)
    have hle := bubbleParabola_le_bubbleDensity x C₂ j y
    simp only [bubbleParabola_apply] at hle ⊢; linarith
  · rw [bubbleDensity_le_iff]
    refine ⟨add_nonneg (zero_le_bubbleDensity x C₁ y) hδ, fun j ↦ ?_⟩
    have habs : |C₂ j - C₁ j| ≤ δ := by rw [abs_sub_comm]; exact hC j
    have hj : C₂ j - C₁ j ≤ δ := (le_abs_self _).trans habs
    have hle := bubbleParabola_le_bubbleDensity x C₁ j y
    simp only [bubbleParabola_apply] at hle ⊢; linarith

/-- Pointwise Lipschitz bound on `bubbleDensity x` with respect to the Euclidean norm on `C`. -/
theorem abs_bubbleDensity_sub_le_norm (x : Fin n → ℝ) (C₁ C₂ : EuclideanSpace ℝ (Fin n)) (y : ℝ) :
    |bubbleDensity x C₁ y - bubbleDensity x C₂ y| ≤ ‖C₁ - C₂‖ :=
  abs_bubbleDensity_sub_le x C₁ C₂ y (norm_nonneg _) fun j ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (C₁ - C₂) j

/-- The `j`-th active bubble set `E_j^{(C)} = {y ∈ ℝ | f_j^{(C)}(y) = f^{(C)}(y)}`. -/
def bubbleSet (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) : Set ℝ :=
  {y | bubbleParabola x C j y = bubbleDensity x C y}

theorem bubbleSet_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleSet x C j = {y | bubbleParabola x C j y = bubbleDensity x C y} := by rfl

@[simp, grind =]
theorem mem_bubbleSet_iff {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {j : Fin n} {y : ℝ} :
    y ∈ bubbleSet x C j ↔ bubbleParabola x C j y = bubbleDensity x C y := by rfl

/-- Pairwise superlevel characterization of `bubbleSet x C j`. -/
theorem mem_bubbleSet_iff_le {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {j : Fin n} {y : ℝ} :
    y ∈ bubbleSet x C j ↔
      0 ≤ bubbleParabola x C j y ∧ ∀ i, bubbleParabola x C i y ≤ bubbleParabola x C j y := by
  rw [mem_bubbleSet_iff, ← bubbleDensity_le_iff]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (bubbleParabola_le_bubbleDensity x C j y) h⟩

/-- Every active set `bubbleSet x C j` is contained in `[x j - √(C j), x j + √(C j)]`. -/
theorem bubbleSet_subset_Icc (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleSet x C j ⊆ Set.Icc (x j - √(C j)) (x j + √(C j)) := by
  intro y hy
  have h0 : (y - x j) ^ 2 ≤ C j := by
    have hnn := (mem_bubbleSet_iff_le.mp hy).1
    simp only [bubbleParabola_apply] at hnn; linarith
  have habs : |y - x j| ≤ √(C j) := Real.sqrt_sq_eq_abs (y - x j) ▸ Real.sqrt_le_sqrt h0
  rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩

/-- If `C j < 0`, `bubbleSet x C j` is empty. -/
theorem bubbleSet_eq_empty_of_neg (x : Fin n → ℝ) {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hC : C j < 0) : bubbleSet x C j = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
  have hnn := (mem_bubbleSet_iff_le.mp hy).1
  simp only [bubbleParabola_apply] at hnn; linarith [sq_nonneg (y - x j)]

/-- If `C j ≤ 0`, `bubbleSet x C j` is contained in `{x j}`. -/
theorem bubbleSet_subset_singleton_of_nonpos (x : Fin n → ℝ) {C : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} (hC : C j ≤ 0) : bubbleSet x C j ⊆ {x j} := by
  intro y hy
  have hnn := (mem_bubbleSet_iff_le.mp hy).1
  simp only [bubbleParabola_apply] at hnn
  have hsq : (y - x j) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Each active set `bubbleSet x C j` is convex in `ℝ`. -/
theorem convex_bubbleSet (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    Convex ℝ (bubbleSet x C j) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  rw [mem_bubbleSet_iff_le] at hy₁ hy₂ ⊢
  simp only [smul_eq_mul]
  refine ⟨?_, fun i ↦ ?_⟩
  · have h1 := hy₁.1; have h2 := hy₂.1
    simp only [bubbleParabola_apply] at h1 h2 ⊢
    have hconv : (a * y₁ + b * y₂ - x j) ^ 2 ≤ a * (y₁ - x j) ^ 2 + b * (y₂ - x j) ^ 2 := by
      have hid : (a + b) * (a * (y₁ - x j) ^ 2 + b * (y₂ - x j) ^ 2) -
          (a * y₁ + b * y₂ - (a + b) * x j) ^ 2 = a * b * (y₁ - y₂) ^ 2 := by ring
      rw [hab, one_mul, one_mul] at hid
      have hnn : 0 ≤ a * b * (y₁ - y₂) ^ 2 := by positivity
      linarith
    nlinarith
  · have h1 : 0 ≤ bubbleParabola x C j y₁ - bubbleParabola x C i y₁ := sub_nonneg.mpr (hy₁.2 i)
    have h2 : 0 ≤ bubbleParabola x C j y₂ - bubbleParabola x C i y₂ := sub_nonneg.mpr (hy₂.2 i)
    rw [bubbleParabola_sub_bubbleParabola] at h1 h2
    refine sub_nonneg.mp ?_
    rw [bubbleParabola_sub_bubbleParabola]
    have hid : C j - C i + 2 * (x j - x i) * (a * y₁ + b * y₂ - (x j + x i) / 2) =
        a * (C j - C i + 2 * (x j - x i) * (y₁ - (x j + x i) / 2)) +
        b * (C j - C i + 2 * (x j - x i) * (y₂ - (x j + x i) / 2)) +
        (1 - (a + b)) * (C j - C i - (x j - x i) * (x j + x i)) := by ring
    rw [hid, hab]; nlinarith

/-- Each active set `bubbleSet x C j` is closed in `ℝ`. -/
theorem isClosed_bubbleSet (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    IsClosed (bubbleSet x C j) :=
  isClosed_eq (continuous_bubbleParabola x C j) (continuous_bubbleDensity x C)

/-- Each active set `bubbleSet x C j` is compact in `ℝ`. -/
theorem isCompact_bubbleSet (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    IsCompact (bubbleSet x C j) :=
  isCompact_Icc.of_isClosed_subset (isClosed_bubbleSet x C j) (bubbleSet_subset_Icc x C j)

/-- Each active set `bubbleSet x C j` is Borel measurable. -/
theorem measurableSet_bubbleSet (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    MeasurableSet (bubbleSet x C j) := (isClosed_bubbleSet x C j).measurableSet

/-- Outside `⋃ j, bubbleSet x C j`, `bubbleDensity x C` vanishes. -/
theorem bubbleDensity_eq_zero_of_notMem_iUnion_bubbleSet {x : Fin n → ℝ}
    {C : EuclideanSpace ℝ (Fin n)} {y : ℝ} (hy : y ∉ ⋃ j, bubbleSet x C j) :
    bubbleDensity x C y = 0 := by
  rcases bubbleDensity_eq_zero_or_exists x C y with h0 | ⟨j, hj⟩
  · exact h0
  · exact (hy (Set.mem_iUnion.mpr ⟨j, hj.symm⟩)).elim

/-- The topological support of `bubbleDensity x C` is contained in `⋃ j, bubbleSet x C j`. -/
theorem tsupport_bubbleDensity_subset_iUnion_bubbleSet (x : Fin n → ℝ)
    (C : EuclideanSpace ℝ (Fin n)) : tsupport (bubbleDensity x C) ⊆ ⋃ j, bubbleSet x C j := by
  refine closure_minimal ?_ (isClosed_iUnion_of_finite fun j ↦ isClosed_bubbleSet x C j)
  intro y hy; by_contra hnot; exact hy (bubbleDensity_eq_zero_of_notMem_iUnion_bubbleSet hnot)

/-- The envelope density `bubbleDensity x C` has compact topological support. -/
theorem hasCompactSupport_bubbleDensity (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) :
    HasCompactSupport (bubbleDensity x C) :=
  (isCompact_iUnion fun j ↦ isCompact_bubbleSet x C j).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_bubbleDensity_subset_iUnion_bubbleSet x C)

/-- The envelope density `bubbleDensity x C` is Lebesgue integrable on `ℝ`. -/
theorem integrable_bubbleDensity (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) :
    Integrable (bubbleDensity x C) volume :=
  (continuous_bubbleDensity x C).integrable_of_hasCompactSupport
    (hasCompactSupport_bubbleDensity x C)

/-- Interval trichotomy: `bubbleSet x C j` is empty, a singleton, or `Set.Icc α β` with `α < β`. -/
theorem bubbleSet_eq_empty_or_singleton_or_Icc (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    bubbleSet x C j = ∅ ∨ (∃ p, bubbleSet x C j = {p}) ∨
      (∃ α β, α < β ∧ bubbleSet x C j = Set.Icc α β) := by
  rcases (bubbleSet x C j).eq_empty_or_nonempty with hemp | hne
  · exact Or.inl hemp
  · have hcomp := isCompact_bubbleSet x C j
    have hconv := convex_bubbleSet x C j
    set α := sInf (bubbleSet x C j)
    set β := sSup (bubbleSet x C j)
    have hα : α ∈ bubbleSet x C j := hcomp.sInf_mem hne
    have hβ : β ∈ bubbleSet x C j := hcomp.sSup_mem hne
    have hIcc : bubbleSet x C j = Set.Icc α β :=
      Set.Subset.antisymm (fun y hy ↦ ⟨csInf_le hcomp.bddBelow hy, le_csSup hcomp.bddAbove hy⟩)
        (hconv.ordConnected.out hα hβ)
    have hle : α ≤ β := csInf_le hcomp.bddBelow hβ
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inr (Or.inr ⟨α, β, hlt, hIcc⟩)
    · rw [heq, Set.Icc_self] at hIcc; exact Or.inr (Or.inl ⟨β, hIcc⟩)

/-- The `j`-th bubble mass `F_j(C) = ∫ y in E_j^{(C)}, f^{(C)}(y)`. -/
def bubbleMass (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  ∫ y in bubbleSet x C j, bubbleDensity x C y

theorem bubbleMass_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleMass x C j = ∫ y in bubbleSet x C j, bubbleDensity x C y := by rfl

/-- `bubbleDensity x C` is integrable on `bubbleSet x C j`. -/
theorem integrableOn_bubbleDensity_bubbleSet (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : IntegrableOn (bubbleDensity x C) (bubbleSet x C j) volume :=
  (integrable_bubbleDensity x C).integrableOn

/-- `bubbleParabola x C j` is integrable on `bubbleSet x C j`. -/
theorem integrableOn_bubbleParabola_bubbleSet (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : IntegrableOn (bubbleParabola x C j) (bubbleSet x C j) volume :=
  (continuous_bubbleParabola x C j).continuousOn.integrableOn_compact (isCompact_bubbleSet x C j)

/-- Integrating `bubbleDensity x C` over `bubbleSet x C j` equals integrating `bubbleParabola`. -/
theorem bubbleMass_eq_integral_parabola (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n))
    (j : Fin n) : bubbleMass x C j = ∫ y in bubbleSet x C j, bubbleParabola x C j y := by
  rw [bubbleMass_def]
  exact setIntegral_congr_fun (measurableSet_bubbleSet x C j) fun _ hy ↦
    (mem_bubbleSet_iff.mp hy).symm

/-- Every component `bubbleMass x C j` is nonnegative. -/
theorem bubbleMass_nonneg (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    0 ≤ bubbleMass x C j := by
  rw [bubbleMass_def]
  exact setIntegral_nonneg (measurableSet_bubbleSet x C j) fun y _ ↦ zero_le_bubbleDensity x C y

/-- If `bubbleSet x C j` is empty, then `bubbleMass x C j = 0`. -/
theorem bubbleMass_eq_zero_of_empty {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (h : bubbleSet x C j = ∅) : bubbleMass x C j = 0 := by rw [bubbleMass_def, h, setIntegral_empty]

/-- If `bubbleSet x C j` is a subsingleton, then `bubbleMass x C j = 0`. -/
theorem bubbleMass_eq_zero_of_subsingleton {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} (h : (bubbleSet x C j).Subsingleton) : bubbleMass x C j = 0 := by
  rcases h.eq_empty_or_singleton with hemp | ⟨p, hp⟩
  · exact bubbleMass_eq_zero_of_empty hemp
  · rw [bubbleMass_def, hp, setIntegral_measure_zero _ Real.volume_singleton]

/-- If `C j ≤ 0`, then `bubbleMass x C j = 0`. -/
theorem bubbleMass_eq_zero_of_nonpos (x : Fin n → ℝ) {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hC : C j ≤ 0) : bubbleMass x C j = 0 :=
  bubbleMass_eq_zero_of_subsingleton
    (Set.subsingleton_singleton.anti (bubbleSet_subset_singleton_of_nonpos x hC))

/-- Finite-dimensional mass map `F(C) = (F_1(C), ..., F_n(C))` on `EuclideanSpace ℝ (Fin n)`. -/
def bubbleMassMap (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ bubbleMass x C j

theorem bubbleMassMap_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) :
    bubbleMassMap x C = WithLp.toLp 2 fun j ↦ bubbleMass x C j := by rfl

@[simp, grind =]
theorem bubbleMassMap_apply (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleMassMap x C j = bubbleMass x C j := by rfl

end BubbleEnvelope

/-! ### 4. Interval endpoints, effective domain, and parabola intersections -/

section EndpointsAndIntersections

variable {n : ℕ}

/-- Left endpoint `α_j = inf E_j^{(C)}` of `bubbleSet x C j`. -/
def bubbleLeft (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  sInf (bubbleSet x C j)

theorem bubbleLeft_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleLeft x C j = sInf (bubbleSet x C j) := by rfl

/-- Right endpoint `β_j = sup E_j^{(C)}` of `bubbleSet x C j`. -/
def bubbleRight (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  sSup (bubbleSet x C j)

theorem bubbleRight_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleRight x C j = sSup (bubbleSet x C j) := by rfl

/-- Lebesgue length `‖E_j^{(C)}‖` of `bubbleSet x C j`. -/
def bubbleLength (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  (volume (bubbleSet x C j)).toReal

theorem bubbleLength_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleLength x C j = (volume (bubbleSet x C j)).toReal := by rfl

/-- The length `bubbleLength x C j` is always nonnegative. -/
theorem bubbleLength_nonneg (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    0 ≤ bubbleLength x C j := by rw [bubbleLength_def]; exact ENNReal.toReal_nonneg

/-- If `bubbleSet x C j` is empty, its length is `0`. -/
theorem bubbleLength_eq_zero_of_empty {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (h : bubbleSet x C j = ∅) : bubbleLength x C j = 0 := by
  rw [bubbleLength_def, h, measure_empty, ENNReal.toReal_zero]

/-- If `bubbleSet x C j` is a subsingleton, its length is `0`. -/
theorem bubbleLength_eq_zero_of_subsingleton {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} (h : (bubbleSet x C j).Subsingleton) : bubbleLength x C j = 0 := by
  rcases h.eq_empty_or_singleton with hemp | ⟨p, hp⟩
  · exact bubbleLength_eq_zero_of_empty hemp
  · rw [bubbleLength_def, hp, Real.volume_singleton, ENNReal.toReal_zero]

/-- When `bubbleSet x C j` is nonempty, `bubbleLeft x C j ∈ bubbleSet x C j`. -/
theorem bubbleLeft_mem_bubbleSet {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hne : (bubbleSet x C j).Nonempty) : bubbleLeft x C j ∈ bubbleSet x C j :=
  (isCompact_bubbleSet x C j).sInf_mem hne

/-- When `bubbleSet x C j` is nonempty, `bubbleRight x C j ∈ bubbleSet x C j`. -/
theorem bubbleRight_mem_bubbleSet {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hne : (bubbleSet x C j).Nonempty) : bubbleRight x C j ∈ bubbleSet x C j :=
  (isCompact_bubbleSet x C j).sSup_mem hne

/-- Every element of `bubbleSet x C j` is bounded below by `bubbleLeft x C j`. -/
theorem bubbleLeft_le_of_mem_bubbleSet {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    {y : ℝ} (hy : y ∈ bubbleSet x C j) : bubbleLeft x C j ≤ y :=
  csInf_le (isCompact_bubbleSet x C j).bddBelow hy

/-- Every element of `bubbleSet x C j` is bounded above by `bubbleRight x C j`. -/
theorem le_bubbleRight_of_mem_bubbleSet {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    {y : ℝ} (hy : y ∈ bubbleSet x C j) : y ≤ bubbleRight x C j :=
  le_csSup (isCompact_bubbleSet x C j).bddAbove hy

/-- When `bubbleSet x C j` is nonempty, `bubbleLeft x C j ≤ bubbleRight x C j`. -/
theorem bubbleLeft_le_bubbleRight {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hne : (bubbleSet x C j).Nonempty) : bubbleLeft x C j ≤ bubbleRight x C j :=
  bubbleLeft_le_of_mem_bubbleSet (bubbleRight_mem_bubbleSet hne)

/-- Any nonempty `bubbleSet x C j` equals `Set.Icc (bubbleLeft x C j) (bubbleRight x C j)`. -/
theorem bubbleSet_eq_Icc {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hne : (bubbleSet x C j).Nonempty) :
    bubbleSet x C j = Set.Icc (bubbleLeft x C j) (bubbleRight x C j) :=
  Set.Subset.antisymm
    (fun _ hy ↦ ⟨bubbleLeft_le_of_mem_bubbleSet hy, le_bubbleRight_of_mem_bubbleSet hy⟩)
    ((convex_bubbleSet x C j).ordConnected.out
      (bubbleLeft_mem_bubbleSet hne) (bubbleRight_mem_bubbleSet hne))

/-- For nonempty `bubbleSet x C j`, `bubbleLength x C j = bubbleRight x C j - bubbleLeft x C j`. -/
theorem bubbleLength_eq_sub {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hne : (bubbleSet x C j).Nonempty) :
    bubbleLength x C j = bubbleRight x C j - bubbleLeft x C j := by
  rw [bubbleLength_def, bubbleSet_eq_Icc hne, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (bubbleLeft_le_bubbleRight hne))]

/-- Inside a nonempty `bubbleSet x C j`, `(y - α_j) * (β_j - y) ≤ bubbleParabola x C j y`. -/
theorem mul_sub_le_bubbleParabola_of_mem_Icc {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} (hne : (bubbleSet x C j).Nonempty) {y : ℝ}
    (hy : y ∈ Set.Icc (bubbleLeft x C j) (bubbleRight x C j)) :
    (y - bubbleLeft x C j) * (bubbleRight x C j - y) ≤ bubbleParabola x C j y := by
  set α := bubbleLeft x C j; set β := bubbleRight x C j
  rcases eq_or_lt_of_le (bubbleLeft_le_bubbleRight hne) with heq | hlt
  · have hyα : y = α := by linarith [hy.1, hy.2]
    rw [hyα, sub_self, zero_mul]
    exact (mem_bubbleSet_iff_le.mp (bubbleLeft_mem_bubbleSet hne)).1
  · have hα0 : 0 ≤ C j - (α - x j) ^ 2 := by
      simpa [bubbleParabola_apply] using (mem_bubbleSet_iff_le.mp (bubbleLeft_mem_bubbleSet hne)).1
    have hβ0 : 0 ≤ C j - (β - x j) ^ 2 := by
      simpa [bubbleParabola_apply] using (mem_bubbleSet_iff_le.mp (bubbleRight_mem_bubbleSet hne)).1
    have hid : (β - α) * (C j - (y - x j) ^ 2 - (y - α) * (β - y)) =
        (β - y) * (C j - (α - x j) ^ 2) + (y - α) * (C j - (β - x j) ^ 2) := by ring
    have hnn : 0 ≤ (β - α) * (C j - (y - x j) ^ 2 - (y - α) * (β - y)) := by
      rw [hid]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) hα0)
        (mul_nonneg (sub_nonneg.mpr hy.1) hβ0)
    have hsub : 0 ≤ C j - (y - x j) ^ 2 - (y - α) * (β - y) :=
      nonneg_of_mul_nonneg_right hnn (sub_pos.mpr hlt)
    rw [bubbleParabola_apply]; linarith

/-- On `Set.Ioo (bubbleLeft x C j) (bubbleRight x C j)`, `0 < bubbleParabola x C j y`. -/
theorem bubbleParabola_pos_of_mem_Ioo {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (hne : (bubbleSet x C j).Nonempty) {y : ℝ}
    (hy : y ∈ Set.Ioo (bubbleLeft x C j) (bubbleRight x C j)) : 0 < bubbleParabola x C j y :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr hy.1) (sub_pos.mpr hy.2))
    (mul_sub_le_bubbleParabola_of_mem_Icc hne ⟨hy.1.le, hy.2.le⟩)

/-- At every point in `interior (bubbleSet x C j)`, `0 < bubbleParabola x C j y`. -/
theorem bubbleParabola_pos_of_mem_interior_bubbleSet {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} {y : ℝ} (hy : y ∈ interior (bubbleSet x C j)) : 0 < bubbleParabola x C j y := by
  have hne : (bubbleSet x C j).Nonempty := ⟨y, interior_subset hy⟩
  rw [bubbleSet_eq_Icc hne, interior_Icc] at hy
  exact bubbleParabola_pos_of_mem_Ioo hne hy

/-- Effective domain `𝔾 = {C ∈ ℝ^n | ∀ j, F_j(C) > 0}` where every bubble has positive mass. -/
def bubbleDomain (x : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {C | ∀ j, 0 < bubbleMass x C j}

theorem bubbleDomain_def (x : Fin n → ℝ) : bubbleDomain x = {C | ∀ j, 0 < bubbleMass x C j} := by
  rfl

@[simp, grind =]
theorem mem_bubbleDomain_iff {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} :
    C ∈ bubbleDomain x ↔ ∀ j, 0 < bubbleMass x C j := by rfl

/-- Positive bubble mass `0 < bubbleMass x C j` forces `0 < C j`. -/
theorem pos_of_bubbleMass_pos {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} {j : Fin n}
    (h : 0 < bubbleMass x C j) : 0 < C j := by
  by_contra hle; push Not at hle; linarith [bubbleMass_eq_zero_of_nonpos x hle]

/-- Every vector `C ∈ bubbleDomain x` has strictly positive coordinates `0 < C j`. -/
theorem pos_of_mem_bubbleDomain {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    (hC : C ∈ bubbleDomain x) (j : Fin n) : 0 < C j := pos_of_bubbleMass_pos (hC j)

/-- Positive bubble mass implies that `bubbleSet x C j` is nonempty. -/
theorem nonempty_bubbleSet_of_bubbleMass_pos {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} (h : 0 < bubbleMass x C j) : (bubbleSet x C j).Nonempty := by
  rcases (bubbleSet x C j).eq_empty_or_nonempty with hemp | hne
  · linarith [bubbleMass_eq_zero_of_empty hemp]
  · exact hne

/-- Positive bubble mass implies `bubbleLeft x C j < bubbleRight x C j`. -/
theorem bubbleLeft_lt_bubbleRight_of_bubbleMass_pos {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} (h : 0 < bubbleMass x C j) : bubbleLeft x C j < bubbleRight x C j := by
  have hne := nonempty_bubbleSet_of_bubbleMass_pos h
  rcases lt_or_eq_of_le (bubbleLeft_le_bubbleRight hne) with hlt | heq
  · exact hlt
  · have hsub : (bubbleSet x C j).Subsingleton := by
      rw [bubbleSet_eq_Icc hne, heq, Set.Icc_self]; exact Set.subsingleton_singleton
    linarith [bubbleMass_eq_zero_of_subsingleton hsub]

/-- Positive bubble mass implies strictly positive interval length `0 < bubbleLength x C j`. -/
theorem bubbleLength_pos_of_bubbleMass_pos {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} (h : 0 < bubbleMass x C j) : 0 < bubbleLength x C j := by
  rw [bubbleLength_eq_sub (nonempty_bubbleSet_of_bubbleMass_pos h)]
  exact sub_pos.mpr (bubbleLeft_lt_bubbleRight_of_bubbleMass_pos h)

/-- Strictly positive interval length `0 < bubbleLength x C j` implies `0 < bubbleMass x C j`. -/
theorem bubbleMass_pos_of_bubbleLength_pos {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} (h : 0 < bubbleLength x C j) : 0 < bubbleMass x C j := by
  have hne : (bubbleSet x C j).Nonempty := by
    rcases (bubbleSet x C j).eq_empty_or_nonempty with hemp | hne
    · linarith [bubbleLength_eq_zero_of_empty hemp]
    · exact hne
  set α := bubbleLeft x C j; set β := bubbleRight x C j
  have hlt : α < β := by linarith [bubbleLength_eq_sub hne]
  let K : Set ℝ := Set.Icc ((3 * α + β) / 4) ((α + 3 * β) / 4)
  have hK_sub : K ⊆ bubbleSet x C j := by
    rw [bubbleSet_eq_Icc hne]; exact fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hlow : ∀ y ∈ K, (β - α) ^ 2 / 16 ≤ bubbleParabola x C j y := fun y hy ↦ by
    have hmul : (β - α) ^ 2 / 16 ≤ (y - α) * (β - y) := by nlinarith [hy.1, hy.2]
    exact hmul.trans
      (mul_sub_le_bubbleParabola_of_mem_Icc hne ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hK_fin : volume K ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hK_int : ∫ _ in K, ((β - α) ^ 2 / 16 : ℝ) ≤ ∫ y in K, bubbleParabola x C j y :=
    setIntegral_mono_on (integrableOn_const hK_fin)
      ((integrableOn_bubbleParabola_bubbleSet x C j).mono_set hK_sub) measurableSet_Icc hlow
  have hK_le : ∫ y in K, bubbleParabola x C j y ≤ bubbleMass x C j := by
    rw [bubbleMass_eq_integral_parabola]
    exact setIntegral_mono_set (integrableOn_bubbleParabola_bubbleSet x C j)
      ((ae_restrict_mem (measurableSet_bubbleSet x C j)).mono fun y hy ↦
        (mem_bubbleSet_iff_le.mp hy).1) hK_sub.eventuallySubset
  have hconst : ∫ _ in K, ((β - α) ^ 2 / 16 : ℝ) = (β - α) ^ 3 / 32 := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
  have hpos : 0 < (β - α) ^ 3 / 32 := by positivity
  linarith

/-- Bubble mass is strictly positive if and only if bubble interval length is strictly positive. -/
theorem bubbleMass_pos_iff_bubbleLength_pos {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    {j : Fin n} : 0 < bubbleMass x C j ↔ 0 < bubbleLength x C j :=
  ⟨bubbleLength_pos_of_bubbleMass_pos, bubbleMass_pos_of_bubbleLength_pos⟩

/-- For `C ∈ bubbleDomain x`, each `bubbleSet x C j` is `Set.Icc α β` with `α < β`. -/
theorem exists_Icc_eq_bubbleSet_of_mem_bubbleDomain {x : Fin n → ℝ}
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) (j : Fin n) :
    ∃ α β, α < β ∧ bubbleSet x C j = Set.Icc α β :=
  ⟨bubbleLeft x C j, bubbleRight x C j, bubbleLeft_lt_bubbleRight_of_bubbleMass_pos (hC j),
    bubbleSet_eq_Icc (nonempty_bubbleSet_of_bubbleMass_pos (hC j))⟩

/-- For `C ∈ bubbleDomain x`, `bubbleSet x C j = Set.Icc (bubbleLeft x C j) (bubbleRight x C j)`. -/
theorem bubbleSet_eq_Icc_of_mem_bubbleDomain {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    (hC : C ∈ bubbleDomain x) (j : Fin n) :
    bubbleSet x C j = Set.Icc (bubbleLeft x C j) (bubbleRight x C j) :=
  bubbleSet_eq_Icc (nonempty_bubbleSet_of_bubbleMass_pos (hC j))

/-- For `C ∈ bubbleDomain x`, `bubbleLeft x C j < bubbleRight x C j` for every `j`. -/
theorem bubbleLeft_lt_bubbleRight_of_mem_bubbleDomain {x : Fin n → ℝ}
    {C : EuclideanSpace ℝ (Fin n)} (hC : C ∈ bubbleDomain x) (j : Fin n) :
    bubbleLeft x C j < bubbleRight x C j := bubbleLeft_lt_bubbleRight_of_bubbleMass_pos (hC j)

/-- For `C ∈ bubbleDomain x`, `0 < bubbleLength x C j` for every `j`. -/
theorem bubbleLength_pos_of_mem_bubbleDomain {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    (hC : C ∈ bubbleDomain x) (j : Fin n) : 0 < bubbleLength x C j :=
  bubbleLength_pos_of_bubbleMass_pos (hC j)

/-- Characterization of `bubbleDomain x` by strictly positive interval lengths. -/
theorem mem_bubbleDomain_iff_bubbleLength_pos {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)} :
    C ∈ bubbleDomain x ↔ ∀ j, 0 < bubbleLength x C j := by
  simp [bubbleMass_pos_iff_bubbleLength_pos]

/-- Intersection coordinate `γ_{ij} = (C_i - C_j) / (2 (x_j - x_i)) + (x_j + x_i) / 2`. -/
def parabolaIntersection (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  (C i - C j) / (2 * (x j - x i)) + (x j + x i) / 2

theorem parabolaIntersection_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    parabolaIntersection x C i j = (C i - C j) / (2 * (x j - x i)) + (x j + x i) / 2 := by rfl

/-- Symmetry of `parabolaIntersection x C i j` in `i` and `j`. -/
theorem parabolaIntersection_comm (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    parabolaIntersection x C i j = parabolaIntersection x C j i := by
  rw [parabolaIntersection_def, parabolaIntersection_def, show C j - C i = -(C i - C j) by ring,
    show 2 * (x i - x j) = -(2 * (x j - x i)) by ring, neg_div_neg_eq, add_comm (x i) (x j)]

/-- Collinearity / weighted-addition identity for three distinct parabola intersections. -/
theorem parabolaIntersection_weighted_add {x : Fin n → ℝ} (C : EuclideanSpace ℝ (Fin n))
    {i j k : Fin n} (hij : x i ≠ x j) (hjk : x j ≠ x k) (hik : x i ≠ x k) :
    (x k - x i) * parabolaIntersection x C i k =
      (x j - x i) * parabolaIntersection x C i j +
        (x k - x j) * parabolaIntersection x C j k := by
  have h1 : x j - x i ≠ 0 := sub_ne_zero.mpr hij.symm
  have h2 : x k - x j ≠ 0 := sub_ne_zero.mpr hjk.symm
  have h3 : x k - x i ≠ 0 := sub_ne_zero.mpr hik.symm
  simp only [parabolaIntersection_def]
  field_simp [h1, h2, h3]
  ring

/-- Factored affine difference of distinct-center bubble parabolas around `parabolaIntersection`. -/
theorem bubbleParabola_sub_eq_mul_sub_parabolaIntersection {x : Fin n → ℝ}
    (C : EuclideanSpace ℝ (Fin n)) {i j : Fin n} (h : x i ≠ x j) (y : ℝ) :
    bubbleParabola x C i y - bubbleParabola x C j y =
      2 * (x i - x j) * (y - parabolaIntersection x C i j) := by
  have hne : x j - x i ≠ 0 := sub_ne_zero.mpr h.symm
  rw [bubbleParabola_sub_bubbleParabola, parabolaIntersection_def]; field_simp [hne]; ring

/-- Two bubble parabolas with `x i ≠ x j` take equal values at `parabolaIntersection x C i j`. -/
theorem bubbleParabola_eq_at_parabolaIntersection {x : Fin n → ℝ} (C : EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (h : x i ≠ x j) :
    bubbleParabola x C i (parabolaIntersection x C i j) =
      bubbleParabola x C j (parabolaIntersection x C i j) :=
  sub_eq_zero.mp (by rw [bubbleParabola_sub_eq_mul_sub_parabolaIntersection C h]; ring)

/-- Two bubble parabolas with `x i ≠ x j` agree at `y` iff `y = parabolaIntersection x C i j`. -/
theorem bubbleParabola_eq_iff {x : Fin n → ℝ} (C : EuclideanSpace ℝ (Fin n)) {i j : Fin n}
    (h : x i ≠ x j) {y : ℝ} :
    bubbleParabola x C i y = bubbleParabola x C j y ↔ y = parabolaIntersection x C i j := by
  rw [← sub_eq_zero, bubbleParabola_sub_eq_mul_sub_parabolaIntersection C h, mul_eq_zero,
    sub_eq_zero]
  simp [mul_ne_zero two_ne_zero (sub_ne_zero.mpr h)]

/-- When `x i < x j`, `bubbleParabola x C i y ≤ bubbleParabola x C j y` iff `γ_{ij} ≤ y`. -/
theorem bubbleParabola_le_iff_of_lt {x : Fin n → ℝ} (C : EuclideanSpace ℝ (Fin n)) {i j : Fin n}
    (h : x i < x j) {y : ℝ} :
    bubbleParabola x C i y ≤ bubbleParabola x C j y ↔ parabolaIntersection x C i j ≤ y := by
  rw [← sub_nonpos, bubbleParabola_sub_eq_mul_sub_parabolaIntersection C h.ne]
  have hneg : 2 * (x i - x j) < 0 := by linarith
  exact ⟨fun hle ↦ sub_nonneg.mp (nonneg_of_mul_nonpos_right hle hneg),
    fun hle ↦ mul_nonpos_of_nonpos_of_nonneg hneg.le (sub_nonneg.mpr hle)⟩

/-- When `x i < x j`, `bubbleParabola x C i y < bubbleParabola x C j y` iff `γ_{ij} < y`. -/
theorem bubbleParabola_lt_iff_of_lt {x : Fin n → ℝ} (C : EuclideanSpace ℝ (Fin n)) {i j : Fin n}
    (h : x i < x j) {y : ℝ} :
    bubbleParabola x C i y < bubbleParabola x C j y ↔ parabolaIntersection x C i j < y := by
  have hsub := bubbleParabola_sub_eq_mul_sub_parabolaIntersection C h.ne y
  constructor <;> intro hlt <;> nlinarith

/-- When `x i < x j`, `bubbleParabola x C j y < bubbleParabola x C i y` iff `y < γ_{ij}`. -/
theorem bubbleParabola_gt_iff_of_lt {x : Fin n → ℝ} (C : EuclideanSpace ℝ (Fin n)) {i j : Fin n}
    (h : x i < x j) {y : ℝ} :
    bubbleParabola x C j y < bubbleParabola x C i y ↔ y < parabolaIntersection x C i j := by
  rw [← not_le, bubbleParabola_le_iff_of_lt C h, not_le]

/-- For `x i ≠ x j`, `bubbleSet x C i ∩ bubbleSet x C j ⊆ {parabolaIntersection x C i j}`. -/
theorem bubbleSet_inter_subset_singleton {x : Fin n → ℝ} (C : EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (h : x i ≠ x j) :
    bubbleSet x C i ∩ bubbleSet x C j ⊆ {parabolaIntersection x C i j} := by
  rintro y ⟨hyi, hyj⟩; rw [mem_bubbleSet_iff] at hyi hyj
  exact Set.mem_singleton_iff.mpr ((bubbleParabola_eq_iff C h).mp (hyi.trans hyj.symm))

/-- Points in `interior (bubbleSet x C j)` are disjoint from `bubbleSet x C i` when `x i ≠ x j`. -/
theorem notMem_bubbleSet_of_mem_interior_bubbleSet {x : Fin n → ℝ} {C : EuclideanSpace ℝ (Fin n)}
    {i j : Fin n} (h : x i ≠ x j) {y : ℝ} (hy : y ∈ interior (bubbleSet x C j)) :
    y ∉ bubbleSet x C i := by
  intro hyi
  have hne : (bubbleSet x C j).Nonempty := ⟨y, interior_subset hy⟩
  rw [bubbleSet_eq_Icc hne, interior_Icc] at hy
  have hy_eq : y = parabolaIntersection x C i j :=
    Set.mem_singleton_iff.mp
      (bubbleSet_inter_subset_singleton C h ⟨hyi, bubbleSet_eq_Icc hne ▸ ⟨hy.1.le, hy.2.le⟩⟩)
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hα := (mem_bubbleSet_iff_le.mp (bubbleLeft_mem_bubbleSet hne)).2 i
    exact not_lt_of_ge hα ((bubbleParabola_gt_iff_of_lt C hlt).mpr (hy_eq ▸ hy.1))
  · have hβ := (mem_bubbleSet_iff_le.mp (bubbleRight_mem_bubbleSet hne)).2 i
    have hgt' : parabolaIntersection x C j i < bubbleRight x C j := by
      rw [parabolaIntersection_comm]; exact hy_eq ▸ hy.2
    exact not_lt_of_ge hβ ((bubbleParabola_lt_iff_of_lt C hgt).mpr hgt')

/-- For distinct centers `x i ≠ x j`, `bubbleSet x C i ∩ bubbleSet x C j` has Lebesgue measure `0`.
-/
theorem volume_bubbleSet_inter_eq_zero {x : Fin n → ℝ} (C : EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (h : x i ≠ x j) : volume (bubbleSet x C i ∩ bubbleSet x C j) = 0 :=
  measure_mono_null (bubbleSet_inter_subset_singleton C h) Real.volume_singleton

/-- When `x` is injective, `∫ y, bubbleDensity x C y = ∑ j, bubbleMass x C j`. -/
theorem integral_bubbleDensity_eq_sum_bubbleMass {x : Fin n → ℝ} (hx : Function.Injective x)
    (C : EuclideanSpace ℝ (Fin n)) : ∫ y, bubbleDensity x C y = ∑ j, bubbleMass x C j := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      bubbleDensity_eq_zero_of_notMem_iUnion_bubbleSet hy,
    integral_iUnion_ae (fun j ↦ (measurableSet_bubbleSet x C j).nullMeasurableSet)
      (fun i j hij ↦ volume_bubbleSet_inter_eq_zero C (hx.ne hij))
      (integrable_bubbleDensity x C).integrableOn, tsum_fintype]
  rfl

/-- When `x` is injective and `∑ j, bubbleMass x C j = 1`, `bubbleDensity x C` is a continuous pdf.
-/
theorem isContinuousPdf_bubbleDensity {x : Fin n → ℝ} (hx : Function.Injective x)
    {C : EuclideanSpace ℝ (Fin n)} (hsum : ∑ j, bubbleMass x C j = 1) :
    IsContinuousPdf (bubbleDensity x C) :=
  ⟨continuous_bubbleDensity x C, zero_le_bubbleDensity x C, integrable_bubbleDensity x C,
    (integral_bubbleDensity_eq_sum_bubbleMass hx C).trans hsum⟩

/-- Explicit nearest-neighbor formula for `β_j(C)` on the effective domain. -/
def bubbleRightFormula (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  if h : j.1 + 1 < n then min (parabolaIntersection x C j ⟨j.1 + 1, h⟩) (x j + Real.sqrt (C j))
  else x j + Real.sqrt (C j)

theorem bubbleRightFormula_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleRightFormula x C j =
      if h : j.1 + 1 < n then min (parabolaIntersection x C j ⟨j.1 + 1, h⟩) (x j + Real.sqrt (C j))
      else x j + Real.sqrt (C j) := by rfl

theorem bubbleRightFormula_of_lt (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) {j : Fin n}
    (h : j.1 + 1 < n) :
    bubbleRightFormula x C j =
      min (parabolaIntersection x C j ⟨j.1 + 1, h⟩) (x j + Real.sqrt (C j)) := by
  simp [bubbleRightFormula_def, h]

theorem bubbleRightFormula_of_not_lt (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) {j : Fin n}
    (h : ¬ j.1 + 1 < n) : bubbleRightFormula x C j = x j + Real.sqrt (C j) := by
  simp [bubbleRightFormula_def, h]

/-- Explicit nearest-neighbor formula for `α_j(C)` on the effective domain. -/
def bubbleLeftFormula (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  if h : 0 < j.1 then
    max (parabolaIntersection x C ⟨j.1 - 1, by omega⟩ j) (x j - Real.sqrt (C j))
  else x j - Real.sqrt (C j)

theorem bubbleLeftFormula_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleLeftFormula x C j =
      if h : 0 < j.1 then
        max (parabolaIntersection x C ⟨j.1 - 1, by omega⟩ j) (x j - Real.sqrt (C j))
      else x j - Real.sqrt (C j) := by rfl

theorem bubbleLeftFormula_of_pos (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) {j : Fin n}
    (h : 0 < j.1) :
    bubbleLeftFormula x C j =
      max (parabolaIntersection x C ⟨j.1 - 1, by omega⟩ j) (x j - Real.sqrt (C j)) := by
  simp [bubbleLeftFormula_def, h]

theorem bubbleLeftFormula_of_eq_zero (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) {j : Fin n}
    (h : j.1 = 0) : bubbleLeftFormula x C j = x j - Real.sqrt (C j) := by
  simp [bubbleLeftFormula_def, h]

/-- Algebraic interval-length formula `k_j(C) = bubbleRightFormula x C j - bubbleLeftFormula x C j`.
-/
def bubbleLengthFormula (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) : ℝ :=
  bubbleRightFormula x C j - bubbleLeftFormula x C j

theorem bubbleLengthFormula_def (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleLengthFormula x C j = bubbleRightFormula x C j - bubbleLeftFormula x C j := by rfl

@[simp, grind =]
theorem bubbleLengthFormula_apply (x : Fin n → ℝ) (C : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    bubbleLengthFormula x C j = bubbleRightFormula x C j - bubbleLeftFormula x C j := by rfl

end EndpointsAndIntersections

end Papers.arxiv_2405_01424
