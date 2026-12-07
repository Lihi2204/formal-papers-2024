module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritik Jain, "The number of solutions of a
   random system of polynomials over a finite field", arXiv:2409.06866v2 (2026-01-24),
   https://arxiv.org/abs/2409.06866v2. Original paper copyright (c) 2024-2026 Ritik Jain, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Polynomial
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.UnitInterval
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Foundations for Random Polynomial Systems over Finite Fields and Finite Commutative Rings

This module develops the measure-theoretic, algebraic, and asymptotic-density foundations for
studying the number of common solutions of uniformly random systems of multivariate polynomials
sampled from submodules of `R[X₁, …, Xₙ]` over a finite field or a finite commutative ring.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2409_06866`.

* `uniformCounting`, `isProbabilityMeasure_uniformCounting`, `uniformCounting_apply`,
  `uniformCounting_real_apply`, `integrable_uniformCounting`, `integral_uniformCounting_eq_sum`,
  `integral_uniformCounting_eq_tsum`, `integral_uniformCounting_indicator_one`,
  `integral_uniformCounting_finset_sum`, `uniformCounting_real_pi_forall`,
  `uniformCounting_preimage_add_left`, `eq_uniformCounting_of_isProbability_of_add_left_invariant`:
  normalized counting measure on `(α, ⊤)`, finite expectation formulas, product events, and
  discrete Haar probability uniqueness on finite additive commutative groups.
* `invCardPowUnit`, `IsZeroAt`, `IsSystemSolution`, `rawSolutionCount`, `solutionCount`,
  `solutionLevelSet`: reciprocal cardinality parameter in `unitInterval`, common solutions,
  solution counts `X_R(M, n, m)`, and solution-count level sets.
* `ContainsFunctions`, `ExtendsRing`, `vanishingAtProdEquiv`: function-representing and
  ring-extending submodules, split-exact vanishing fiber bijection, and bounded-degree examples
  (`containsFunctions_restrictDegree`, `containsFunctions_restrictTotalDegree`,
  `containsFunctions_top`, `extendsRing_top`, `extendsRing_restrictDegree`,
  `extendsRing_restrictTotalDegree`).
* `degreeTrunc`, `degreeTruncDensityAt`, `HasTupleDensity`, `tupleDensity`,
  `exists_eval_image_degreeTrunc_eq`, `eventually_degreeTruncDensityAt_eval_mem_eq`,
  `exists_hasTupleDensity_eval_mem`, `exists_hasTupleDensity_solutionLevelSet`,
  `eventually_degreeTruncDensityAt_solutionLevelSet_eq_tupleDensity`: total-degree truncation
  filtration, asymptotic tuple density, and universal evaluation stabilization.

## Source correspondence

* **Section 1, Definition 1.1**: `IsZeroAt`, `IsSystemSolution`.
* **Section 1, Definition 1.2**: `ContainsFunctions`, `containsFunctions_iff_surjective_evalₗ`,
  `ExtendsRing`, `extendsRing_iff_forall_C_mem`, `surjective_eval_of_one_mem`.
* **Section 1, Examples**: `containsFunctions_top`, `containsFunctions_restrictTotalDegree`,
  `containsFunctions_restrictDegree`, `extendsRing_top`, `extendsRing_restrictTotalDegree`,
  `extendsRing_restrictDegree`.
* **Section 2, Eq. (1)**: `solutionCount`, `uniformCounting`,
  `eq_uniformCounting_of_isProbability_of_add_left_invariant`.
* **Section 2, Eq. (2)**: `degreeTrunc`, `degreeTruncDensityAt`, `HasTupleDensity`,
  `tupleDensity`, `one_mem_degreeTrunc`, `eventually_containsFunctions_degreeTrunc`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2409_06866

section UniformCounting

open MeasureTheory MeasureTheory.Measure

/-- Normalized counting measure `(|α|)⁻¹ • count` on `(α, ⊤)`. -/
@[expose] noncomputable def uniformCounting (α : Type*) : @MeasureTheory.Measure α ⊤ :=
  (Nat.card α : ℝ≥0∞)⁻¹ • @MeasureTheory.Measure.count α ⊤

/-- Unfolding equation for `uniformCounting`. -/
theorem uniformCounting_def (α : Type*) :
    uniformCounting α = (Nat.card α : ℝ≥0∞)⁻¹ • @MeasureTheory.Measure.count α ⊤ := rfl

/-- Evaluation of `uniformCounting α` on a subset `E` of a finite type `α`. -/
@[simp, grind =] theorem uniformCounting_apply {α : Type*} [Finite α] (E : Set α) :
    uniformCounting α E = (Nat.card E : ℝ≥0∞) / (Nat.card α : ℝ≥0∞) := by
  let _ : MeasurableSpace α := ⊤
  have hencard : (E.encard : ℝ≥0∞) = (Nat.card E : ℝ≥0∞) := by
    rw [← (Set.toFinite E).cast_ncard_eq, ← Nat.card_coe_set_eq, ENat.toENNReal_coe]
  rw [uniformCounting_def, smul_apply, smul_eq_mul, count_apply MeasurableSpace.measurableSet_top,
    hencard, div_eq_mul_inv, mul_comm]

/-- On any finite type `α`, `uniformCounting α` is a finite measure. -/
scoped instance isFiniteMeasure_uniformCounting (α : Type*) [Finite α] :
    @MeasureTheory.IsFiniteMeasure α ⊤ (uniformCounting α) := by
  let _ : MeasurableSpace α := ⊤
  refine ⟨?_⟩
  rw [uniformCounting_apply]
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  · have h0 : (Nat.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    simp [ENNReal.div_self h0 (ENNReal.natCast_ne_top _)]

/-- On any finite nonempty type `α`, `uniformCounting α` is a probability measure. -/
scoped instance isProbabilityMeasure_uniformCounting (α : Type*) [Finite α] [Nonempty α] :
    @MeasureTheory.IsProbabilityMeasure α ⊤ (uniformCounting α) := by
  let _ : MeasurableSpace α := ⊤
  refine ⟨?_⟩
  rw [uniformCounting_apply, Nat.card_coe_set_eq, Set.ncard_univ]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- Real-valued evaluation of `uniformCounting α` on a subset `E` of a finite type `α`. -/
@[simp, grind =] theorem uniformCounting_real_apply {α : Type*} [Finite α] (E : Set α) :
    (uniformCounting α).real E = (Nat.card E : ℝ) / (Nat.card α : ℝ) := by
  let _ : MeasurableSpace α := ⊤
  rw [MeasureTheory.Measure.real, uniformCounting_apply, ENNReal.toReal_div]
  simp

/-- Every function from a finite type into a normed additive commutative group is Bochner
integrable with respect to `uniformCounting α`. -/
theorem integrable_uniformCounting {α E : Type*} [Finite α] [NormedAddCommGroup E] (g : α → E) :
    MeasureTheory.Integrable g (uniformCounting α) := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  exact Integrable.of_finite

/-- The Bochner integral of a real-valued function on a `Fintype` with respect to
`uniformCounting α` equals the arithmetic average of its values. -/
theorem integral_uniformCounting_eq_sum {α : Type*} [Fintype α] (g : α → ℝ) :
    ∫ x, g x ∂(uniformCounting α) = (Fintype.card α : ℝ)⁻¹ * ∑ x : α, g x := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  rw [uniformCounting_def, integral_smul_measure, integral_count, smul_eq_mul,
    Nat.card_eq_fintype_card]
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The Bochner integral of a real-valued function on a finite type `α` with respect to
`uniformCounting α` equals `(Nat.card α : ℝ)⁻¹ * ∑' x : α, g x`. -/
theorem integral_uniformCounting_eq_tsum {α : Type*} [Finite α] (g : α → ℝ) :
    ∫ x, g x ∂(uniformCounting α) = (Nat.card α : ℝ)⁻¹ * ∑' x : α, g x := by
  cases nonempty_fintype α
  rw [integral_uniformCounting_eq_sum, tsum_fintype, Nat.card_eq_fintype_card]

/-- The expectation of the `{0, 1}`-indicator of `E` under `uniformCounting α` equals
`(uniformCounting α).real E`. -/
theorem integral_uniformCounting_indicator_one {α : Type*} (E : Set α) :
    ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂(uniformCounting α) = (uniformCounting α).real E := by
  let _ : MeasurableSpace α := ⊤
  exact integral_indicator_one MeasurableSpace.measurableSet_top

/-- Finite-sum linearity of the Bochner integral with respect to `uniformCounting α`. -/
theorem integral_uniformCounting_finset_sum {α ι E : Type*} [Finite α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (g : ι → α → E) :
    ∫ x, (∑ i ∈ s, g i x) ∂(uniformCounting α) = ∑ i ∈ s, ∫ x, g i x ∂(uniformCounting α) :=
  integral_finsetSum s fun i _ ↦ integrable_uniformCounting (g i)

/-- On `Fin m → α` for a finite type `α`, the `uniformCounting` probability of a product event
`{f | ∀ i, f i ∈ S i}` factors as the product of the coordinate probabilities. -/
theorem uniformCounting_real_pi_forall {α : Type*} [Finite α] {m : ℕ} (S : Fin m → Set α) :
    (uniformCounting (Fin m → α)).real {f : Fin m → α | ∀ i, f i ∈ S i} =
      ∏ i : Fin m, (uniformCounting α).real (S i) := by
  rw [uniformCounting_real_apply]
  have hcard_dom : Nat.card (Fin m → α) = ∏ _i : Fin m, Nat.card α := by simp [Nat.card_pi]
  have hcard_set :
      Nat.card {f : Fin m → α | ∀ i, f i ∈ S i} = ∏ i : Fin m, Nat.card (S i) := by
    have e : {f : Fin m → α // ∀ i, f i ∈ S i} ≃ ∀ i : Fin m, S i := Equiv.subtypePiEquivPi
    rw [show Nat.card {f : Fin m → α | ∀ i, f i ∈ S i} =
        Nat.card {f : Fin m → α // ∀ i, f i ∈ S i} from rfl, Nat.card_congr e, Nat.card_pi]
  rw [hcard_set, hcard_dom]
  push_cast
  rw [← Finset.prod_div_distrib]
  simp [uniformCounting_real_apply]

/-- Left translation on a finite additive commutative group `G` preserves `uniformCounting G`. -/
theorem uniformCounting_preimage_add_left {G : Type*} [AddCommGroup G] [Finite G]
    (g : G) (E : Set G) : uniformCounting G ((g + ·) ⁻¹' E) = uniformCounting G E := by
  rw [uniformCounting_apply, uniformCounting_apply]
  have e : ↥((g + ·) ⁻¹' E) ≃ ↥E :=
    { toFun := fun x ↦ ⟨g + x.1, x.2⟩
      invFun := fun y ↦ ⟨-g + y.1, by simp [y.2]⟩
      left_inv := fun x ↦ Subtype.ext (neg_add_cancel_left g x.1)
      right_inv := fun y ↦ Subtype.ext (add_neg_cancel_left g y.1) }
  rw [Nat.card_congr e]

/-- Discrete Haar probability uniqueness: any translation-invariant probability measure on a finite
additive commutative group `(G, ⊤)` equals `uniformCounting G`. -/
theorem eq_uniformCounting_of_isProbability_of_add_left_invariant {G : Type*} [AddCommGroup G]
    [Finite G] (μ : @MeasureTheory.Measure G ⊤) (hprob : @MeasureTheory.IsProbabilityMeasure G ⊤ μ)
    (hinv : ∀ g : G, ∀ E : Set G, μ ((g + ·) ⁻¹' E) = μ E) : μ = uniformCounting G := by
  let _ : MeasurableSpace G := ⊤
  cases nonempty_fintype G
  have hsingle : ∀ x : G, μ {x} = μ {0} := fun x ↦ by
    have hpre : ((-x + ·) ⁻¹' ({0} : Set G)) = {x} := by ext y; simp [eq_comm]
    rw [← hpre, hinv (-x) {0}]
  have hfinset : ∀ s : Finset G, μ (s : Set G) = (s.card : ℝ≥0∞) * μ {0} := fun s ↦ by
    have hbi : (s : Set G) = ⋃ x ∈ s, ({x} : Set G) := by ext y; simp
    rw [hbi, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun _ _ ↦ MeasurableSpace.measurableSet_top)]
    simp [hsingle]
  have huniv : (Fintype.card G : ℝ≥0∞) * μ {0} = 1 := by
    simpa [hprob.measure_univ] using (hfinset Finset.univ).symm
  have hcard_ne_zero : (Fintype.card G : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard_ne_top : (Fintype.card G : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hzero : μ {0} = (Fintype.card G : ℝ≥0∞)⁻¹ := by
    calc
      μ {0} = (Fintype.card G : ℝ≥0∞)⁻¹ * ((Fintype.card G : ℝ≥0∞) * μ {0}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcard_ne_zero hcard_ne_top, one_mul]
      _ = (Fintype.card G : ℝ≥0∞)⁻¹ := by rw [huniv, mul_one]
  ext E _
  classical
  have hE : (E.toFinset : Set G) = E := Set.coe_toFinset E
  rw [← hE, hfinset E.toFinset, hzero, uniformCounting_apply, ← hE,
    Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_eq_fintype_card, div_eq_mul_inv]

end UniformCounting

section MvPolynomialSystems

open MvPolynomial

/-! ### Unit-interval binomial parameter -/

/-- The reciprocal cardinality power `(|R| ^ m)⁻¹` packaged in `unitInterval` for a nonempty
finite type `R`. -/
@[expose] noncomputable def invCardPowUnit (R : Type*) [Fintype R] [Nonempty R] (m : ℕ) :
    unitInterval :=
  ⟨((Fintype.card R : ℝ) ^ m)⁻¹, by
    have h1 : (1 : ℝ) ≤ (Fintype.card R : ℝ) ^ m :=
      one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
    exact ⟨by positivity, inv_le_one_of_one_le₀ h1⟩⟩

/-- Unfolding equation for `invCardPowUnit`. -/
theorem invCardPowUnit_def (R : Type*) [Fintype R] [Nonempty R] (m : ℕ) :
    invCardPowUnit R m = ⟨((Fintype.card R : ℝ) ^ m)⁻¹, (invCardPowUnit R m).2⟩ := rfl

/-- Real coercion of `invCardPowUnit`. -/
@[simp, grind =] theorem coe_invCardPowUnit (R : Type*) [Fintype R] [Nonempty R] (m : ℕ) :
    (invCardPowUnit R m : ℝ) = ((Fintype.card R : ℝ) ^ m)⁻¹ := rfl

/-! ### Zeros, common solutions, solution counts, and level sets -/

section Solutions

variable {n m : ℕ} {R : Type*} [CommSemiring R]

/-- A point `p : Fin n → R` is a zero of `f : MvPolynomial (Fin n) R` when `eval p f = 0`. -/
@[expose] def IsZeroAt (f : MvPolynomial (Fin n) R) (p : Fin n → R) : Prop :=
  MvPolynomial.eval p f = 0

/-- Unfolding equation for `IsZeroAt`. -/
theorem isZeroAt_def (f : MvPolynomial (Fin n) R) (p : Fin n → R) :
    IsZeroAt f p = (MvPolynomial.eval p f = 0) := rfl

/-- Characterization of `IsZeroAt` via polynomial evaluation. -/
@[simp, grind =] theorem isZeroAt_iff {f : MvPolynomial (Fin n) R} {p : Fin n → R} :
    IsZeroAt f p ↔ MvPolynomial.eval p f = 0 := Iff.rfl

/-- A point `p : Fin n → R` is a common solution of `f : Fin m → MvPolynomial (Fin n) R` when
`eval p (f i) = 0` for every `i : Fin m`. -/
@[expose] def IsSystemSolution (f : Fin m → MvPolynomial (Fin n) R) (p : Fin n → R) : Prop :=
  ∀ i : Fin m, MvPolynomial.eval p (f i) = 0

/-- Unfolding equation for `IsSystemSolution`. -/
theorem isSystemSolution_def (f : Fin m → MvPolynomial (Fin n) R) (p : Fin n → R) :
    IsSystemSolution f p = (∀ i : Fin m, MvPolynomial.eval p (f i) = 0) := rfl

/-- Characterization of `IsSystemSolution` via coordinatewise vanishing. -/
@[simp, grind =] theorem isSystemSolution_iff {f : Fin m → MvPolynomial (Fin n) R} {p : Fin n → R} :
    IsSystemSolution f p ↔ ∀ i : Fin m, MvPolynomial.eval p (f i) = 0 := Iff.rfl

/-- Number of distinct common solutions in `Fin n → R` of `f : Fin m → MvPolynomial (Fin n) R`. -/
@[expose] noncomputable def rawSolutionCount (f : Fin m → MvPolynomial (Fin n) R) : ℕ :=
  Nat.card {p : Fin n → R | IsSystemSolution f p}

/-- Unfolding equation for `rawSolutionCount`. -/
theorem rawSolutionCount_def (f : Fin m → MvPolynomial (Fin n) R) :
    rawSolutionCount f = Nat.card {p : Fin n → R | IsSystemSolution f p} := rfl

/-- Number of distinct common solutions `X_R(M, n, m)(f)` in `Fin n → R` of `f : Fin m → M`. -/
@[expose] noncomputable def solutionCount (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ)
    (f : Fin m → M) : ℕ := rawSolutionCount (fun i ↦ (f i).1)

/-- Unfolding equation for `solutionCount`. -/
theorem solutionCount_def (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ) (f : Fin m → M) :
    solutionCount M m f = rawSolutionCount (fun i ↦ (f i).1) := rfl

/-- Explicit `Nat.card` characterization of `solutionCount`. -/
theorem solutionCount_eq_natCard (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ)
    (f : Fin m → M) :
    solutionCount M m f =
      Nat.card {p : Fin n → R | ∀ i : Fin m, MvPolynomial.eval p (f i).1 = 0} := rfl

/-- Including a smaller submodule into a larger one preserves `solutionCount`. -/
theorem solutionCount_comp_inclusion {M₁ M₂ : Submodule R (MvPolynomial (Fin n) R)}
    (h : M₁ ≤ M₂) (m : ℕ) (f : Fin m → M₁) :
    solutionCount M₂ m (fun i ↦ Submodule.inclusion h (f i)) = solutionCount M₁ m f := rfl

/-- Over a finite commutative semiring `R`, `solutionCount M m f` is at most `|R| ^ n`. -/
theorem solutionCount_le_card_pow [Fintype R] (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ)
    (f : Fin m → M) : solutionCount M m f ≤ Fintype.card R ^ n := by
  rw [solutionCount_eq_natCard, Nat.card_coe_set_eq]
  calc
    {p : Fin n → R | ∀ i : Fin m, MvPolynomial.eval p (f i).1 = 0}.ncard ≤
        (Set.univ : Set (Fin n → R)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Fintype.card R ^ n := by simp [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Over a finite commutative semiring `R`, `(solutionCount M m f : ℝ)` decomposes as the sum over
all points `p : Fin n → R` of the `{0, 1}`-indicators of simultaneous vanishing at `p`. -/
theorem cast_solutionCount_eq_sum_indicator [Fintype R]
    (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ) (f : Fin m → M) :
    (solutionCount M m f : ℝ) =
      ∑ p : Fin n → R, ({g : Fin m → M | ∀ i, MvPolynomial.eval p (g i).1 = 0} :
        Set (Fin m → M)).indicator (fun _ ↦ (1 : ℝ)) f := by
  classical
  let s : Finset (Fin n → R) :=
    Finset.univ.filter fun p : Fin n → R ↦ ∀ i : Fin m, MvPolynomial.eval p (f i).1 = 0
  have hset : {p : Fin n → R | ∀ i : Fin m, MvPolynomial.eval p (f i).1 = 0} = (s : Set _) := by
    ext p; simp [s]
  rw [solutionCount_eq_natCard, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [s, Nat.cast_one, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : ∀ i : Fin m, MvPolynomial.eval p (f i).1 = 0 <;> simp [Set.indicator, hp]

/-- Level set `{f : Fin m → M | solutionCount M m f = r}` of polynomial systems in `M^m` having
exactly `r` distinct common solutions in `Fin n → R`. -/
@[expose] def solutionLevelSet (M : Submodule R (MvPolynomial (Fin n) R)) (m r : ℕ) :
    Set (Fin m → M) :=
  {f | solutionCount M m f = r}

/-- Unfolding equation for `solutionLevelSet`. -/
theorem solutionLevelSet_def (M : Submodule R (MvPolynomial (Fin n) R)) (m r : ℕ) :
    solutionLevelSet M m r = {f | solutionCount M m f = r} := rfl

/-- Membership characterization for `solutionLevelSet`. -/
@[simp, grind =] theorem mem_solutionLevelSet_iff {M : Submodule R (MvPolynomial (Fin n) R)}
    {m r : ℕ} {f : Fin m → M} : f ∈ solutionLevelSet M m r ↔ solutionCount M m f = r := Iff.rfl

/-- Distinct solution-count level sets are disjoint. -/
theorem disjoint_solutionLevelSet (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ)
    {r₁ r₂ : ℕ} (h : r₁ ≠ r₂) : Disjoint (solutionLevelSet M m r₁) (solutionLevelSet M m r₂) :=
  Set.disjoint_left.mpr fun _ hf₁ hf₂ ↦ h (hf₁.symm.trans hf₂)

/-- The family of level sets `solutionLevelSet M m r` is pairwise disjoint over `r : ℕ`. -/
theorem pairwiseDisjoint_solutionLevelSet (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (solutionLevelSet M m) :=
  fun _ _ _ _ h ↦ disjoint_solutionLevelSet M m h

/-- Over a finite commutative semiring `R`, the level sets `solutionLevelSet M m r` for
`0 ≤ r ≤ |R| ^ n` exhaust `Fin m → M`. -/
theorem biUnion_Iic_solutionLevelSet [Fintype R] (M : Submodule R (MvPolynomial (Fin n) R))
    (m : ℕ) : (⋃ r ∈ Finset.Iic (Fintype.card R ^ n), solutionLevelSet M m r) = Set.univ := by
  ext f; simp [Finset.mem_Iic, solutionCount_le_card_pow]

end Solutions

/-! ### Sample space structural properties: `ContainsFunctions` and `ExtendsRing` -/

section SampleSpaces

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- A submodule `V ⊆ R[X₁, …, Xₙ]` contains functions when every map `(Fin n → R) → R` is
represented via polynomial evaluation by an element of `V`. -/
@[expose] def ContainsFunctions (V : Submodule R (MvPolynomial (Fin n) R)) : Prop :=
  ∀ φ : (Fin n → R) → R, ∃ f ∈ V, ∀ x : Fin n → R, MvPolynomial.eval x f = φ x

/-- Unfolding equation for `ContainsFunctions`. -/
theorem containsFunctions_def (V : Submodule R (MvPolynomial (Fin n) R)) :
    ContainsFunctions V =
      (∀ φ : (Fin n → R) → R, ∃ f ∈ V, ∀ x : Fin n → R, MvPolynomial.eval x f = φ x) := rfl

/-- `ContainsFunctions V` is equivalent to surjectivity of `(evalₗ R (Fin n)).comp V.subtype`. -/
theorem containsFunctions_iff_surjective_evalₗ (V : Submodule R (MvPolynomial (Fin n) R)) :
    ContainsFunctions V ↔ Function.Surjective ((MvPolynomial.evalₗ R (Fin n)).comp V.subtype) := by
  constructor
  · intro hV φ
    obtain ⟨f, hfV, hfφ⟩ := hV φ
    refine ⟨⟨f, hfV⟩, ?_⟩; ext x; exact hfφ x
  · intro hsurj φ
    obtain ⟨⟨f, hfV⟩, hfφ⟩ := hsurj φ
    exact ⟨f, hfV, fun x ↦ by simpa using congr_fun hfφ x⟩

/-- Upward monotonicity of `ContainsFunctions` under submodule inclusion. -/
theorem ContainsFunctions.mono {V W : Submodule R (MvPolynomial (Fin n) R)}
    (hV : ContainsFunctions V) (hVW : V ≤ W) : ContainsFunctions W :=
  fun φ ↦ let ⟨f, hfV, hfφ⟩ := hV φ; ⟨f, hVW hfV, hfφ⟩

/-- A submodule `K ⊆ R[X₁, …, Xₙ]` extends `R` when `K` is free over `R` and `1 ∈ K`. -/
@[expose] def ExtendsRing (K : Submodule R (MvPolynomial (Fin n) R)) : Prop :=
  Module.Free R K ∧ (1 : MvPolynomial (Fin n) R) ∈ K

/-- Unfolding equation for `ExtendsRing`. -/
theorem extendsRing_def (K : Submodule R (MvPolynomial (Fin n) R)) :
    ExtendsRing K = (Module.Free R K ∧ (1 : MvPolynomial (Fin n) R) ∈ K) := rfl

/-- If `K` extends `R`, then `K` is a free `R`-module. -/
theorem ExtendsRing.free {K : Submodule R (MvPolynomial (Fin n) R)} (hK : ExtendsRing K) :
    Module.Free R K := hK.1

/-- If `K` extends `R`, then `(1 : MvPolynomial (Fin n) R) ∈ K`. -/
theorem ExtendsRing.one_mem {K : Submodule R (MvPolynomial (Fin n) R)} (hK : ExtendsRing K) :
    (1 : MvPolynomial (Fin n) R) ∈ K := hK.2

/-- If `K` extends `R`, then `K` contains every constant polynomial `C r`. -/
theorem ExtendsRing.C_mem {K : Submodule R (MvPolynomial (Fin n) R)} (hK : ExtendsRing K)
    (r : R) : MvPolynomial.C r ∈ K := by
  simpa [Algebra.smul_def] using K.smul_mem r hK.2

/-- `ExtendsRing K` holds iff `K` is free over `R` and contains all constant polynomials `C r`. -/
theorem extendsRing_iff_forall_C_mem (K : Submodule R (MvPolynomial (Fin n) R)) :
    ExtendsRing K ↔ Module.Free R K ∧ ∀ r : R, MvPolynomial.C r ∈ K := by
  refine ⟨fun hK ↦ ⟨hK.free, hK.C_mem⟩, fun ⟨hfree, hC⟩ ↦ ⟨hfree, ?_⟩⟩
  simpa using hC 1

/-- Any submodule `K` containing `1` surjects onto `R` under evaluation at every `p : Fin n → R`. -/
theorem surjective_eval_of_one_mem {K : Submodule R (MvPolynomial (Fin n) R)}
    (h1 : (1 : MvPolynomial (Fin n) R) ∈ K) (p : Fin n → R) :
    Function.Surjective (fun f : K ↦ MvPolynomial.eval p f.1) := fun r ↦
  ⟨⟨MvPolynomial.C r, by simpa [Algebra.smul_def] using K.smul_mem r h1⟩, by simp⟩

end SampleSpaces

/-! ### Split-exact vanishing fiber equivalence over a commutative ring -/

section VanishingEquiv

variable {n : ℕ} {R : Type*} [CommRing R]

/-- For any submodule `L ⊆ R[X₁, …, Xₙ]` containing `1` and any point `p : Fin n → R`, splitting
off the constant polynomial `C (eval p f)` gives a bijection `{f : L // eval p f.1 = 0} × R ≃ L`. -/
@[expose] noncomputable def vanishingAtProdEquiv {L : Submodule R (MvPolynomial (Fin n) R)}
    (h1 : (1 : MvPolynomial (Fin n) R) ∈ L) (p : Fin n → R) :
    {f : L // MvPolynomial.eval p f.1 = 0} × R ≃ L where
  toFun x := ⟨x.1.1.1 + MvPolynomial.C x.2,
    L.add_mem x.1.1.2 (by simpa [Algebra.smul_def] using L.smul_mem x.2 h1)⟩
  invFun f :=
    (⟨⟨f.1 - MvPolynomial.C (MvPolynomial.eval p f.1),
        L.sub_mem f.2 (by simpa [Algebra.smul_def] using L.smul_mem (MvPolynomial.eval p f.1) h1)⟩,
      by simp⟩, MvPolynomial.eval p f.1)
  left_inv x := by rcases x with ⟨⟨⟨g, hgL⟩, hg0⟩, r⟩; ext <;> simp [hg0]
  right_inv f := Subtype.ext (sub_add_cancel f.1 _)

/-- Forward evaluation formula for `vanishingAtProdEquiv`. -/
@[simp, grind =] theorem coe_vanishingAtProdEquiv_apply {L : Submodule R (MvPolynomial (Fin n) R)}
    (h1 : (1 : MvPolynomial (Fin n) R) ∈ L) (p : Fin n → R)
    (x : {f : L // MvPolynomial.eval p f.1 = 0} × R) :
    (vanishingAtProdEquiv h1 p x : MvPolynomial (Fin n) R) = x.1.1.1 + MvPolynomial.C x.2 := rfl

/-- First projection of `(vanishingAtProdEquiv h1 p).symm`. -/
@[simp, grind =] theorem coe_fst_vanishingAtProdEquiv_symm_apply
    {L : Submodule R (MvPolynomial (Fin n) R)} (h1 : (1 : MvPolynomial (Fin n) R) ∈ L)
    (p : Fin n → R) (f : L) :
    (((vanishingAtProdEquiv h1 p).symm f).1.1 : MvPolynomial (Fin n) R) =
      f.1 - MvPolynomial.C (MvPolynomial.eval p f.1) := rfl

/-- Second projection of `(vanishingAtProdEquiv h1 p).symm`. -/
@[simp, grind =] theorem snd_vanishingAtProdEquiv_symm_apply
    {L : Submodule R (MvPolynomial (Fin n) R)} (h1 : (1 : MvPolynomial (Fin n) R) ∈ L)
    (p : Fin n → R) (f : L) :
    ((vanishingAtProdEquiv h1 p).symm f).2 = MvPolynomial.eval p f.1 := rfl

/-- Cardinality factorization `|L| = |{f ∈ L | f(p) = 0}| * |R|` when `1 ∈ L`. -/
theorem natCard_eq_natCard_vanishingAt_mul {L : Submodule R (MvPolynomial (Fin n) R)}
    (h1 : (1 : MvPolynomial (Fin n) R) ∈ L) (p : Fin n → R) :
    Nat.card L = Nat.card {f : L // MvPolynomial.eval p f.1 = 0} * Nat.card R := by
  rw [Nat.card_congr (vanishingAtProdEquiv h1 p).symm, Nat.card_prod]

/-- Under `uniformCounting L` for any finite submodule `L ⊆ R[X₁, …, Xₙ]` containing `1`, the
probability of vanishing at a fixed point `p : Fin n → R` equals `1 / |R|`. -/
theorem uniformCounting_vanishingAt_of_one_mem [Fintype R]
    {L : Submodule R (MvPolynomial (Fin n) R)} [Finite L]
    (h1 : (1 : MvPolynomial (Fin n) R) ∈ L) (p : Fin n → R) :
    (uniformCounting L).real {f : L | MvPolynomial.eval p f.1 = 0} =
      1 / (Fintype.card R : ℝ) := by
  let c : ℕ := Nat.card {f : L // MvPolynomial.eval p f.1 = 0}
  have hne : Nonempty {f : L // MvPolynomial.eval p f.1 = 0} := ⟨⟨0, by simp⟩⟩
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hset : Nat.card ↥{f : L | MvPolynomial.eval p f.1 = 0} = c := rfl
  have hL : Nat.card L = c * Fintype.card R := by
    rw [natCard_eq_natCard_vanishingAt_mul h1 p, Nat.card_eq_fintype_card (α := R)]
  rw [uniformCounting_real_apply, hset, hL, one_div]
  push_cast
  exact div_mul_cancel_left₀ hc_ne (Fintype.card R : ℝ)

end VanishingEquiv

/-! ### Bounded-degree and full polynomial ring examples -/

section Examples

private lemma restrictDegree_mono_nat {n : ℕ} {R : Type*} [CommSemiring R] {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) : restrictDegree (Fin n) R d₁ ≤ restrictDegree (Fin n) R d₂ :=
  restrictSupport_mono R fun _ hs i ↦ (hs i).trans hd

private lemma restrictDegree_le_restrictTotalDegree_of_mul_le {n k d : ℕ} {R : Type*}
    [CommSemiring R] (hd : n * k ≤ d) :
    restrictDegree (Fin n) R k ≤ restrictTotalDegree (Fin n) R d := by
  refine restrictSupport_mono R fun s hs ↦ ?_
  calc
    (s.sum fun _ e ↦ e) = ∑ i : Fin n, s i := by simp [Finsupp.sum_fintype]
    _ ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ ↦ hs i
    _ = n * k := by simp
    _ ≤ d := hd

/-- Over a finite field `F`, `restrictDegree (Fin n) F d` contains functions if `|F| - 1 ≤ d`. -/
theorem containsFunctions_restrictDegree {n d : ℕ} {F : Type*} [Field F] [Fintype F]
    (hd : Fintype.card F - 1 ≤ d) : ContainsFunctions (restrictDegree (Fin n) F d) := by
  refine ContainsFunctions.mono ?_ (restrictDegree_mono_nat hd)
  intro φ
  have hmem : φ ∈ (restrictDegree (Fin n) F (Fintype.card F - 1)).map (evalₗ F (Fin n)) := by
    rw [map_restrict_dom_evalₗ]; trivial
  rcases Submodule.mem_map.mp hmem with ⟨f, hf, hfφ⟩
  exact ⟨f, hf, fun x ↦ congr_fun hfφ x⟩

/-- Over a finite field `F`, `restrictTotalDegree (Fin n) F d` contains functions whenever
`n * (|F| - 1) ≤ d`. -/
theorem containsFunctions_restrictTotalDegree {n d : ℕ} {F : Type*} [Field F] [Fintype F]
    (hd : n * (Fintype.card F - 1) ≤ d) : ContainsFunctions (restrictTotalDegree (Fin n) F d) :=
  (containsFunctions_restrictDegree (F := F) (n := n) le_rfl).mono
    (restrictDegree_le_restrictTotalDegree_of_mul_le hd)

/-- Over a finite field `F`, the full polynomial space `⊤` contains all functions. -/
theorem containsFunctions_top {n : ℕ} {F : Type*} [Field F] [Finite F] :
    ContainsFunctions (⊤ : Submodule F (MvPolynomial (Fin n) F)) := by
  cases nonempty_fintype F
  exact (containsFunctions_restrictDegree (F := F) (n := n) le_rfl).mono le_top

/-- Over any commutative semiring `R`, the full polynomial ring `⊤` extends `R`. -/
theorem extendsRing_top {n : ℕ} {R : Type*} [CommSemiring R] :
    ExtendsRing (⊤ : Submodule R (MvPolynomial (Fin n) R)) :=
  ⟨Module.Free.of_basis ((basisMonomials (Fin n) R).map Submodule.topEquiv.symm), trivial⟩

/-- Over any commutative semiring `R`, `restrictDegree (Fin n) R d` extends `R`. -/
theorem extendsRing_restrictDegree {n d : ℕ} {R : Type*} [CommSemiring R] :
    ExtendsRing (restrictDegree (Fin n) R d) := by
  refine ⟨Module.Free.of_basis (basisRestrictSupport R {s : Fin n →₀ ℕ | ∀ i, s i ≤ d}), ?_⟩
  rw [mem_restrictDegree]
  intro s hs i
  have hs0 : s = 0 := by
    have hsub : (1 : MvPolynomial (Fin n) R).support ⊆ {0} := support_monomial_subset
    simpa using hsub hs
  simp [hs0]

/-- Over any commutative semiring `R`, `restrictTotalDegree (Fin n) R d` extends `R`. -/
theorem extendsRing_restrictTotalDegree {n d : ℕ} {R : Type*} [CommSemiring R] :
    ExtendsRing (restrictTotalDegree (Fin n) R d) :=
  ⟨Module.Free.of_basis (basisRestrictTotalDegree (Fin n) R d),
    (mem_restrictTotalDegree (Fin n) d 1).mpr (by simp)⟩

end Examples

/-! ### Total-degree truncation filtration and asymptotic tuple density -/

section DegreeTruncation

variable {n : ℕ} {R : Type*} [CommSemiring R]

/-- Total-degree truncation `M_t = M ⊓ restrictTotalDegree (Fin n) R t`. -/
@[expose] noncomputable def degreeTrunc (M : Submodule R (MvPolynomial (Fin n) R)) (t : ℕ) :
    Submodule R (MvPolynomial (Fin n) R) := M ⊓ restrictTotalDegree (Fin n) R t

/-- Unfolding equation for `degreeTrunc`. -/
theorem degreeTrunc_def (M : Submodule R (MvPolynomial (Fin n) R)) (t : ℕ) :
    degreeTrunc M t = M ⊓ restrictTotalDegree (Fin n) R t := rfl

/-- Membership in `degreeTrunc M t` holds iff `f ∈ M` and `f.totalDegree ≤ t`. -/
@[simp, grind =] theorem mem_degreeTrunc_iff {M : Submodule R (MvPolynomial (Fin n) R)} {t : ℕ}
    {f : MvPolynomial (Fin n) R} : f ∈ degreeTrunc M t ↔ f ∈ M ∧ f.totalDegree ≤ t := by
  rw [degreeTrunc_def, Submodule.mem_inf, mem_restrictTotalDegree]

/-- `degreeTrunc M t` is a submodule of `M`. -/
theorem degreeTrunc_le (M : Submodule R (MvPolynomial (Fin n) R)) (t : ℕ) :
    degreeTrunc M t ≤ M := inf_le_left

/-- `degreeTrunc M t` is monotone increasing in the degree bound `t`. -/
theorem degreeTrunc_mono (M : Submodule R (MvPolynomial (Fin n) R)) : Monotone (degreeTrunc M) :=
  fun _ _ h ↦ inf_le_inf_left M (restrictTotalDegree_mono (Fin n) R h)

/-- The filtration `{degreeTrunc M t}_{t : ℕ}` exhausts `M`. -/
@[simp] theorem iSup_degreeTrunc (M : Submodule R (MvPolynomial (Fin n) R)) :
    (⨆ t : ℕ, degreeTrunc M t) = M :=
  le_antisymm (iSup_le fun t ↦ degreeTrunc_le M t) fun f hf ↦
    Submodule.mem_iSup_of_mem f.totalDegree (mem_degreeTrunc_iff.mpr ⟨hf, le_rfl⟩)

private lemma finite_of_moduleFinite (S : Type*) {N : Type*} [Semiring S] [Finite S]
    [AddCommMonoid N] [Module S N] [Module.Finite S N] : Finite N := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := S) (M := N)
  refine Finite.of_surjective (fun c : s → S ↦ ∑ g : s, c g • g.1) fun x ↦ ?_
  have hx : x ∈ Submodule.span S (s : Set N) := by rw [hs]; trivial
  obtain ⟨c, _, rfl⟩ := Submodule.mem_span_finset.mp hx
  exact ⟨fun g ↦ c g.1, Finset.sum_coe_sort s (fun g ↦ c g • g)⟩

/-- Over a finite commutative semiring `R`, every truncation `degreeTrunc M t` is finite. -/
instance finite_degreeTrunc [Finite R] (M : Submodule R (MvPolynomial (Fin n) R)) (t : ℕ) :
    Finite (degreeTrunc M t) := by
  have : Finite (restrictTotalDegree (Fin n) R t) := finite_of_moduleFinite R
  exact Finite.of_injective (Submodule.inclusion (inf_le_right : degreeTrunc M t ≤ _))
    (Submodule.inclusion_injective _)

/-- Over a field `F`, every truncation `degreeTrunc V t` is finite-dimensional over `F`. -/
instance moduleFinite_degreeTrunc_of_field {F : Type*} [Field F]
    (V : Submodule F (MvPolynomial (Fin n) F)) (t : ℕ) : Module.Finite F (degreeTrunc V t) :=
  Module.Finite.of_injective (Submodule.inclusion (inf_le_right : degreeTrunc V t ≤ _))
    (Submodule.inclusion_injective _)

/-- If `1 ∈ M`, then `1 ∈ degreeTrunc M t` for every `t : ℕ`. -/
theorem one_mem_degreeTrunc {M : Submodule R (MvPolynomial (Fin n) R)}
    (h1 : (1 : MvPolynomial (Fin n) R) ∈ M) (t : ℕ) :
    (1 : MvPolynomial (Fin n) R) ∈ degreeTrunc M t :=
  mem_degreeTrunc_iff.mpr ⟨h1, by simp⟩

/-- If `V` contains all functions `(Fin n → R) → R` over a finite commutative semiring `R`, then
`degreeTrunc V t` also contains all functions for all sufficiently large `t`. -/
theorem eventually_containsFunctions_degreeTrunc [Finite R]
    {V : Submodule R (MvPolynomial (Fin n) R)} (hV : ContainsFunctions V) :
    ∃ ℓ : ℕ, ∀ t ≥ ℓ, ContainsFunctions (degreeTrunc V t) := by
  cases nonempty_fintype R
  classical
  choose g hgV hg_eval using hV
  refine ⟨Finset.univ.sup (fun φ : (Fin n → R) → R ↦ (g φ).totalDegree), fun t ht φ ↦ ?_⟩
  refine ⟨g φ, mem_degreeTrunc_iff.mpr ⟨hgV φ, ?_⟩, hg_eval φ⟩
  exact (Finset.le_sup (f := fun ψ : (Fin n → R) → R ↦ (g ψ).totalDegree)
    (Finset.mem_univ φ)).trans ht

/-- If `M` is finitely generated over `R`, then `degreeTrunc M t = M` for all large `t`. -/
theorem eventually_degreeTrunc_eq_self (M : Submodule R (MvPolynomial (Fin n) R))
    [Module.Finite R M] : ∃ ℓ : ℕ, ∀ t ≥ ℓ, degreeTrunc M t = M := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  refine ⟨s.sup (fun g : M ↦ g.1.totalDegree), fun t ht ↦ le_antisymm (degreeTrunc_le M t) ?_⟩
  have hspan :
      Submodule.span R ((Subtype.val : M → MvPolynomial (Fin n) R) '' (s : Set M)) = M := by
    simpa [Submodule.map_span] using congr_arg (Submodule.map M.subtype) hs
  calc
    M = Submodule.span R ((Subtype.val : M → MvPolynomial (Fin n) R) '' (s : Set M)) := hspan.symm
    _ ≤ degreeTrunc M t := Submodule.span_le.mpr <| by
      rintro _ ⟨g, hg, rfl⟩
      exact mem_degreeTrunc_iff.mpr ⟨g.2,
        (Finset.le_sup (f := fun x : M ↦ x.1.totalDegree) hg).trans ht⟩

/-- Finite-truncation density `|A ∩ M_t^m| / |M_t^m|` of `A : Set (Fin m → M)` at cutoff `t`. -/
@[expose] noncomputable def degreeTruncDensityAt (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ)
    (A : Set (Fin m → M)) (t : ℕ) : ℝ :=
  (uniformCounting (Fin m → degreeTrunc M t)).real
    {f : Fin m → degreeTrunc M t | (fun i ↦ Submodule.inclusion (degreeTrunc_le M t) (f i)) ∈ A}

/-- Unfolding equation for `degreeTruncDensityAt`. -/
theorem degreeTruncDensityAt_def (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ)
    (A : Set (Fin m → M)) (t : ℕ) :
    degreeTruncDensityAt M m A t =
      (uniformCounting (Fin m → degreeTrunc M t)).real
        {f : Fin m → degreeTrunc M t |
          (fun i ↦ Submodule.inclusion (degreeTrunc_le M t) (f i)) ∈ A} := rfl

/-- Over a finite commutative semiring `R`, `degreeTruncDensityAt M m A t` equals
`|A ∩ M_t^m| / |M_t^m|` via `Nat.card`. -/
theorem degreeTruncDensityAt_eq_div_natCard [Finite R]
    (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ) (A : Set (Fin m → M)) (t : ℕ) :
    degreeTruncDensityAt M m A t =
      (Nat.card {f : Fin m → degreeTrunc M t |
          (fun i ↦ Submodule.inclusion (degreeTrunc_le M t) (f i)) ∈ A} : ℝ) /
        (Nat.card (Fin m → degreeTrunc M t) : ℝ) := by
  rw [degreeTruncDensityAt_def, uniformCounting_real_apply]

/-- On `solutionLevelSet M m r`, the truncation density at cutoff `t` equals the uniform counting
probability of `solutionLevelSet (degreeTrunc M t) m r`. -/
@[simp] theorem degreeTruncDensityAt_solutionLevelSet (M : Submodule R (MvPolynomial (Fin n) R))
    (m r t : ℕ) :
    degreeTruncDensityAt M m (solutionLevelSet M m r) t =
      (uniformCounting (Fin m → degreeTrunc M t)).real
        (solutionLevelSet (degreeTrunc M t) m r) := rfl

/-- Predicate asserting that `A : Set (Fin m → M)` has asymptotic tuple density `d` as `t → ∞`. -/
@[expose] def HasTupleDensity (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ)
    (A : Set (Fin m → M)) (d : ℝ) : Prop :=
  Filter.Tendsto (degreeTruncDensityAt M m A) Filter.atTop (nhds d)

/-- Unfolding equation for `HasTupleDensity`. -/
theorem hasTupleDensity_def (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ)
    (A : Set (Fin m → M)) (d : ℝ) :
    HasTupleDensity M m A d =
      Filter.Tendsto (degreeTruncDensityAt M m A) Filter.atTop (nhds d) := rfl

/-- Asymptotic tuple density `lim_{t → ∞} |A ∩ M_t^m| / |M_t^m|` of `A : Set (Fin m → M)`. -/
@[expose] noncomputable def tupleDensity (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ)
    (A : Set (Fin m → M)) : ℝ :=
  Filter.limUnder Filter.atTop (degreeTruncDensityAt M m A)

/-- Unfolding equation for `tupleDensity`. -/
theorem tupleDensity_def (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ)
    (A : Set (Fin m → M)) :
    tupleDensity M m A = Filter.limUnder Filter.atTop (degreeTruncDensityAt M m A) := rfl

/-- If `HasTupleDensity M m A d`, then `tupleDensity M m A = d`. -/
theorem HasTupleDensity.tupleDensity_eq {M : Submodule R (MvPolynomial (Fin n) R)} {m : ℕ}
    {A : Set (Fin m → M)} {d : ℝ} (h : HasTupleDensity M m A d) :
    tupleDensity M m A = d := h.limUnder_eq

/-- Uniqueness of asymptotic tuple density limits. -/
theorem HasTupleDensity.unique {M : Submodule R (MvPolynomial (Fin n) R)} {m : ℕ}
    {A : Set (Fin m → M)} {d₁ d₂ : ℝ}
    (h₁ : HasTupleDensity M m A d₁) (h₂ : HasTupleDensity M m A d₂) :
    d₁ = d₂ := tendsto_nhds_unique h₁ h₂

/-- The empty subset of `Fin m → M` has asymptotic tuple density `0`. -/
theorem hasTupleDensity_empty (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ) :
    HasTupleDensity M m ∅ 0 := by
  have hzero : degreeTruncDensityAt M m ∅ = fun _ ↦ 0 := by
    ext t; let _ : MeasurableSpace (Fin m → degreeTrunc M t) := ⊤; simp [degreeTruncDensityAt_def]
  rw [HasTupleDensity, hzero]
  exact tendsto_const_nhds

/-- Over a finite commutative semiring `R`, `Set.univ : Set (Fin m → M)` has tuple density `1`. -/
theorem hasTupleDensity_univ [Finite R] (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ) :
    HasTupleDensity M m Set.univ 1 := by
  have hone : degreeTruncDensityAt M m Set.univ = fun _ ↦ 1 := by
    ext t; let _ : MeasurableSpace (Fin m → degreeTrunc M t) := ⊤; simp [degreeTruncDensityAt_def]
  rw [HasTupleDensity, hone]
  exact tendsto_const_nhds

/-- Finite additivity of `HasTupleDensity` on disjoint subsets of `Fin m → M`. -/
theorem HasTupleDensity.union_disjoint [Finite R] {M : Submodule R (MvPolynomial (Fin n) R)}
    {m : ℕ} {A₁ A₂ : Set (Fin m → M)} {d₁ d₂ : ℝ}
    (h₁ : HasTupleDensity M m A₁ d₁) (h₂ : HasTupleDensity M m A₂ d₂) (hdisj : Disjoint A₁ A₂) :
    HasTupleDensity M m (A₁ ∪ A₂) (d₁ + d₂) := by
  have hadd : degreeTruncDensityAt M m (A₁ ∪ A₂) =
      fun t ↦ degreeTruncDensityAt M m A₁ t + degreeTruncDensityAt M m A₂ t := by
    ext t
    let _ : MeasurableSpace (Fin m → degreeTrunc M t) := ⊤
    let ι : (Fin m → degreeTrunc M t) → (Fin m → M) :=
      fun f i ↦ Submodule.inclusion (degreeTrunc_le M t) (f i)
    change (uniformCounting (Fin m → degreeTrunc M t)).real
        (ι ⁻¹' (A₁ ∪ A₂)) =
      (uniformCounting (Fin m → degreeTrunc M t)).real (ι ⁻¹' A₁) +
        (uniformCounting (Fin m → degreeTrunc M t)).real (ι ⁻¹' A₂)
    rw [Set.preimage_union]
    exact MeasureTheory.measureReal_union (hdisj.preimage ι) MeasurableSpace.measurableSet_top
  rw [HasTupleDensity, hadd]
  exact h₁.add h₂

/-- Finite additivity of `HasTupleDensity` across pairwise disjoint finite unions. -/
theorem HasTupleDensity.finset_biUnion {ι : Type*} [Finite R]
    {M : Submodule R (MvPolynomial (Fin n) R)} {m : ℕ} (s : Finset ι)
    {A : ι → Set (Fin m → M)} {d : ι → ℝ} (hdisj : (s : Set ι).PairwiseDisjoint A)
    (hd : ∀ i ∈ s, HasTupleDensity M m (A i) (d i)) :
    HasTupleDensity M m (⋃ i ∈ s, A i) (∑ i ∈ s, d i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using hasTupleDensity_empty M m
  | cons a s has ih =>
    rw [Finset.coe_cons] at hdisj
    have hd_a : HasTupleDensity M m (A a) (d a) := hd a (Finset.mem_cons_self a s)
    have hd_s : HasTupleDensity M m (⋃ i ∈ s, A i) (∑ i ∈ s, d i) :=
      ih (hdisj.subset (Set.subset_insert a (s : Set ι)))
        (fun i hi ↦ hd i (Finset.mem_cons_of_mem hi))
    have hdisj_as : Disjoint (A a) (⋃ i ∈ s, A i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Set.mem_insert a _) (Set.mem_insert_of_mem a hi) (fun h_eq ↦ has (h_eq ▸ hi))
    have hu : (⋃ i ∈ Finset.cons a s has, A i) = A a ∪ ⋃ i ∈ s, A i := by ext x; simp
    rw [hu, Finset.sum_cons]
    exact hd_a.union_disjoint hd_s hdisj_as

/-- When `M` is finitely generated over a finite commutative semiring `R`, every subset
`A : Set (Fin m → M)` has asymptotic tuple density `(uniformCounting (Fin m → M)).real A`. -/
theorem hasTupleDensity_of_moduleFinite [Finite R]
    {M : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R M] {m : ℕ} (A : Set (Fin m → M)) :
    HasTupleDensity M m A ((uniformCounting (Fin m → M)).real A) := by
  obtain ⟨ℓ, hℓ⟩ := eventually_degreeTrunc_eq_self M
  have : Finite M := finite_of_moduleFinite R
  have hev : degreeTruncDensityAt M m A =ᶠ[Filter.atTop]
      fun _ ↦ (uniformCounting (Fin m → M)).real A := by
    refine Filter.eventually_atTop.mpr ⟨ℓ, fun t ht ↦ ?_⟩
    let e : (Fin m → degreeTrunc M t) ≃ (Fin m → M) :=
      Equiv.piCongrRight fun _ ↦ (LinearEquiv.ofEq (degreeTrunc M t) M (hℓ t ht)).toEquiv
    have he_incl : ∀ f : Fin m → degreeTrunc M t,
        e f = fun i ↦ Submodule.inclusion (degreeTrunc_le M t) (f i) := by intro f; ext i; rfl
    have hsub : {f : Fin m → degreeTrunc M t //
        (fun i ↦ Submodule.inclusion (degreeTrunc_le M t) (f i)) ∈ A} ≃ {g : Fin m → M // g ∈ A} :=
      Equiv.subtypeEquiv e fun f ↦ by simp [he_incl]
    have hcard_num :
        Nat.card ↥{f : Fin m → degreeTrunc M t |
          (fun i ↦ Submodule.inclusion (degreeTrunc_le M t) (f i)) ∈ A} =
        Nat.card ↥A := Nat.card_congr hsub
    rw [degreeTruncDensityAt_eq_div_natCard, uniformCounting_real_apply,
      hcard_num, Nat.card_congr e]
  exact tendsto_const_nhds.congr' hev.symm

end DegreeTruncation

/-! ### Universal evaluation stabilization along total-degree truncations -/

section EvaluationStabilization

private lemma uniformCounting_real_preimage_addMonoidHom {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [Finite G] (φ : G →+ H) (B : Set H) :
    (uniformCounting G).real (φ ⁻¹' B) =
      (Nat.card ↥(B ∩ Set.range φ) : ℝ) / (Nat.card ↥(Set.range φ) : ℝ) := by
  have hker_card : ∀ z : Set.range φ, Nat.card {g : G // φ g = z.1} = Nat.card φ.ker := fun z ↦ by
    obtain ⟨g₀, hg₀⟩ := z.2
    let e : {g : G // φ g = z.1} ≃ φ.ker :=
      { toFun := fun g ↦ ⟨g.1 - g₀, by simp [map_sub, g.2, hg₀]⟩
        invFun := fun k ↦ ⟨k.1 + g₀, by simp [map_add, show φ k.1 = 0 from k.2, hg₀]⟩
        left_inv := fun g ↦ Subtype.ext (sub_add_cancel g.1 g₀)
        right_inv := fun k ↦ Subtype.ext (add_sub_cancel_right k.1 g₀) }
    exact Nat.card_congr e
  have hpre_card : ∀ S : Set H,
      Nat.card ↥(φ ⁻¹' S) = Nat.card ↥(S ∩ Set.range φ) * Nat.card φ.ker := fun S ↦ by
    let e : ↥(φ ⁻¹' S) ≃ Σ z : ↥(S ∩ Set.range φ), {g : G // φ g = z.1} :=
      { toFun := fun g ↦ ⟨⟨φ g.1, ⟨g.2, ⟨g.1, rfl⟩⟩⟩, ⟨g.1, rfl⟩⟩
        invFun := fun p ↦ ⟨p.2.1, Set.mem_preimage.mpr (by rw [p.2.2]; exact p.1.2.1)⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun p ↦ by
          rcases p with ⟨⟨z, hz⟩, ⟨g, hgz⟩⟩
          change φ g = z at hgz; subst hgz; rfl }
    have hfin_base : Finite ↥(S ∩ Set.range φ) :=
      ((Set.finite_range φ).subset Set.inter_subset_right).to_subtype
    cases nonempty_fintype ↥(S ∩ Set.range φ)
    rw [Nat.card_congr e, Nat.card_sigma]
    have hsum : (∑ z : ↥(S ∩ Set.range φ), Nat.card {g : G // φ g = z.1}) =
        ∑ _z : ↥(S ∩ Set.range φ), Nat.card φ.ker :=
      Finset.sum_congr rfl fun z _ ↦ hker_card ⟨z.1, z.2.2⟩
    rw [hsum, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have hG_card : Nat.card G = Nat.card ↥(Set.range φ) * Nat.card φ.ker := by
    simpa using hpre_card Set.univ
  have hker_ne : (Nat.card φ.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [uniformCounting_real_apply, hpre_card B, hG_card]
  push_cast
  exact mul_div_mul_right _ _ hker_ne

/-- Over a finite commutative semiring `R`, the evaluation image of `degreeTrunc M t` inside
`(Fin n → R) → R` stabilizes at the evaluation image of `M` for all sufficiently large `t`. -/
theorem exists_eval_image_degreeTrunc_eq {n : ℕ} {R : Type*} [CommSemiring R] [Finite R]
    (M : Submodule R (MvPolynomial (Fin n) R)) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      (fun f x ↦ MvPolynomial.eval x f) '' (degreeTrunc M t : Set (MvPolynomial (Fin n) R)) =
        (fun f x ↦ MvPolynomial.eval x f) '' (M : Set (MvPolynomial (Fin n) R)) := by
  cases nonempty_fintype R
  classical
  let ev : MvPolynomial (Fin n) R → ((Fin n → R) → R) := fun f x ↦ MvPolynomial.eval x f
  let Im : Set ((Fin n → R) → R) := ev '' (M : Set (MvPolynomial (Fin n) R))
  cases nonempty_fintype ↥Im
  let T₀ : ℕ := Finset.univ.sup (fun φ : ↥Im ↦ φ.2.choose.totalDegree)
  refine ⟨T₀, fun t ht ↦ le_antisymm (Set.image_mono (degreeTrunc_le M t)) ?_⟩
  rintro φ hφ
  let φ' : ↥Im := ⟨φ, hφ⟩
  obtain ⟨hfM, hfev⟩ := φ'.2.choose_spec
  refine ⟨φ'.2.choose, mem_degreeTrunc_iff.mpr ⟨hfM, ?_⟩, hfev⟩
  exact (Finset.le_sup (f := fun ψ : ↥Im ↦ ψ.2.choose.totalDegree)
    (Finset.mem_univ φ')).trans ht

/-- Universal evaluation-stabilization theorem: over a finite commutative ring `R`, for any
submodule `M ⊆ R[X₁, …, Xₙ]` and tuple length `m : ℕ`, there exists a single cutoff `T₀ : ℕ` such
that for every `t ≥ T₀` and every evaluation predicate `B : Set (Fin m → (Fin n → R) → R)`, the
truncation density `degreeTruncDensityAt M m {f | (fun i x ↦ eval x (f i).1) ∈ B} t` already equals
its limiting `tupleDensity`. -/
theorem eventually_degreeTruncDensityAt_eval_mem_eq {n : ℕ} {R : Type*} [CommRing R] [Finite R]
    (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ B : Set (Fin m → (Fin n → R) → R),
      degreeTruncDensityAt M m {f : Fin m → M | (fun i x ↦ MvPolynomial.eval x (f i).1) ∈ B} t =
        tupleDensity M m {f : Fin m → M | (fun i x ↦ MvPolynomial.eval x (f i).1) ∈ B} := by
  obtain ⟨T₀, hT₀⟩ := exists_eval_image_degreeTrunc_eq M
  let ev : MvPolynomial (Fin n) R → ((Fin n → R) → R) := fun f x ↦ MvPolynomial.eval x f
  let ImM : Set (Fin m → (Fin n → R) → R) :=
    {ψ | ∀ i : Fin m, ψ i ∈ ev '' (M : Set (MvPolynomial (Fin n) R))}
  have hconst : ∀ t ≥ T₀, ∀ B : Set (Fin m → (Fin n → R) → R),
      degreeTruncDensityAt M m {f : Fin m → M | (fun i x ↦ MvPolynomial.eval x (f i).1) ∈ B} t =
        (Nat.card ↥(B ∩ ImM) : ℝ) / (Nat.card ↥ImM : ℝ) := by
    intro t ht B
    let φ_t : (Fin m → degreeTrunc M t) →+ (Fin m → (Fin n → R) → R) :=
      { toFun := fun f i x ↦ MvPolynomial.eval x (f i).1
        map_zero' := by ext i x; simp
        map_add' := fun f g ↦ by ext i x; simp }
    have hrange_t : Set.range φ_t =
        {ψ | ∀ i : Fin m, ψ i ∈ ev '' (degreeTrunc M t : Set (MvPolynomial (Fin n) R))} := by
      ext ψ
      constructor
      · rintro ⟨f, rfl⟩ i; exact ⟨(f i).1, (f i).2, rfl⟩
      · intro hψ
        choose g hg_mem hg_ev using hψ
        refine ⟨fun i ↦ ⟨g i, hg_mem i⟩, ?_⟩; ext i x; exact congr_fun (hg_ev i) x
    have hT₀' : ev '' (degreeTrunc M t : Set (MvPolynomial (Fin n) R)) =
        ev '' (M : Set (MvPolynomial (Fin n) R)) := hT₀ t ht
    have hrange : Set.range φ_t = ImM := by rw [hrange_t]; dsimp only [ImM]; rw [hT₀']
    change (uniformCounting (Fin m → degreeTrunc M t)).real (φ_t ⁻¹' B) = _
    rw [uniformCounting_real_preimage_addMonoidHom φ_t B, hrange]
  refine ⟨T₀, fun t ht B ↦ ?_⟩
  have hev : degreeTruncDensityAt M m
      {f : Fin m → M | (fun i x ↦ MvPolynomial.eval x (f i).1) ∈ B} =ᶠ[Filter.atTop]
        fun _ ↦ (Nat.card ↥(B ∩ ImM) : ℝ) / (Nat.card ↥ImM : ℝ) :=
    Filter.eventually_atTop.mpr ⟨T₀, fun s hs ↦ hconst s hs B⟩
  have htend : HasTupleDensity M m
      {f : Fin m → M | (fun i x ↦ MvPolynomial.eval x (f i).1) ∈ B}
      ((Nat.card ↥(B ∩ ImM) : ℝ) / (Nat.card ↥ImM : ℝ)) :=
    tendsto_const_nhds.congr' hev.symm
  rw [hconst t ht B, htend.tupleDensity_eq]

/-- Over a finite commutative ring `R`, any subset of `Fin m → M` determined solely by the
induced polynomial functions on `Fin n → R` has asymptotic tuple density `tupleDensity`. -/
theorem hasTupleDensity_eval_mem {n : ℕ} {R : Type*} [CommRing R] [Finite R]
    (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ) (B : Set (Fin m → (Fin n → R) → R)) :
    HasTupleDensity M m {f : Fin m → M | (fun i x ↦ MvPolynomial.eval x (f i).1) ∈ B}
      (tupleDensity M m {f : Fin m → M | (fun i x ↦ MvPolynomial.eval x (f i).1) ∈ B}) := by
  obtain ⟨T₀, hT₀⟩ := eventually_degreeTruncDensityAt_eval_mem_eq M m
  have hev : degreeTruncDensityAt M m
      {f : Fin m → M | (fun i x ↦ MvPolynomial.eval x (f i).1) ∈ B} =ᶠ[Filter.atTop]
        fun _ ↦ tupleDensity M m {f : Fin m → M | (fun i x ↦ MvPolynomial.eval x (f i).1) ∈ B} :=
    Filter.eventually_atTop.mpr ⟨T₀, fun t ht ↦ hT₀ t ht B⟩
  exact tendsto_const_nhds.congr' hev.symm

/-- Over a finite commutative ring `R`, every evaluation-determined subset of `Fin m → M`
admits a convergent asymptotic tuple density. -/
theorem exists_hasTupleDensity_eval_mem {n : ℕ} {R : Type*} [CommRing R] [Finite R]
    (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ) (B : Set (Fin m → (Fin n → R) → R)) :
    ∃ d : ℝ, HasTupleDensity M m
      {f : Fin m → M | (fun i x ↦ MvPolynomial.eval x (f i).1) ∈ B} d :=
  ⟨_, hasTupleDensity_eval_mem M m B⟩

private lemma solutionLevelSet_eq_eval_mem {n : ℕ} {R : Type*} [CommSemiring R]
    (M : Submodule R (MvPolynomial (Fin n) R)) (m r : ℕ) :
    solutionLevelSet M m r =
      {f : Fin m → M | (fun i x ↦ MvPolynomial.eval x (f i).1) ∈
        ({ψ : Fin m → (Fin n → R) → R |
          Nat.card {p : Fin n → R | ∀ i : Fin m, ψ i p = 0} = r} :
            Set (Fin m → (Fin n → R) → R))} := rfl

/-- Over a finite commutative ring `R`, every solution-count level set `solutionLevelSet M m r`
has asymptotic tuple density equal to `tupleDensity M m (solutionLevelSet M m r)`. -/
theorem hasTupleDensity_solutionLevelSet {n : ℕ} {R : Type*} [CommRing R] [Finite R]
    (M : Submodule R (MvPolynomial (Fin n) R)) (m r : ℕ) :
    HasTupleDensity M m (solutionLevelSet M m r) (tupleDensity M m (solutionLevelSet M m r)) := by
  rw [solutionLevelSet_eq_eval_mem]; exact hasTupleDensity_eval_mem M m _

/-- Over a finite commutative ring `R`, every solution-count level set `solutionLevelSet M m r`
admits a convergent asymptotic tuple density. -/
theorem exists_hasTupleDensity_solutionLevelSet {n : ℕ} {R : Type*} [CommRing R] [Finite R]
    (M : Submodule R (MvPolynomial (Fin n) R)) (m r : ℕ) :
    ∃ d : ℝ, HasTupleDensity M m (solutionLevelSet M m r) d :=
  ⟨_, hasTupleDensity_solutionLevelSet M m r⟩

/-- Uniform cutoff stabilization of solution-count level-set densities: there exists `T₀ : ℕ`
such that for all `t ≥ T₀` and all `r : ℕ`, `degreeTruncDensityAt M m (solutionLevelSet M m r) t`
equals `tupleDensity M m (solutionLevelSet M m r)`. -/
theorem eventually_degreeTruncDensityAt_solutionLevelSet_eq_tupleDensity {n : ℕ} {R : Type*}
    [CommRing R] [Finite R] (M : Submodule R (MvPolynomial (Fin n) R)) (m : ℕ) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, ∀ r : ℕ,
      degreeTruncDensityAt M m (solutionLevelSet M m r) t =
        tupleDensity M m (solutionLevelSet M m r) := by
  obtain ⟨T₀, hT₀⟩ := eventually_degreeTruncDensityAt_eval_mem_eq M m
  refine ⟨T₀, fun t ht r ↦ ?_⟩
  rw [solutionLevelSet_eq_eval_mem]; exact hT₀ t ht _

end EvaluationStabilization

end MvPolynomialSystems

end Papers.arxiv_2409_06866
