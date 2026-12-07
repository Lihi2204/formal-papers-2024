

/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Johnson, Lampros Gavalakis, Ioannis
   Kontoyiannis, "Relative entropy bounds for sampling with and without replacement",
   arXiv:2404.06632v1, https://arxiv.org/abs/2404.06632v1, DOI: https://doi.org/10.1017/jpr.2025.27.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06632.TupleStam
public import TauCeti.Probability.Exchangeability.Basic

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.ProductKernel
import TauCeti.Probability.Exchangeability.SamplingWithoutReplacement

/-!
# Finite de Finetti Theorems via Relative Entropy Sampling Bounds

Finite de Finetti mixture representations, relative-entropy and total-variation approximation
bounds, monotonicity in the marginal length, and sharpness witnesses from Section 1.3 of Oliver
Johnson, Lampros Gavalakis, and Ioannis Kontoyiannis, *Relative entropy bounds for sampling with
and without replacement* (arXiv:2404.06632v1), polymorphic over any finite alphabet `α`.

All declarations reside in `namespace Papers.arxiv_2404_06632`.

## Main declarations

* `empiricalCountLaw`, `empiricalTypeLaw`, `iidMixtureMeasure`: empirical count and empirical type
  laws, the `k`-fold i.i.d. mixture `M_{k,μ}`, its integral p.m.f. formula, and the bridge
  `iidMixtureMeasure_empiricalTypeLaw` to `sampleWithReplacement`.
* `sampleWithoutReplacement_real_singleton_eq_sum`, `prefixLaw_real_singleton_eq_sum`,
  `sampleWithReplacement_real_singleton_eq_sum`,
  `iidMixtureMeasure_empiricalTypeLaw_real_singleton_eq_sum`: exact multinomial/hypergeometric and
  multinomial/with-replacement representations of `P_k` and `M_{k,μ}`.
* `klDiv_sampleWithoutReplacement_sampleWithReplacement_le`,
  `toReal_klDiv_sampleWithoutReplacement_sampleWithReplacement_le_sum`,
  `toReal_klDiv_sampleWithoutReplacement_sampleWithReplacement_le_sup'`,
  `klDiv_prefixLaw_iidMixture_le`, `klDiv_prefixLaw_iidMixture_ne_top`,
  `toReal_klDiv_prefixLaw_iidMixture_le_sum`, `toReal_klDiv_prefixLaw_iidMixture_le_sup'`:
  convexity comparison bounding `D(P_k ‖ M_{k,μ})` by the average and support-maximum of
  `D(n, k, ℓ)`.
* `toReal_klDiv_prefixLaw_iidMixture_le_stam`, `mul_toReal_klDiv_prefixLaw_iidMixture_le_stam`,
  `tvDist_prefixLaw_iidMixture_le_stam`,
  `abs_measureReal_sub_prefixLaw_iidMixture_le_stam_sharp`,
  `abs_measureReal_sub_prefixLaw_iidMixture_le_stam`: sharp finite de Finetti bounds in relative
  entropy and total variation.
* `map_castLE_iidMixtureMeasure`, `klDiv_prefixLaw_iidMixture_mono`,
  `toReal_klDiv_prefixLaw_iidMixture_mono`,
  `toReal_klDiv_prefixLaw_iidMixture_empiricalTypeLaw_mono`,
  `etvDist_prefixLaw_iidMixture_mono`, `tvDist_prefixLaw_iidMixture_mono`: monotonicity in `k` of
  `D(P_k ‖ M_{k,μ})` and total variation distance.
* `exists_exchangeableAt_klDiv_prefixLaw_iidMixture_eq_log_two`,
  `exists_exchangeableAt_klDiv_prefixLaw_iidMixture_lt_sum`: nontrivial equality and
  strict-inequality witnesses on `Fin 2`.

## Source correspondence

`main.tex` (Section 1.3):
* Equations (14)–(17): `empiricalCountLaw`, `empiricalTypeLaw`, `empiricalTypeLaw_real_singleton`,
  `empiricalTypeLaw_real_singleton_empiricalMeasureOfFintype`, `iidMixtureMeasure`,
  `iidMixtureMeasure_real_singleton`, `iidMixtureMeasure_empiricalTypeLaw`,
  `sampleWithoutReplacement_real_singleton_eq_sum`, `prefixLaw_real_singleton_eq_sum`,
  `sampleWithReplacement_real_singleton_eq_sum`,
  `iidMixtureMeasure_empiricalTypeLaw_real_singleton_eq_sum`.
* Proposition 1.3: `klDiv_sampleWithoutReplacement_sampleWithReplacement_le`,
  `toReal_klDiv_sampleWithoutReplacement_sampleWithReplacement_le_sum`,
  `toReal_klDiv_sampleWithoutReplacement_sampleWithReplacement_le_sup'`,
  `klDiv_prefixLaw_iidMixture_le`, `klDiv_prefixLaw_iidMixture_ne_top`,
  `toReal_klDiv_prefixLaw_iidMixture_le_sum`,
  `sum_empiricalCountLaw_mul_samplingRelEntropy_le_sup'`,
  `toReal_klDiv_prefixLaw_iidMixture_le_sup'`.
* Corollary 1.4 (Equation (18)) and Pinsker total-variation corollary:
  `toReal_klDiv_prefixLaw_iidMixture_le_stam`, `mul_toReal_klDiv_prefixLaw_iidMixture_le_stam`,
  `klDiv_prefixLaw_iidMixture_zero`, `klDiv_prefixLaw_iidMixture_one`,
  `tvDist_prefixLaw_iidMixture_le_stam`, `abs_measureReal_sub_prefixLaw_iidMixture_le_stam_sharp`,
  `abs_measureReal_sub_prefixLaw_iidMixture_le_stam`.
* Monotonicity in `k`: `map_castLE_iidMixtureMeasure`, `klDiv_prefixLaw_iidMixture_mono`,
  `klDiv_prefixLaw_iidMixture_le_add`, `toReal_klDiv_prefixLaw_iidMixture_mono`,
  `toReal_klDiv_prefixLaw_iidMixture_empiricalTypeLaw_mono`,
  `etvDist_prefixLaw_iidMixture_mono`, `tvDist_prefixLaw_iidMixture_mono`,
  `tvDist_prefixLaw_iidMixture_le_add`.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2404_06632

/-! ### 1. Empirical Laws and i.i.d. Mixtures -/

/-- The empirical category-count map `colorCount : (κ → α) → (α → ℕ)` is measurable whenever
singletons in `α` are measurable. -/
@[fun_prop]
theorem measurable_colorCount {κ α : Type*} [Fintype κ] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    Measurable (colorCount : (κ → α) → (α → ℕ)) := by
  classical
  refine Measurable.of_eval fun a ↦ ?_
  have h : (fun x : κ → α ↦ colorCount x a) =
      fun x ↦ ∑ j : κ, Set.indicator ({a} : Set α) (fun _ ↦ (1 : ℕ)) (x j) := by
    ext x
    rw [colorCount_def, Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hxa : x j = a <;> simp [hxa]
  rw [h]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_const.indicator (measurableSet_singleton a)).comp (measurable_pi_apply j)

section EmpiricalLaws

variable {α : Type*} [MeasurableSpace α]

/-- Law of the empirical category-count vector `colorCount` induced by a tuple measure `ρ`. -/
def empiricalCountLaw {n : ℕ} (ρ : Measure (Fin n → α)) : Measure (α → ℕ) :=
  ρ.map colorCount

/-- Definitional unfolding of `empiricalCountLaw`. -/
theorem empiricalCountLaw_def {n : ℕ} (ρ : Measure (Fin n → α)) :
    empiricalCountLaw ρ = ρ.map colorCount := (rfl)

/-- The empirical count law of a finite tuple measure is finite. -/
instance isFiniteMeasure_empiricalCountLaw {n : ℕ} (ρ : Measure (Fin n → α))
    [IsFiniteMeasure ρ] : IsFiniteMeasure (empiricalCountLaw ρ) := by
  rw [empiricalCountLaw_def]; infer_instance

/-- The empirical count law of a probability measure is a probability measure. -/
instance isProbabilityMeasure_empiricalCountLaw {n : ℕ} (ρ : Measure (Fin n → α))
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (empiricalCountLaw ρ) := by
  rw [empiricalCountLaw_def]; infer_instance

@[simp, grind =]
theorem empiricalCountLaw_zero (n : ℕ) :
    empiricalCountLaw (0 : Measure (Fin n → α)) = 0 := by
  rw [empiricalCountLaw_def, Measure.map_zero]

@[simp, grind =]
theorem empiricalCountLaw_dirac [MeasurableSingletonClass α] {n : ℕ} (x : Fin n → α) :
    empiricalCountLaw (Measure.dirac x) = Measure.dirac (colorCount x) := by
  rw [empiricalCountLaw_def, Measure.map_dirac' measurable_colorCount]

@[simp, grind =]
theorem empiricalCountLaw_univ [MeasurableSingletonClass α] {n : ℕ} (ρ : Measure (Fin n → α)) :
    empiricalCountLaw ρ Set.univ = ρ Set.univ := by
  rw [empiricalCountLaw_def, Measure.map_apply measurable_colorCount MeasurableSet.univ,
    Set.preimage_univ]

/-- Evaluation of `empiricalCountLaw ρ` on a measurable set `s`. -/
theorem empiricalCountLaw_apply [MeasurableSingletonClass α] {n : ℕ} (ρ : Measure (Fin n → α))
    {s : Set (α → ℕ)} (hs : MeasurableSet s) :
    empiricalCountLaw ρ s = ρ (colorCount ⁻¹' s) := by
  rw [empiricalCountLaw_def, Measure.map_apply measurable_colorCount hs]

/-- Singleton mass of `empiricalCountLaw ρ` on a finite alphabet. -/
theorem empiricalCountLaw_real_singleton [Finite α] [MeasurableSingletonClass α] {n : ℕ}
    (ρ : Measure (Fin n → α)) (ℓ : α → ℕ) :
    (empiricalCountLaw ρ).real {ℓ} = ρ.real {x : Fin n → α | colorCount x = ℓ} := by
  rw [measureReal_def, empiricalCountLaw_apply ρ (measurableSet_singleton ℓ), measureReal_def]
  rfl

/-- Finite-sum formula for the singleton mass `(empiricalCountLaw ρ).real {ℓ}`. -/
theorem empiricalCountLaw_real_singleton_eq_sum [Fintype α] [MeasurableSingletonClass α] {n : ℕ}
    (ρ : Measure (Fin n → α)) [IsFiniteMeasure ρ] (ℓ : α → ℕ) :
    (empiricalCountLaw ρ).real {ℓ} =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → α ↦ colorCount x = ℓ), ρ.real {x} := by
  rw [empiricalCountLaw_real_singleton, measureReal_def,
    show {x : Fin n → α | colorCount x = ℓ} =
      ↑(Finset.univ.filter fun x : Fin n → α ↦ colorCount x = ℓ) by ext x; simp,
    ← sum_measure_singleton, ENNReal.toReal_sum fun x _ ↦ measure_ne_top ρ {x}]
  rfl

/-- The singleton masses of `empiricalCountLaw ρ` over `Finset.piAntidiag Finset.univ n` sum to
`ρ.real Set.univ`. -/
theorem sum_empiricalCountLaw_real_singleton [Fintype α] [DecidableEq α]
    [MeasurableSingletonClass α] {n : ℕ} (ρ : Measure (Fin n → α)) [IsFiniteMeasure ρ] :
    ∑ ℓ ∈ Finset.piAntidiag Finset.univ n, (empiricalCountLaw ρ).real {ℓ} = ρ.real Set.univ := by
  simp_rw [empiricalCountLaw_real_singleton_eq_sum]
  rw [Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n → α)))
    (g := colorCount) (t := Finset.piAntidiag Finset.univ n) fun x _ ↦
      Finset.mem_piAntidiag.mpr ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩]
  simp_rw [measureReal_def]
  rw [← ENNReal.toReal_sum fun x _ ↦ measure_ne_top ρ {x}, sum_measure_singleton,
    Finset.coe_univ]

/-- The empirical count support of a probability measure on `Fin n → α` is nonempty. -/
theorem empiricalCountLaw_support_nonempty [Fintype α] [DecidableEq α]
    [MeasurableSingletonClass α] {n : ℕ} (ρ : Measure (Fin n → α)) [IsProbabilityMeasure ρ] :
    ((Finset.piAntidiag Finset.univ n).filter
      fun ℓ ↦ (empiricalCountLaw ρ).real {ℓ} ≠ 0).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
  have hsum := sum_empiricalCountLaw_real_singleton ρ
  rw [probReal_univ, Finset.sum_eq_zero fun ℓ hℓ ↦ not_not.mp (hemp hℓ)] at hsum
  exact zero_ne_one hsum

/-- The empirical count support of `prefixLaw P X n` is nonempty whenever `P` is a probability
measure. -/
theorem empiricalCountLaw_prefixLaw_support_nonempty [Fintype α] [DecidableEq α]
    [MeasurableSingletonClass α] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → α) (n : ℕ) :
    ((Finset.piAntidiag Finset.univ n).filter
      fun ℓ ↦ (empiricalCountLaw (prefixLaw P X n)).real {ℓ} ≠ 0).Nonempty := by
  let _ : IsProbabilityMeasure (prefixLaw P X n) := by
    rw [prefixLaw_def, blockLaw_def]; infer_instance
  exact empiricalCountLaw_support_nonempty (prefixLaw P X n)

/-- Law of the empirical probability measure `empiricalMeasureOfFintype` induced by a tuple law
`ρ : Measure (Fin n → α)` (`n ≠ 0`). -/
def empiricalTypeLaw {n : ℕ} [NeZero n] (ρ : Measure (Fin n → α)) :
    Measure (ProbabilityMeasure α) :=
  ρ.map empiricalMeasureOfFintype

/-- Definitional unfolding of `empiricalTypeLaw`. -/
theorem empiricalTypeLaw_def {n : ℕ} [NeZero n] (ρ : Measure (Fin n → α)) :
    empiricalTypeLaw ρ = ρ.map empiricalMeasureOfFintype := (rfl)

/-- The empirical type law of a finite tuple measure is finite. -/
instance isFiniteMeasure_empiricalTypeLaw {n : ℕ} [NeZero n] (ρ : Measure (Fin n → α))
    [IsFiniteMeasure ρ] : IsFiniteMeasure (empiricalTypeLaw ρ) := by
  rw [empiricalTypeLaw_def]; infer_instance

/-- The empirical type law of a probability measure is a probability measure. -/
instance isProbabilityMeasure_empiricalTypeLaw {n : ℕ} [NeZero n] (ρ : Measure (Fin n → α))
    [IsProbabilityMeasure ρ] : IsProbabilityMeasure (empiricalTypeLaw ρ) := by
  rw [empiricalTypeLaw_def]; infer_instance

@[simp, grind =]
theorem empiricalTypeLaw_zero (n : ℕ) [NeZero n] :
    empiricalTypeLaw (0 : Measure (Fin n → α)) = 0 := by
  rw [empiricalTypeLaw_def, Measure.map_zero]

@[simp, grind =]
theorem empiricalTypeLaw_dirac {n : ℕ} [NeZero n] (x : Fin n → α) :
    empiricalTypeLaw (Measure.dirac x) = Measure.dirac (empiricalMeasureOfFintype x) := by
  rw [empiricalTypeLaw_def, Measure.map_dirac' measurable_empiricalMeasureOfFintype]

@[simp, grind =]
theorem empiricalTypeLaw_univ {n : ℕ} [NeZero n] (ρ : Measure (Fin n → α)) :
    empiricalTypeLaw ρ Set.univ = ρ Set.univ := by
  rw [empiricalTypeLaw_def,
    Measure.map_apply measurable_empiricalMeasureOfFintype MeasurableSet.univ, Set.preimage_univ]

/-- Evaluation of `empiricalTypeLaw ρ` on a measurable set `s`. -/
theorem empiricalTypeLaw_apply {n : ℕ} [NeZero n] (ρ : Measure (Fin n → α))
    {s : Set (ProbabilityMeasure α)} (hs : MeasurableSet s) :
    empiricalTypeLaw ρ s = ρ (empiricalMeasureOfFintype ⁻¹' s) := by
  rw [empiricalTypeLaw_def, Measure.map_apply measurable_empiricalMeasureOfFintype hs]

/-- Real singleton frequency of `empiricalMeasureOfFintype x` in terms of `colorCount x`. -/
theorem empiricalMeasureOfFintype_real_singleton [MeasurableSingletonClass α] {n : ℕ} [NeZero n]
    (x : Fin n → α) (a : α) :
    ((empiricalMeasureOfFintype x : Measure α).real {a}) = (colorCount x a : ℝ) / (n : ℝ) := by
  classical
  rw [measureReal_def, empiricalMeasureOfFintype_apply (measurableSet_singleton a),
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ ↦ by by_cases h : x i = a <;> simp [h]]
  have hsum : ∑ i : Fin n, (({a} : Set α).indicator (1 : α → ℝ≥0∞) (x i)).toReal =
      (colorCount x a : ℝ) := by
    rw [colorCount_def, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x i = a <;> simp [h]
  rw [hsum, inv_mul_eq_div]

/-- Two `n`-tuples on a countable alphabet have the same empirical probability measure if and only
if they have the same empirical category-count vector. -/
theorem empiricalMeasureOfFintype_eq_iff_colorCount_eq [Countable α] [MeasurableSingletonClass α]
    {n : ℕ} [NeZero n] {x y : Fin n → α} :
    empiricalMeasureOfFintype x = empiricalMeasureOfFintype y ↔ colorCount x = colorCount y := by
  constructor
  · intro hxy; funext a
    have hreal : ((empiricalMeasureOfFintype x : Measure α).real {a}) =
        ((empiricalMeasureOfFintype y : Measure α).real {a}) := by rw [hxy]
    rw [empiricalMeasureOfFintype_real_singleton, empiricalMeasureOfFintype_real_singleton] at hreal
    exact_mod_cast (div_left_inj₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))).mp hreal
  · intro hcc
    refine ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton fun a ↦ ?_)
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    change ((empiricalMeasureOfFintype x : Measure α).real {a}) =
      ((empiricalMeasureOfFintype y : Measure α).real {a})
    rw [empiricalMeasureOfFintype_real_singleton, empiricalMeasureOfFintype_real_singleton, hcc]

private lemma measurableSet_singleton_probabilityMeasure [Countable α] [MeasurableSingletonClass α]
    (p : ProbabilityMeasure α) : MeasurableSet ({p} : Set (ProbabilityMeasure α)) := by
  have h : ({p} : Set (ProbabilityMeasure α)) =
      ⋂ a : α, (fun q : ProbabilityMeasure α ↦ (q : Measure α) {a}) ⁻¹' {(p : Measure α) {a}} := by
    ext q
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun hq _ ↦ by rw [hq], fun hq ↦
      ProbabilityMeasure.toMeasure_injective (Measure.ext_of_singleton hq)⟩
  rw [h]
  exact MeasurableSet.iInter fun a ↦
    ((Measure.measurable_coe (measurableSet_singleton a)).comp measurable_subtype_coe)
      (measurableSet_singleton _)

/-- Singleton probability of `empiricalTypeLaw ρ`: `μ({p}) = ρ({x | empiricalMeasure x = p})`. -/
theorem empiricalTypeLaw_real_singleton [Countable α] [MeasurableSingletonClass α] {n : ℕ}
    [NeZero n] (ρ : Measure (Fin n → α)) (p : ProbabilityMeasure α) :
    (empiricalTypeLaw ρ).real {p} =
      ρ.real {x : Fin n → α | empiricalMeasureOfFintype x = p} := by
  rw [measureReal_def, empiricalTypeLaw_apply ρ (measurableSet_singleton_probabilityMeasure p),
    measureReal_def]
  rfl

/-- The empirical type law assigns each empirical measure `empiricalMeasureOfFintype x` the exact
same probability mass as `empiricalCountLaw ρ` assigns `colorCount x`. -/
theorem empiricalTypeLaw_real_singleton_empiricalMeasureOfFintype [Finite α]
    [MeasurableSingletonClass α] {n : ℕ} [NeZero n] (ρ : Measure (Fin n → α)) (x : Fin n → α) :
    (empiricalTypeLaw ρ).real {empiricalMeasureOfFintype x} =
      (empiricalCountLaw ρ).real {colorCount x} := by
  rw [empiricalTypeLaw_real_singleton, empiricalCountLaw_real_singleton]
  congr 1; ext y
  exact empiricalMeasureOfFintype_eq_iff_colorCount_eq

/-- Mixture of `k`-fold i.i.d. product distributions with respect to a mixing measure
`μ : Measure (ProbabilityMeasure α)`. -/
def iidMixtureMeasure (k : ℕ) (μ : Measure (ProbabilityMeasure α)) : Measure (Fin k → α) :=
  μ.bind fun p ↦ (ProbabilityMeasure.pi fun _ : Fin k ↦ p).toMeasure

/-- Definitional unfolding of `iidMixtureMeasure`. -/
theorem iidMixtureMeasure_def (k : ℕ) (μ : Measure (ProbabilityMeasure α)) :
    iidMixtureMeasure k μ = μ.bind fun p ↦ (ProbabilityMeasure.pi fun _ : Fin k ↦ p).toMeasure :=
  (rfl)

/-- Evaluation of `iidMixtureMeasure k μ` on a measurable set `s`. -/
theorem iidMixtureMeasure_apply (k : ℕ) (μ : Measure (ProbabilityMeasure α))
    {s : Set (Fin k → α)} (hs : MeasurableSet s) :
    iidMixtureMeasure k μ s =
      ∫⁻ p, (ProbabilityMeasure.pi fun _ : Fin k ↦ p).toMeasure s ∂μ := by
  rw [iidMixtureMeasure_def]
  exact TauCeti.MeasureTheory.bind_probabilityMeasure_pi_const_apply
    (fun p : ProbabilityMeasure α ↦ p) measurable_id.aemeasurable hs

@[simp, grind =]
theorem iidMixtureMeasure_univ (k : ℕ) (μ : Measure (ProbabilityMeasure α)) :
    iidMixtureMeasure k μ Set.univ = μ Set.univ := by
  rw [iidMixtureMeasure_apply k μ MeasurableSet.univ]; simp

@[simp, grind =]
theorem iidMixtureMeasure_zero_measure (k : ℕ) :
    iidMixtureMeasure k (0 : Measure (ProbabilityMeasure α)) = 0 := by
  rw [iidMixtureMeasure_def, Measure.bind_zero_left]

@[simp, grind =]
theorem iidMixtureMeasure_dirac (k : ℕ) (p : ProbabilityMeasure α) :
    iidMixtureMeasure k (Measure.dirac p) =
      (ProbabilityMeasure.pi fun _ : Fin k ↦ p).toMeasure := by
  rw [iidMixtureMeasure_def, Measure.dirac_bind
    (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure
      (fun q : ProbabilityMeasure α ↦ q) measurable_id)]

/-- The i.i.d. mixture over a finite mixing measure is finite. -/
instance isFiniteMeasure_iidMixtureMeasure (k : ℕ) (μ : Measure (ProbabilityMeasure α))
    [IsFiniteMeasure μ] : IsFiniteMeasure (iidMixtureMeasure k μ) :=
  ⟨by rw [iidMixtureMeasure_univ]; exact measure_lt_top μ Set.univ⟩

/-- The i.i.d. mixture over a probability mixing measure is a probability measure. -/
instance isProbabilityMeasure_iidMixtureMeasure (k : ℕ) (μ : Measure (ProbabilityMeasure α))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (iidMixtureMeasure k μ) :=
  ⟨by rw [iidMixtureMeasure_univ, measure_univ]⟩

/-- Exact singleton p.m.f. integral formula for `iidMixtureMeasure k μ`:
`M_{k,μ}({z}) = ∫ p, (∏ i, p({z i})) ∂μ`. -/
theorem iidMixtureMeasure_real_singleton [MeasurableSingletonClass α] (k : ℕ)
    (μ : Measure (ProbabilityMeasure α)) (z : Fin k → α) :
    (iidMixtureMeasure k μ).real {z} = ∫ p, (∏ i : Fin k, (p : Measure α).real {z i}) ∂μ := by
  have hrect : ({z} : Set (Fin k → α)) = Set.univ.pi (fun i : Fin k ↦ ({z i} : Set α)) := by
    ext w; simp [funext_iff]
  have hmeas_g : Measurable (fun p : ProbabilityMeasure α ↦
      ∏ i : Fin k, (p : Measure α).real {z i}) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      ENNReal.measurable_toReal.comp
        ((Measure.measurable_coe (measurableSet_singleton (z i))).comp measurable_subtype_coe)
  have hofReal (p : ProbabilityMeasure α) :
      ENNReal.ofReal (∏ i : Fin k, (p : Measure α).real {z i}) =
        ∏ i : Fin k, (p : Measure α) {z i} := by
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ measureReal_nonneg]
    exact Finset.prod_congr rfl fun i _ ↦ ofReal_measureReal (measure_ne_top _ _)
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun p ↦ Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg)
    hmeas_g.aestronglyMeasurable, measureReal_def, hrect, iidMixtureMeasure_def,
    TauCeti.MeasureTheory.bind_probabilityMeasure_pi_const_pi
      (fun p : ProbabilityMeasure α ↦ p) measurable_id.aemeasurable
      (fun i : Fin k ↦ ({z i} : Set α)) (fun i ↦ measurableSet_singleton (z i))]
  simp_rw [hofReal]

/-- Mixing `k`-fold i.i.d. product distributions with respect to `empiricalTypeLaw ρ` equals
`sampleWithReplacement (ι := Fin k) ρ`. -/
theorem iidMixtureMeasure_empiricalTypeLaw {n : ℕ} [NeZero n] (k : ℕ)
    (ρ : Measure (Fin n → α)) [SFinite ρ] :
    iidMixtureMeasure k (empiricalTypeLaw ρ) = sampleWithReplacement (ι := Fin k) ρ := by
  rw [iidMixtureMeasure_def, empiricalTypeLaw_def,
    Measure.bind_map measurable_empiricalMeasureOfFintype.aemeasurable
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure
        (fun p : ProbabilityMeasure α ↦ p) measurable_id).aemeasurable,
    sampleWithReplacement_eq_bind_pi_empiricalMeasureOfFintype]

/-- Projecting `iidMixtureMeasure k μ` onto its first `r ≤ k` coordinates yields
`iidMixtureMeasure r μ`. -/
theorem map_castLE_iidMixtureMeasure {r k : ℕ} (hrk : r ≤ k)
    (μ : Measure (ProbabilityMeasure α)) :
    (iidMixtureMeasure k μ).map (fun z : Fin k → α ↦ fun i : Fin r ↦ z (Fin.castLE hrk i)) =
      iidMixtureMeasure r μ := by
  have hproj : Measurable (fun z : Fin k → α ↦ fun i : Fin r ↦ z (Fin.castLE hrk i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hrk i)
  have hstep (p : ProbabilityMeasure α) :
      ((ProbabilityMeasure.pi fun _ : Fin k ↦ p).toMeasure).map
        (fun z : Fin k → α ↦ fun i : Fin r ↦ z (Fin.castLE hrk i)) =
        (ProbabilityMeasure.pi fun _ : Fin r ↦ p).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_pi, ProbabilityMeasure.toMeasure_pi,
      ← TauCeti.MeasureTheory.map_prefixProj_infinitePi_const p k,
      ← TauCeti.MeasureTheory.map_prefixProj_infinitePi_const p r,
      Measure.map_map hproj (Measurable.of_eval fun i : Fin k ↦ measurable_pi_apply i.val)]
    rfl
  rw [iidMixtureMeasure_def, iidMixtureMeasure_def,
    Measure.map_bind
      (TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure
        (fun p : ProbabilityMeasure α ↦ p) measurable_id).aemeasurable hproj.aemeasurable]
  simp_rw [hstep]

end EmpiricalLaws

/-! ### 2. Exact Multinomial Representations of `P_k` and `M_{k,μ}` -/

section MultinomialRepresentations

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

private lemma isFiniteMeasure_uniformOn_of_finite {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] [Finite β] (s : Set β) :
    IsFiniteMeasure (uniformOn s) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [uniformOn_empty_meas]; infer_instance
  · have := isProbabilityMeasure_uniformOn (Set.toFinite s) hne; infer_instance

private lemma samplePopulation_eq_sum_colorCount [Fintype α] [DecidableEq α] {n k : ℕ}
    (σ : Measure (Fin k → Fin n)) (ρ : Measure (Fin n → α)) [IsFiniteMeasure ρ]
    (hinv : ∀ {x y : Fin n → α}, colorCount x = colorCount y →
      samplePopulation σ (Measure.dirac x) = samplePopulation σ (Measure.dirac y)) :
    samplePopulation σ ρ =
      ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
        (empiricalCountLaw ρ {ℓ}).toNNReal •
          if hℓ : ∑ a, ℓ a = n then
            samplePopulation σ (Measure.dirac (Classical.choose (exists_tuple_colorCount_eq hℓ)))
          else 0 := by
  have hsum_x : samplePopulation σ ρ =
      ∑ x : Fin n → α, (ρ {x}).toNNReal • samplePopulation σ (Measure.dirac x) := by
    apply Measure.ext_of_singleton; intro z
    rw [samplePopulation_apply_population (measurableSet_singleton z), lintegral_fintype,
      _root_.sum_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [_root_.smul_apply, ENNReal.smul_def, smul_eq_mul,
      ENNReal.coe_toNNReal (measure_ne_top ρ {x}), samplePopulation_dirac,
      Measure.map_apply (measurable_readPopulation x) (measurableSet_singleton z), mul_comm]
  rw [hsum_x, ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n → α)))
    (g := colorCount) (t := Finset.piAntidiag Finset.univ n) fun x _ ↦
      Finset.mem_piAntidiag.mpr ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hsum : ∑ a, ℓ a = n := (Finset.mem_piAntidiag.mp hℓ).1
  rw [dite_eq_left hsum]
  have hspec : colorCount (Classical.choose (exists_tuple_colorCount_eq hsum)) = ℓ :=
    Classical.choose_spec (exists_tuple_colorCount_eq hsum)
  have hfiber : ∑ x ∈ Finset.univ.filter (fun x : Fin n → α ↦ colorCount x = ℓ),
      (ρ {x}).toNNReal = (empiricalCountLaw ρ {ℓ}).toNNReal := by
    rw [← ENNReal.coe_inj, ENNReal.coe_toNNReal (measure_ne_top _ _),
      empiricalCountLaw_apply ρ (measurableSet_singleton ℓ)]
    push_cast
    simp_rw [ENNReal.coe_toNNReal (measure_ne_top ρ _)]
    rw [sum_measure_singleton]; congr 1; ext x; simp
  rw [Finset.sum_congr rfl fun x hx ↦ by
    rw [hinv ((Finset.mem_filter.mp hx).2.trans hspec.symm)], ← Finset.sum_smul, hfiber]

private lemma sampleWithoutReplacement_dirac_eq_of_colorCount_eq [Finite α] {n k : ℕ} (hk : k ≤ n)
    {x y : Fin n → α} (hxy : colorCount x = colorCount y) :
    sampleWithoutReplacement (ι := Fin k) (Measure.dirac x) =
      sampleWithoutReplacement (ι := Fin k) (Measure.dirac y) := by
  let _ := Fintype.ofFinite α
  let _ := isProbabilityMeasure_sampleWithoutReplacement (Measure.dirac x) (Fin.castLEEmb hk)
  let _ := isProbabilityMeasure_sampleWithoutReplacement (Measure.dirac y) (Fin.castLEEmb hk)
  apply Measure.ext_of_singleton; intro z
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  change (sampleWithoutReplacement (ι := Fin k) (Measure.dirac x)).real {z} =
    (sampleWithoutReplacement (ι := Fin k) (Measure.dirac y)).real {z}
  rw [sampleWithoutReplacement_dirac_real_singleton x z,
    sampleWithoutReplacement_dirac_real_singleton y z, hxy]

private lemma sampleWithReplacement_dirac_eq_of_colorCount_eq [Finite α] {n k : ℕ}
    {x y : Fin n → α} (hxy : colorCount x = colorCount y) :
    sampleWithReplacement (ι := Fin k) (Measure.dirac x) =
      sampleWithReplacement (ι := Fin k) (Measure.dirac y) := by
  let _ := Fintype.ofFinite α
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Subsingleton.elim x y]
  · apply Measure.ext_of_singleton; intro z
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
    change (sampleWithReplacement (ι := Fin k) (Measure.dirac x)).real {z} =
      (sampleWithReplacement (ι := Fin k) (Measure.dirac y)).real {z}
    rw [sampleWithReplacement_dirac_real_singleton (Nat.one_le_iff_ne_zero.mpr hn0) x z,
      sampleWithReplacement_dirac_real_singleton (Nat.one_le_iff_ne_zero.mpr hn0) y z, hxy]

private lemma sampleWithoutReplacement_eq_sum_colorCount [Fintype α] [DecidableEq α] {n k : ℕ}
    (hk : k ≤ n) (ρ : Measure (Fin n → α)) [IsFiniteMeasure ρ] :
    sampleWithoutReplacement (ι := Fin k) ρ =
      ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
        (empiricalCountLaw ρ {ℓ}).toNNReal •
          if hℓ : ∑ a, ℓ a = n then
            sampleWithoutReplacement (ι := Fin k)
              (Measure.dirac (Classical.choose (exists_tuple_colorCount_eq hℓ)))
          else 0 := by
  let _ := isFiniteMeasure_uniformOn_of_finite {f : Fin k → Fin n | Function.Injective f}
  simpa only [← sampleWithoutReplacement_def] using
    samplePopulation_eq_sum_colorCount (uniformOn {f : Fin k → Fin n | Function.Injective f}) ρ
      (fun hxy ↦ by
        simpa only [← sampleWithoutReplacement_def] using
          sampleWithoutReplacement_dirac_eq_of_colorCount_eq hk hxy)

private lemma sampleWithReplacement_eq_sum_colorCount [Fintype α] [DecidableEq α] {n k : ℕ}
    (ρ : Measure (Fin n → α)) [IsFiniteMeasure ρ] :
    sampleWithReplacement (ι := Fin k) ρ =
      ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
        (empiricalCountLaw ρ {ℓ}).toNNReal •
          if hℓ : ∑ a, ℓ a = n then
            sampleWithReplacement (ι := Fin k)
              (Measure.dirac (Classical.choose (exists_tuple_colorCount_eq hℓ)))
          else 0 := by
  let _ := isFiniteMeasure_uniformOn_of_finite (Set.univ : Set (Fin k → Fin n))
  simpa only [← sampleWithReplacement_eq_samplePopulation_uniformOn] using
    samplePopulation_eq_sum_colorCount (uniformOn (Set.univ : Set (Fin k → Fin n))) ρ
      (fun hxy ↦ by
        simpa only [← sampleWithReplacement_eq_samplePopulation_uniformOn] using
          sampleWithReplacement_dirac_eq_of_colorCount_eq hxy)

/-- Exact hypergeometric-mixture representation of `sampleWithoutReplacement (ι := Fin k) ρ` on
singletons (`k ≤ n`). -/
theorem sampleWithoutReplacement_real_singleton_eq_sum [Fintype α] [DecidableEq α] {n k : ℕ}
    (hk : k ≤ n) (ρ : Measure (Fin n → α)) [IsFiniteMeasure ρ] (z : Fin k → α) :
    (sampleWithoutReplacement (ι := Fin k) ρ).real {z} =
      (Nat.multinomial Finset.univ (colorCount z) : ℝ)⁻¹ *
        ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
          (multivariateHypergeometricMeasure ℓ k).real {colorCount z} *
            (empiricalCountLaw ρ).real {ℓ} := by
  rw [sampleWithoutReplacement_eq_sum_colorCount hk ρ, measureReal_def, _root_.sum_apply,
    ENNReal.toReal_sum fun ℓ _ ↦ by
      rw [_root_.smul_apply, ENNReal.smul_def, smul_eq_mul]
      refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
      split_ifs with hℓ
      · let _ := isProbabilityMeasure_sampleWithoutReplacement
          (Measure.dirac (Classical.choose (exists_tuple_colorCount_eq hℓ))) (Fin.castLEEmb hk)
        exact measure_ne_top _ _
      · simp,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hsum : ∑ a, ℓ a = n := (Finset.mem_piAntidiag.mp hℓ).1
  rw [dite_eq_left hsum, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal]
  change (empiricalCountLaw ρ).real {ℓ} *
      (sampleWithoutReplacement (ι := Fin k)
        (Measure.dirac (Classical.choose (exists_tuple_colorCount_eq hsum)))).real {z} = _
  rw [sampleWithoutReplacement_dirac_real_singleton,
    Classical.choose_spec (exists_tuple_colorCount_eq hsum)]
  ring

/-- Exact hypergeometric-mixture representation of the `k`-prefix law of a finite exchangeable
sequence (`k ≤ n`). -/
theorem prefixLaw_real_singleton_eq_sum [Fintype α] [DecidableEq α] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → α} {n k : ℕ} (hk : k ≤ n)
    (h : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) (z : Fin k → α) :
    (prefixLaw P X k).real {z} =
      (Nat.multinomial Finset.univ (colorCount z) : ℝ)⁻¹ *
        ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
          (multivariateHypergeometricMeasure ℓ k).real {colorCount z} *
            (empiricalCountLaw (prefixLaw P X n)).real {ℓ} := by
  rw [← h.sampleWithoutReplacement_eq_prefixLaw hk hX]
  exact sampleWithoutReplacement_real_singleton_eq_sum hk (prefixLaw P X n) z

/-- Exact multinomial-mixture representation of `sampleWithReplacement (ι := Fin k) ρ` on
singletons (`1 ≤ n`). -/
theorem sampleWithReplacement_real_singleton_eq_sum [Fintype α] [DecidableEq α] {n k : ℕ}
    (hn : 1 ≤ n) (ρ : Measure (Fin n → α)) [IsFiniteMeasure ρ] (z : Fin k → α) :
    (sampleWithReplacement (ι := Fin k) ρ).real {z} =
      (Nat.multinomial Finset.univ (colorCount z) : ℝ)⁻¹ *
        ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
          (urnWithReplacementMeasure ℓ k).real {colorCount z} *
            (empiricalCountLaw ρ).real {ℓ} := by
  rw [sampleWithReplacement_eq_sum_colorCount ρ, measureReal_def, _root_.sum_apply,
    ENNReal.toReal_sum fun ℓ _ ↦ by
      rw [_root_.smul_apply, ENNReal.smul_def, smul_eq_mul]
      refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
      split_ifs with hℓ
      · exact measure_ne_top _ _
      · simp,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hsum : ∑ a, ℓ a = n := (Finset.mem_piAntidiag.mp hℓ).1
  rw [dite_eq_left hsum, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal]
  change (empiricalCountLaw ρ).real {ℓ} *
      (sampleWithReplacement (ι := Fin k)
        (Measure.dirac (Classical.choose (exists_tuple_colorCount_eq hsum)))).real {z} = _
  rw [sampleWithReplacement_dirac_real_singleton hn,
    Classical.choose_spec (exists_tuple_colorCount_eq hsum)]
  ring

/-- Exact multinomial-mixture representation of the empirical i.i.d. mixture `M_{k,μ}` on
singletons (`n ≠ 0`). -/
theorem iidMixtureMeasure_empiricalTypeLaw_real_singleton_eq_sum [Fintype α] [DecidableEq α]
    {n : ℕ} [NeZero n] (k : ℕ) (ρ : Measure (Fin n → α)) [IsFiniteMeasure ρ] (z : Fin k → α) :
    (iidMixtureMeasure k (empiricalTypeLaw ρ)).real {z} =
      (Nat.multinomial Finset.univ (colorCount z) : ℝ)⁻¹ *
        ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
          (urnWithReplacementMeasure ℓ k).real {colorCount z} *
            (empiricalCountLaw ρ).real {ℓ} := by
  rw [iidMixtureMeasure_empiricalTypeLaw]
  exact sampleWithReplacement_real_singleton_eq_sum NeZero.one_le ρ z

end MultinomialRepresentations

/-! ### 3. Proposition 1.3: Mixing Convexity Bound -/

section MixingBounds

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]

private lemma sum_toNNReal_empiricalCountLaw [Fintype α] [DecidableEq α] {n : ℕ}
    (ρ : Measure (Fin n → α)) [IsProbabilityMeasure ρ] :
    ∑ ℓ ∈ Finset.piAntidiag Finset.univ n, (empiricalCountLaw ρ {ℓ}).toNNReal = 1 := by
  rw [← NNReal.coe_inj, NNReal.coe_sum, NNReal.coe_one]
  exact (sum_empiricalCountLaw_real_singleton ρ).trans probReal_univ

/-- Extended-valued mixing convexity bound comparing sampling without vs. with replacement from a
random finite population (`k ≤ n`). -/
theorem klDiv_sampleWithoutReplacement_sampleWithReplacement_le [Fintype α] [DecidableEq α]
    {n k : ℕ} (hk : k ≤ n) (ρ : Measure (Fin n → α)) [IsProbabilityMeasure ρ] :
    klDiv (sampleWithoutReplacement (ι := Fin k) ρ) (sampleWithReplacement (ι := Fin k) ρ) ≤
      ∑ ℓ ∈ Finset.piAntidiag Finset.univ n, empiricalCountLaw ρ {ℓ} * samplingKLDiv ℓ k := by
  let P_ : (α → ℕ) → Measure (Fin k → α) := fun ℓ ↦
    if hℓ : ∑ a, ℓ a = n then
      sampleWithoutReplacement (ι := Fin k)
        (Measure.dirac (Classical.choose (exists_tuple_colorCount_eq hℓ)))
    else 0
  let Q_ : (α → ℕ) → Measure (Fin k → α) := fun ℓ ↦
    if hℓ : ∑ a, ℓ a = n then
      sampleWithReplacement (ι := Fin k)
        (Measure.dirac (Classical.choose (exists_tuple_colorCount_eq hℓ)))
    else 0
  let _ : ∀ ℓ, IsFiniteMeasure (P_ ℓ) := fun ℓ ↦ by
    dsimp only [P_]; split_ifs with hℓ
    · let _ := isProbabilityMeasure_sampleWithoutReplacement
        (Measure.dirac (Classical.choose (exists_tuple_colorCount_eq hℓ))) (Fin.castLEEmb hk)
      infer_instance
    · infer_instance
  let _ : ∀ ℓ, IsFiniteMeasure (Q_ ℓ) := fun ℓ ↦ by
    dsimp only [Q_]; split_ifs with hℓ <;> infer_instance
  rw [sampleWithoutReplacement_eq_sum_colorCount hk ρ,
    sampleWithReplacement_eq_sum_colorCount ρ]
  refine (klDiv_finset_sum_le (μ := P_) (ν := Q_) (sum_toNNReal_empiricalCountLaw ρ)).trans_eq ?_
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hsum : ∑ a, ℓ a = n := (Finset.mem_piAntidiag.mp hℓ).1
  rw [ENNReal.coe_toNNReal (measure_ne_top _ _)]
  congr 1
  dsimp only [P_, Q_]
  rw [dite_eq_left hsum, dite_eq_left hsum,
    klDiv_sampleWithoutReplacement_dirac_eq_samplingKLDiv hk,
    Classical.choose_spec (exists_tuple_colorCount_eq hsum)]

/-- Finiteness of the KL divergence between sampling without vs. with replacement (`k ≤ n`). -/
theorem klDiv_sampleWithoutReplacement_sampleWithReplacement_ne_top [Finite α] {n k : ℕ}
    (hk : k ≤ n) (ρ : Measure (Fin n → α)) [IsProbabilityMeasure ρ] :
    klDiv (sampleWithoutReplacement (ι := Fin k) ρ)
      (sampleWithReplacement (ι := Fin k) ρ) ≠ ∞ := by
  classical
  let _ := Fintype.ofFinite α
  refine ne_top_of_le_ne_top ?_ (klDiv_sampleWithoutReplacement_sampleWithReplacement_le hk ρ)
  refine ENNReal.sum_ne_top.mpr fun ℓ hℓ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) ?_
  exact samplingKLDiv_ne_top ((Finset.mem_piAntidiag.mp hℓ).1.symm ▸ hk)

/-- Real-valued mixing convexity bound comparing sampling without vs. with replacement from a
random finite population (`k ≤ n`). -/
theorem toReal_klDiv_sampleWithoutReplacement_sampleWithReplacement_le_sum [Fintype α]
    [DecidableEq α] {n k : ℕ} (hk : k ≤ n) (ρ : Measure (Fin n → α)) [IsProbabilityMeasure ρ] :
    (klDiv (sampleWithoutReplacement (ι := Fin k) ρ)
        (sampleWithReplacement (ι := Fin k) ρ)).toReal ≤
      ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
        (empiricalCountLaw ρ).real {ℓ} * samplingRelEntropy ℓ k := by
  have hne : ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
      empiricalCountLaw ρ {ℓ} * samplingKLDiv ℓ k ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun ℓ hℓ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
      (samplingKLDiv_ne_top ((Finset.mem_piAntidiag.mp hℓ).1.symm ▸ hk))
  refine (ENNReal.toReal_mono hne
    (klDiv_sampleWithoutReplacement_sampleWithReplacement_le hk ρ)).trans_eq ?_
  rw [ENNReal.toReal_sum fun ℓ hℓ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
    (samplingKLDiv_ne_top ((Finset.mem_piAntidiag.mp hℓ).1.symm ▸ hk))]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [ENNReal.toReal_mul, ← measureReal_def, ← samplingRelEntropy_def]

/-- The average sampling relative entropy over `empiricalCountLaw ρ` is bounded above by the
maximum over the support of `empiricalCountLaw ρ`. -/
theorem sum_empiricalCountLaw_mul_samplingRelEntropy_le_sup' [Fintype α] [DecidableEq α] {n : ℕ}
    (k : ℕ) (ρ : Measure (Fin n → α)) [IsProbabilityMeasure ρ] :
    ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
        (empiricalCountLaw ρ).real {ℓ} * samplingRelEntropy ℓ k ≤
      ((Finset.piAntidiag Finset.univ n).filter
        fun ℓ ↦ (empiricalCountLaw ρ).real {ℓ} ≠ 0).sup'
        (empiricalCountLaw_support_nonempty ρ) (fun ℓ ↦ samplingRelEntropy ℓ k) := by
  set M := ((Finset.piAntidiag Finset.univ n).filter
      fun ℓ ↦ (empiricalCountLaw ρ).real {ℓ} ≠ 0).sup'
    (empiricalCountLaw_support_nonempty ρ) (fun ℓ ↦ samplingRelEntropy ℓ k)
  calc ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
        (empiricalCountLaw ρ).real {ℓ} * samplingRelEntropy ℓ k
      ≤ ∑ ℓ ∈ Finset.piAntidiag Finset.univ n, (empiricalCountLaw ρ).real {ℓ} * M := by
        refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
        by_cases hw : (empiricalCountLaw ρ).real {ℓ} = 0
        · simp [hw]
        · exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (f := fun ℓ ↦ samplingRelEntropy ℓ k)
              (Finset.mem_filter.mpr ⟨hℓ, hw⟩)) measureReal_nonneg
    _ = M := by
        rw [← Finset.sum_mul, sum_empiricalCountLaw_real_singleton, probReal_univ, one_mul]

/-- Maximum-over-support relative-entropy bound comparing sampling without vs. with replacement
from a random finite population (`k ≤ n`). -/
theorem toReal_klDiv_sampleWithoutReplacement_sampleWithReplacement_le_sup' [Fintype α]
    [DecidableEq α] {n k : ℕ} (hk : k ≤ n) (ρ : Measure (Fin n → α)) [IsProbabilityMeasure ρ] :
    (klDiv (sampleWithoutReplacement (ι := Fin k) ρ)
        (sampleWithReplacement (ι := Fin k) ρ)).toReal ≤
      ((Finset.piAntidiag Finset.univ n).filter
        fun ℓ ↦ (empiricalCountLaw ρ).real {ℓ} ≠ 0).sup'
        (empiricalCountLaw_support_nonempty ρ) (fun ℓ ↦ samplingRelEntropy ℓ k) :=
  (toReal_klDiv_sampleWithoutReplacement_sampleWithReplacement_le_sum hk ρ).trans
    (sum_empiricalCountLaw_mul_samplingRelEntropy_le_sup' k ρ)

/-- Extended-valued mixing bound for a finite exchangeable sequence (`n ≠ 0`, `k ≤ n`):
`D(P_k ‖ M_{k,μ}) ≤ ∑ ℓ, μ({ℓ}) D(n, k, ℓ)`. -/
theorem klDiv_prefixLaw_iidMixture_le [Fintype α] [DecidableEq α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α} {n k : ℕ} [NeZero n] (hk : k ≤ n)
    (h : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    klDiv (prefixLaw P X k) (iidMixtureMeasure k (empiricalTypeLaw (prefixLaw P X n))) ≤
      ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
        empiricalCountLaw (prefixLaw P X n) {ℓ} * samplingKLDiv ℓ k := by
  let _ : IsProbabilityMeasure (prefixLaw P X n) := by
    rw [prefixLaw_def, blockLaw_def]; infer_instance
  rw [← h.sampleWithoutReplacement_eq_prefixLaw hk hX, iidMixtureMeasure_empiricalTypeLaw]
  exact klDiv_sampleWithoutReplacement_sampleWithReplacement_le hk (prefixLaw P X n)

/-- Finiteness of `D(P_k ‖ M_{k,μ})` for a finite exchangeable sequence (`n ≠ 0`, `k ≤ n`). -/
theorem klDiv_prefixLaw_iidMixture_ne_top [Finite α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α} {n k : ℕ} [NeZero n] (hk : k ≤ n)
    (h : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    klDiv (prefixLaw P X k) (iidMixtureMeasure k (empiricalTypeLaw (prefixLaw P X n))) ≠ ∞ := by
  let _ : IsProbabilityMeasure (prefixLaw P X n) := by
    rw [prefixLaw_def, blockLaw_def]; infer_instance
  rw [← h.sampleWithoutReplacement_eq_prefixLaw hk hX, iidMixtureMeasure_empiricalTypeLaw]
  exact klDiv_sampleWithoutReplacement_sampleWithReplacement_ne_top hk (prefixLaw P X n)

/-- Real-valued mixing bound for a finite exchangeable sequence (`n ≠ 0`, `k ≤ n`):
`D(P_k ‖ M_{k,μ}) ≤ ∑ ℓ, μ({ℓ}) D(n, k, ℓ)`. -/
theorem toReal_klDiv_prefixLaw_iidMixture_le_sum [Fintype α] [DecidableEq α] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α} {n k : ℕ}
    [NeZero n] (hk : k ≤ n) (h : ExchangeableAt P X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    (klDiv (prefixLaw P X k) (iidMixtureMeasure k (empiricalTypeLaw (prefixLaw P X n)))).toReal ≤
      ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
        (empiricalCountLaw (prefixLaw P X n)).real {ℓ} * samplingRelEntropy ℓ k := by
  let _ : IsProbabilityMeasure (prefixLaw P X n) := by
    rw [prefixLaw_def, blockLaw_def]; infer_instance
  rw [← h.sampleWithoutReplacement_eq_prefixLaw hk hX, iidMixtureMeasure_empiricalTypeLaw]
  exact toReal_klDiv_sampleWithoutReplacement_sampleWithReplacement_le_sum hk (prefixLaw P X n)

/-- Maximum-over-support mixing bound for a finite exchangeable sequence (`n ≠ 0`, `k ≤ n`):
`D(P_k ‖ M_{k,μ}) ≤ max_{ℓ ∈ supp(μ)} D(n, k, ℓ)`. -/
theorem toReal_klDiv_prefixLaw_iidMixture_le_sup' [Fintype α] [DecidableEq α] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α} {n k : ℕ}
    [NeZero n] (hk : k ≤ n) (h : ExchangeableAt P X n)
    (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    (klDiv (prefixLaw P X k) (iidMixtureMeasure k (empiricalTypeLaw (prefixLaw P X n)))).toReal ≤
      ((Finset.piAntidiag Finset.univ n).filter
        fun ℓ ↦ (empiricalCountLaw (prefixLaw P X n)).real {ℓ} ≠ 0).sup'
        (empiricalCountLaw_prefixLaw_support_nonempty P X n)
        (fun ℓ ↦ samplingRelEntropy ℓ k) := by
  let _ : IsProbabilityMeasure (prefixLaw P X n) := by
    rw [prefixLaw_def, blockLaw_def]; infer_instance
  exact (toReal_klDiv_prefixLaw_iidMixture_le_sum hk h hX).trans
    (sum_empiricalCountLaw_mul_samplingRelEntropy_le_sup' k (prefixLaw P X n))

/-- At `k = 0`, the relative entropy `D(P_0 ‖ M_{0,μ})` vanishes. -/
theorem klDiv_prefixLaw_iidMixture_zero [Finite α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → α} {n : ℕ} [NeZero n]
    (h : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    klDiv (prefixLaw P X 0) (iidMixtureMeasure 0 (empiricalTypeLaw (prefixLaw P X n))) = 0 := by
  classical
  let _ := Fintype.ofFinite α
  exact le_antisymm
    ((klDiv_prefixLaw_iidMixture_le (Nat.zero_le n) h hX).trans_eq (by simp)) zero_le

/-- At `k = 1` (for any `n ≠ 0`), the relative entropy `D(P_1 ‖ M_{1,μ})` vanishes. -/
theorem klDiv_prefixLaw_iidMixture_one [Finite α] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → α} {n : ℕ} [NeZero n]
    (h : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    klDiv (prefixLaw P X 1) (iidMixtureMeasure 1 (empiricalTypeLaw (prefixLaw P X n))) = 0 := by
  classical
  let _ := Fintype.ofFinite α
  have hzero : ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
      empiricalCountLaw (prefixLaw P X n) {ℓ} * samplingKLDiv ℓ 1 = 0 :=
    Finset.sum_eq_zero fun ℓ hℓ ↦ by
      rw [samplingKLDiv_one ((Finset.mem_piAntidiag.mp hℓ).1.symm ▸ NeZero.one_le), mul_zero]
  exact le_antisymm ((klDiv_prefixLaw_iidMixture_le NeZero.one_le h hX).trans_eq hzero) zero_le

end MixingBounds

/-! ### 4. Sharp Finite de Finetti Theorem and Pinsker Corollaries -/

private lemma stam_bound_num_nonneg {α : Type*} [Fintype α] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : ℕ → Ω → α) (k : ℕ) :
    0 ≤ ((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) := by
  have hΩ : Nonempty Ω := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have := measure_univ (μ := P); rw [Set.univ_eq_empty_iff.mpr hemp, measure_empty] at this
    exact zero_ne_one this
  have hα : Nonempty α := ⟨X 0 (Classical.arbitrary Ω)⟩
  have hc1 : (1 : ℝ) ≤ Fintype.card α := mod_cast Fintype.card_pos (α := α)
  have hk_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
    rcases k with _ | k
    · simp
    · rw [Nat.cast_succ, add_sub_cancel_right]; positivity
  linarith [mul_nonneg (show 0 ≤ (Fintype.card α : ℝ) - 1 by linarith) hk_nn]

section FiniteDeFinettiBounds

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- **Sharp finite de Finetti theorem in relative entropy**: for an `n`-exchangeable sequence
(`2 ≤ n`, `k ≤ n`) valued in a finite alphabet `α` of size `c`,
`D(P_k ‖ M_{k,μ}) ≤ (c - 1) k (k - 1) / (2 (n - 1) (n - k + 1))`. -/
theorem toReal_klDiv_prefixLaw_iidMixture_le_stam {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → α} {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : k ≤ n)
    (h : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    (klDiv (prefixLaw P X k) (iidMixtureMeasure k (empiricalTypeLaw (prefixLaw P X n)))).toReal ≤
      ((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) /
        (2 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1)) := by
  classical
  let _ : IsProbabilityMeasure (prefixLaw P X n) := by
    rw [prefixLaw_def, blockLaw_def]; infer_instance
  calc (klDiv (prefixLaw P X k)
          (iidMixtureMeasure k (empiricalTypeLaw (prefixLaw P X n)))).toReal
      ≤ ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
          (empiricalCountLaw (prefixLaw P X n)).real {ℓ} * samplingRelEntropy ℓ k :=
        toReal_klDiv_prefixLaw_iidMixture_le_sum hk h hX
    _ ≤ ∑ ℓ ∈ Finset.piAntidiag Finset.univ n,
          (empiricalCountLaw (prefixLaw P X n)).real {ℓ} *
            (((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) /
              (2 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1))) :=
        Finset.sum_le_sum fun ℓ hℓ ↦
          mul_le_mul_of_nonneg_left
            (samplingRelEntropy_le_stam hn hk (Finset.mem_piAntidiag.mp hℓ).1) measureReal_nonneg
    _ = _ := by
        rw [← Finset.sum_mul, sum_empiricalCountLaw_real_singleton, probReal_univ, one_mul]

/-- Cleared-denominator form of the sharp finite de Finetti relative-entropy bound valid for all
`n ≠ 0` and `k ≤ n` (including `n = 1`). -/
theorem mul_toReal_klDiv_prefixLaw_iidMixture_le_stam {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α} {n k : ℕ} [NeZero n] (hk : k ≤ n)
    (h : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    2 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1) *
        (klDiv (prefixLaw P X k)
          (iidMixtureMeasure k (empiricalTypeLaw (prefixLaw P X n)))).toReal ≤
      ((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) := by
  rcases Nat.lt_or_ge n 2 with hn_lt | hn
  · have hn1 : n = 1 := by have := NeZero.one_le (n := n); omega
    subst hn1; interval_cases k <;> simp
  · have hn2 : (2 : ℝ) ≤ n := mod_cast hn
    have hk_le : (k : ℝ) ≤ n := mod_cast hk
    linarith [(le_div_iff₀ (by nlinarith : 0 < 2 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1))).mp
      (toReal_klDiv_prefixLaw_iidMixture_le_stam hn hk h hX)]

/-- **Pinsker total-variation finite de Finetti bound**: for `2 ≤ n` and `k ≤ n`, in Mathlib's
`tvDist` normalization (`tvDist = 2 * sup_A |P(A) - Q(A)|`),
`tvDist (P_k) (M_{k,μ}) ≤ 2 * √((c - 1) k (k - 1) / (4 (n - 1) (n - k + 1)))`. -/
theorem tvDist_prefixLaw_iidMixture_le_stam {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → α} {n k : ℕ} [NeZero n] (hn : 2 ≤ n) (hk : k ≤ n)
    (h : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    tvDist (prefixLaw P X k) (iidMixtureMeasure k (empiricalTypeLaw (prefixLaw P X n))) ≤
      2 * Real.sqrt (((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) /
        (4 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1))) := by
  let _ : IsProbabilityMeasure (prefixLaw P X n) := by
    rw [prefixLaw_def, blockLaw_def]; infer_instance
  let _ : IsProbabilityMeasure (prefixLaw P X k) := by
    rw [prefixLaw_def, blockLaw_def]; infer_instance
  set Pk := prefixLaw P X k
  set Mk := iidMixtureMeasure k (empiricalTypeLaw (prefixLaw P X n))
  have hpin := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (klDiv_prefixLaw_iidMixture_ne_top hk h hX))
    (TauCeti.etvDist_sq_le_two_mul_klDiv (μ := Pk) (ν := Mk))
  rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hpin
  have hn2 : (2 : ℝ) ≤ n := mod_cast hn
  have hk_le : (k : ℝ) ≤ n := mod_cast hk
  have hden_pos : 0 < 4 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1) := by nlinarith
  have harg_nn : 0 ≤ ((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) /
      (4 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1)) :=
    div_nonneg (stam_bound_num_nonneg (P := P) X k) hden_pos.le
  have hsq : (tvDist Pk Mk) ^ 2 ≤
      (2 * Real.sqrt (((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) /
        (4 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1)))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt harg_nn]
    have h4 : (2 : ℝ) ^ 2 * (((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) /
        (4 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1))) =
        2 * (((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) /
          (2 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1))) := by
      field_simp [(by nlinarith : ((n : ℝ) - 1) * ((n : ℝ) - k + 1) ≠ 0)]; ring
    rw [h4]
    exact hpin.trans (mul_le_mul_of_nonneg_left
      (toReal_klDiv_prefixLaw_iidMixture_le_stam hn hk h hX) (by norm_num))
  exact le_of_sq_le_sq hsq (by positivity)

/-- **Sharp eventwise Pinsker finite de Finetti bound**: for `2 ≤ n`, `k ≤ n`, and every event
`A : Set (Fin k → α)`, `|P_k(A) - M_{k,μ}(A)| ≤ √((c - 1) k (k - 1) / (4 (n - 1) (n - k + 1)))`. -/
theorem abs_measureReal_sub_prefixLaw_iidMixture_le_stam_sharp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α} {n k : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hk : k ≤ n) (h : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P)
    (A : Set (Fin k → α)) :
    |(prefixLaw P X k).real A -
        (iidMixtureMeasure k (empiricalTypeLaw (prefixLaw P X n))).real A| ≤
      Real.sqrt (((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) /
        (4 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1))) := by
  let _ : IsProbabilityMeasure (prefixLaw P X n) := by
    rw [prefixLaw_def, blockLaw_def]; infer_instance
  let _ : IsProbabilityMeasure (prefixLaw P X k) := by
    rw [prefixLaw_def, blockLaw_def]; infer_instance
  set Pk := prefixLaw P X k
  set Mk := iidMixtureMeasure k (empiricalTypeLaw (prefixLaw P X n))
  have hpin := (ENNReal.ofReal_le_iff_le_toReal (klDiv_prefixLaw_iidMixture_ne_top hk h hX)).mp
    (TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := Pk) (ν := Mk) (s := A)
      MeasurableSet.of_discrete)
  have hn2 : (2 : ℝ) ≤ n := mod_cast hn
  have hk_le : (k : ℝ) ≤ n := mod_cast hk
  have harg_nn : 0 ≤ ((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) /
      (4 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1)) :=
    div_nonneg (stam_bound_num_nonneg (P := P) X k) (by nlinarith)
  have hsq : |Pk.real A - Mk.real A| ^ 2 ≤
      (Real.sqrt (((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) /
        (4 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1)))) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt harg_nn]
    have hhalf : (((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) /
        (2 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1))) / 2 =
        ((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) /
          (4 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1)) := by
      field_simp [(by nlinarith : ((n : ℝ) - 1) * ((n : ℝ) - k + 1) ≠ 0)]; ring
    linarith [toReal_klDiv_prefixLaw_iidMixture_le_stam hn hk h hX]
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

/-- **Eventwise Pinsker finite de Finetti bound** with denominator `2`: for `2 ≤ n`, `k ≤ n`, and
every event `A : Set (Fin k → α)`,
`|P_k(A) - M_{k,μ}(A)| ≤ √((c - 1) k (k - 1) / (2 (n - 1) (n - k + 1)))`. -/
theorem abs_measureReal_sub_prefixLaw_iidMixture_le_stam {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α} {n k : ℕ} [NeZero n] (hn : 2 ≤ n)
    (hk : k ≤ n) (h : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P)
    (A : Set (Fin k → α)) :
    |(prefixLaw P X k).real A -
        (iidMixtureMeasure k (empiricalTypeLaw (prefixLaw P X n))).real A| ≤
      Real.sqrt (((Fintype.card α : ℝ) - 1) * k * ((k : ℝ) - 1) /
        (2 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1))) := by
  have hn2 : (2 : ℝ) ≤ n := mod_cast hn
  have hk_le : (k : ℝ) ≤ n := mod_cast hk
  exact (abs_measureReal_sub_prefixLaw_iidMixture_le_stam_sharp hn hk h hX A).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left
      (stam_bound_num_nonneg (P := P) X k) (by nlinarith) (by nlinarith)))

end FiniteDeFinettiBounds

/-! ### 5. Monotonicity in the Marginal Length `k` -/

section Monotonicity

private lemma etvDist_map_le_aux {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {f : β → γ} (hf : Measurable f) (μ ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
  have := Measure.isFiniteMeasure_map μ f
  have := Measure.isFiniteMeasure_map ν f
  rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub]
  refine add_le_add (iSup₂_le fun A hA ↦ ?_) (iSup₂_le fun A hA ↦ ?_)
  · rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
    exact le_iSup₂ (f := fun (B : Set β) (_ : MeasurableSet B) ↦ μ B - ν B) (f ⁻¹' A) (hf hA)
  · rw [Measure.map_apply hf hA, Measure.map_apply hf hA]
    exact le_iSup₂ (f := fun (B : Set β) (_ : MeasurableSet B) ↦ ν B - μ B) (f ⁻¹' A) (hf hA)

/-- Extended-valued KL divergence `D(P_k ‖ M_{k,μ})` is nondecreasing in `k`. -/
theorem klDiv_prefixLaw_iidMixture_mono {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → α} (μ : Measure (ProbabilityMeasure α))
    [IsFiniteMeasure μ] {r k : ℕ} (hrk : r ≤ k) (hX : ∀ i : Fin k, AEMeasurable (X i.val) P) :
    klDiv (prefixLaw P X r) (iidMixtureMeasure r μ) ≤
      klDiv (prefixLaw P X k) (iidMixtureMeasure k μ) := by
  have hproj : Measurable (fun z : Fin k → α ↦ fun i : Fin r ↦ z (Fin.castLE hrk i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hrk i)
  rw [← map_prefixLaw_castLE P hrk hX, ← map_castLE_iidMixtureMeasure hrk μ]
  exact klDiv_map_le _ _ hproj

/-- Additive-step form of KL monotonicity: `D(P_r ‖ M_{r,μ}) ≤ D(P_{r+s} ‖ M_{r+s,μ})`. -/
theorem klDiv_prefixLaw_iidMixture_le_add {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → α} (μ : Measure (ProbabilityMeasure α))
    [IsFiniteMeasure μ] (r s : ℕ) (hX : ∀ i : Fin (r + s), AEMeasurable (X i.val) P) :
    klDiv (prefixLaw P X r) (iidMixtureMeasure r μ) ≤
      klDiv (prefixLaw P X (r + s)) (iidMixtureMeasure (r + s) μ) :=
  klDiv_prefixLaw_iidMixture_mono μ (Nat.le_add_right r s) hX

/-- Real-valued KL divergence `(D(P_k ‖ M_{k,μ})).toReal` is nondecreasing in `k` whenever the
larger divergence is finite. -/
theorem toReal_klDiv_prefixLaw_iidMixture_mono {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → α}
    (μ : Measure (ProbabilityMeasure α)) [IsFiniteMeasure μ] {r k : ℕ} (hrk : r ≤ k)
    (hX : ∀ i : Fin k, AEMeasurable (X i.val) P)
    (hfin : klDiv (prefixLaw P X k) (iidMixtureMeasure k μ) ≠ ∞) :
    (klDiv (prefixLaw P X r) (iidMixtureMeasure r μ)).toReal ≤
      (klDiv (prefixLaw P X k) (iidMixtureMeasure k μ)).toReal :=
  ENNReal.toReal_mono hfin (klDiv_prefixLaw_iidMixture_mono μ hrk hX)

/-- For an `n`-exchangeable sequence (`n ≠ 0`) on a finite alphabet, the real-valued KL divergence
`D(P_k ‖ M_{k,μ})` against the empirical mixing law `μ` is nondecreasing for `r ≤ k ≤ n`. -/
theorem toReal_klDiv_prefixLaw_iidMixture_empiricalTypeLaw_mono {Ω α : Type*} [MeasurableSpace Ω]
    [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → α} {n r k : ℕ} [NeZero n] (hrk : r ≤ k) (hk : k ≤ n)
    (h : ExchangeableAt P X n) (hX : ∀ i : Fin n, AEMeasurable (X i.val) P) :
    (klDiv (prefixLaw P X r)
        (iidMixtureMeasure r (empiricalTypeLaw (prefixLaw P X n)))).toReal ≤
      (klDiv (prefixLaw P X k)
        (iidMixtureMeasure k (empiricalTypeLaw (prefixLaw P X n)))).toReal :=
  toReal_klDiv_prefixLaw_iidMixture_mono (empiricalTypeLaw (prefixLaw P X n)) hrk
    (fun i ↦ hX (Fin.castLE hk i)) (klDiv_prefixLaw_iidMixture_ne_top hk h hX)

/-- Extended total-variation distance `etvDist (P_k) (M_{k,μ})` is nondecreasing in `k`. -/
theorem etvDist_prefixLaw_iidMixture_mono {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → α} (μ : Measure (ProbabilityMeasure α))
    [IsFiniteMeasure μ] {r k : ℕ} (hrk : r ≤ k) (hX : ∀ i : Fin k, AEMeasurable (X i.val) P) :
    etvDist (prefixLaw P X r) (iidMixtureMeasure r μ) ≤
      etvDist (prefixLaw P X k) (iidMixtureMeasure k μ) := by
  have hproj : Measurable (fun z : Fin k → α ↦ fun i : Fin r ↦ z (Fin.castLE hrk i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hrk i)
  rw [← map_prefixLaw_castLE P hrk hX, ← map_castLE_iidMixtureMeasure hrk μ]
  exact etvDist_map_le_aux hproj _ _

/-- Real-valued total-variation distance `tvDist (P_k) (M_{k,μ})` is nondecreasing in `k`. -/
theorem tvDist_prefixLaw_iidMixture_mono {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → α} (μ : Measure (ProbabilityMeasure α))
    [IsFiniteMeasure μ] {r k : ℕ} (hrk : r ≤ k) (hX : ∀ i : Fin k, AEMeasurable (X i.val) P) :
    tvDist (prefixLaw P X r) (iidMixtureMeasure r μ) ≤
      tvDist (prefixLaw P X k) (iidMixtureMeasure k μ) :=
  ENNReal.toReal_mono (etvDist_ne_top _ _) (etvDist_prefixLaw_iidMixture_mono μ hrk hX)

/-- Additive-step form of total-variation monotonicity:
`tvDist (P_r) (M_{r,μ}) ≤ tvDist (P_{r+s}) (M_{r+s,μ})`. -/
theorem tvDist_prefixLaw_iidMixture_le_add {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → α} (μ : Measure (ProbabilityMeasure α))
    [IsFiniteMeasure μ] (r s : ℕ) (hX : ∀ i : Fin (r + s), AEMeasurable (X i.val) P) :
    tvDist (prefixLaw P X r) (iidMixtureMeasure r μ) ≤
      tvDist (prefixLaw P X (r + s)) (iidMixtureMeasure (r + s) μ) :=
  tvDist_prefixLaw_iidMixture_mono μ (Nat.le_add_right r s) hX

end Monotonicity

/-! ### 6. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section SharpnessWitnesses

private def coordFin2 (i : ℕ) (ω : Fin 2 → Fin 2) : Fin 2 :=
  if h : i < 2 then ω ⟨i, h⟩ else 0

private lemma prefixLaw_coordFin2 (P : Measure (Fin 2 → Fin 2)) :
    prefixLaw P coordFin2 2 = P := by
  rw [prefixLaw_def, blockLaw_def,
    show (fun (ω : Fin 2 → Fin 2) (i : Fin 2) ↦ coordFin2 i.val ω) = id from
      funext fun ω ↦ funext fun i ↦ by simp [coordFin2, i.isLt],
    Measure.map_id]

private lemma exchangeableAt_coordFin2_sym (a b : ℝ≥0) :
    ExchangeableAt
      (a • Measure.dirac (![0, 0] : Fin 2 → Fin 2) +
        (b • Measure.dirac (![0, 1] : Fin 2 → Fin 2) +
          b • Measure.dirac (![1, 0] : Fin 2 → Fin 2))) coordFin2 2 := by
  intro σ
  rw [prefixLaw_coordFin2, blockLaw_def]
  have hcases : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
    have hne : σ 0 ≠ σ 1 := fun h ↦ by simpa using σ.injective h
    revert hne; generalize σ 0 = u; generalize σ 1 = v
    fin_cases u <;> fin_cases v <;> decide
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [show (fun (ω : Fin 2 → Fin 2) (i : Fin 2) ↦ coordFin2 (σ i).val ω) = id from
      funext fun ω ↦ funext fun i ↦ by fin_cases i <;> simp [coordFin2, h0, h1], Measure.map_id]
  · have hswap : (fun (ω : Fin 2 → Fin 2) (i : Fin 2) ↦ coordFin2 (σ i).val ω) =
        fun ω i ↦ ω (σ i) := funext fun ω ↦ funext fun i ↦ by simp [coordFin2, (σ i).isLt]
    have hx00 : (fun i : Fin 2 ↦ (![0, 0] : Fin 2 → Fin 2) (σ i)) = ![0, 0] := by
      funext i; fin_cases i <;> simp [h0, h1]
    have hx01 : (fun i : Fin 2 ↦ (![0, 1] : Fin 2 → Fin 2) (σ i)) = ![1, 0] := by
      funext i; fin_cases i <;> simp [h0, h1]
    have hx10 : (fun i : Fin 2 ↦ (![1, 0] : Fin 2 → Fin 2) (σ i)) = ![0, 1] := by
      funext i; fin_cases i <;> simp [h0, h1]
    rw [hswap, Measure.map_add _ _ Measurable.of_discrete,
      Measure.map_add _ _ Measurable.of_discrete,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_dirac' Measurable.of_discrete, Measure.map_dirac' Measurable.of_discrete,
      Measure.map_dirac' Measurable.of_discrete, hx00, hx01, hx10,
      add_comm (b • Measure.dirac (![1, 0] : Fin 2 → Fin 2))]

private lemma colorCount_fin2_apply (x : Fin 2 → Fin 2) (a : Fin 2) :
    colorCount x a = (if x 0 = a then 1 else 0) + (if x 1 = a then 1 else 0) := by
  rw [colorCount_def]
  simp only [Finset.card_filter, Fin.sum_univ_two]
  by_cases h0 : x 0 = a <;> by_cases h1 : x 1 = a <;> simp [h0, h1]

private lemma sum_piAntidiag_fin2 {M : Type*} [AddCommMonoid M] (f : (Fin 2 → ℕ) → M) :
    ∑ ℓ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2, f ℓ =
      f ![2, 0] + f ![1, 1] + f ![0, 2] := by
  have hset : Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2 =
      {![2, 0], ![1, 1], ![0, 2]} := by
    ext ℓ
    simp only [Finset.mem_piAntidiag, Finset.mem_univ, implies_true, and_true, Fin.sum_univ_two,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have h0 : ℓ 0 ≤ 2 := by omega
      interval_cases h0v : ℓ 0
      · right; right; funext i; fin_cases i <;> simp [h0v]; omega
      · right; left; funext i; fin_cases i <;> simp [h0v]; omega
      · left; funext i; fin_cases i <;> simp [h0v]; omega
    · rintro (rfl | rfl | rfl) <;> norm_num
  have h1 : (![2, 0] : Fin 2 → ℕ) ∉ ({![1, 1], ![0, 2]} : Finset (Fin 2 → ℕ)) := by decide
  have h2 : (![1, 1] : Fin 2 → ℕ) ∉ ({![0, 2]} : Finset (Fin 2 → ℕ)) := by decide
  rw [hset, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, add_assoc]

private lemma multinomial_fin2_11 : Nat.multinomial Finset.univ (![1, 1] : Fin 2 → ℕ) = 2 := by
  simpa [Fin.sum_univ_two, Fin.prod_univ_two] using
    Nat.multinomial_spec Finset.univ (![1, 1] : Fin 2 → ℕ)

private lemma multinomial_fin2_20 : Nat.multinomial Finset.univ (![2, 0] : Fin 2 → ℕ) = 1 := by
  have h := Nat.multinomial_spec Finset.univ (![2, 0] : Fin 2 → ℕ)
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Nat.add_zero, Nat.factorial_zero, mul_one] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < Nat.factorial 2) (by simpa using h)

private lemma samplingRelEntropy_fin2_11 :
    samplingRelEntropy (![1, 1] : Fin 2 → ℕ) 2 = Real.log 2 := by
  have hk : 2 ≤ ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i := by simp [Fin.sum_univ_two]
  rw [samplingRelEntropy_eq_sum hk, sum_piAntidiag_fin2]
  have hH20 : (multivariateHypergeometricMeasure (![1, 1] : Fin 2 → ℕ) 2).real {![2, 0]} = 0 := by
    rw [multivariateHypergeometricMeasure_real_singleton]
    simp [Fin.sum_univ_two, Fin.prod_univ_two]
  have hH02 : (multivariateHypergeometricMeasure (![1, 1] : Fin 2 → ℕ) 2).real {![0, 2]} = 0 := by
    rw [multivariateHypergeometricMeasure_real_singleton]
    simp [Fin.sum_univ_two, Fin.prod_univ_two]
  have hH11 : (multivariateHypergeometricMeasure (![1, 1] : Fin 2 → ℕ) 2).real {![1, 1]} = 1 := by
    rw [multivariateHypergeometricMeasure_real_singleton]
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two]
  have hB11 : (urnWithReplacementMeasure (![1, 1] : Fin 2 → ℕ) 2).real {![1, 1]} = 1 / 2 := by
    rw [urnWithReplacementMeasure_real_singleton (by simp [Fin.sum_univ_two]), multinomial_fin2_11]
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two]
  rw [hH20, hH02, hH11, hB11]; norm_num

private lemma samplingRelEntropy_fin2_20 :
    samplingRelEntropy (![2, 0] : Fin 2 → ℕ) 2 = 0 := by
  have hk : 2 ≤ ∑ i : Fin 2, (![2, 0] : Fin 2 → ℕ) i := by simp [Fin.sum_univ_two]
  rw [samplingRelEntropy_eq_sum hk, sum_piAntidiag_fin2]
  have hH11 : (multivariateHypergeometricMeasure (![2, 0] : Fin 2 → ℕ) 2).real {![1, 1]} = 0 := by
    rw [multivariateHypergeometricMeasure_real_singleton]
    simp [Fin.sum_univ_two, Fin.prod_univ_two]
  have hH02 : (multivariateHypergeometricMeasure (![2, 0] : Fin 2 → ℕ) 2).real {![0, 2]} = 0 := by
    rw [multivariateHypergeometricMeasure_real_singleton]
    simp [Fin.sum_univ_two, Fin.prod_univ_two]
  have hH20 : (multivariateHypergeometricMeasure (![2, 0] : Fin 2 → ℕ) 2).real {![2, 0]} = 1 := by
    rw [multivariateHypergeometricMeasure_real_singleton]
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two]
  have hB20 : (urnWithReplacementMeasure (![2, 0] : Fin 2 → ℕ) 2).real {![2, 0]} = 1 := by
    rw [urnWithReplacementMeasure_real_singleton (by simp [Fin.sum_univ_two]), multinomial_fin2_20]
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two]
  rw [hH11, hH02, hH20, hB20]; norm_num

/-- **Non-vacuity and equality sharpness witness on `Fin 2`**: the exchangeable process uniform on
`{![0, 1], ![1, 0]}` has strictly positive KL divergence `log 2` to its empirical i.i.d. mixture,
achieving exact equality in the mixing bound (`D(P_2 ‖ M_{2,μ}) = ∑ μ({ℓ}) D(2, 2, ℓ) =
D(2, 2, ![1, 1]) = log 2`). -/
theorem exists_exchangeableAt_klDiv_prefixLaw_iidMixture_eq_log_two :
    ∃ (P : Measure (Fin 2 → Fin 2)) (_ : IsProbabilityMeasure P)
      (X : ℕ → (Fin 2 → Fin 2) → Fin 2),
      (∀ i, Measurable (X i)) ∧ ExchangeableAt P X 2 ∧
        0 < (klDiv (prefixLaw P X 2)
          (iidMixtureMeasure 2 (empiricalTypeLaw (prefixLaw P X 2)))).toReal ∧
        (klDiv (prefixLaw P X 2)
          (iidMixtureMeasure 2 (empiricalTypeLaw (prefixLaw P X 2)))).toReal =
          ∑ ℓ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2,
            (empiricalCountLaw (prefixLaw P X 2)).real {ℓ} * samplingRelEntropy ℓ 2 ∧
        (klDiv (prefixLaw P X 2)
          (iidMixtureMeasure 2 (empiricalTypeLaw (prefixLaw P X 2)))).toReal =
          samplingRelEntropy (![1, 1] : Fin 2 → ℕ) 2 ∧
        samplingRelEntropy (![1, 1] : Fin 2 → ℕ) 2 = Real.log 2 := by
  let P : Measure (Fin 2 → Fin 2) :=
    (0 : ℝ≥0) • Measure.dirac (![0, 0] : Fin 2 → Fin 2) +
      ((2⁻¹ : ℝ≥0) • Measure.dirac (![0, 1] : Fin 2 → Fin 2) +
        (2⁻¹ : ℝ≥0) • Measure.dirac (![1, 0] : Fin 2 → Fin 2))
  let _ : IsProbabilityMeasure P := ⟨by
    simp only [P, zero_smul, zero_add, add_apply, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.coe_add]
    norm_cast; norm_num⟩
  have hXmeas : ∀ i, Measurable (coordFin2 i) := fun _ ↦ Measurable.of_discrete
  have hexch : ExchangeableAt P coordFin2 2 := exchangeableAt_coordFin2_sym 0 2⁻¹
  have hc01 : colorCount (![0, 1] : Fin 2 → Fin 2) = ![1, 1] := by
    funext a; fin_cases a <;> simp [colorCount_fin2_apply]
  have hc10 : colorCount (![1, 0] : Fin 2 → Fin 2) = ![1, 1] := by
    funext a; fin_cases a <;> simp [colorCount_fin2_apply]
  have hemp_count : empiricalCountLaw P = Measure.dirac (![1, 1] : Fin 2 → ℕ) := by
    rw [empiricalCountLaw_def]; dsimp only [P]
    rw [zero_smul, zero_add, Measure.map_add _ _ measurable_colorCount,
      Measure.map_smul _ measurable_colorCount.aemeasurable,
      Measure.map_smul _ measurable_colorCount.aemeasurable,
      Measure.map_dirac' measurable_colorCount, Measure.map_dirac' measurable_colorCount,
      hc01, hc10, ← add_smul, show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num, one_smul]
  have hPeq : P =
      sampleWithoutReplacement (ι := Fin 2) (Measure.dirac (![0, 1] : Fin 2 → Fin 2)) := by
    have hsw := hexch.sampleWithoutReplacement_eq_prefixLaw le_rfl
      (fun i ↦ (hXmeas i.val).aemeasurable)
    rw [prefixLaw_coordFin2, sampleWithoutReplacement_eq_sum_colorCount le_rfl P,
      sum_piAntidiag_fin2, hemp_count] at hsw
    have hne1 : (![2, 0] : Fin 2 → ℕ) ≠ ![1, 1] := by decide
    have hne2 : (![0, 2] : Fin 2 → ℕ) ≠ ![1, 1] := by decide
    have hsum11 : ∑ a : Fin 2, (![1, 1] : Fin 2 → ℕ) a = 2 := by simp [Fin.sum_univ_two]
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne1.symm),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne2.symm)] at hsw
    simp only [ENNReal.toNNReal_zero, ENNReal.toNNReal_one, zero_smul, zero_add, add_zero,
      one_smul, dite_eq_left hsum11] at hsw
    rw [← hsw]
    exact sampleWithoutReplacement_dirac_eq_of_colorCount_eq le_rfl
      ((Classical.choose_spec (exists_tuple_colorCount_eq hsum11)).trans hc01.symm)
  have hemp_type : empiricalTypeLaw P =
      Measure.dirac (empiricalMeasureOfFintype (![0, 1] : Fin 2 → Fin 2)) := by
    have heq : empiricalMeasureOfFintype (![1, 0] : Fin 2 → Fin 2) =
        empiricalMeasureOfFintype (![0, 1] : Fin 2 → Fin 2) :=
      empiricalMeasureOfFintype_eq_iff_colorCount_eq.mpr (hc10.trans hc01.symm)
    rw [empiricalTypeLaw_def]; dsimp only [P]
    rw [zero_smul, zero_add, Measure.map_add _ _ measurable_empiricalMeasureOfFintype,
      Measure.map_smul _ measurable_empiricalMeasureOfFintype.aemeasurable,
      Measure.map_smul _ measurable_empiricalMeasureOfFintype.aemeasurable,
      Measure.map_dirac' measurable_empiricalMeasureOfFintype,
      Measure.map_dirac' measurable_empiricalMeasureOfFintype, heq, ← add_smul,
      show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num, one_smul]
  have hkl : (klDiv (prefixLaw P coordFin2 2)
      (iidMixtureMeasure 2 (empiricalTypeLaw (prefixLaw P coordFin2 2)))).toReal =
      samplingRelEntropy (![1, 1] : Fin 2 → ℕ) 2 := by
    rw [prefixLaw_coordFin2, hemp_type, ← empiricalTypeLaw_dirac,
      iidMixtureMeasure_empiricalTypeLaw, hPeq,
      klDiv_sampleWithoutReplacement_dirac_eq_samplingKLDiv le_rfl, hc01, samplingRelEntropy_def]
  have hsum_eq : ∑ ℓ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2,
      (empiricalCountLaw (prefixLaw P coordFin2 2)).real {ℓ} * samplingRelEntropy ℓ 2 =
      samplingRelEntropy (![1, 1] : Fin 2 → ℕ) 2 := by
    rw [prefixLaw_coordFin2, hemp_count, sum_piAntidiag_fin2]
    simp [measureReal_def]
  refine ⟨P, inferInstance, coordFin2, hXmeas, hexch, ?_, ?_, hkl, samplingRelEntropy_fin2_11⟩
  · rw [hkl, samplingRelEntropy_fin2_11]; exact Real.log_pos (by norm_num)
  · rw [hkl, hsum_eq]

/-- **Strict-inequality sharpness witness on `Fin 2`**: the exchangeable process putting mass
`1/2` on `![0, 0]` and `1/4` each on `![0, 1]` and `![1, 0]` satisfies strict inequality in the
mixing bound (`0 < D(P_2 ‖ M_{2,μ}) < ∑ μ({ℓ}) D(2, 2, ℓ)`). -/
theorem exists_exchangeableAt_klDiv_prefixLaw_iidMixture_lt_sum :
    ∃ (P : Measure (Fin 2 → Fin 2)) (_ : IsProbabilityMeasure P)
      (X : ℕ → (Fin 2 → Fin 2) → Fin 2),
      (∀ i, Measurable (X i)) ∧ ExchangeableAt P X 2 ∧
        0 < (klDiv (prefixLaw P X 2)
          (iidMixtureMeasure 2 (empiricalTypeLaw (prefixLaw P X 2)))).toReal ∧
        (klDiv (prefixLaw P X 2)
          (iidMixtureMeasure 2 (empiricalTypeLaw (prefixLaw P X 2)))).toReal <
          ∑ ℓ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2,
            (empiricalCountLaw (prefixLaw P X 2)).real {ℓ} * samplingRelEntropy ℓ 2 := by
  let P : Measure (Fin 2 → Fin 2) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac (![0, 0] : Fin 2 → Fin 2) +
      ((4⁻¹ : ℝ≥0) • Measure.dirac (![0, 1] : Fin 2 → Fin 2) +
        (4⁻¹ : ℝ≥0) • Measure.dirac (![1, 0] : Fin 2 → Fin 2))
  let _ : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul, measure_univ,
      mul_one, ← ENNReal.coe_add]
    norm_cast; norm_num⟩
  have hXmeas : ∀ i, Measurable (coordFin2 i) := fun _ ↦ Measurable.of_discrete
  have hexch : ExchangeableAt P coordFin2 2 := exchangeableAt_coordFin2_sym 2⁻¹ 4⁻¹
  have hc00 : colorCount (![0, 0] : Fin 2 → Fin 2) = ![2, 0] := by
    funext a; fin_cases a <;> simp [colorCount_fin2_apply]
  have hc01 : colorCount (![0, 1] : Fin 2 → Fin 2) = ![1, 1] := by
    funext a; fin_cases a <;> simp [colorCount_fin2_apply]
  have hc10 : colorCount (![1, 0] : Fin 2 → Fin 2) = ![1, 1] := by
    funext a; fin_cases a <;> simp [colorCount_fin2_apply]
  have hemp_count : empiricalCountLaw P =
      (2⁻¹ : ℝ≥0) • Measure.dirac (![2, 0] : Fin 2 → ℕ) +
        (2⁻¹ : ℝ≥0) • Measure.dirac (![1, 1] : Fin 2 → ℕ) := by
    rw [empiricalCountLaw_def]; dsimp only [P]
    rw [Measure.map_add _ _ measurable_colorCount, Measure.map_add _ _ measurable_colorCount,
      Measure.map_smul _ measurable_colorCount.aemeasurable,
      Measure.map_smul _ measurable_colorCount.aemeasurable,
      Measure.map_smul _ measurable_colorCount.aemeasurable,
      Measure.map_dirac' measurable_colorCount, Measure.map_dirac' measurable_colorCount,
      Measure.map_dirac' measurable_colorCount, hc00, hc01, hc10, ← add_smul,
      show (4⁻¹ : ℝ≥0) + 4⁻¹ = 2⁻¹ by ext; norm_num]
  have hsum_rhs : ∑ ℓ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) 2,
      (empiricalCountLaw P).real {ℓ} * samplingRelEntropy ℓ 2 = Real.log 2 / 2 := by
    rw [hemp_count, sum_piAntidiag_fin2, samplingRelEntropy_fin2_20, samplingRelEntropy_fin2_11]
    have hm11 : ((2⁻¹ : ℝ≥0) • Measure.dirac (![2, 0] : Fin 2 → ℕ) +
        (2⁻¹ : ℝ≥0) • Measure.dirac (![1, 1] : Fin 2 → ℕ)).real {![1, 1]} = 1 / 2 := by
      simp [measureReal_def]
    have hm02 : ((2⁻¹ : ℝ≥0) • Measure.dirac (![2, 0] : Fin 2 → ℕ) +
        (2⁻¹ : ℝ≥0) • Measure.dirac (![1, 1] : Fin 2 → ℕ)).real {![0, 2]} = 0 := by
      simp [measureReal_def]
    rw [hm11, hm02]; ring
  set M := iidMixtureMeasure 2 (empiricalTypeLaw P)
  have hM_eval (z : Fin 2 → Fin 2) :
      M.real {z} = (Nat.multinomial Finset.univ (colorCount z) : ℝ)⁻¹ *
        ((urnWithReplacementMeasure (![2, 0] : Fin 2 → ℕ) 2).real {colorCount z} * (1 / 2) +
          (urnWithReplacementMeasure (![1, 1] : Fin 2 → ℕ) 2).real {colorCount z} * (1 / 2)) := by
    dsimp only [M]
    rw [iidMixtureMeasure_empiricalTypeLaw_real_singleton_eq_sum, sum_piAntidiag_fin2, hemp_count]
    have hm20 : ((2⁻¹ : ℝ≥0) • Measure.dirac (![2, 0] : Fin 2 → ℕ) +
        (2⁻¹ : ℝ≥0) • Measure.dirac (![1, 1] : Fin 2 → ℕ)).real {![2, 0]} = 1 / 2 := by
      simp [measureReal_def]
    have hm11 : ((2⁻¹ : ℝ≥0) • Measure.dirac (![2, 0] : Fin 2 → ℕ) +
        (2⁻¹ : ℝ≥0) • Measure.dirac (![1, 1] : Fin 2 → ℕ)).real {![1, 1]} = 1 / 2 := by
      simp [measureReal_def]
    have hm02 : ((2⁻¹ : ℝ≥0) • Measure.dirac (![2, 0] : Fin 2 → ℕ) +
        (2⁻¹ : ℝ≥0) • Measure.dirac (![1, 1] : Fin 2 → ℕ)).real {![0, 2]} = 0 := by
      simp [measureReal_def]
    rw [hm20, hm11, hm02]; ring
  have hpos20 : 0 < ∑ i : Fin 2, (![2, 0] : Fin 2 → ℕ) i := by simp [Fin.sum_univ_two]
  have hpos11 : 0 < ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i := by simp [Fin.sum_univ_two]
  have hM00 : M.real {![0, 0]} = 5 / 8 := by
    rw [hM_eval, hc00, urnWithReplacementMeasure_real_singleton hpos20,
      urnWithReplacementMeasure_real_singleton hpos11, multinomial_fin2_20]
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two]
  have hM01 : M.real {![0, 1]} = 1 / 8 := by
    rw [hM_eval, hc01, urnWithReplacementMeasure_real_singleton hpos20,
      urnWithReplacementMeasure_real_singleton hpos11, multinomial_fin2_11]
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two]
  have hM10 : M.real {![1, 0]} = 1 / 8 := by
    rw [hM_eval, hc10, urnWithReplacementMeasure_real_singleton hpos20,
      urnWithReplacementMeasure_real_singleton hpos11, multinomial_fin2_11]
    norm_num [Fin.sum_univ_two, Fin.prod_univ_two]
  have hP00 : P.real {![0, 0]} = 1 / 2 := by simp [P, measureReal_def]
  have hP01 : P.real {![0, 1]} = 1 / 4 := by simp [P, measureReal_def]
  have hP10 : P.real {![1, 0]} = 1 / 4 := by simp [P, measureReal_def]
  have hP11 : P.real {![1, 1]} = 0 := by simp [P, measureReal_def]
  have hkl_ne_top : klDiv P M ≠ ∞ := by
    simpa only [prefixLaw_coordFin2] using
      klDiv_prefixLaw_iidMixture_ne_top (P := P) (X := coordFin2) le_rfl hexch
        (fun i ↦ (hXmeas i.val).aemeasurable)
  have hac : P ≪ M := (klDiv_ne_top_iff.mp hkl_ne_top).1
  have huniv : (Finset.univ : Finset (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
    ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h0 : z 0 = 0 ∨ z 0 = 1 := by generalize z 0 = u; fin_cases u <;> decide
    have h1 : z 1 = 0 ∨ z 1 = 1 := by generalize z 1 = v; fin_cases v <;> decide
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; funext i; fin_cases i <;> simp [h0, h1]
    · right; left; funext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; funext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; funext i; fin_cases i <;> simp [h0, h1]
  have hkl_val : (klDiv P M).toReal = Real.log (4 / 5) / 2 + Real.log 2 / 2 := by
    let _ : IsProbabilityMeasure M :=
      isProbabilityMeasure_iidMixtureMeasure 2 (empiricalTypeLaw P)
    let _ : P.HaveLebesgueDecomposition M := Measure.haveLebesgueDecomposition_of_sigmaFinite P M
    rw [toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ]),
      integral_fintype Integrable.of_finite, huniv]
    have h1 : (![0, 0] : Fin 2 → Fin 2) ∉ ({![0, 1], ![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 2)) :=
      by decide
    have h2 : (![0, 1] : Fin 2 → Fin 2) ∉ ({![1, 0], ![1, 1]} : Finset (Fin 2 → Fin 2)) := by decide
    have h3 : (![1, 0] : Fin 2 → Fin 2) ∉ ({![1, 1]} : Finset (Fin 2 → Fin 2)) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    have hllr (z : Fin 2 → Fin 2) (hMz : M.real {z} ≠ 0) :
        llr P M z = Real.log (P.real {z} / M.real {z}) :=
      Measure.llr_eq_log_real_div_real_singleton P M z
        (fun h0 ↦ hMz (by simp [measureReal_def, h0])) (measure_ne_top M _)
    simp only [smul_eq_mul]
    rw [hllr ![0, 0] (by rw [hM00]; norm_num), hllr ![0, 1] (by rw [hM01]; norm_num),
      hllr ![1, 0] (by rw [hM10]; norm_num), hP00, hP01, hP10, hP11, hM00, hM01, hM10]
    norm_num; ring
  refine ⟨P, inferInstance, coordFin2, hXmeas, hexch, ?_, ?_⟩
  · rw [prefixLaw_coordFin2, hkl_val,
      show Real.log (4 / 5) / 2 + Real.log 2 / 2 = Real.log (8 / 5) / 2 by
        rw [← add_div, ← Real.log_mul (by norm_num) (by norm_num)]; norm_num]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  · rw [prefixLaw_coordFin2, hkl_val, hsum_rhs]
    linarith [Real.log_neg (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (4 / 5 : ℝ) < 1)]

end SharpnessWitnesses

end Papers.arxiv_2404_06632
