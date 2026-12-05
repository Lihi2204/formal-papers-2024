module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ottmar Cronie, "New density/likelihood
   representations for Gibbs models based on generating functionals of point processes",
   arXiv:2406.07075, https://arxiv.org/abs/2406.07075. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.ContinuumGibbs.Basic
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import TauCeti.Probability.RandomMeasure.LaplaceFunctional

import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Generating Functionals and Void Probabilities of Point Processes

Formalization of Section 2.1.1 of Ottmar Cronie, *New
density/likelihood representations for Gibbs models based on generating functionals of point
processes*, arXiv:2406.07075v1, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_07075.IsGenFunTest`, `Papers.arxiv_2406_07075.genFunLogNeg`,
  `Papers.arxiv_2406_07075.generatingFunctional`,
  `Papers.arxiv_2406_07075.generatingFunctionalReal`,
  `Papers.arxiv_2406_07075.expNeg_lintegral_genFunLogNeg_eq_prod`,
  `Papers.arxiv_2406_07075.generatingFunctional_eq_lintegral_prod`,
  `Papers.arxiv_2406_07075.generatingFunctionalReal_eq_integral_prod`.
- `Papers.arxiv_2406_07075.voidProbConfig`,
  `Papers.arxiv_2406_07075.voidProbConfig_eq_voidProb`,
  `Papers.arxiv_2406_07075.voidProbConfig_eq_generatingFunctional`,
  `Papers.arxiv_2406_07075.generatingFunctional_poisson`,
  `Papers.arxiv_2406_07075.generatingFunctional_poisson_withDensity`,
  `Papers.arxiv_2406_07075.voidProbConfig_poisson`,
  `Papers.arxiv_2406_07075.voidProbConfig_poisson_withDensity`.

## Source correspondence

- `main.tex` §2.1.1 (lines 292–307):
  - `IsGenFunTest`, `genFunLogNeg`, `generatingFunctional`, `generatingFunctionalReal`,
    `generatingFunctional_eq_lintegral_prod`, `generatingFunctionalReal_eq_integral_prod`,
    `voidProbConfig`, `voidProbConfig_eq_voidProb`, `voidProbConfig_eq_generatingFunctional`,
    `generatingFunctional_poisson`, `voidProbConfig_poisson`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_07075

/-! ### Section 2.1.1: Generating functionals and void probabilities -/

section GeneratingFunctionals

/-- A test function `f : S → ℝ` belongs to the generating-functional test class `V(S)` if it is
measurable, takes values in `[0, 1]`, and `1 - f` has bounded support. -/
def IsGenFunTest {S : Type*} [Bornology S] [MeasurableSpace S] (f : S → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    Bornology.IsBounded (Function.support fun x ↦ 1 - f x)

/-- Defining equation for `IsGenFunTest`. -/
theorem isGenFunTest_def {S : Type*} [Bornology S] [MeasurableSpace S] (f : S → ℝ) :
    IsGenFunTest f ↔ Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      Bornology.IsBounded (Function.support fun x ↦ 1 - f x) := Iff.rfl

/-- Equivalence characterization for `IsGenFunTest`. -/
@[grind =]
theorem isGenFunTest_iff {S : Type*} [Bornology S] [MeasurableSpace S] {f : S → ℝ} :
    IsGenFunTest f ↔ Measurable f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      Bornology.IsBounded (Function.support fun x ↦ 1 - f x) := Iff.rfl

/-- The constant function `1` is a generating-functional test function. -/
theorem isGenFunTest_const_one {S : Type*} [Bornology S] [MeasurableSpace S] :
    IsGenFunTest (fun _ : S ↦ (1 : ℝ)) :=
  ⟨measurable_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩, by simp⟩

/-- For a bounded measurable set `B`, `x ↦ 1 - B.indicator 1 x` belongs to `V(S)`. -/
theorem isGenFunTest_one_sub_indicator {S : Type*} [Bornology S] [MeasurableSpace S] {B : Set S}
    (hBb : Bornology.IsBounded B) (hBm : MeasurableSet B) :
    IsGenFunTest (fun x ↦ 1 - B.indicator (1 : S → ℝ) x) := by
  refine ⟨measurable_const.sub (measurable_one.indicator hBm), fun x ↦ ?_,
    hBb.subset fun x hx ↦ ?_⟩
  · by_cases hx : x ∈ B <;> simp [hx]
  · simp only [Function.mem_support, sub_sub_cancel, ne_eq] at hx
    by_contra hxB; exact hx (indicator_of_notMem hxB _)

/-- Extended-nonnegative log-transform `genFunLogNeg f x = -log (f x)` (with value `⊤` when
`f x ≤ 0`), used to realize the generating functional as a Laplace functional. -/
def genFunLogNeg {S : Type*} (f : S → ℝ) (x : S) : ℝ≥0∞ :=
  if f x ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (f x))

/-- Defining equation for `genFunLogNeg`. -/
theorem genFunLogNeg_def {S : Type*} (f : S → ℝ) (x : S) :
    genFunLogNeg f x = if f x ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (f x)) := (rfl)

/-- Measurability of `genFunLogNeg f` whenever `f : S → ℝ` is measurable. -/
@[fun_prop]
theorem measurable_genFunLogNeg {S : Type*} [MeasurableSpace S] {f : S → ℝ} (hf : Measurable f) :
    Measurable (genFunLogNeg f) := by
  have heq : genFunLogNeg f = {x : S | f x ≤ 0}.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) +
      {x : S | 0 < f x}.indicator (fun x ↦ ENNReal.ofReal (-Real.log (f x))) := by
    ext x; by_cases hx : f x ≤ 0
    · have hnot : ¬ (0 < f x) := not_lt.mpr hx; simp [genFunLogNeg_def, hx, hnot]
    · have hpos : 0 < f x := lt_of_not_ge hx; simp [genFunLogNeg_def, hx, hpos]
  rw [heq]; exact (measurable_const.indicator (measurableSet_le hf measurable_const)).add
    ((ENNReal.measurable_ofReal.comp (Real.measurable_log.comp hf).neg).indicator
      (measurableSet_lt measurable_const hf))

/-- `genFunLogNeg f x = 0` whenever `f x = 1`. -/
@[simp, grind =]
theorem genFunLogNeg_of_eq_one {S : Type*} {f : S → ℝ} {x : S} (hx : f x = 1) :
    genFunLogNeg f x = 0 := by simp [genFunLogNeg_def, hx]

/-- `ENNReal.expNeg (genFunLogNeg f x) = ENNReal.ofReal (f x)` whenever `0 ≤ f x ≤ 1`. -/
theorem expNeg_genFunLogNeg {S : Type*} {f : S → ℝ} {x : S} (hf0 : 0 ≤ f x) (hf1 : f x ≤ 1) :
    (ENNReal.expNeg (genFunLogNeg f x) : ℝ≥0∞) = ENNReal.ofReal (f x) := by
  by_cases hx : f x ≤ 0
  · simp [genFunLogNeg_def, le_antisymm hx hf0]
  · have hpos : 0 < f x := lt_of_not_ge hx
    rw [genFunLogNeg_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx), ENNReal.ofReal,
      ENNReal.expNeg_coe, ENNReal.ofReal]
    congr 1; apply NNReal.coe_injective
    simp [Real.coe_toNNReal _ (neg_nonneg.mpr (Real.log_nonpos hf0 hf1)),
      Real.coe_toNNReal _ hf0, Real.exp_log hpos]

/-- `1 - ENNReal.expNeg (genFunLogNeg f x) = ENNReal.ofReal (1 - f x)` when `0 ≤ f x ≤ 1`. -/
theorem one_sub_expNeg_genFunLogNeg {S : Type*} {f : S → ℝ} {x : S} (hf0 : 0 ≤ f x)
    (hf1 : f x ≤ 1) :
    1 - (ENNReal.expNeg (genFunLogNeg f x) : ℝ≥0∞) = ENNReal.ofReal (1 - f x) := by
  rw [expNeg_genFunLogNeg hf0 hf1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hf0]

/-- The probability generating functional `G(f) = ∫⁻ ω, exp(-∫ genFunLogNeg f dω) ∂P` of a
configuration measure `P` on `PointConfig S`. -/
def generatingFunctional {S : Type*} [Bornology S] [MeasurableSpace S]
    (P : Measure (PointConfig S)) (f : S → ℝ) : ℝ≥0∞ :=
  P.laplaceFunctional PointConfig.toMeasure (genFunLogNeg f)

/-- Defining equation for `generatingFunctional`. -/
theorem generatingFunctional_def {S : Type*} [Bornology S] [MeasurableSpace S]
    (P : Measure (PointConfig S)) (f : S → ℝ) :
    generatingFunctional P f = P.laplaceFunctional PointConfig.toMeasure (genFunLogNeg f) := (rfl)

/-- Real-valued probability generating functional `(generatingFunctional P f).toReal`. -/
def generatingFunctionalReal {S : Type*} [Bornology S] [MeasurableSpace S]
    (P : Measure (PointConfig S)) (f : S → ℝ) : ℝ := (generatingFunctional P f).toReal

/-- Defining equation for `generatingFunctionalReal`. -/
theorem generatingFunctionalReal_def {S : Type*} [Bornology S] [MeasurableSpace S]
    (P : Measure (PointConfig S)) (f : S → ℝ) :
    generatingFunctionalReal P f = (generatingFunctional P f).toReal := (rfl)

/-- `generatingFunctional P f` is bounded by `P univ`. -/
theorem generatingFunctional_le_univ {S : Type*} [Bornology S] [MeasurableSpace S]
    (P : Measure (PointConfig S)) (f : S → ℝ) : generatingFunctional P f ≤ P univ :=
  P.laplaceFunctional_le PointConfig.toMeasure (genFunLogNeg f)

/-- For a probability measure `P`, `generatingFunctional P f ≤ 1`. -/
theorem generatingFunctional_le_one {S : Type*} [Bornology S] [MeasurableSpace S]
    (P : Measure (PointConfig S)) [IsProbabilityMeasure P] (f : S → ℝ) :
    generatingFunctional P f ≤ 1 := (generatingFunctional_le_univ P f).trans_eq measure_univ

private lemma expNeg_lintegral_genFunLogNeg_eq_prod_aux {S : Type*} [Bornology S]
    [MeasurableSpace S] (ω : PointConfig S) {f : S → ℝ}
    (hf_supp : Bornology.IsBounded (Function.support fun x ↦ 1 - f x))
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hlint : ∫⁻ x, genFunLogNeg f x ∂ω.toMeasure = ∑' x : ω.pts, genFunLogNeg f x.1) :
    (ENNReal.expNeg (∫⁻ x, genFunLogNeg f x ∂ω.toMeasure) : ℝ≥0∞) =
      ENNReal.ofReal (∏ x ∈ (ω.finite_inter hf_supp).toFinset, f x) := by
  classical
  let s : Finset S := (ω.finite_inter hf_supp).toFinset
  have htsum_eq : (∑' x : ω.pts, genFunLogNeg f x.1) = ∑ x ∈ s, genFunLogNeg f x := by
    rw [tsum_subtype ω.pts (genFunLogNeg f),
      tsum_eq_sum (s := s) (f := ω.pts.indicator (genFunLogNeg f))]
    · exact Finset.sum_congr rfl fun x hx ↦
        indicator_of_mem ((ω.finite_inter hf_supp).mem_toFinset.mp hx).1 (genFunLogNeg f)
    · intro x hx; by_cases hxω : x ∈ ω.pts
      · have hxn : x ∉ Function.support (fun y ↦ 1 - f y) := fun hsupp ↦
          hx ((ω.finite_inter hf_supp).mem_toFinset.mpr ⟨hxω, hsupp⟩)
        simp only [Function.mem_support, not_not, sub_eq_zero] at hxn
        rw [indicator_of_mem hxω, genFunLogNeg_of_eq_one hxn.symm]
      · rw [indicator_of_notMem hxω]
  rw [hlint, htsum_eq, ENNReal.expNeg_sum, ENNReal.ofNNReal_finsetProd,
    show (∏ x ∈ s, (ENNReal.expNeg (genFunLogNeg f x) : ℝ≥0∞)) =
      ∏ x ∈ s, ENNReal.ofReal (f x) from
      Finset.prod_congr rfl fun x _ ↦ expNeg_genFunLogNeg (hf01 x).1 (hf01 x).2]
  exact (ENNReal.ofReal_prod_of_nonneg fun x _ ↦ (hf01 x).1).symm

/-- For a measurable `f : S → ℝ` taking values in `[0, 1]` such that `1 - f` has bounded support,
`exp(-∫ genFunLogNeg f dω.toMeasure)` equals `∏_{x ∈ ω ∩ supp(1 - f)} f(x)`. -/
theorem expNeg_lintegral_genFunLogNeg_eq_prod_of_measurable {S : Type*} [Bornology S]
    [MeasurableSpace S] (ω : PointConfig S) {f : S → ℝ} (hf_meas : Measurable f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_supp : Bornology.IsBounded (Function.support fun x ↦ 1 - f x)) :
    (ENNReal.expNeg (∫⁻ x, genFunLogNeg f x ∂ω.toMeasure) : ℝ≥0∞) =
      ENNReal.ofReal (∏ x ∈ (ω.finite_inter hf_supp).toFinset, f x) :=
  expNeg_lintegral_genFunLogNeg_eq_prod_aux ω hf_supp hf01
    (ω.lintegral_toMeasure (measurable_genFunLogNeg hf_meas))

/-- On a space with measurable singletons, `exp(-∫ genFunLogNeg f dω.toMeasure)` equals
`∏_{x ∈ ω ∩ supp(1 - f)} f(x)` for any `f : S → ℝ` with `0 ≤ f ≤ 1` and bounded
`supp(1 - f)`. -/
theorem expNeg_lintegral_genFunLogNeg_eq_prod {S : Type*} [Bornology S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ω : PointConfig S) {f : S → ℝ} (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_supp : Bornology.IsBounded (Function.support fun x ↦ 1 - f x)) :
    (ENNReal.expNeg (∫⁻ x, genFunLogNeg f x ∂ω.toMeasure) : ℝ≥0∞) =
      ENNReal.ofReal (∏ x ∈ (ω.finite_inter hf_supp).toFinset, f x) := by
  refine expNeg_lintegral_genFunLogNeg_eq_prod_aux ω hf_supp hf01 ?_
  rw [PointConfig.toMeasure_def, lintegral_sum_measure]
  exact tsum_congr fun x ↦ lintegral_dirac x.1 (genFunLogNeg f)

/-- Extended-nonnegative product formula for the probability generating functional `G(f)` for
`f ∈ V(S)`. -/
theorem generatingFunctional_eq_lintegral_prod {S : Type*} [Bornology S] [MeasurableSpace S]
    (P : Measure (PointConfig S)) {f : S → ℝ} (hf : IsGenFunTest f) :
    generatingFunctional P f = ∫⁻ ω, ENNReal.ofReal
      (∏ x ∈ (ω.finite_inter (isGenFunTest_def f |>.mp hf).2.2).toFinset, f x) ∂P := by
  rw [isGenFunTest_def] at hf; rw [generatingFunctional_def, Measure.laplaceFunctional_def]
  exact lintegral_congr fun ω ↦
    expNeg_lintegral_genFunLogNeg_eq_prod_of_measurable ω hf.1 hf.2.1 hf.2.2

/-- Real expectation product formula `G(f) = E[∏_{x ∈ X} f(x)]` for `f ∈ V(S)`. -/
theorem generatingFunctionalReal_eq_integral_prod {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (P : Measure (PointConfig S))
    {f : S → ℝ} (hf : IsGenFunTest f) :
    generatingFunctionalReal P f =
      ∫ ω, ∏ x ∈ (ω.finite_inter (isGenFunTest_def f |>.mp hf).2.2).toFinset, f x ∂P := by
  have hf' := (isGenFunTest_def f).mp hf
  rw [generatingFunctionalReal_def, generatingFunctional_def, Measure.laplaceFunctional_def,
    ← integral_toReal (Measure.measurable_expNeg_lintegral PointConfig.measurable_toMeasure
      (measurable_genFunLogNeg hf'.1)).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only
  rw [expNeg_lintegral_genFunLogNeg_eq_prod_of_measurable ω hf'.1 hf'.2.1 hf'.2.2,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun x _ ↦ (hf'.2.1 x).1)]

/-- The void probability `V(B) = P {ω | ω.pts ∩ B = ∅}` of a configuration law `P` on `B`. -/
def voidProbConfig {S : Type*} [Bornology S] [MeasurableSpace S]
    (P : Measure (PointConfig S)) (B : Set S) : ℝ≥0∞ :=
  P {ω : PointConfig S | ω.pts ∩ B = ∅}

/-- Defining equation for `voidProbConfig`. -/
theorem voidProbConfig_def {S : Type*} [Bornology S] [MeasurableSpace S]
    (P : Measure (PointConfig S)) (B : Set S) :
    voidProbConfig P B = P {ω : PointConfig S | ω.pts ∩ B = ∅} := (rfl)

/-- On any measurable set `B`, `voidProbConfig P B` equals `P.voidProb PointConfig.toMeasure B`.
-/
theorem voidProbConfig_eq_voidProb {S : Type*} [Bornology S] [MeasurableSpace S]
    (P : Measure (PointConfig S)) {B : Set S} (hB : MeasurableSet B) :
    voidProbConfig P B = P.voidProb PointConfig.toMeasure B := by
  rw [voidProbConfig_def, Measure.voidProb_def]; congr 1; ext ω
  rw [mem_ofPred_eq, mem_ofPred_eq, ω.toMeasure_apply hB, ENat.toENNReal_eq_zero,
    Set.encard_eq_zero]

/-- Void probability expressed via the generating functional: `V(B) = G(1 - 1_B)`. -/
theorem voidProbConfig_eq_generatingFunctional {S : Type*} [PseudoMetricSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (P : Measure (PointConfig S))
    {B : Set S} (hB : MeasurableSet B) :
    voidProbConfig P B = generatingFunctional P (fun x ↦ 1 - B.indicator (1 : S → ℝ) x) := by
  rw [voidProbConfig_eq_voidProb P hB,
    Measure.voidProb_eq_laplaceFunctional_indicator_top PointConfig.measurable_toMeasure hB,
    generatingFunctional_def]
  congr 1; ext x; by_cases hx : x ∈ B <;> simp [genFunLogNeg_def, hx]

/-- Generating functional of a Poisson point process on `PointConfig S` with intensity `Λ`:
`G(f) = exp(-∫ (1 - f) dΛ)`. -/
theorem generatingFunctional_poisson {S : Type*} [Bornology S] [MeasurableSpace S]
    {P : Measure (PointConfig S)} {Λ : Measure S}
    (hP : IsPoissonRandomMeasure P PointConfig.toMeasure Λ)
    {f : S → ℝ} (hf_meas : Measurable f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    generatingFunctional P f = expNegENNReal (∫⁻ x, ENNReal.ofReal (1 - f x) ∂Λ) := by
  rw [generatingFunctional_def, hP.laplaceFunctional_eq_expNeg (measurable_genFunLogNeg hf_meas),
    expNegENNReal_def]
  congr 2; exact lintegral_congr fun x ↦ one_sub_expNeg_genFunLogNeg (hf01 x).1 (hf01 x).2

/-- Generating functional of a Poisson point process with intensity `ν.withDensity ρ`:
`G(f) = exp(-∫ (1 - f(u)) ρ(u) dν(u))`. -/
theorem generatingFunctional_poisson_withDensity {S : Type*} [Bornology S] [MeasurableSpace S]
    {P : Measure (PointConfig S)} {ν : Measure S} {ρ : S → ℝ≥0∞} (hρ : Measurable ρ)
    (hP : IsPoissonRandomMeasure P PointConfig.toMeasure (ν.withDensity ρ))
    {f : S → ℝ} (hf_meas : Measurable f) (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    generatingFunctional P f = expNegENNReal (∫⁻ x, ENNReal.ofReal (1 - f x) * ρ x ∂ν) := by
  rw [generatingFunctional_poisson hP hf_meas hf01,
    lintegral_withDensity_eq_lintegral_mul ν hρ (g := fun x ↦ ENNReal.ofReal (1 - f x))
      (ENNReal.measurable_ofReal.comp (measurable_const.sub hf_meas))]
  congr 2; ext x; simp [mul_comm]

/-- Void probability of a Poisson point process on `PointConfig S`: `V(B) = exp(-Λ(B))`. -/
theorem voidProbConfig_poisson {S : Type*} [Bornology S] [MeasurableSpace S]
    {P : Measure (PointConfig S)} {Λ : Measure S}
    (hP : IsPoissonRandomMeasure P PointConfig.toMeasure Λ) {B : Set S} (hB : MeasurableSet B) :
    voidProbConfig P B = expNegENNReal (Λ B) := by
  rw [voidProbConfig_eq_voidProb P hB, hP.voidProb_eq hB, expNegENNReal_def]

/-- Void probability of a Poisson point process with intensity `ν.withDensity ρ`:
`V(B) = exp(-∫_B ρ(u) dν(u))`. -/
theorem voidProbConfig_poisson_withDensity {S : Type*} [Bornology S] [MeasurableSpace S]
    {P : Measure (PointConfig S)} {ν : Measure S} {ρ : S → ℝ≥0∞}
    (hP : IsPoissonRandomMeasure P PointConfig.toMeasure (ν.withDensity ρ))
    {B : Set S} (hB : MeasurableSet B) :
    voidProbConfig P B = expNegENNReal (∫⁻ x in B, ρ x ∂ν) := by
  rw [voidProbConfig_poisson hP hB, withDensity_apply _ hB]

end GeneratingFunctionals

end Papers.arxiv_2406_07075
