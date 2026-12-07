module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lakshman Mahto, "Introduction to
   probability and statistics: a computational framework of randomness", arXiv:2401.08622 (v2),
   https://arxiv.org/abs/2401.08622. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08622.JointDiscreteMoments
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.ConditionalProbability
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Discrete Expectation, Moments, Conditioning, and Derived PMFs

Formalizes `dist.tex` (lines 950–1271) under standard Lean axioms:
- discrete expectation (`discrete_integral_eq_tsum`), law of the unconscious statistician
  (`discrete_lotus`), variance (`discrete_variance_formulas`), and covariance
  (`discrete_covariance_formulas`);
- independent product expectations (`discrete_indepFun_integral_mul`,
  `discrete_indepFun_integral_comp_mul`), the `Unif{-1, 0, 1}` uncorrelated-but-dependent
  counterexample (`unifNegOneZeroOne_cov_zero_dependent`), and positive correlation of `X` with
  `X ^ 2` for nonnegative non-constant random variables (`nonneg_nonconst_cov_sq_pos`);
- hiring-women hypergeometric moments (`hiring_women_hypergeometric_moments`) and classical
  discrete moments for Bernoulli, Binomial, trial-count Geometric, and Poisson laws
  (`classical_discrete_moments`);
- conditional expectation given an event (`condExpectationEvent`, `condExpectationEvent_def`,
  `condExpectationEvent_apply`, `condExpectationEvent_eq_integral`) or random variable
  (`condExpectationRV`, `condExpectationRV_def`, `condExpectationRV_apply`,
  `condExpectationRV_ae_eq_condExp`), law of iterated expectation
  (`discrete_law_of_iterated_expectation`), linearity (`discrete_expectation_linear_combo`),
  first-6 fair die rolls (`firstSix_die_moments`), and spaghetti bowl expected loops on
  `TauCeti.PerfectMatching` (`loopCount`, `spaghetti_bowl_expected_loops`);
- discrete total probability (`discrete_total_probability_rv`) and derived independent PMFs for
  sums, quotients, and products (`derivedPMF_add_indep`, `derivedPMF_div_indep`,
  `derivedPMF_mul_indep`).

Also proves errata for printed formulas in `dist.tex:1004-1008` (`t = 0`),
`dist.tex:1181` (missing `P(B₁)` factor), `dist.tex:1200, 1202` (remaining noodles and ends),
and `dist.tex:1228-1254` (`Y / X` and `X * Y` when `P(X = 0) > 0`).
-/

public section

namespace Papers.arxiv_2401_08622

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Nat NNReal ProbabilityTheory Topology unitInterval

/-! ### 1. Discrete Expectation, LOTUS, Variance, and Covariance -/

section DiscreteExpectation

private lemma measurable_indicator_of_countable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Set α} (hS : S.Countable) (g : α → ℝ) :
    Measurable (S.indicator g) := by
  intro t _
  by_cases h0 : (0 : ℝ) ∈ t
  · have hpre : S.indicator g ⁻¹' t = (S ∩ g ⁻¹' t) ∪ Sᶜ := by
      ext x; by_cases hx : x ∈ S <;> simp [hx, h0]
    rw [hpre]
    exact (hS.mono Set.inter_subset_left).measurableSet.union hS.measurableSet.compl
  · have hpre : S.indicator g ⁻¹' t = S ∩ g ⁻¹' t := by
      ext x; by_cases hx : x ∈ S <;> simp [hx, h0]
    rw [hpre]
    exact (hS.mono Set.inter_subset_left).measurableSet

private lemma discrete_lotus_hasSum {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure Ω} {X : Ω → α}
    (hX : AEMeasurable X P) {g : α → ℝ} {SX : Set α} (hSX : SX.Countable)
    (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX) (hg : Integrable (fun ω ↦ g (X ω)) P) :
    HasSum (fun x : SX ↦ g x.1 * (P.map X).real {x.1}) (∫ ω, g (X ω) ∂P) := by
  have : Countable SX := hSX.to_subtype
  let g' : α → ℝ := SX.indicator g
  have hm_g' : Measurable g' := measurable_indicator_of_countable hSX g
  have h_ae : (fun ω ↦ g' (X ω)) =ᵐ[P] fun ω ↦ g (X ω) := by
    filter_upwards [hsuppX] with ω hω
    exact Set.indicator_of_mem hω g
  have hg'_intP : Integrable (fun ω ↦ g' (X ω)) P := hg.congr h_ae.symm
  have hg'_intMap : Integrable g' (P.map X) :=
    (integrable_map_measure hm_g'.aestronglyMeasurable hX).2 hg'_intP
  have h_int_eq : ∫ ω, g (X ω) ∂P = ∫ x in SX, g' x ∂(P.map X) := by
    rw [← integral_congr_ae h_ae, ← integral_map hX hm_g'.aestronglyMeasurable,
      ← integral_indicator hSX.measurableSet]
    congr 1; ext x; by_cases hx : x ∈ SX <;> simp [g', hx]
  let ν : Measure SX := Measure.comap Subtype.val (P.map X)
  have h_comap_eq : ∫ x in SX, g' x ∂(P.map X) = ∫ x : SX, g' x.1 ∂ν := by
    rw [integral_subtype_comap hSX.measurableSet]
  have h_int_ν : Integrable (fun x : SX ↦ g' x.1) ν := by
    have hg'On : IntegrableOn g' SX (P.map X) := hg'_intMap.integrableOn
    rw [IntegrableOn, ← map_comap_subtype_coe hSX.measurableSet] at hg'On
    exact (integrable_map_measure hm_g'.aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mp hg'On
  have h_sum_dirac : Measure.sum (fun x : SX ↦ ν {x} • Measure.dirac x) = ν :=
    Measure.sum_smul_dirac ν
  have h_int_sum : Integrable (fun x : SX ↦ g' x.1)
      (Measure.sum (fun x : SX ↦ ν {x} • Measure.dirac x)) := by
    rwa [h_sum_dirac]
  have hs := hasSum_integral_measure h_int_sum
  rw [h_sum_dirac, ← h_comap_eq, ← h_int_eq] at hs
  refine hs.congr_fun fun x ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def,
    Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun s hs' ↦ MeasurableSet.subtype_image hSX.measurableSet hs') _ (measurableSet_singleton x)]
  simp only [Set.image_singleton, ← measureReal_def, Set.indicator_of_mem x.2, mul_comm, g']

/-- Discrete expectation and LOTUS (`dist.tex:951-964`). -/
theorem discrete_lotus {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α}
    (hX : AEMeasurable X P) {g : α → ℝ} {SX : Set α} (hSX : SX.Countable)
    (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX) {SY : Set ℝ} (hSY : SY.Countable)
    (hsuppY : ∀ᵐ ω ∂P, g (X ω) ∈ SY) (hg : Integrable (fun ω ↦ g (X ω)) P) :
    HasSum (fun x : SX ↦ g x.1 * (P.map X).real {x.1}) (∫ ω, g (X ω) ∂P) ∧
      (∫ ω, g (X ω) ∂P = ∑' y : SY, y.1 * (P.map (fun ω ↦ g (X ω))).real {y.1}) ∧
      (∫ ω, g (X ω) ∂P =
        ∑' y : SY, y.1 * ∑' x : ↥(SX ∩ g ⁻¹' {y.1}), (P.map X).real {x.1}) ∧
      (∫ ω, g (X ω) ∂P = ∑' x : SX, g x.1 * (P.map X).real {x.1}) := by
  have hHasSumX := discrete_lotus_hasSum hX hSX hsuppX hg
  have htsumX : ∫ ω, g (X ω) ∂P = ∑' x : SX, g x.1 * (P.map X).real {x.1} :=
    hHasSumX.tsum_eq.symm
  have hY_ae : AEMeasurable (fun ω ↦ g (X ω)) P := hg.aestronglyMeasurable.aemeasurable
  have hHasSumY : HasSum (fun y : SY ↦ y.1 * (P.map (fun ω ↦ g (X ω))).real {y.1})
      (∫ ω, g (X ω) ∂P) := by
    have h := discrete_lotus_hasSum (X := fun ω ↦ g (X ω)) hY_ae hSY hsuppY (g := id)
      (by simpa using hg)
    simpa only [id_eq] using h
  have hpmf_fib : ∀ y : ℝ, (P.map (fun ω ↦ g (X ω))).real {y} =
      ∑' x : ↥(SX ∩ g ⁻¹' {y}), (P.map X).real {x.1} := fun y ↦ by
    have hS' : (SX ∩ g ⁻¹' {y}).Countable := hSX.mono Set.inter_subset_left
    have hP_eq : P ((fun ω ↦ g (X ω)) ⁻¹' {y}) = P (X ⁻¹' (SX ∩ g ⁻¹' {y})) := by
      have hsub : P ((fun ω ↦ g (X ω)) ⁻¹' {y} ∩ (X ⁻¹' SX)ᶜ) = 0 :=
        measure_mono_null Set.inter_subset_right (ae_iff.mp hsuppX)
      have h1 : P ((fun ω ↦ g (X ω)) ⁻¹' {y}) =
          P ((fun ω ↦ g (X ω)) ⁻¹' {y} ∩ X ⁻¹' SX) := by
        have hm2 : NullMeasurableSet (X ⁻¹' SX) P := hX.nullMeasurable hSX.measurableSet
        rw [← measure_inter_add_sdiff₀ ((fun ω ↦ g (X ω)) ⁻¹' {y}) hm2,
          show (fun ω ↦ g (X ω)) ⁻¹' {y} \ X ⁻¹' SX =
            (fun ω ↦ g (X ω)) ⁻¹' {y} ∩ (X ⁻¹' SX)ᶜ from rfl, hsub, add_zero]
      rw [h1]
      congr 1; ext ω; simp [Set.inter_comm]
    have hmap_sub : (P.map X) (SX ∩ g ⁻¹' {y}) = P (X ⁻¹' (SX ∩ g ⁻¹' {y})) :=
      Measure.map_apply_of_aemeasurable hX hS'.measurableSet
    have hpre := tsum_measure_preimage_singleton (μ := P.map X) (f := id) hS'
      (fun z _ ↦ measurableSet_singleton z)
    simp only [Set.preimage_id, hmap_sub, ← hP_eq] at hpre
    have hfin := ENNReal.hasSum_toReal (f := fun x : ↥(SX ∩ g ⁻¹' {y}) ↦ (P.map X) {x.1})
      (by rw [hpre]; exact measure_ne_top _ _)
    rw [← ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), hpre,
      ← Measure.map_apply_of_aemeasurable hY_ae (measurableSet_singleton y),
      ← measureReal_def] at hfin
    simpa [measureReal_def] using hfin.tsum_eq.symm
  refine ⟨hHasSumX, hHasSumY.tsum_eq.symm, ?_, htsumX⟩
  rw [hHasSumY.tsum_eq.symm]
  exact tsum_congr fun y ↦ by rw [hpmf_fib y.1]

/-- Expectation of a discrete real-valued random variable as a `tsum` over countable support. -/
theorem discrete_integral_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hInt : Integrable X P)
    {S : Set ℝ} (hS : S.Countable) (hsupp : ∀ᵐ ω ∂P, X ω ∈ S) :
    HasSum (fun x : S ↦ x.1 * (P.map X).real {x.1}) (∫ ω, X ω ∂P) ∧
      ∫ ω, X ω ∂P = ∑' x : S, x.1 * (P.map X).real {x.1} :=
  ⟨discrete_lotus_hasSum (g := id) hX hS hsupp hInt,
    (discrete_lotus_hasSum (g := id) hX hS hsupp hInt).tsum_eq.symm⟩

/-- Variance of a discrete random variable (`dist.tex:968-974`). -/
theorem discrete_variance_formulas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) {S : Set ℝ} (hS : S.Countable)
    (hsupp : ∀ᵐ ω ∂P, X ω ∈ S) :
    Var[X; P] = ∫ ω, (X ω - P[X]) ^ 2 ∂P ∧
      Var[X; P] = P[fun ω ↦ X ω ^ 2] - P[X] ^ 2 ∧
      Var[X; P] = ∑' x : S, (x.1 - P[X]) ^ 2 * (P.map X).real {x.1} ∧
      Var[X; P] = (∑' x : S, x.1 ^ 2 * (P.map X).real {x.1}) -
        (∑' x : S, x.1 * (P.map X).real {x.1}) ^ 2 := by
  have h1 : Integrable X P := hX.integrable one_le_two
  have h2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq
  have hsub_int : Integrable (fun ω ↦ (X ω - P[X]) ^ 2) P := by
    convert (h2.sub ((h1.mul_const P[X]).const_mul 2)).add (integrable_const (P[X] ^ 2)) using 1
    ext ω; dsimp; ring
  have hvar1 : Var[X; P] = ∫ ω, (X ω - P[X]) ^ 2 ∂P := variance_eq_integral hX.aemeasurable
  have hvar2 : Var[X; P] = P[fun ω ↦ X ω ^ 2] - P[X] ^ 2 := variance_eq_sub hX
  have hts1 := (discrete_lotus_hasSum (g := fun x : ℝ ↦ (x - P[X]) ^ 2)
    hX.aemeasurable hS hsupp hsub_int).tsum_eq.symm
  have hts2 := (discrete_lotus_hasSum (g := fun x : ℝ ↦ x ^ 2)
    hX.aemeasurable hS hsupp h2).tsum_eq.symm
  have htsX := (discrete_integral_eq_tsum hX.aemeasurable h1 hS hsupp).2
  refine ⟨hvar1, hvar2, hvar1.trans hts1, ?_⟩
  rw [hvar2, hts2, htsX]

/-- Covariance of two jointly discrete random variables (`dist.tex:978-984`). -/
theorem discrete_covariance_formulas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    {SX SY : Set ℝ} (hSX : SX.Countable) (hSY : SY.Countable)
    (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX) (hsuppY : ∀ᵐ ω ∂P, Y ω ∈ SY) :
    cov[X, Y; P] = ∫ ω, (X ω - P[X]) * (Y ω - P[Y]) ∂P ∧
      cov[X, Y; P] = P[X * Y] - P[X] * P[Y] ∧
      cov[X, Y; P] = ∑' z : ↥(SX ×ˢ SY),
        (z.1.1 - P[X]) * (z.1.2 - P[Y]) * jointPMF P X Y z.1.1 z.1.2 ∧
      cov[X, Y; P] =
        (∑' z : ↥(SX ×ˢ SY), z.1.1 * z.1.2 * jointPMF P X Y z.1.1 z.1.2) -
          (∑' x : SX, x.1 * (P.map X).real {x.1}) * (∑' y : SY, y.1 * (P.map Y).real {y.1}) := by
  have h1X : Integrable X P := hX.integrable one_le_two
  have h1Y : Integrable Y P := hY.integrable one_le_two
  have hXY_int : Integrable (fun ω ↦ X ω * Y ω) P := hX.integrable_mul hY
  have hprod_int : Integrable (fun ω ↦ (X ω - P[X]) * (Y ω - P[Y])) P :=
    (hX.sub (memLp_const _)).integrable_mul (hY.sub (memLp_const _))
  have hsuppXY : ∀ᵐ ω ∂P, (X ω, Y ω) ∈ SX ×ˢ SY := by
    filter_upwards [hsuppX, hsuppY] with ω hx hy; exact ⟨hx, hy⟩
  have hmXY : AEMeasurable (fun ω ↦ (X ω, Y ω)) P := hX.aemeasurable.prodMk hY.aemeasurable
  have hts1 := discrete_lotus_hasSum hmXY (hSX.prod hSY) hsuppXY
    (g := fun z : ℝ × ℝ ↦ (z.1 - P[X]) * (z.2 - P[Y])) hprod_int
  have hts2 := discrete_lotus_hasSum hmXY (hSX.prod hSY) hsuppXY
    (g := fun z : ℝ × ℝ ↦ z.1 * z.2) hXY_int
  have htsX := (discrete_integral_eq_tsum hX.aemeasurable h1X hSX hsuppX).2
  have htsY := (discrete_integral_eq_tsum hY.aemeasurable h1Y hSY hsuppY).2
  have hcov2 : cov[X, Y; P] = P[X * Y] - P[X] * P[Y] := covariance_eq_sub hX hY
  refine ⟨rfl, hcov2, ?_, ?_⟩
  · change ∫ ω, (X ω - P[X]) * (Y ω - P[Y]) ∂P = _
    simpa [jointPMF_apply] using hts1.tsum_eq.symm
  · rw [hcov2, htsX, htsY]
    simpa [Pi.mul_apply, jointPMF_apply] using hts2.tsum_eq.symm

end DiscreteExpectation

/-! ### 2. Independent Expectations and `Unif{-1, 0, 1}` Counterexample -/

section IndependenceAndCounterexample

/-- Expectation of products of independent random variables (`th:indrvexp-01`,
`dist.tex:986-991`). -/
theorem discrete_indepFun_integral_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) (hX : AEStronglyMeasurable X P)
    (hY : AEStronglyMeasurable Y P) :
    P[X * Y] = P[X] * P[Y] ∧
      (MemLp X 2 P → MemLp Y 2 P → cov[X, Y; P] = 0) ∧
      (∀ g h : ℝ → ℝ, AEStronglyMeasurable g (P.map X) → AEStronglyMeasurable h (P.map Y) →
        ∫ ω, g (X ω) * h (Y ω) ∂P = (∫ ω, g (X ω) ∂P) * (∫ ω, h (Y ω) ∂P)) :=
  ⟨hXY.integral_mul_eq_mul_integral hX hY,
    fun hX2 hY2 ↦ hXY.covariance_eq_zero hX2 hY2,
    fun _ _ hg hh ↦ hXY.integral_fun_comp_mul_comp hX.aemeasurable hY.aemeasurable hg hh⟩

/-- General composition form of `th:indrvexp-01` part `(b)` for arbitrary value spaces. -/
theorem discrete_indepFun_integral_comp_mul {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} {X : Ω → α} {Y : Ω → β}
    (hXY : X ⟂ᵢ[P] Y) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) {g : α → ℝ} {h : β → ℝ}
    (hg : AEStronglyMeasurable g (P.map X)) (hh : AEStronglyMeasurable h (P.map Y)) :
    ∫ ω, g (X ω) * h (Y ω) ∂P = (∫ ω, g (X ω) ∂P) * (∫ ω, h (Y ω) ∂P) :=
  hXY.integral_fun_comp_mul_comp hX hY hg hh

/-- Counterexample (`dist.tex:993-1011`): for `X ~ Unif{-1, 0, 1}`, `Cov(X, X^2) = 0` yet
`X` and `X^2` are dependent (`p_{X|X^2}(1|1) = 1/2 ≠ 1/3 = p_X(1)`). Also proves the
erratum at `t = 0` (`dist.tex:1004-1008`): `p_X(√0)/(p_X(-√0)+p_X(√0)) = 1/2 ≠ 1 = p_{X|X^2}(0|0)`.
-/
theorem unifNegOneZeroOne_cov_zero_dependent :
    let S : Finset ℝ := {-1, 0, 1}
    let P : Measure ℝ := Measure.uniformOfFinset S
    let X : ℝ → ℝ := id
    IsProbabilityMeasure P ∧
      P[X] = 0 ∧
      P[fun x ↦ x ^ 2] = 2 / 3 ∧
      P[fun x ↦ x ^ 3] = 0 ∧
      cov[X, fun x ↦ x ^ 2; P] = 0 ∧
      condPMF P X (fun x ↦ x ^ 2) 1 1 = 1 / 2 ∧
      (P.map X).real {1} = 1 / 3 ∧
      condPMF P X (fun x ↦ x ^ 2) 1 1 ≠ (P.map X).real {1} ∧
      ¬ (X ⟂ᵢ[P] fun x ↦ x ^ 2) ∧
      ((P.map X).real {Real.sqrt 0} /
        ((P.map X).real {-Real.sqrt 0} + (P.map X).real {Real.sqrt 0}) = 1 / 2 ∧
       condPMF P X (fun x ↦ x ^ 2) (Real.sqrt 0) 0 = 1 ∧
       (P.map X).real {Real.sqrt 0} /
        ((P.map X).real {-Real.sqrt 0} + (P.map X).real {Real.sqrt 0}) ≠
         condPMF P X (fun x ↦ x ^ 2) (Real.sqrt 0) 0) := by
  intro S P X
  have hS_card : S.card = 3 := by
    have h1 : (-1 : ℝ) ∉ ({0, 1} : Finset ℝ) := by norm_num
    have h2 : (0 : ℝ) ∉ ({1} : Finset ℝ) := by norm_num
    simp [S, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2]
  have hPunif : P = uniformOn (S : Set ℝ) :=
    (Finset.uniformOn_coe_finset_eq_uniformOfFinset S).symm
  have hP : IsProbabilityMeasure P := by
    rw [hPunif]
    exact isProbabilityMeasure_uniformOn (Finset.finite_toSet S) ⟨0, by simp [S]⟩
  have hmap : P.map X = P := Measure.map_id
  have hX_meas : Measurable X := measurable_id
  have hsq_meas : Measurable (fun x : ℝ ↦ x ^ 2) := by fun_prop
  have h_int (f : ℝ → ℝ) : ∫ x, f x ∂P = (1 / 3 : ℝ) * (f (-1) + f 0 + f 1) := by
    rw [hPunif, Finset.integral_uniformOn_finset, hS_card, smul_eq_mul, one_div]
    have h1 : (-1 : ℝ) ∉ ({0, 1} : Finset ℝ) := by norm_num
    have h2 : (0 : ℝ) ∉ ({1} : Finset ℝ) := by norm_num
    simp only [S, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    norm_num; ring
  have hEX : P[X] = 0 := by rw [h_int X]; norm_num [X]
  have hEX2 : P[fun x ↦ x ^ 2] = 2 / 3 := by rw [h_int]; norm_num
  have hEX3 : P[fun x ↦ x ^ 3] = 0 := by rw [h_int]; norm_num
  have hcov : cov[X, fun x ↦ x ^ 2; P] = 0 := by
    rw [covariance, hEX, hEX2, h_int]; norm_num [X]
  have hpmf (x : ℝ) : (P.map X).real {x} = if x ∈ S then 1 / 3 else 0 := by
    rw [hmap, measureReal_def, Measure.uniformOfFinset_apply_singleton, hS_card]
    split_ifs <;> norm_num
  have hpx1 : (P.map X).real {1} = 1 / 3 := by rw [hpmf]; simp [S]
  have hpx0 : (P.map X).real {0} = 1 / 3 := by rw [hpmf]; simp [S]
  have hpx_neg1 : P.real {-1} = 1 / 3 := by rw [← hmap, hpmf]; simp [S]
  have hpx1_P : P.real {1} = 1 / 3 := by rw [← hmap]; exact hpx1
  have hpx0_P : P.real {0} = 1 / 3 := by rw [← hmap]; exact hpx0
  have hden1 : (P.map (fun x ↦ x ^ 2)).real {1} = 2 / 3 := by
    rw [measureReal_def, Measure.map_apply hsq_meas (measurableSet_singleton 1), ← measureReal_def,
      show (fun x : ℝ ↦ x ^ 2) ⁻¹' {1} = ({-1} : Set ℝ) ∪ {1} from by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
        exact sq_eq_one_iff.trans or_comm,
      measureReal_union (by simp only [Set.disjoint_singleton]; norm_num)
        (measurableSet_singleton 1), hpx_neg1, hpx1_P]
    norm_num
  have hcond11 : condPMF P X (fun x ↦ x ^ 2) 1 1 = 1 / 2 := by
    rw [condPMF_eq_div hX_meas hsq_meas, jointPMF_apply, measureReal_def,
      Measure.map_apply (hX_meas.prodMk hsq_meas) (measurableSet_singleton (1, 1)),
      ← measureReal_def, show (fun ω : ℝ ↦ (X ω, ω ^ 2)) ⁻¹' {(1, 1)} = {(1 : ℝ)} from by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, X]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩,
      hpx1_P, hden1]
    norm_num
  have hcond00 : condPMF P X (fun x ↦ x ^ 2) 0 0 = 1 := by
    have hden0 : (P.map (fun x ↦ x ^ 2)).real {0} = 1 / 3 := by
      rw [measureReal_def, Measure.map_apply hsq_meas (measurableSet_singleton 0),
        ← measureReal_def, show (fun x : ℝ ↦ x ^ 2) ⁻¹' {0} = {(0 : ℝ)} from by ext x; simp,
        hpx0_P]
    rw [condPMF_eq_div hX_meas hsq_meas, jointPMF_apply, measureReal_def,
      Measure.map_apply (hX_meas.prodMk hsq_meas) (measurableSet_singleton (0, 0)),
      ← measureReal_def, show (fun ω : ℝ ↦ (X ω, ω ^ 2)) ⁻¹' {(0, 0)} = {(0 : ℝ)} from by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, X]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩,
      hpx0_P, hden0]
    norm_num
  have hdep : ¬ (X ⟂ᵢ[P] fun x ↦ x ^ 2) := fun hind ↦ by
    have hfac := congrArg (fun m : Measure (ℝ × ℝ) ↦ m.real {(1, 1)})
      ((indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hsq_meas.aemeasurable).mp hind)
    have hpre11 : (fun x : ℝ ↦ (X x, x ^ 2)) ⁻¹' {(1, 1)} = {(1 : ℝ)} := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, X]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩
    rw [measureReal_def, Measure.map_apply (hX_meas.prodMk hsq_meas)
      (measurableSet_singleton (1, 1)), hpre11, ← measureReal_def,
      ← Set.singleton_prod_singleton, measureReal_prod_prod, hmap, hpx1_P, hden1] at hfac
    norm_num at hfac
  exact ⟨hP, hEX, hEX2, hEX3, hcov, hcond11, hpx1, by rw [hcond11, hpx1]; norm_num, hdep,
    by rw [Real.sqrt_zero, neg_zero, hpx0]; norm_num, by rwa [Real.sqrt_zero],
    by rw [Real.sqrt_zero, neg_zero, hpx0, hcond00]; norm_num⟩

/-- Positive correlation of `X` and `X ^ 2` for nonnegative non-constant random variables
(`dist.tex:1013-1027`): `Cov(X, X^2) = E[(X - E[X])^2 (X + E[X])] > 0`, hence `X` and `X ^ 2` are
dependent. -/
theorem nonneg_nonconst_cov_sq_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 3 P) (hnonneg : ∀ᵐ ω ∂P, 0 ≤ X ω)
    (hnonconst : ∀ c : ℝ, ¬ (X =ᵐ[P] fun _ ↦ c)) :
    cov[X, fun ω ↦ X ω ^ 2; P] = ∫ ω, (X ω - P[X]) ^ 2 * (X ω + P[X]) ∂P ∧
      0 < cov[X, fun ω ↦ X ω ^ 2; P] ∧
      ¬ (X ⟂ᵢ[P] fun ω ↦ X ω ^ 2) := by
  have hX1 : Integrable X P := hX.integrable (by norm_num)
  have hX2_lp : MemLp X 2 P := hX.mono_exponent (by norm_num)
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := hX2_lp.integrable_sq
  have hX3 : Integrable (fun ω ↦ X ω ^ 3) P := by
    have hnorm : Integrable (fun ω ↦ ‖X ω‖ ^ 3) P := by
      simpa using hX.integrable_norm_pow (by norm_num)
    refine hnorm.mono' (hX.aestronglyMeasurable.pow 3) ?_
    filter_upwards with ω
    simp [norm_pow]
  have hX2_asm : AEStronglyMeasurable (fun ω ↦ X ω ^ 2) P := hX.aestronglyMeasurable.pow 2
  let μ : ℝ := P[X]
  let ν : ℝ := P[fun ω ↦ X ω ^ 2]
  have hf_int : Integrable (fun ω ↦ (X ω - μ) ^ 2 * (X ω + μ)) P := by
    have hlin := ((hX3.sub (hX2.const_mul μ)).sub (hX1.const_mul (μ ^ 2))).add
      (integrable_const (μ ^ 3))
    refine hlin.congr ?_
    filter_upwards with ω
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hcov_eq : cov[X, fun ω ↦ X ω ^ 2; P] = ∫ ω, (X ω - μ) ^ 2 * (X ω + μ) ∂P := by
    have hf2 : Integrable (fun ω ↦ (X ω - μ) * (μ ^ 2 - ν)) P :=
      (hX1.sub (integrable_const μ)).mul_const (μ ^ 2 - ν)
    have hpoint : ∀ ω, (X ω - μ) * (X ω ^ 2 - ν) =
        (X ω - μ) ^ 2 * (X ω + μ) + (X ω - μ) * (μ ^ 2 - ν) := fun ω ↦ by ring
    have hzero : ∫ ω, (X ω - μ) * (μ ^ 2 - ν) ∂P = 0 := by
      rw [integral_mul_const, integral_sub hX1 (integrable_const μ), integral_const]
      simp [μ]
    calc
      cov[X, fun ω ↦ X ω ^ 2; P] = ∫ ω, (X ω - μ) * (X ω ^ 2 - ν) ∂P := rfl
      _ = ∫ ω, ((X ω - μ) ^ 2 * (X ω + μ) + (X ω - μ) * (μ ^ 2 - ν)) ∂P := by
        simp_rw [hpoint]
      _ = (∫ ω, (X ω - μ) ^ 2 * (X ω + μ) ∂P) + ∫ ω, (X ω - μ) * (μ ^ 2 - ν) ∂P :=
        integral_add hf_int hf2
      _ = ∫ ω, (X ω - μ) ^ 2 * (X ω + μ) ∂P := by rw [hzero, add_zero]
  have hμ_nonneg : 0 ≤ μ := integral_nonneg_of_ae hnonneg
  have hμ_pos : 0 < μ := by
    refine lt_of_le_of_ne hμ_nonneg fun h0 ↦ ?_
    have hzero : X =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hX1).mp h0.symm
    exact hnonconst 0 hzero
  have hf_nonneg : ∀ᵐ ω ∂P, 0 ≤ (X ω - μ) ^ 2 * (X ω + μ) := by
    filter_upwards [hnonneg] with ω hω
    exact mul_nonneg (sq_nonneg _) (add_nonneg hω hμ_nonneg)
  have hpos : 0 < ∫ ω, (X ω - μ) ^ 2 * (X ω + μ) ∂P := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hf_nonneg) fun h0 ↦ ?_
    have hae0 : (fun ω ↦ (X ω - μ) ^ 2 * (X ω + μ)) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hf_nonneg hf_int).mp h0.symm
    have hX_ae : X =ᵐ[P] fun _ ↦ μ := by
      filter_upwards [hae0, hnonneg] with ω hω hω0
      have hadd_pos : 0 < X ω + μ := add_pos_of_nonneg_of_pos hω0 hμ_pos
      have hsq : (X ω - μ) ^ 2 = 0 := (mul_eq_zero.mp hω).resolve_right hadd_pos.ne'
      linarith [sq_eq_zero_iff.mp hsq]
    exact hnonconst μ hX_ae
  have hdep : ¬ (X ⟂ᵢ[P] fun ω ↦ X ω ^ 2) := fun hind ↦ by
    have hmul : ∫ ω, X ω * X ω ^ 2 ∂P = μ * ν :=
      hind.integral_mul_eq_mul_integral hX.aestronglyMeasurable hX2_asm
    have hcov0 : cov[X, fun ω ↦ X ω ^ 2; P] = 0 := by
      have hpt : ∀ ω, (X ω - μ) * (X ω ^ 2 - ν) =
          X ω * X ω ^ 2 - X ω * ν - μ * X ω ^ 2 + μ * ν := fun ω ↦ by ring
      have hX3' : Integrable (fun ω ↦ X ω * X ω ^ 2) P :=
        hX3.congr (Filter.Eventually.of_forall fun ω ↦ by ring)
      have ha1 : Integrable (fun ω ↦ X ω * X ω ^ 2 - X ω * ν) P :=
        hX3'.sub (hX1.mul_const ν)
      have ha2 : Integrable (fun ω ↦ X ω * X ω ^ 2 - X ω * ν - μ * X ω ^ 2) P :=
        ha1.sub (hX2.const_mul μ)
      calc
        cov[X, fun ω ↦ X ω ^ 2; P] = ∫ ω, (X ω - μ) * (X ω ^ 2 - ν) ∂P := rfl
        _ = ∫ ω, (X ω * X ω ^ 2 - X ω * ν - μ * X ω ^ 2 + μ * ν) ∂P := by simp_rw [hpt]
        _ = (∫ ω, X ω * X ω ^ 2 ∂P) - (∫ ω, X ω * ν ∂P) -
              (∫ ω, μ * X ω ^ 2 ∂P) + ∫ _ω, μ * ν ∂P := by
          rw [integral_add ha2 (integrable_const _), integral_sub ha1 (hX2.const_mul μ),
            integral_sub hX3' (hX1.mul_const ν)]
        _ = 0 := by
          rw [hmul, integral_mul_const, integral_const_mul, integral_const]
          simp only [probReal_univ, one_smul, μ, ν]
          ring
    linarith [hcov_eq, hpos, hcov0]
  exact ⟨hcov_eq, hcov_eq.symm ▸ hpos, hdep⟩

end IndependenceAndCounterexample

/-! ### 3. Worked Hypergeometric and Classical Discrete Moments -/

section ClassicalDiscreteMoments

/-- Hiring-women hypergeometric example (`dist.tex:1029-1046`): 5 candidates (3 women, 2 men),
2 openings — `|\Omega| = \binom{5}{2} = 10`, PMF `(1/10, 6/10, 3/10)`, `E[X] = 12/10`,
`E[X^2] = 18/10`, and `Var[X] = 36/100`. -/
theorem hiring_women_hypergeometric_moments :
    let μ := (hypergeometricMeasure 5 3 2).map (Nat.cast : ℕ → ℝ)
    Nat.choose 5 2 = 10 ∧
      IsProbabilityMeasure (hypergeometricMeasure 5 3 2) ∧
      (hypergeometricMeasure 5 3 2).real {0} = 1 / 10 ∧
      (hypergeometricMeasure 5 3 2).real {1} = 6 / 10 ∧
      (hypergeometricMeasure 5 3 2).real {2} = 3 / 10 ∧
      ∫ x, x ∂μ = 12 / 10 ∧
      ∫ x, x ^ 2 ∂μ = 18 / 10 ∧
      Var[id; μ] = 36 / 100 := by
  intro μ
  have hprob : IsProbabilityMeasure (hypergeometricMeasure 5 3 2) :=
    isProbabilityMeasure_hypergeometricMeasure (by decide) (by decide)
  have hpmf0 : (hypergeometricMeasure 5 3 2).real {0} = 1 / 10 := by
    rw [hypergeometricMeasure_real_singleton (by decide) 0]; norm_num [Nat.choose]
  have hpmf1 : (hypergeometricMeasure 5 3 2).real {1} = 6 / 10 := by
    rw [hypergeometricMeasure_real_singleton (by decide) 1]; norm_num [Nat.choose]
  have hpmf2 : (hypergeometricMeasure 5 3 2).real {2} = 3 / 10 := by
    rw [hypergeometricMeasure_real_singleton (by decide) 2]; norm_num [Nat.choose]
  have hEX : ∫ x, x ∂μ = 12 / 10 := by
    rw [integral_id_map_cast_hypergeometricMeasure (by decide) (by decide)]; norm_num
  have hEX2 : ∫ x, x ^ 2 ∂μ = 18 / 10 := by
    have hhw (k : ℕ) : (hypergeometricWeight 5 3 2 k).toReal =
        (hypergeometricMeasure 5 3 2).real {k} := by
      rw [← hypergeometricMeasure_singleton (by decide) k, measureReal_def]
    rw [integral_map_cast_hypergeometricMeasure (fun x : ℝ ↦ x ^ 2) (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, smul_eq_mul,
      hhw, hpmf0, hpmf1, hpmf2]; norm_num
  have hVar : Var[id; μ] = 36 / 100 := by
    rw [variance_id_map_cast_hypergeometricMeasure (by decide) (by decide)]; norm_num
  exact ⟨by decide, hprob, hpmf0, hpmf1, hpmf2, hEX, hEX2, hVar⟩

/-- Expectation, second (and factorial) moments, and variance of Bernoulli, Binomial, trial-count
Geometric, and Poisson laws (`dist.tex:1048-1108`). -/
theorem classical_discrete_moments (p : I) (hp : p ≠ 0) (n : ℕ) (r : ℝ≥0) :
    (∫ x, x ∂Ber((1 : ℝ), 0, p) = (p : ℝ) ∧
      ∫ x, x ^ 2 ∂Ber((1 : ℝ), 0, p) = (p : ℝ) ∧
      Var[id; Ber((1 : ℝ), 0, p)] = (p : ℝ) * (1 - (p : ℝ))) ∧
    (∫ x, x ∂Bin(ℝ, n, p) = (n : ℝ) * (p : ℝ) ∧
      ∫ x, x ^ 2 ∂Bin(ℝ, n, p) = ((n : ℝ) * (p : ℝ)) ^ 2 + (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ∧
      Var[id; Bin(ℝ, n, p)] = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) ∧
    (let μG := (geometricMeasure p).map (fun k : ℕ ↦ (k : ℝ) + 1)
      ∫ x, x ∂μG = 1 / (p : ℝ) ∧
      ∫ x, x * (x - 1) ∂μG = 2 * (1 - (p : ℝ)) / (p : ℝ) ^ 2 ∧
      ∫ x, x ^ 2 ∂μG = (2 - (p : ℝ)) / (p : ℝ) ^ 2 ∧
      Var[id; μG] = (1 - (p : ℝ)) / (p : ℝ) ^ 2) ∧
    (∫ x, x ∂Po(ℝ, r) = (r : ℝ) ∧
      ∫ x, x ^ 2 ∂Po(ℝ, r) = (r : ℝ) ^ 2 + (r : ℝ) ∧
      Var[id; Po(ℝ, r)] = (r : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) :=
    lt_of_le_of_ne p.2.1 fun h0 ↦ hp (Subtype.ext h0.symm)
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hBer2 : ∫ x, x ^ 2 ∂Ber((1 : ℝ), 0, p) = (p : ℝ) := by
    have h_ae : (fun x : ℝ ↦ x ^ 2) =ᵐ[Ber((1 : ℝ), 0, p)] id := by
      have hsupp : ∀ᵐ x ∂Ber((1 : ℝ), 0, p), x ∈ ({(1 : ℝ), 0} : Set ℝ) := by
        rw [ae_iff, bernoulliMeasure]; simp
      filter_upwards [hsupp] with x hx; rcases hx with rfl | rfl <;> norm_num
    rw [integral_congr_ae h_ae]; exact integral_id_bernoulliMeasure p
  have hBin1 : ∫ x, x ∂Bin(ℝ, n, p) = (n : ℝ) * (p : ℝ) := by
    have hlaw : HasLaw (id : ℝ → ℝ) Bin(ℝ, n, p) Bin(ℝ, n, p) := ⟨aemeasurable_id, Measure.map_id⟩
    rw [show (∫ x, x ∂Bin(ℝ, n, p)) = ∫ x, id x ∂Bin(ℝ, n, p) from rfl,
      integral_of_hasLaw_binomial hlaw, mul_comm]
  have hBin2 : ∫ x, x ^ 2 ∂Bin(ℝ, n, p) =
      ((n : ℝ) * (p : ℝ)) ^ 2 + (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    rw [integral_sq_id_map_cast_binomial]; ring
  have hBinV : Var[id; Bin(ℝ, n, p)] = (n : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    rw [variance_id_map_cast_binomial]; ring
  refine ⟨⟨integral_id_bernoulliMeasure p, hBer2, variance_id_bernoulliMeasure p⟩,
    ⟨hBin1, hBin2, hBinV⟩, ?_,
    ⟨integral_id_map_cast_poissonMeasure r, integral_sq_map_cast_poissonMeasure r,
      variance_id_map_cast_poissonMeasure r⟩⟩
  intro μG
  let νG : Measure ℝ := (geometricMeasure p).map (Nat.cast : ℕ → ℝ)
  have hμG_eq : μG = νG.map (fun x : ℝ ↦ x + 1) := by
    simp only [μG, νG, Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ x + 1)
      (measurable_of_countable _)]; rfl
  have hν_eq : νG = (negativeBinomialMeasure 1 (p : ℝ)).map (Nat.cast : ℕ → ℝ) := by
    simp only [νG, geometricMeasure_eq_negativeBinomialMeasure_one p hp]
  have hlp2 : MemLp (id : ℝ → ℝ) 2 νG := by
    rw [hν_eq]; exact memLp_id_map_cast_negativeBinomialMeasure 2
  have hint1 : Integrable (fun x : ℝ ↦ x) νG := hlp2.integrable one_le_two
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) νG := hlp2.integrable_sq
  have hEX0 : ∫ x, x ∂νG = (1 - (p : ℝ)) / (p : ℝ) := integral_id_map_cast_geometricMeasure
  have hEX0_sq : ∫ x, x ^ 2 ∂νG = (1 - (p : ℝ)) * (2 - (p : ℝ)) / (p : ℝ) ^ 2 := by
    rw [hν_eq, integral_sq_map_cast_negativeBinomialMeasure (by norm_num) hp_pos p.2.2]; ring
  have hshift : ∀ f : ℝ → ℝ, Measurable f → ∫ x, f x ∂μG = ∫ x, f (x + 1) ∂νG := fun f hf ↦ by
    rw [hμG_eq, integral_map (by fun_prop) hf.aestronglyMeasurable]
  have hEG1 : ∫ x, x ∂μG = 1 / (p : ℝ) := by
    rw [show (∫ x, x ∂μG) = ∫ x, id x ∂μG from rfl, hshift id measurable_id,
      show (fun x : ℝ ↦ id (x + 1)) = fun x ↦ x + 1 from rfl,
      integral_add hint1 (integrable_const 1), integral_const]
    simp only [hEX0, probReal_univ, one_smul]; field_simp [hp_ne]; ring
  have hEGfac : ∫ x, x * (x - 1) ∂μG = 2 * (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
    rw [hshift (fun x ↦ x * (x - 1)) (by fun_prop)]
    have hpt : (fun x : ℝ ↦ (x + 1) * (x + 1 - 1)) = fun x : ℝ ↦ x ^ 2 + x := by ext x; ring
    rw [hpt, integral_add hint2 hint1, hEX0_sq, hEX0]; field_simp [hp_ne]; ring
  have hEG2 : ∫ x, x ^ 2 ∂μG = (2 - (p : ℝ)) / (p : ℝ) ^ 2 := by
    rw [hshift (fun x ↦ x ^ 2) (by fun_prop)]
    have hpt : (fun x : ℝ ↦ (x + 1) ^ 2) = fun x : ℝ ↦ x ^ 2 + 2 * x + 1 := by ext x; ring
    have h21 : Integrable (fun x : ℝ ↦ x ^ 2 + 2 * x) νG := hint2.add (hint1.const_mul 2)
    rw [hpt, integral_add h21 (integrable_const 1), integral_add hint2 (hint1.const_mul 2),
      integral_const_mul, integral_const]
    simp only [hEX0_sq, hEX0, probReal_univ, one_smul]; field_simp [hp_ne]; ring
  have hEGVar : Var[id; μG] = (1 - (p : ℝ)) / (p : ℝ) ^ 2 := by
    have hlp2_μG : MemLp (id : ℝ → ℝ) 2 μG := by
      rw [hμG_eq]
      exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
        (hlp2.add (memLp_const 1))
    rw [variance_eq_sub hlp2_μG]; simp only [Pi.pow_apply, id_eq, hEG2, hEG1]
    field_simp [hp_ne]; ring
  exact ⟨hEG1, hEGfac, hEG2, hEGVar⟩

end ClassicalDiscreteMoments

/-! ### 4. Conditional Expectation, Law of Iterated Expectation, and Linearity -/

section ConditionalExpectation

/-- Conditional expectation of a discrete real random variable given an event
(`dist.tex:1110-1114`). -/
noncomputable def condExpectationEvent {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (A : Set Ω) : ℝ :=
  ∑' x : ℝ, x * condEventPMF P X A x

/-- Unapplied definitional equation for `condExpectationEvent`. -/
theorem condExpectationEvent_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    condExpectationEvent P X = fun A ↦ ∑' x : ℝ, x * condEventPMF P X A x := by rfl

/-- Evaluation equation for `condExpectationEvent`. -/
@[simp]
theorem condExpectationEvent_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (A : Set Ω) : condExpectationEvent P X A = ∑' x : ℝ, x * condEventPMF P X A x := by rfl

/-- For a discrete integrable random variable, `condExpectationEvent P X A` equals the Bochner
integral of `X` under the conditional measure `P[|A]`. -/
theorem condExpectationEvent_eq_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hInt : Integrable X P)
    {S : Set ℝ} (hS : S.Countable) (hsupp : ∀ᵐ ω ∂P, X ω ∈ S) (A : Set Ω) :
    condExpectationEvent P X A = ∫ ω, X ω ∂P[|A] := by
  by_cases hPA : P A = 0
  · have hcond0 : P[|A] = 0 := by simp [ProbabilityTheory.cond, hPA]
    simp [condExpectationEvent_apply, condEventPMF_apply, hcond0]
  · have hX_c : AEMeasurable X P[|A] := hX.mono_ac cond_absolutelyContinuous
    have hInt_c : Integrable X P[|A] :=
      hInt.restrict.smul_measure (ENNReal.inv_ne_top.mpr hPA)
    have hsupp_c : ∀ᵐ ω ∂P[|A], X ω ∈ S := cond_absolutelyContinuous hsupp
    have hts := (discrete_integral_eq_tsum hX_c hInt_c hS hsupp_c).2
    rw [condExpectationEvent_apply, hts]
    have hsub : Function.support (fun x : ℝ ↦ x * condEventPMF P X A x) ⊆ S := by
      intro x hx
      by_contra hxS
      apply hx
      have hzero : (P[|A].map X) {x} = 0 := by
        rw [Measure.map_apply_of_aemeasurable hX_c (measurableSet_singleton x)]
        exact measure_mono_null (fun ω hω ↦ by
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
          simp [hω, hxS]) (ae_iff.mp hsupp_c)
      simp [condEventPMF_apply, measureReal_def, hzero]
    rw [← tsum_subtype_eq_of_support_subset hsub]
    simp only [condEventPMF_apply]

/-- Conditional expectation of `X` given a discrete random variable `Y` (`dist.tex:1115-1123`). -/
noncomputable def condExpectationRV {Ω β : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (Y : Ω → β) (ω : Ω) : ℝ :=
  condExpectationEvent P X (Y ⁻¹' {Y ω})

/-- Unapplied definitional equation for `condExpectationRV`. -/
theorem condExpectationRV_def {Ω β : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (Y : Ω → β) :
    condExpectationRV P X Y = fun ω ↦ condExpectationEvent P X (Y ⁻¹' {Y ω}) := by rfl

/-- Evaluation equation for `condExpectationRV`. -/
@[simp]
theorem condExpectationRV_apply {Ω β : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (Y : Ω → β) (ω : Ω) :
    condExpectationRV P X Y ω = condExpectationEvent P X (Y ⁻¹' {Y ω}) := by rfl

private lemma condExpectationEvent_mul_measureReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hInt : Integrable X P) {S : Set ℝ} (hS : S.Countable) (hsupp : ∀ᵐ ω ∂P, X ω ∈ S)
    (A : Set Ω) :
    condExpectationEvent P X A * P.real A = ∫ ω in A, X ω ∂P := by
  rw [condExpectationEvent_eq_integral hX hInt hS hsupp A, mul_comm, measureReal_def]
  simpa [ENNReal.toReal, NNReal.smul_def, smul_eq_mul] using
    Measure.toNNReal_smul_integral_cond_eq_setIntegral P A X (measure_ne_top P A)

/-- For jointly discrete random variables `(X, Y)` with `X` integrable, `condExpectationRV P X Y`
agrees `P`-a.e. with Mathlib's conditional expectation `P[X | comap Y mβ]`. -/
theorem condExpectationRV_ae_eq_condExp {Ω β : Type*} [mΩ : MeasurableSpace Ω]
    [mβ : MeasurableSpace β] [MeasurableSingletonClass β] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} {Y : Ω → β} (hInt : Integrable X P) (hY : Measurable Y)
    {SX : Set ℝ} (hSX : SX.Countable) (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX)
    {SY : Set β} (hSY : SY.Countable) (hsuppY : ∀ᵐ ω ∂P, Y ω ∈ SY) :
    condExpectationRV P X Y =ᵐ[P] P[X | MeasurableSpace.comap Y mβ] := by
  have hm : MeasurableSpace.comap Y mβ ≤ mΩ := hY.comap_le
  have hX_ae : AEMeasurable X P := hInt.aestronglyMeasurable.aemeasurable
  let g : β → ℝ := fun y ↦ condExpectationEvent P X (Y ⁻¹' {y})
  let g' : β → ℝ := SY.indicator g
  have hm_g' : Measurable g' := measurable_indicator_of_countable hSY g
  have hsm_comap : StronglyMeasurable[MeasurableSpace.comap Y mβ] (g' ∘ Y) :=
    (hm_g'.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hae_eq : condExpectationRV P X Y =ᵐ[P] g' ∘ Y := by
    filter_upwards [hsuppY] with ω hω
    simp [condExpectationRV_apply, g', g, Set.indicator_of_mem hω]
  have hgm : AEStronglyMeasurable[MeasurableSpace.comap Y mβ] (condExpectationRV P X Y) P :=
    hsm_comap.aestronglyMeasurable.congr hae_eq.symm
  have hInt_rv : Integrable (condExpectationRV P X Y) P := by
    have : Countable SY := hSY.to_subtype
    have hInt_g' : Integrable (g' ∘ Y) P := by
      have hmeas_g'Y : AEStronglyMeasurable (g' ∘ Y) P := (hm_g'.comp hY).aestronglyMeasurable
      refine ⟨hmeas_g'Y, ?_⟩
      have hsub_ae : (fun ω ↦ ‖(g' ∘ Y) ω‖ₑ) =ᵐ[P]
          (⋃ y : SY, Y ⁻¹' {y.1}).indicator (fun ω ↦ ‖(g' ∘ Y) ω‖ₑ) := by
        filter_upwards [hsuppY] with ω hω
        have hmem : ω ∈ ⋃ y : SY, Y ⁻¹' {y.1} := Set.mem_iUnion.mpr ⟨⟨Y ω, hω⟩, rfl⟩
        exact (Set.indicator_of_mem hmem (fun ω ↦ ‖(g' ∘ Y) ω‖ₑ)).symm
      rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hsub_ae,
        lintegral_indicator (MeasurableSet.iUnion fun y : SY ↦ hY (measurableSet_singleton y.1)),
        lintegral_iUnion (fun y : SY ↦ hY (measurableSet_singleton y.1))
          (fun y₁ y₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
            hne (Subtype.ext (h1.symm.trans h2)))]
      have hle : ∀ y : SY, ∫⁻ ω in Y ⁻¹' {y.1}, ‖(g' ∘ Y) ω‖ₑ ∂P ≤
          ∫⁻ ω in Y ⁻¹' {y.1}, ‖X ω‖ₑ ∂P := fun y ↦ by
        have hconst : ∀ ω ∈ Y ⁻¹' {y.1}, ‖(g' ∘ Y) ω‖ₑ = ‖g y.1‖ₑ := fun ω hω ↦ by
          simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
          simp [g', hω]
        rw [setLIntegral_congr_fun (hY (measurableSet_singleton y.1)) hconst,
          setLIntegral_const]
        have h1 : ‖g y.1‖ * P.real (Y ⁻¹' {y.1}) = ‖∫ ω in Y ⁻¹' {y.1}, X ω ∂P‖ := by
          rw [← condExpectationEvent_mul_measureReal hX_ae hInt hSX hsuppX (Y ⁻¹' {y.1}),
            norm_mul, Real.norm_of_nonneg measureReal_nonneg]
        have h2 : ‖∫ ω in Y ⁻¹' {y.1}, X ω ∂P‖ ≤ ∫ ω in Y ⁻¹' {y.1}, ‖X ω‖ ∂P :=
          norm_integral_le_integral_norm _
        have hfin_X : ∫⁻ ω in Y ⁻¹' {y.1}, ‖X ω‖ₑ ∂P ≠ ∞ :=
          hInt.integrableOn.2.ne
        rw [← ENNReal.ofReal_toReal hfin_X,
          ← integral_norm_eq_lintegral_eNorm hInt.aestronglyMeasurable.restrict]
        have hlhs : ‖g y.1‖ₑ * P (Y ⁻¹' {y.1}) =
            ENNReal.ofReal (‖g y.1‖ * P.real (Y ⁻¹' {y.1})) := by
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm,
            measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
        rw [hlhs, h1]
        exact ENNReal.ofReal_le_ofReal h2
      calc
        ∑' y : SY, ∫⁻ ω in Y ⁻¹' {y.1}, ‖(g' ∘ Y) ω‖ₑ ∂P
            ≤ ∑' y : SY, ∫⁻ ω in Y ⁻¹' {y.1}, ‖X ω‖ₑ ∂P := tsum_le_tsum hle
        _ = ∫⁻ ω in ⋃ y : SY, Y ⁻¹' {y.1}, ‖X ω‖ₑ ∂P := by
          rw [← lintegral_iUnion (fun y : SY ↦ hY (measurableSet_singleton y.1))
            (fun y₁ y₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
              hne (Subtype.ext (h1.symm.trans h2)))]
        _ ≤ ∫⁻ ω, ‖X ω‖ₑ ∂P := setLIntegral_le_lintegral _ _
        _ < ∞ := hInt.2
    exact hInt_g'.congr hae_eq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hInt
    (fun s _ _ ↦ hInt_rv.integrableOn) (fun s hs _ ↦ ?_) hgm
  rcases hs with ⟨B, hB, rfl⟩
  have hS' : (SY ∩ B).Countable := hSY.mono Set.inter_subset_left
  have : Countable ↥(SY ∩ B) := hS'.to_subtype
  have hU_ae : (Y ⁻¹' B : Set Ω) =ᵐ[P] ⋃ y : ↥(SY ∩ B), Y ⁻¹' {y.1} := by
    have hsub : ⋃ y : ↥(SY ∩ B), Y ⁻¹' {y.1} ⊆ Y ⁻¹' B :=
      Set.iUnion_subset fun y ω hω ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
        exact Set.mem_preimage.mpr (hω.symm ▸ y.2.2)
    filter_upwards [hsuppY] with ω hω
    exact ⟨fun h ↦ Set.mem_iUnion.mpr ⟨⟨Y ω, hω, h⟩, rfl⟩, fun h ↦ hsub h⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun y : ↥(SY ∩ B) ↦ Y ⁻¹' {y.1}) :=
    fun y₁ y₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Subtype.ext (h1.symm.trans h2))
  have hm_fib : ∀ y : ↥(SY ∩ B), MeasurableSet (Y ⁻¹' {y.1}) :=
    fun y ↦ hY (measurableSet_singleton y.1)
  rw [setIntegral_congr_set hU_ae, setIntegral_congr_set hU_ae,
    integral_iUnion hm_fib hdisj hInt_rv.integrableOn,
    integral_iUnion hm_fib hdisj hInt.integrableOn]
  refine tsum_congr fun y ↦ ?_
  have hconst : Set.EqOn (condExpectationRV P X Y) (fun _ ↦ g y.1) (Y ⁻¹' {y.1}) := fun ω hω ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp [condExpectationRV_apply, g, hω]
  rw [setIntegral_congr_fun (hm_fib y) hconst, setIntegral_const, smul_eq_mul, mul_comm]
  exact condExpectationEvent_mul_measureReal hX_ae hInt hSX hsuppX (Y ⁻¹' {y.1})

/-- Law of iterated expectation (`dist.tex:1125-1150`): countable partition form
`E(X) = ∑_i E(X | B_i) P(B_i)` and random-variable form
`E(X) = ∑_y E(X | Y = y) p_Y(y) = E(E(X | Y))`. -/
theorem discrete_law_of_iterated_expectation {Ω β ι : Type*} [MeasurableSpace Ω]
    [mβ : MeasurableSpace β] [MeasurableSingletonClass β] [Countable ι]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hInt : Integrable X P)
    {SX : Set ℝ} (hSX : SX.Countable) (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX)
    {B : ι → Set Ω} (hBm : ∀ i, MeasurableSet (B i))
    (hBdisj : Pairwise (Function.onFun Disjoint B)) (hBuniv : ⋃ i, B i = Set.univ)
    {Y : Ω → β} (hY : Measurable Y) {SY : Set β} (hSY : SY.Countable)
    (hsuppY : ∀ᵐ ω ∂P, Y ω ∈ SY) :
    (∫ ω, X ω ∂P = ∑' i : ι, condExpectationEvent P X (B i) * P.real (B i)) ∧
      (∫ ω, X ω ∂P = ∑' y : SY, condExpectationEvent P X (Y ⁻¹' {y.1}) * (P.map Y).real {y.1}) ∧
      (∫ ω, X ω ∂P = ∫ ω, condExpectationRV P X Y ω ∂P) := by
  have hX_ae : AEMeasurable X P := hInt.aestronglyMeasurable.aemeasurable
  have hpart : ∫ ω, X ω ∂P = ∑' i : ι, condExpectationEvent P X (B i) * P.real (B i) := by
    have h1 : ∫ ω, X ω ∂P = ∫ ω in ⋃ i, B i, X ω ∂P := by rw [hBuniv, setIntegral_univ]
    rw [h1, integral_iUnion hBm hBdisj hInt.integrableOn]
    exact tsum_congr fun i ↦ (condExpectationEvent_mul_measureReal hX_ae hInt hSX hsuppX (B i)).symm
  have : Countable SY := hSY.to_subtype
  have hrv_sum : ∫ ω, X ω ∂P =
      ∑' y : SY, condExpectationEvent P X (Y ⁻¹' {y.1}) * (P.map Y).real {y.1} := by
    have hU_ae : (Set.univ : Set Ω) =ᵐ[P] ⋃ y : SY, Y ⁻¹' {y.1} := by
      filter_upwards [hsuppY] with ω hω
      exact ⟨fun _ ↦ Set.mem_iUnion.mpr ⟨⟨Y ω, hω⟩, rfl⟩, fun _ ↦ trivial⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun y : SY ↦ Y ⁻¹' {y.1}) := fun y₁ y₂ hne ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Subtype.ext (h1.symm.trans h2))
    rw [← setIntegral_univ, setIntegral_congr_set hU_ae,
      integral_iUnion (fun y : SY ↦ hY (measurableSet_singleton y.1)) hdisj hInt.integrableOn]
    refine tsum_congr fun y ↦ ?_
    rw [measureReal_def, Measure.map_apply hY (measurableSet_singleton y.1), ← measureReal_def]
    exact (condExpectationEvent_mul_measureReal hX_ae hInt hSX hsuppX (Y ⁻¹' {y.1})).symm
  have hrv_int : ∫ ω, X ω ∂P = ∫ ω, condExpectationRV P X Y ω ∂P := by
    have hae := condExpectationRV_ae_eq_condExp hInt hY hSX hsuppX hSY hsuppY
    rw [integral_congr_ae hae, integral_condExp hY.comap_le]
  exact ⟨hpart, hrv_sum, hrv_int⟩

/-- Linearity of expectation (`dist.tex:1152-1166`): `E(a X + b Y) = a E(X) + b E(Y)`. -/
theorem discrete_expectation_linear_combo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) (a b : ℝ) :
    ∫ ω, (a * X ω + b * Y ω) ∂P = a * (∫ ω, X ω ∂P) + b * (∫ ω, Y ω ∂P) := by
  rw [integral_add (hX.const_mul a) (hY.const_mul b), integral_const_mul, integral_const_mul]

end ConditionalExpectation

/-! ### 5. Worked Conditional Expectation Examples -/

section ConditionalExpectationExamples

/-- First-6 fair die rolls (`dist.tex:1168-1189`): `X ~ trial-count Geo(1/6)` has
`E[X] = 6`, `E[X^2] = 66`, `Var[X] = 30`, with `E[X | B₁] = 1`, `E[X | B₁ᶜ] = 7`,
`E[X^2 | B₁] = 1`, `E[X^2 | B₁ᶜ] = 79`. Also proves the erratum at `dist.tex:1181`
where the printed `E(X^2 | B₁) + E(X^2 | B₁ᶜ) P(B₁ᶜ)` omits the `P(B₁) = 1/6` factor. -/
theorem firstSix_die_moments :
    let p6 : I := ⟨1 / 6, by norm_num, by norm_num⟩
    let μ : Measure ℝ := (geometricMeasure p6).map (fun k : ℕ ↦ (k : ℝ) + 1)
    let B₁ : Set ℝ := {(1 : ℝ)}
    IsProbabilityMeasure μ ∧
      μ.real B₁ = 1 / 6 ∧
      μ.real B₁ᶜ = 5 / 6 ∧
      condExpectationEvent μ id B₁ = 1 ∧
      condExpectationEvent μ id B₁ᶜ = 7 ∧
      ∫ x, x ∂μ = 6 ∧
      condExpectationEvent μ (fun x ↦ x ^ 2) B₁ = 1 ∧
      condExpectationEvent μ (fun x ↦ x ^ 2) B₁ᶜ = 79 ∧
      ∫ x, x ^ 2 ∂μ = 66 ∧
      Var[id; μ] = 30 ∧
      ∫ x, x ^ 2 ∂μ = condExpectationEvent μ (fun x ↦ x ^ 2) B₁ * μ.real B₁ +
        condExpectationEvent μ (fun x ↦ x ^ 2) B₁ᶜ * μ.real B₁ᶜ ∧
      (condExpectationEvent μ (fun x ↦ x ^ 2) B₁ +
        condExpectationEvent μ (fun x ↦ x ^ 2) B₁ᶜ * μ.real B₁ᶜ = 401 / 6 ∧
       condExpectationEvent μ (fun x ↦ x ^ 2) B₁ +
        condExpectationEvent μ (fun x ↦ x ^ 2) B₁ᶜ * μ.real B₁ᶜ ≠ ∫ x, x ^ 2 ∂μ) := by
  intro p6 μ B₁
  have hp6 : p6 ≠ 0 := by intro h; have := congrArg Subtype.val h; norm_num [p6] at this
  have hmeas_shift : Measurable (fun k : ℕ ↦ (k : ℝ) + 1) := measurable_of_countable _
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hmeas_shift.aemeasurable).mpr inferInstance
  have hmom := (classical_discrete_moments p6 hp6 0 0).2.2.1
  have hEX : ∫ x, x ∂μ = 6 := by simpa [μ, p6] using hmom.1
  have hEX2 : ∫ x, x ^ 2 ∂μ = 66 := by
    have h := hmom.2.2.1; simp only [μ, p6] at h ⊢; linarith
  have hVar : Var[id; μ] = 30 := by
    have h := hmom.2.2.2; simp only [μ, p6] at h ⊢; linarith
  have hB1_real : μ.real B₁ = 1 / 6 := by
    rw [measureReal_def, Measure.map_apply hmeas_shift (measurableSet_singleton 1)]
    have hpre : (fun k : ℕ ↦ (k : ℝ) + 1) ⁻¹' B₁ = {0} := by ext k; simp [B₁]
    rw [hpre, ← measureReal_def, geometricMeasure_real_singleton hp6 0]
    norm_num [p6]
  have hB1_ne : μ B₁ ≠ 0 := fun h0 ↦ by
    have : μ.real B₁ = 0 := by simp [measureReal_def, h0]
    linarith [hB1_real]
  have hB1c_real : μ.real B₁ᶜ = 5 / 6 := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton 1), hB1_real]; norm_num
  have hS_cnt : (Set.range (fun k : ℕ ↦ (k : ℝ) + 1)).Countable := Set.countable_range _
  have hS2_cnt : (Set.range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2)).Countable := Set.countable_range _
  have hsupp_μ : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℕ ↦ (k : ℝ) + 1) := by
    rw [ae_iff]
    change μ (Set.range (fun k : ℕ ↦ (k : ℝ) + 1))ᶜ = 0
    rw [Measure.map_apply hmeas_shift hS_cnt.measurableSet.compl]
    have hempty : (fun k : ℕ ↦ (k : ℝ) + 1) ⁻¹' (Set.range (fun k : ℕ ↦ (k : ℝ) + 1))ᶜ = ∅ := by
      ext k; simp
    simp [hempty]
  have hlp_μ : MemLp (id : ℝ → ℝ) 2 μ := by
    have hν : (geometricMeasure p6).map (Nat.cast : ℕ → ℝ) =
        (negativeBinomialMeasure 1 (p6 : ℝ)).map (Nat.cast : ℕ → ℝ) := by
      rw [geometricMeasure_eq_negativeBinomialMeasure_one p6 hp6]
    have hlp : MemLp (id : ℝ → ℝ) 2 ((geometricMeasure p6).map (Nat.cast : ℕ → ℝ)) := by
      rw [hν]; exact memLp_id_map_cast_negativeBinomialMeasure 2
    have hμ_eq : μ = ((geometricMeasure p6).map (Nat.cast : ℕ → ℝ)).map (fun x : ℝ ↦ x + 1) := by
      simp only [μ, Measure.map_map (by fun_prop : Measurable fun x : ℝ ↦ x + 1)
        (measurable_of_countable _)]; rfl
    rw [hμ_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
      (hlp.add (memLp_const 1))
  have hInt1 : Integrable (id : ℝ → ℝ) μ := hlp_μ.integrable one_le_two
  have hInt2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := hlp_μ.integrable_sq
  have hcond_B1 : μ[|B₁] = Measure.dirac 1 := by
    ext s hs
    rw [cond_apply (measurableSet_singleton 1) μ s, Measure.dirac_apply' 1 hs]
    by_cases h1 : (1 : ℝ) ∈ s
    · have hinter : B₁ ∩ s = B₁ := Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr h1)
      rw [hinter, ENNReal.inv_mul_cancel hB1_ne (measure_ne_top _ _), Set.indicator_of_mem h1]
      rfl
    · have hinter : B₁ ∩ s = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, B₁, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        rintro rfl
        exact h1
      rw [hinter, measure_empty, mul_zero, Set.indicator_of_notMem h1]
  have hsupp2 : ∀ᵐ x ∂μ, x ^ 2 ∈ Set.range (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) := by
    filter_upwards [hsupp_μ] with x hx
    rcases hx with ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  have hEX_B1 : condExpectationEvent μ id B₁ = 1 := by
    rw [condExpectationEvent_eq_integral aemeasurable_id hInt1 hS_cnt hsupp_μ B₁,
      hcond_B1, integral_dirac]; rfl
  have hEX_B1c : condExpectationEvent μ id B₁ᶜ = 7 := by
    rw [condExpectationEvent_eq_integral aemeasurable_id hInt1 hS_cnt hsupp_μ B₁ᶜ,
      integral_cond_compl_singleton hInt1, smul_eq_mul, smul_eq_mul]
    have h1 : μ.real {1} = 1 / 6 := hB1_real
    simp only [id_eq, h1, hEX]; norm_num
  have hEX2_B1 : condExpectationEvent μ (fun x ↦ x ^ 2) B₁ = 1 := by
    rw [condExpectationEvent_eq_integral (by fun_prop) hInt2 hS2_cnt hsupp2 B₁,
      hcond_B1, integral_dirac]; norm_num
  have hEX2_B1c : condExpectationEvent μ (fun x ↦ x ^ 2) B₁ᶜ = 79 := by
    rw [condExpectationEvent_eq_integral (by fun_prop) hInt2 hS2_cnt hsupp2 B₁ᶜ,
      integral_cond_compl_singleton hInt2, smul_eq_mul, smul_eq_mul]
    have h1 : μ.real {1} = 1 / 6 := hB1_real
    simp only [h1, hEX2]; norm_num
  exact ⟨hprob, hB1_real, hB1c_real, hEX_B1, hEX_B1c, hEX, hEX2_B1, hEX2_B1c, hEX2, hVar,
    by rw [hEX2, hEX2_B1, hEX2_B1c, hB1_real, hB1c_real]; norm_num,
    by rw [hEX2_B1, hEX2_B1c, hB1c_real]; norm_num,
    by rw [hEX2, hEX2_B1, hEX2_B1c, hB1c_real]; norm_num⟩

/-- Number of spaghetti loops formed when tying `2n` noodle ends according to a perfect matching
`D : PerfectMatching (Fin n × Bool)` against the intrinsic strand pairing `(i, b) ↦ (i, !b)`
(`dist.tex:1191-1216`). -/
noncomputable def loopCount {n : ℕ} (D : PerfectMatching (Fin n × Bool)) : ℕ :=
  orbitCount (Equiv.prodCongrRight (fun _ : Fin n ↦ Equiv.swap false true) * D.val) / 2

/-- Unapplied definitional equation for `loopCount`. -/
theorem loopCount_def (n : ℕ) :
    (loopCount (n := n)) = fun D ↦
      orbitCount (Equiv.prodCongrRight (fun _ : Fin n ↦ Equiv.swap false true) * D.val) / 2 := by
  rfl

/-- Evaluation equation for `loopCount`. -/
@[simp]
theorem loopCount_apply {n : ℕ} (D : PerfectMatching (Fin n × Bool)) :
    loopCount D =
      orbitCount (Equiv.prodCongrRight (fun _ : Fin n ↦ Equiv.swap false true) * D.val) / 2 := by
  rfl

/-- `loopCount D` equals the number of connected components (loops) of the 2-regular graph formed
by the `n` spaghetti strands and the `n` random ties `D`. -/
theorem loopCount_eq_card_quotient {n : ℕ} (D : PerfectMatching (Fin n × Bool)) :
    loopCount D = Nat.card (Quotient (Relation.EqvGen.setoid fun a b : Fin n × Bool ↦
      b = D.val a ∨ b = (Equiv.prodCongrRight (fun _ : Fin n ↦ Equiv.swap false true)) a)) := by
  have hT : IsPerfectMatching (Equiv.prodCongrRight (fun _ : Fin n ↦ Equiv.swap false true)) :=
    isPerfectMatching_iff.mpr ⟨fun ⟨i, b⟩ ↦ by cases b <;> simp, fun ⟨i, b⟩ ↦ by cases b <;> simp⟩
  have h2 := hT.two_mul_card_quotient_eqvGen D.2
  rw [loopCount_apply, ← h2]
  omega

private def spaghettiSubEquiv (n : ℕ) :
    Fin n × Bool ≃
      {x : Fin (n + 1) × Bool // x ≠ (Fin.last n, false) ∧ x ≠ (Fin.last n, true)} where
  toFun p := ⟨(p.1.castSucc, p.2),
    fun h ↦ Fin.castSucc_ne_last p.1 (congrArg Prod.fst h),
    fun h ↦ Fin.castSucc_ne_last p.1 (congrArg Prod.fst h)⟩
  invFun x :=
    ⟨x.1.1.castPred fun h ↦ by
        cases hb : x.1.2
        · exact x.2.1 (Prod.ext h hb)
        · exact x.2.2 (Prod.ext h hb),
      x.1.2⟩
  left_inv p := by ext <;> simp
  right_inv x := by ext <;> simp

private lemma loopCount_of_val_last_eq {n : ℕ} (D : PerfectMatching (Fin (n + 1) × Bool))
    (hab : D.val (Fin.last n, false) = (Fin.last n, true)) :
    loopCount D =
      loopCount ((PerfectMatching.congr (spaghettiSubEquiv n)).symm (D.restrict hab)) + 1 := by
  let a : Fin (n + 1) × Bool := (Fin.last n, false)
  let b : Fin (n + 1) × Bool := (Fin.last n, true)
  have hab_ne : a ≠ b := by simp [a, b]
  let T₁ : Equiv.Perm (Fin (n + 1) × Bool) :=
    Equiv.prodCongrRight fun _ : Fin (n + 1) ↦ Equiv.swap false true
  let T₀ : Equiv.Perm (Fin n × Bool) :=
    Equiv.prodCongrRight fun _ : Fin n ↦ Equiv.swap false true
  let D' : PerfectMatching (Fin n × Bool) :=
    (PerfectMatching.congr (spaghettiSubEquiv n)).symm (D.restrict hab)
  have hT₁_a : T₁ a = b := by simp [T₁, a, b]
  have hD_b : D.val b = a := D.apply_eq_of_apply_eq hab
  have hfix_b : (T₁ * D.val) b = b := by simp [Equiv.Perm.mul_apply, hD_b, hT₁_a]
  have hinv_b : ∀ x : Fin (n + 1) × Bool, (T₁ * D.val) x ≠ b ↔ x ≠ b := fun x ↦ by
    constructor <;> intro hx h <;> apply hx
    · rw [h, hfix_b]
    · exact (T₁ * D.val).injective (h.trans hfix_b.symm)
  let τ₁ : Equiv.Perm {x : Fin (n + 1) × Bool // x ≠ b} := (T₁ * D.val).subtypePerm hinv_b
  have hstep1 : orbitCount τ₁ + 1 = orbitCount (T₁ * D.val) :=
    orbitCount_add_one_eq_of_semiconj Subtype.val_injective (fun x ↦ x.2)
      (fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩) (fun x ↦ rfl)
  let f₁ : Fin n × Bool → {x : Fin (n + 1) × Bool // x ≠ b} := fun p ↦
    ⟨(spaghettiSubEquiv n p).1, (spaghettiSubEquiv n p).2.2⟩
  have hf₁_inj : Function.Injective f₁ := fun p q hpq ↦ by
    have hval : (f₁ p).1 = (f₁ q).1 := congrArg Subtype.val hpq
    exact (spaghettiSubEquiv n).injective (Subtype.ext hval)
  have hf₁_ne : ∀ p, f₁ p ≠ ⟨a, hab_ne⟩ := fun p h ↦
    (spaghettiSubEquiv n p).2.1 (congrArg Subtype.val h)
  have hf₁_surj : ∀ y : {x : Fin (n + 1) × Bool // x ≠ b},
      y ≠ ⟨a, hab_ne⟩ → ∃ p, f₁ p = y := fun y hy ↦ by
    have hya : y.1 ≠ a := fun h ↦ hy (Subtype.ext h)
    refine ⟨(spaghettiSubEquiv n).symm ⟨y.1, hya, y.2⟩, ?_⟩
    have heq : ((spaghettiSubEquiv n) ((spaghettiSubEquiv n).symm ⟨y.1, hya, y.2⟩)).1 = y.1 :=
      congrArg Subtype.val ((spaghettiSubEquiv n).apply_symm_apply ⟨y.1, hya, y.2⟩)
    exact Subtype.ext heq
  have hf₁_comm : Function.Semiconj f₁ (T₀ * D'.val) τ₁ := fun p ↦ by
    apply Subtype.ext
    change (spaghettiSubEquiv n ((T₀ * D'.val) p)).1 = (T₁ * D.val) (spaghettiSubEquiv n p).1
    have hD' : (spaghettiSubEquiv n (D'.val p)).1 = D.val (spaghettiSubEquiv n p).1 := by
      have hc := PerfectMatching.congr_val_apply_apply (spaghettiSubEquiv n) D' p
      have hre : PerfectMatching.congr (spaghettiSubEquiv n) D' = D.restrict hab :=
        (PerfectMatching.congr (spaghettiSubEquiv n)).apply_symm_apply _
      rw [hre] at hc
      exact (congrArg Subtype.val hc).symm.trans (D.restrict_apply_coe hab _)
    have hTcomm : ∀ q : Fin n × Bool,
        (spaghettiSubEquiv n (T₀ q)).1 = T₁ (spaghettiSubEquiv n q).1 := fun ⟨i, s⟩ ↦ by
      cases s <;> simp [spaghettiSubEquiv, T₀, T₁]
    simp only [Equiv.Perm.mul_apply, hTcomm, hD']
  have hstep2 : orbitCount (T₀ * D'.val) + 1 = orbitCount τ₁ :=
    orbitCount_add_one_eq_of_semiconj hf₁_inj hf₁_ne hf₁_surj hf₁_comm
  have horb : orbitCount (T₁ * D.val) = orbitCount (T₀ * D'.val) + 2 := by omega
  simp only [loopCount_apply, T₁, T₀, D'] at horb ⊢
  omega

private lemma spaghetti_sum_and_card_rec (n : ℕ) :
    Fintype.card (PerfectMatching (Fin (n + 1) × Bool)) =
      (2 * n + 1) * Fintype.card (PerfectMatching (Fin n × Bool)) ∧
    ∑ D : PerfectMatching (Fin (n + 1) × Bool), (loopCount D : ℝ) =
      (2 * (n : ℝ) + 1) * (∑ D : PerfectMatching (Fin n × Bool), (loopCount D : ℝ)) +
        (Fintype.card (PerfectMatching (Fin n × Bool)) : ℝ) := by
  let a : Fin (n + 1) × Bool := (Fin.last n, false)
  let b : Fin (n + 1) × Bool := (Fin.last n, true)
  have hab : a ≠ b := by simp [a, b]
  let T₁ : Equiv.Perm (Fin (n + 1) × Bool) :=
    Equiv.prodCongrRight fun _ : Fin (n + 1) ↦ Equiv.swap false true
  let proj : PerfectMatching (Fin (n + 1) × Bool) → {x : Fin (n + 1) × Bool // x ≠ a} :=
    fun D ↦ ⟨D.val a, D.apply_ne a⟩
  let eBase : {D : PerfectMatching (Fin (n + 1) × Bool) // D.val a = b} ≃
      PerfectMatching (Fin n × Bool) :=
    (PerfectMatching.fiberEquiv hab).trans (PerfectMatching.congr (spaghettiSubEquiv n)).symm
  have hcard_idx : Fintype.card {x : Fin (n + 1) × Bool // x ≠ a} = 2 * n + 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unique]
    omega
  let eFib (c : {x : Fin (n + 1) × Bool // x ≠ a}) :
      {D : PerfectMatching (Fin (n + 1) × Bool) // proj D = c} ≃
        PerfectMatching (Fin n × Bool) :=
    { toFun := fun D ↦ eBase ⟨D.1.reconnect a b, PerfectMatching.reconnect_val_self hab.symm⟩
      invFun := fun E ↦
        ⟨(eBase.symm E).1.reconnect a c.1,
          Subtype.ext (PerfectMatching.reconnect_val_self c.2)⟩
      left_inv := fun D ↦ by
        apply Subtype.ext
        have hc : D.1.val a = c.1 := congrArg Subtype.val D.2
        have h1 : (eBase.symm (eBase ⟨D.1.reconnect a b,
            PerfectMatching.reconnect_val_self hab.symm⟩)).1 = D.1.reconnect a b :=
          congrArg Subtype.val (eBase.symm_apply_apply _)
        change (eBase.symm (eBase ⟨D.1.reconnect a b,
          PerfectMatching.reconnect_val_self hab.symm⟩)).1.reconnect a c.1 = D.1
        rw [h1, ← hc, PerfectMatching.reconnect_reconnect_val]
      right_inv := fun E ↦ by
        have h1 := PerfectMatching.reconnect_reconnect_val (D := (eBase.symm E).1) (a := a)
          (b := c.1)
        rw [(eBase.symm E).2] at h1
        exact (congrArg eBase (Subtype.ext h1)).trans (eBase.apply_symm_apply E) }
  have hcard : Fintype.card (PerfectMatching (Fin (n + 1) × Bool)) =
      (2 * n + 1) * Fintype.card (PerfectMatching (Fin n × Bool)) := by
    calc
      Fintype.card (PerfectMatching (Fin (n + 1) × Bool))
          = Fintype.card (Σ c, {D // proj D = c}) :=
            Fintype.card_congr (Equiv.sigmaFiberEquiv proj).symm
      _ = ∑ c : {x : Fin (n + 1) × Bool // x ≠ a}, Fintype.card {D // proj D = c} :=
            Fintype.card_sigma
      _ = ∑ _c : {x : Fin (n + 1) × Bool // x ≠ a},
            Fintype.card (PerfectMatching (Fin n × Bool)) :=
            Finset.sum_congr rfl fun c _ ↦ Fintype.card_congr (eFib c)
      _ = (2 * n + 1) * Fintype.card (PerfectMatching (Fin n × Bool)) := by
            rw [Finset.sum_const, Finset.card_univ, hcard_idx, smul_eq_mul]
  have hsum : ∑ D : PerfectMatching (Fin (n + 1) × Bool), (loopCount D : ℝ) =
      (2 * (n : ℝ) + 1) * (∑ D : PerfectMatching (Fin n × Bool), (loopCount D : ℝ)) +
        (Fintype.card (PerfectMatching (Fin n × Bool)) : ℝ) := by
    have hsplit : ∑ D : PerfectMatching (Fin (n + 1) × Bool), (loopCount D : ℝ) =
        ∑ p : Σ c, {D // proj D = c}, (loopCount p.2.1 : ℝ) :=
      Fintype.sum_equiv (Equiv.sigmaFiberEquiv proj).symm _ _ fun _ ↦ rfl
    rw [hsplit, Fintype.sum_sigma]
    have hfib_sum : ∀ c : {x : Fin (n + 1) × Bool // x ≠ a},
        ∑ D : {D // proj D = c}, (loopCount D.1 : ℝ) =
          (∑ E : PerfectMatching (Fin n × Bool), (loopCount E : ℝ)) +
            if c.1 = b then (Fintype.card (PerfectMatching (Fin n × Bool)) : ℝ) else 0 := fun c ↦ by
      by_cases hcb : c.1 = b
      · simp only [hcb, ↓reduceIte]
        rw [Fintype.sum_equiv (eFib c) _ (fun E ↦ (loopCount E : ℝ) + 1) (fun D ↦ ?_),
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have hDa : D.1.val a = b := (congrArg Subtype.val D.2).trans hcb
        have hrec : D.1.reconnect a b = D.1 := by
          rw [← hDa, PerfectMatching.reconnect_partner]
        have hres : (D.1.reconnect a b).restrict (PerfectMatching.reconnect_val_self hab.symm) =
            D.1.restrict hDa := by
          apply Subtype.ext; apply Equiv.ext; intro x; apply Subtype.ext
          rw [PerfectMatching.restrict_apply_coe, PerfectMatching.restrict_apply_coe, hrec]
        have heval : eFib c D =
            (PerfectMatching.congr (spaghettiSubEquiv n)).symm (D.1.restrict hDa) := by
          simp only [eFib, eBase, Equiv.coe_fn_mk, Equiv.trans_apply,
            PerfectMatching.fiberEquiv_apply, hres]
        rw [loopCount_of_val_last_eq D.1 hDa, ← heval]
        push_cast; ring
      · simp only [hcb, ↓reduceIte, add_zero]
        refine Fintype.sum_equiv (eFib c) _ (fun E ↦ (loopCount E : ℝ)) fun D ↦ ?_
        have hDa : D.1.val a ≠ T₁ a := by
          have h1 : D.1.val a = c.1 := congrArg Subtype.val D.2
          have h2 : T₁ a = b := by simp [T₁, a, b]
          rw [h1, h2]; exact hcb
        have hT₁_inv : T₁ (T₁ a) = a := by simp [T₁, a]
        have hT₁_ne : T₁ a ≠ a := by simp [T₁, a]
        have horb := PerfectMatching.orbitCount_mul_reconnect D.1 hT₁_inv hT₁_ne hDa
        have hT₁a : T₁ a = b := by simp [T₁, a, b]
        rw [hT₁a] at horb
        have hl1 := loopCount_of_val_last_eq (D.1.reconnect a b)
          (PerfectMatching.reconnect_val_self hab.symm)
        have heval : eFib c D = (PerfectMatching.congr (spaghettiSubEquiv n)).symm
            ((D.1.reconnect a b).restrict (PerfectMatching.reconnect_val_self hab.symm)) := by
          simp only [eFib, eBase, Equiv.coe_fn_mk, Equiv.trans_apply,
            PerfectMatching.fiberEquiv_apply]
        rw [← heval] at hl1
        have hlc : loopCount D.1 = loopCount (eFib c D) := by
          simp only [loopCount_apply] at hl1 ⊢
          have horb' : orbitCount ((Equiv.prodCongrRight fun _ : Fin (n + 1) ↦
              Equiv.swap false true) * (D.1.reconnect a b).val) =
              orbitCount ((Equiv.prodCongrRight fun _ : Fin (n + 1) ↦
              Equiv.swap false true) * D.1.val) + 2 := horb
          omega
        exact_mod_cast hlc
    simp_rw [hfib_sum]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard_idx, nsmul_eq_mul]
    have hite' : ∑ c : {x : Fin (n + 1) × Bool // x ≠ a},
        (if c.1 = b then (Fintype.card (PerfectMatching (Fin n × Bool)) : ℝ) else 0) =
        ∑ c : {x : Fin (n + 1) × Bool // x ≠ a},
          (if c = ⟨b, hab.symm⟩ then (Fintype.card (PerfectMatching (Fin n × Bool)) : ℝ) else 0) :=
      Finset.sum_congr rfl fun c _ ↦ by
        by_cases h : c = ⟨b, hab.symm⟩
        · simp [h]
        · have hne : c.1 ≠ b := fun h1 ↦ h (Subtype.ext h1)
          simp [h, hne]
    rw [hite', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    push_cast; ring
  exact ⟨hcard, hsum⟩

private lemma oddHarmonic_eq_harmonic_sub (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / (2 * (k : ℝ) + 1) =
      (harmonic (2 * n) : ℝ) - (1 / 2 : ℝ) * (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      harmonic_succ, harmonic_succ, harmonic_succ]
    push_cast
    have hne : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring

/-- Expected number of loops in a bowl of `n` spaghetti strands (`dist.tex:1191-1216`):
modeled uniformly on `PerfectMatching (Fin n × Bool)`, proves `E(1) = 1`, the recurrence
`E(n + 1) = E(n) + 1 / (2n + 1)`, the exact sum `E(n) = ∑ k < n, 1 / (2k + 1)`, the asymptotic
`E(n) / ((1/2) ln n) → 1`, and the errata (`dist.tex:1200, 1205, 1214`: `E(n) / ln n → 1/2`
so `¬ Tendsto (E(n) / ln n) (𝓝 1)`, and on the 1-indexed `i`-th step `1 ≤ i ≤ n` there are
`n - i + 1` remaining noodles and `2(n - i + 1)` ends, leaving `2(n - i) + 1` other ends). -/
theorem spaghetti_bowl_expected_loops :
    let E : ℕ → ℝ := fun n ↦
      (∑ D : PerfectMatching (Fin n × Bool), (loopCount D : ℝ)) /
        (Fintype.card (PerfectMatching (Fin n × Bool)) : ℝ)
    E 1 = 1 ∧
      (∀ n : ℕ, E (n + 1) = E n + 1 / (2 * (n : ℝ) + 1)) ∧
      (∀ n : ℕ, E n = ∑ k ∈ Finset.range n, (1 : ℝ) / (2 * (k : ℝ) + 1)) ∧
      Tendsto (fun n : ℕ ↦ E n / ((1 / 2 : ℝ) * Real.log n)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ E n / Real.log n) atTop (𝓝 (1 / 2)) ∧
      ¬ Tendsto (fun n : ℕ ↦ E n / Real.log n) atTop (𝓝 1) ∧
      (∀ n i : ℕ, 1 ≤ i → i ≤ n →
        2 * (n - i + 1) - 1 = 2 * (n - i) + 1 ∧ n - i + 1 ≠ n - i ∧
        2 * (n - i + 1) ≠ 2 * (n - i) + 1) := by
  intro E
  have hcard_pos : ∀ n : ℕ, 0 < Fintype.card (PerfectMatching (Fin n × Bool)) := by
    intro n
    induction n with
    | zero =>
      rw [card_perfectMatching (Fin 0 × Bool) (m := 0) (by simp)]
      decide
    | succ n ih =>
      rw [(spaghetti_sum_and_card_rec n).1]
      positivity
  have hE_eq : ∀ n : ℕ, E n = (∑ D : PerfectMatching (Fin n × Bool), (loopCount D : ℝ)) /
      (Fintype.card (PerfectMatching (Fin n × Bool)) : ℝ) := fun _ ↦ rfl
  have hE0 : E 0 = 0 := by
    rw [hE_eq 0]
    have hzero : ∀ D : PerfectMatching (Fin 0 × Bool), loopCount D = 0 := fun D ↦ by
      rw [loopCount_apply]
      have hle := Equiv.Perm.orbitCount_le_card
        (Equiv.prodCongrRight (fun _ : Fin 0 ↦ Equiv.swap false true) * D.val)
      have hcard0 : Nat.card (Fin 0 × Bool) = 0 := by simp
      omega
    simp only [hzero, Nat.cast_zero, Finset.sum_const_zero, zero_div]
  have hrec : ∀ n : ℕ, E (n + 1) = E n + 1 / (2 * (n : ℝ) + 1) := fun n ↦ by
    rw [hE_eq (n + 1), hE_eq n, (spaghetti_sum_and_card_rec n).1,
      (spaghetti_sum_and_card_rec n).2]
    have hc : (Fintype.card (PerfectMatching (Fin n × Bool)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (hcard_pos n).ne'
    have h2 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp [hc, h2]
  have hclosed : ∀ n : ℕ, E n = ∑ k ∈ Finset.range n, (1 : ℝ) / (2 * (k : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp [hE0]
    | succ n ih => rw [hrec n, ih, Finset.sum_range_succ]
  have hE1 : E 1 = 1 := by rw [hclosed 1]; simp
  have htend_half : Tendsto (fun n : ℕ ↦ E n / Real.log n) atTop (𝓝 (1 / 2)) := by
    have hlog_inf : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlo : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - (1 / 2 : ℝ) / Real.log (n : ℝ))
        atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_inf)
    have hhi : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) + (1 + Real.log 2) / Real.log (n : ℝ))
        atTop (𝓝 (1 / 2)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_inf)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [hclosed n, oddHarmonic_eq_harmonic_sub n]
      have h1 : Real.log (2 * n + 1 : ℕ) ≤ (harmonic (2 * n) : ℝ) := log_add_one_le_harmonic (2 * n)
      have h2 : (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (2 * n + 1 : ℕ) :=
        Real.log_le_log hn_pos (by push_cast; linarith)
      have hbound : (1 / 2 : ℝ) * Real.log (n : ℝ) - 1 / 2 ≤
          (harmonic (2 * n) : ℝ) - (1 / 2 : ℝ) * (harmonic n : ℝ) := by linarith
      have hdiv := div_le_div_of_nonneg_right hbound hlog_pos.le
      calc
        (1 / 2 : ℝ) - (1 / 2 : ℝ) / Real.log (n : ℝ)
            = ((1 / 2 : ℝ) * Real.log (n : ℝ) - 1 / 2) / Real.log (n : ℝ) := by
              field_simp [hlog_pos.ne']
        _ ≤ ((harmonic (2 * n) : ℝ) - (1 / 2 : ℝ) * (harmonic n : ℝ)) / Real.log (n : ℝ) := hdiv
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [hclosed n, oddHarmonic_eq_harmonic_sub n]
      have h1 : (harmonic (2 * n) : ℝ) ≤ 1 + Real.log (2 * n : ℕ) :=
        harmonic_le_one_add_log (2 * n)
      have h2 : Real.log (n + 1 : ℕ) ≤ (harmonic n : ℝ) := log_add_one_le_harmonic n
      have hlog_le : Real.log (n : ℝ) ≤ Real.log (n + 1 : ℕ) :=
        Real.log_le_log hn_pos (by push_cast; linarith)
      have hlog2n : Real.log (2 * n : ℕ) = Real.log 2 + Real.log (n : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hn_pos.ne']
      have hbound : (harmonic (2 * n) : ℝ) - (1 / 2 : ℝ) * (harmonic n : ℝ) ≤
          (1 / 2 : ℝ) * Real.log (n : ℝ) + (1 + Real.log 2) := by linarith
      have hdiv := div_le_div_of_nonneg_right hbound hlog_pos.le
      calc
        ((harmonic (2 * n) : ℝ) - (1 / 2 : ℝ) * (harmonic n : ℝ)) / Real.log (n : ℝ)
            ≤ ((1 / 2 : ℝ) * Real.log (n : ℝ) + (1 + Real.log 2)) / Real.log (n : ℝ) := hdiv
        _ = (1 / 2 : ℝ) + (1 + Real.log 2) / Real.log (n : ℝ) := by
              field_simp [hlog_pos.ne']
  have htend_one : Tendsto (fun n : ℕ ↦ E n / ((1 / 2 : ℝ) * Real.log n)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ ↦ 2 * (E n / Real.log n)) atTop (𝓝 (2 * (1 / 2 : ℝ))) :=
      htend_half.const_mul 2
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h2
    refine h2.congr fun n ↦ ?_; ring
  have hnot_one : ¬ Tendsto (fun n : ℕ ↦ E n / Real.log n) atTop (𝓝 1) := fun h1 ↦ by
    have heq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique htend_half h1
    norm_num at heq
  exact ⟨hE1, hrec, hclosed, htend_one, htend_half, hnot_one,
    fun n i hi hin ↦ ⟨by omega, by omega, by omega⟩⟩

end ConditionalExpectationExamples

/-! ### 6. Discrete Total Probability and Derived Independent PMFs -/

section DiscreteTotalProbabilityAndDerivedPMFs

/-- Discrete law of total probability (`dist.tex:1221-1226`):
`P(Y ∈ A) = ∑_x P(Y ∈ A | X = x) p_X(x) = ∑_x ∑_{y ∈ A} p_{Y | X}(y | x) p_X(x)`. -/
theorem discrete_total_probability_rv {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) {SX : Set α} (hSX : SX.Countable)
    (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX) {SY : Set β} (hSY : SY.Countable)
    (hsuppY : ∀ᵐ ω ∂P, Y ω ∈ SY) {A : Set β} (hA : MeasurableSet A) :
    P.real (Y ⁻¹' A) =
      ∑' x : SX, (P[|X ⁻¹' {x.1}]).real (Y ⁻¹' A) * (P.map X).real {x.1} ∧
    P.real (Y ⁻¹' A) =
      ∑' x : SX, (∑' y : ↥(SY ∩ A), condPMF P Y X y.1 x.1) * (P.map X).real {x.1} := by
  have : Countable SX := hSX.to_subtype
  have hS' : (SY ∩ A).Countable := hSY.mono Set.inter_subset_left
  have : Countable ↥(SY ∩ A) := hS'.to_subtype
  have hU_ae : (Y ⁻¹' A : Set Ω) =ᵐ[P] ⋃ x : SX, Y ⁻¹' A ∩ X ⁻¹' {x.1} := by
    filter_upwards [hsuppX] with ω hω
    exact ⟨fun h ↦ Set.mem_iUnion.mpr ⟨⟨X ω, hω⟩, h, rfl⟩,
      fun h ↦ (Set.iUnion_subset fun _ ↦ Set.inter_subset_left) h⟩
  have hm_fib : ∀ x : SX, MeasurableSet (Y ⁻¹' A ∩ X ⁻¹' {x.1}) := fun x ↦
    (hY hA).inter (hX (measurableSet_singleton x.1))
  have hdisj : Pairwise (Function.onFun Disjoint fun x : SX ↦ Y ⁻¹' A ∩ X ⁻¹' {x.1}) :=
    fun x₁ x₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Subtype.ext (h1.2.symm.trans h2.2))
  have h1 : P.real (Y ⁻¹' A) =
      ∑' x : SX, (P[|X ⁻¹' {x.1}]).real (Y ⁻¹' A) * (P.map X).real {x.1} := by
    have hu := @measure_iUnion _ _ _ P _ _ hdisj hm_fib
    rw [← measure_congr hU_ae] at hu
    rw [measureReal_def, hu, ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
    refine tsum_congr fun x ↦ ?_
    rw [measureReal_def, cond_apply (hX (measurableSet_singleton x.1)), ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, measureReal_def (P.map X),
      Measure.map_apply hX (measurableSet_singleton x.1), ← measureReal_def, ← measureReal_def,
      Set.inter_comm (X ⁻¹' {x.1}) (Y ⁻¹' A)]
    by_cases hPx : P.real (X ⁻¹' {x.1}) = 0
    · have h0 : P.real (Y ⁻¹' A ∩ X ⁻¹' {x.1}) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans hPx.le) measureReal_nonneg
      simp [hPx, h0]
    · field_simp [hPx]
  have hfib_eq : ∀ x : SX,
      (P[|X ⁻¹' {x.1}]).real (Y ⁻¹' A) * (P.map X).real {x.1} =
        (∑' y : ↥(SY ∩ A), condPMF P Y X y.1 x.1) * (P.map X).real {x.1} := fun x ↦ by
    by_cases hPx : P (X ⁻¹' {x.1}) = 0
    · have hPx_real : (P.map X).real {x.1} = 0 := by
        rw [measureReal_def, Measure.map_apply hX (measurableSet_singleton x.1), hPx]; simp
      simp [hPx_real]
    · have : IsProbabilityMeasure (P[|X ⁻¹' {x.1}]) := cond_isProbabilityMeasure hPx
      rw [discretePMF_preimage_real_eq_tsum (P := P[|X ⁻¹' {x.1}])
        hY.aemeasurable hSY (cond_absolutelyContinuous hsuppY) hA]
      congr 1; exact tsum_congr fun y ↦ by rw [condPMF_apply, condEventPMF_apply]
  exact ⟨h1, h1.trans (tsum_congr hfib_eq)⟩

private lemma discrete_indep_fiber_pmf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y Z : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) (hX : Measurable X)
    (hY : Measurable Y) (hZ : Measurable Z) {SX : Set ℝ} (hSX : SX.Countable)
    (z : ℝ) (phi : ℝ → ℝ)
    (hpre_ae : (Z ⁻¹' {z} : Set Ω) =ᵐ[P] ⋃ x : SX, X ⁻¹' {x.1} ∩ Y ⁻¹' {phi x.1}) :
    (P.map Z).real {z} = ∑' x : SX, (P.map X).real {x.1} * (P.map Y).real {phi x.1} := by
  have : Countable SX := hSX.to_subtype
  have hu := @measure_iUnion _ _ _ P _ (f := fun x : SX ↦ X ⁻¹' {x.1} ∩ Y ⁻¹' {phi x.1})
    (fun x₁ x₂ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Subtype.ext (h1.1.symm.trans h2.1)))
    (fun x : SX ↦ (hX (measurableSet_singleton x.1)).inter (hY (measurableSet_singleton (phi x.1))))
  rw [← measure_congr hpre_ae] at hu
  rw [measureReal_def, Measure.map_apply hZ (measurableSet_singleton z), hu,
    ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
  refine tsum_congr fun x ↦ ?_
  rw [(indepFun_iff_measure_inter_preimage_eq_mul.mp hXY) {x.1} {phi x.1}
    (measurableSet_singleton x.1) (measurableSet_singleton (phi x.1)), ENNReal.toReal_mul,
    measureReal_def (P.map X), Measure.map_apply hX (measurableSet_singleton x.1),
    measureReal_def (P.map Y), Measure.map_apply hY (measurableSet_singleton (phi x.1))]

private noncomputable def boolZeroOneEquiv : Bool ≃ ({0, 1} : Set ℝ) where
  toFun b := if b then ⟨1, by simp⟩ else ⟨0, by simp⟩
  invFun x := decide (x.1 = 1)
  left_inv b := by cases b <;> simp
  right_inv := fun ⟨x, hx⟩ ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> simp

/-- Quotient PMF of independent discrete random variables (`dist.tex:1228-1240`): when
`P(X = 0) = 0`, `(P.map (fun ω ↦ Y ω / X ω)).real {z} = ∑' x : SX, p_X(x) p_Y(x * z)`. Also
proves the counterexample when `P(X = 0) > 0` (`X', Y' ~ Ber(1/2)` independent, `z = 1`:
`P'(Y' / X' = 1) = 1/4 ≠ 1/2 = ∑_x p_X(x) p_Y(x)`). -/
theorem derivedPMF_div_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) (hX : Measurable X)
    (hY : Measurable Y) {SX : Set ℝ} (hSX : SX.Countable) (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX)
    (hX0 : P.real (X ⁻¹' {0}) = 0) (z : ℝ) :
    (P.map (fun ω ↦ Y ω / X ω)).real {z} =
      ∑' x : SX, (P.map X).real {x.1} * (P.map Y).real {x.1 * z} ∧
    (∃ (P' : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P') (X' Y' : ℝ × ℝ → ℝ),
      X' ⟂ᵢ[P'] Y' ∧ Measurable X' ∧ Measurable Y' ∧ P'.real (X' ⁻¹' {0}) = 1 / 2 ∧
      (P'.map (fun ω ↦ Y' ω / X' ω)).real {1} = 1 / 4 ∧
      (∑' x : ({0, 1} : Set ℝ), (P'.map X').real {x.1} * (P'.map Y').real {x.1 * 1}) = 1 / 2 ∧
      (P'.map (fun ω ↦ Y' ω / X' ω)).real {1} ≠
        ∑' x : ({0, 1} : Set ℝ), (P'.map X').real {x.1} * (P'.map Y').real {x.1 * 1}) := by
  have hX0_meas : P (X ⁻¹' {0}) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P (X ⁻¹' {0}))).mp hX0
  have hX_ne : ∀ᵐ ω ∂P, X ω ≠ 0 := ae_iff.mpr (by simpa [Set.preimage, Set.mem_singleton_iff])
  have hpre_ae : ((fun ω ↦ Y ω / X ω) ⁻¹' {z} : Set Ω) =ᵐ[P]
      ⋃ x : SX, X ⁻¹' {x.1} ∩ Y ⁻¹' {x.1 * z} := by
    filter_upwards [hsuppX, hX_ne] with ω hxS hx0
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hdiv ↦ ⟨⟨X ω, hxS⟩, rfl, by rw [div_eq_iff hx0] at hdiv; linarith⟩, ?_⟩
    rintro ⟨x, hx, hy⟩; rw [hx, hy, mul_div_cancel_left₀ _ (hx ▸ hx0)]
  refine ⟨discrete_indep_fiber_pmf (Z := fun ω ↦ Y ω / X ω)
    hXY hX hY (hY.div hX) hSX z (fun x ↦ x * z) hpre_ae, ?_⟩
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let μB : Measure ℝ := Ber((1 : ℝ), 0, half)
  let P' : Measure (ℝ × ℝ) := μB.prod μB
  let X' : ℝ × ℝ → ℝ := Prod.fst
  let Y' : ℝ × ℝ → ℝ := Prod.snd
  have hp0 : μB.real {0} = 1 / 2 := by
    have h := (bernoulli_pmf_apply half).1; simp only [half] at h; exact h.trans (by norm_num)
  have hp1 : μB.real {1} = 1 / 2 := (bernoulli_pmf_apply half).2.1
  have hX'0 : P'.real (X' ⁻¹' {0}) = 1 / 2 := by
    rw [measureReal_def, ← Measure.map_apply measurable_fst (measurableSet_singleton 0),
      ← measureReal_def, Measure.map_fst_prod]; simp [hp0]
  have hdiv' : (P'.map (fun ω ↦ Y' ω / X' ω)).real {1} = 1 / 4 := by
    have hm01 : MeasurableSet ({0, 1} : Set ℝ) :=
      (measurableSet_singleton (1 : ℝ)).insert (0 : ℝ)
    have hsuppB : μB ({0, 1} : Set ℝ)ᶜ = 0 := by
      rw [← measureReal_eq_zero_iff (measure_ne_top _ _), probReal_compl_eq_one_sub hm01,
        show ({0, 1} : Set ℝ) = {0} ∪ {1} from rfl,
        measureReal_union (by simp) (measurableSet_singleton 1), hp0, hp1]; norm_num
    have hpre_ae' : ((fun ω : ℝ × ℝ ↦ Y' ω / X' ω) ⁻¹' {1}) =ᵐ[P'] {((1 : ℝ), (1 : ℝ))} := by
      have h01 : ∀ᵐ ω : ℝ × ℝ ∂P', ω.1 ∈ ({0, 1} : Set ℝ) ∧ ω.2 ∈ ({0, 1} : Set ℝ) := by
        rw [ae_iff, show {ω : ℝ × ℝ | ¬ (ω.1 ∈ ({0, 1} : Set ℝ) ∧ ω.2 ∈ ({0, 1} : Set ℝ))} =
            (({0, 1} : Set ℝ)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0, 1} : Set ℝ)ᶜ) by
              ext ⟨x, y⟩; simp; tauto]
        exact measure_union_null
          (by rw [Measure.prod_prod, hsuppB, zero_mul])
          (by rw [Measure.prod_prod, hsuppB, mul_zero])
      filter_upwards [h01] with ⟨x, y⟩ ⟨hx, hy⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, X', Y']
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
    have hm : Measurable (fun ω : ℝ × ℝ ↦ Y' ω / X' ω) := measurable_snd.div measurable_fst
    rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton 1), measure_congr hpre_ae',
      ← measureReal_def, ← Set.singleton_prod_singleton, measureReal_prod_prod, hp1]; norm_num
  have hsum' : (∑' x : ({0, 1} : Set ℝ),
      (P'.map X').real {x.1} * (P'.map Y').real {x.1 * 1}) = 1 / 2 := by
    rw [← boolZeroOneEquiv.tsum_eq, tsum_fintype, Fintype.sum_bool]
    simp only [boolZeroOneEquiv, Equiv.coe_fn_mk, ite_true, Bool.false_eq_true, ite_false,
      one_mul, zero_mul]
    rw [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul, hp1, hp0]; norm_num
  have hind' : X' ⟂ᵢ[P'] Y' := indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ by
    have hinter : X' ⁻¹' s ∩ Y' ⁻¹' t = s ×ˢ t := by ext ⟨x, y⟩; simp [X', Y']
    have hfst : P' (X' ⁻¹' s) = μB s := by
      rw [← Measure.map_apply measurable_fst hs, Measure.map_fst_prod]; simp
    have hsnd : P' (Y' ⁻¹' t) = μB t := by
      rw [← Measure.map_apply measurable_snd ht, Measure.map_snd_prod]; simp
    rw [hinter, Measure.prod_prod, hfst, hsnd]
  exact ⟨P', inferInstance, X', Y', hind', measurable_fst, measurable_snd,
    hX'0, hdiv', hsum', by rw [hdiv', hsum']; norm_num⟩

/-- Product PMF of independent discrete random variables (`dist.tex:1242-1254`): when
`P(X = 0) = 0`, `(P.map (fun ω ↦ X ω * Y ω)).real {z} = ∑' x : SX, p_X(x) p_Y(z / x)`. Also
proves the counterexample when `P(X = 0) > 0` (`X ~ Ber(1/2)`, `Y ~ Ber(1/2)`, `z = 0`:
`P(X * Y = 0) = 3/4 ≠ 1/2 = ∑_x p_X(x) p_Y(0 / x)`). -/
theorem derivedPMF_mul_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) (hX : Measurable X)
    (hY : Measurable Y) {SX : Set ℝ} (hSX : SX.Countable) (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX)
    (hX0 : P.real (X ⁻¹' {0}) = 0) (z : ℝ) :
    (P.map (fun ω ↦ X ω * Y ω)).real {z} =
      ∑' x : SX, (P.map X).real {x.1} * (P.map Y).real {z / x.1} ∧
    (∃ (P' : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P') (X' Y' : ℝ × ℝ → ℝ),
      X' ⟂ᵢ[P'] Y' ∧ Measurable X' ∧ Measurable Y' ∧ P'.real (X' ⁻¹' {0}) = 1 / 2 ∧
      (P'.map (fun ω ↦ X' ω * Y' ω)).real {0} = 3 / 4 ∧
      (∑' x : ({0, 1} : Set ℝ), (P'.map X').real {x.1} * (P'.map Y').real {0 / x.1}) = 1 / 2 ∧
      (P'.map (fun ω ↦ X' ω * Y' ω)).real {0} ≠
        ∑' x : ({0, 1} : Set ℝ), (P'.map X').real {x.1} * (P'.map Y').real {0 / x.1}) := by
  have hX0_meas : P (X ⁻¹' {0}) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P (X ⁻¹' {0}))).mp hX0
  have hX_ne : ∀ᵐ ω ∂P, X ω ≠ 0 := ae_iff.mpr (by simpa [Set.preimage, Set.mem_singleton_iff])
  have hpre_ae : ((fun ω ↦ X ω * Y ω) ⁻¹' {z} : Set Ω) =ᵐ[P]
      ⋃ x : SX, X ⁻¹' {x.1} ∩ Y ⁻¹' {z / x.1} := by
    filter_upwards [hsuppX, hX_ne] with ω hxS hx0
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hmul ↦ ⟨⟨X ω, hxS⟩, rfl, (eq_div_iff_mul_eq hx0).mpr (by linarith)⟩, ?_⟩
    rintro ⟨x, hx, hy⟩; rw [hx, hy, mul_div_cancel₀ _ (hx ▸ hx0)]
  refine ⟨discrete_indep_fiber_pmf (Z := fun ω ↦ X ω * Y ω)
    hXY hX hY (hX.mul hY) hSX z (fun x ↦ z / x) hpre_ae, ?_⟩
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let μB : Measure ℝ := Ber((1 : ℝ), 0, half)
  let P' : Measure (ℝ × ℝ) := μB.prod μB
  let X' : ℝ × ℝ → ℝ := Prod.fst
  let Y' : ℝ × ℝ → ℝ := Prod.snd
  have hp0 : μB.real {0} = 1 / 2 := by
    have h := (bernoulli_pmf_apply half).1; simp only [half] at h; exact h.trans (by norm_num)
  have hp1 : μB.real {1} = 1 / 2 := (bernoulli_pmf_apply half).2.1
  have hX'0 : P'.real (X' ⁻¹' {0}) = 1 / 2 := by
    rw [measureReal_def, ← Measure.map_apply measurable_fst (measurableSet_singleton 0),
      ← measureReal_def, Measure.map_fst_prod]; simp [hp0]
  have hmul' : (P'.map (fun ω ↦ X' ω * Y' ω)).real {0} = 3 / 4 := by
    have hpre : (fun ω : ℝ × ℝ ↦ X' ω * Y' ω) ⁻¹' {0} =
        (({0} : Set ℝ) ×ˢ Set.univ) ∪ (({0}ᶜ : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, mul_eq_zero, Set.mem_union,
        Set.mem_prod, Set.mem_univ, Set.mem_compl_iff, and_true, X', Y']; tauto
    have hm : Measurable (fun ω : ℝ × ℝ ↦ X' ω * Y' ω) := measurable_fst.mul measurable_snd
    rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton 0), hpre,
      ← measureReal_def, measureReal_union (Set.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 ↦ h2.1 h1.1)
        ((measurableSet_singleton 0).compl.prod (measurableSet_singleton 0)),
      measureReal_prod_prod, measureReal_prod_prod, hp0, probReal_univ, mul_one,
      probReal_compl_eq_one_sub (measurableSet_singleton 0), hp0]; norm_num
  have hsum' : (∑' x : ({0, 1} : Set ℝ),
      (P'.map X').real {x.1} * (P'.map Y').real {0 / x.1}) = 1 / 2 := by
    rw [← boolZeroOneEquiv.tsum_eq, tsum_fintype, Fintype.sum_bool]
    change (P'.map Prod.fst).real {1} * (P'.map Prod.snd).real {0 / 1} +
      (P'.map Prod.fst).real {0} * (P'.map Prod.snd).real {0 / 0} = 1 / 2
    rw [Measure.map_fst_prod, Measure.map_snd_prod, zero_div]; simp [hp0, hp1]; norm_num
  have hind' : X' ⟂ᵢ[P'] Y' := indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ by
    have hinter : X' ⁻¹' s ∩ Y' ⁻¹' t = s ×ˢ t := by ext ⟨x, y⟩; simp [X', Y']
    have hfst : P' (X' ⁻¹' s) = μB s := by
      rw [← Measure.map_apply measurable_fst hs, Measure.map_fst_prod]; simp
    have hsnd : P' (Y' ⁻¹' t) = μB t := by
      rw [← Measure.map_apply measurable_snd ht, Measure.map_snd_prod]; simp
    rw [hinter, Measure.prod_prod, hfst, hsnd]
  exact ⟨P', inferInstance, X', Y', hind', measurable_fst, measurable_snd,
    hX'0, hmul', hsum', by rw [hmul', hsum']; norm_num⟩

/-- Sum PMF (discrete convolution) of independent discrete random variables (`dist.tex:1259-1271`):
`(P.map (fun ω ↦ X ω + Y ω)).real {z} = ∑' x : SX, p_X(x) p_Y(z - x)`. -/
theorem derivedPMF_add_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : X ⟂ᵢ[P] Y) (hX : Measurable X)
    (hY : Measurable Y) {SX : Set ℝ} (hSX : SX.Countable) (hsuppX : ∀ᵐ ω ∂P, X ω ∈ SX)
    (z : ℝ) :
    (P.map (fun ω ↦ X ω + Y ω)).real {z} =
      ∑' x : SX, (P.map X).real {x.1} * (P.map Y).real {z - x.1} := by
  have hpre_ae : ((fun ω ↦ X ω + Y ω) ⁻¹' {z} : Set Ω) =ᵐ[P]
      ⋃ x : SX, X ⁻¹' {x.1} ∩ Y ⁻¹' {z - x.1} := by
    filter_upwards [hsuppX] with ω hxS
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hadd ↦ ⟨⟨X ω, hxS⟩, rfl, by linarith⟩, ?_⟩
    rintro ⟨x, hx, hy⟩; linarith
  exact discrete_indep_fiber_pmf (Z := fun ω ↦ X ω + Y ω)
    hXY hX hY (hX.add hY) hSX z (fun x ↦ z - x) hpre_ae

end DiscreteTotalProbabilityAndDerivedPMFs

end Papers.arxiv_2401_08622
