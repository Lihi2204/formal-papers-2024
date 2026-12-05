module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.Probability.Distributions.Cauchy

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Conditional Expectation and Kolmogorov's Characterization

This module formalizes Section 4 (*Conditional Expectation*) of Rohan Shah, *Martingales*
(`arXiv:2407.11914v1`), developing simple random variable representations, pointwise and monotone
approximation by simple random variables, the three-stage Lebesgue expectation construction
(simple, nonnegative, and signed random variables together with the Cauchy non-integrability
counterexample), Kolmogorov's existence and almost-sure uniqueness theorem for conditional
expectation via the Radon–Nikodym derivative, and the tower properties of conditional expectation.

## Main declarations

* `ProbabilityTheory.exists_pos_sum_indicator_iff_simpleFunc`: equivalence between finite positive
  linear combinations of measurable indicator functions and `MeasureTheory.SimpleFunc Ω ℝ`.
* `ProbabilityTheory.exists_monotone_simpleFunc_tendsto_of_nonneg`: every nonnegative measurable
  function `X : Ω → ℝ` is the pointwise limit of a monotone sequence of nonnegative simple
  functions bounded above by `X`.
* `ProbabilityTheory.exists_simpleFunc_abs_le_and_tendsto`: every measurable function `X : Ω → ℝ`
  is the pointwise limit of a sequence of simple functions dominated in absolute value by `|X|`.
* `ProbabilityTheory.expectation_sum_indicator_prob`: expectation of a finite linear combination of
  measurable indicator random variables on a probability space equals `∑ i, c i * P.real (A i)`.
* `ProbabilityTheory.tendsto_lintegral_simpleFunc_of_monotone_tendsto`: monotone convergence in
  `ℝ≥0∞` of extended expectations `∫⁻ ω, ENNReal.ofReal (X_seq i ω) ∂P` along a monotone simple
  sequence converging pointwise to `X`.
* `ProbabilityTheory.tendsto_ofReal_integral_simpleFunc_of_monotone_tendsto`: on a finite measure
  space, `ENNReal.ofReal (∫ ω, X_seq i ω ∂P)` converges in `ℝ≥0∞` to
  `∫⁻ ω, ENNReal.ofReal (X ω) ∂P` for any monotone nonnegative simple sequence converging to `X`.
* `ProbabilityTheory.tendsto_integral_simpleFunc_of_monotone_tendsto`: convergence in `ℝ` of
  Bochner expectations `∫ ω, X_seq i ω ∂P` to `∫ ω, X ω ∂P` when `X` is integrable.
* `ProbabilityTheory.posPart_sub_negPart_eq`: pointwise decomposition `X ω = (X ω)⁺ - (X ω)⁻` into
  nonnegative positive and negative parts.
* `ProbabilityTheory.integrable_iff_lintegral_posPart_negPart_lt_top`: integrability of `X` is
  equivalent to almost-everywhere strong measurability together with finiteness of both
  `∫⁻ ω, ENNReal.ofReal ((X ω)⁺) ∂P` and `∫⁻ ω, ENNReal.ofReal ((X ω)⁻) ∂P`.
* `ProbabilityTheory.integral_eq_integral_posPart_sub_negPart`: Bochner expectation decomposition
  `∫ ω, X ω ∂P = (∫ ω, (X ω)⁺ ∂P) - ∫ ω, (X ω)⁻ ∂P` for integrable `X`.
* `ProbabilityTheory.cauchyMeasure_zero_one_eq_withDensity`: identification of the standard Cauchy
  law `cauchyMeasure 0 1` with density `(π * (1 + x ^ 2))⁻¹` against Lebesgue measure.
* `ProbabilityTheory.lintegral_posPart_and_negPart_cauchy_eq_top`: divergence of both positive-part
  and negative-part extended expectations under any nondegenerate Cauchy distribution
  `cauchyMeasure x₀ γ` (`γ ≠ 0`).
* `ProbabilityTheory.not_integrable_id_cauchyMeasure_of_scale_ne_zero`: non-integrability of a
  nondegenerate Cauchy random variable as a consequence of infinite positive and negative parts.
* `ProbabilityTheory.measurable_and_setIntegral_condExp`: sub-`σ`-algebra measurability,
  integrability, and set-integral identity for `P[X | m]` on a probability space.
* `ProbabilityTheory.ae_eq_condExp_of_measurable_setIntegral_eq`: almost-sure uniqueness of any
  `m`-measurable integrable version satisfying the conditional expectation set-integral identity.
* `ProbabilityTheory.kolmogorov_condExp_exists_unique`: Kolmogorov's existence and almost-sure
  uniqueness theorem for conditional expectation on a probability space.
* `ProbabilityTheory.rnDeriv_trim_withDensityv_ae_eq_condExp`: Radon–Nikodym representation of
  `P[X | m]` via the restricted signed measure `(P.withDensityᵥ X).trim hm` with respect to
  `P.trim hm`.
* `ProbabilityTheory.condExp_tower_of_le`: tower law `P[P[X | mH] | mG] =ᵐ[P] P[X | mG]` when
  conditioning first on a larger sub-`σ`-algebra `mH` and then on `mG ≤ mH`.
* `ProbabilityTheory.condExp_absorb_of_le`: tower absorption `P[P[X | mG] | mH] = P[X | mG]` when
  conditioning first on a smaller sub-`σ`-algebra `mG` and then on `mH ≥ mG`.

## Source correspondence

All items correspond to Section 4 (`main.tex`, lines 337–435,
`arXiv:2407.11914v1`):

* Definition 4.1 (lines 339–346, simple random variables):
  `ProbabilityTheory.exists_pos_sum_indicator_iff_simpleFunc`.
* Theorem 4.2 (lines 347–354, dominated simple approximation of general random variables):
  `ProbabilityTheory.exists_simpleFunc_abs_le_and_tendsto`.
* Theorem 4.3 (lines 355–361, monotone simple approximation of nonnegative random variables):
  `ProbabilityTheory.exists_monotone_simpleFunc_tendsto_of_nonneg`.
* Definition 4.4 (lines 366–371, expectation of simple random variables):
  `ProbabilityTheory.expectation_sum_indicator_prob`.
* Definition 4.5 (lines 373–377, expectation of nonnegative random variables via simple limits):
  `ProbabilityTheory.tendsto_lintegral_simpleFunc_of_monotone_tendsto`,
  `ProbabilityTheory.tendsto_ofReal_integral_simpleFunc_of_monotone_tendsto`,
  `ProbabilityTheory.tendsto_integral_simpleFunc_of_monotone_tendsto`.
* Definition 4.6 and Cauchy example (lines 378–389, signed decomposition $X = X^+ - X^-$ and
  non-existence of expectation when $\mathbb{E}X^+ = \infty = \mathbb{E}X^-$):
  `ProbabilityTheory.posPart_sub_negPart_eq`,
  `ProbabilityTheory.integrable_iff_lintegral_posPart_negPart_lt_top`,
  `ProbabilityTheory.integral_eq_integral_posPart_sub_negPart`,
  `ProbabilityTheory.cauchyMeasure_zero_one_eq_withDensity`,
  `ProbabilityTheory.lintegral_posPart_and_negPart_cauchy_eq_top`,
  `ProbabilityTheory.not_integrable_id_cauchyMeasure_of_scale_ne_zero`.
* Theorem 4.7 and proof (lines 391–424, Kolmogorov's theorem on conditional expectations via the
  Radon–Nikodym theorem):
  `ProbabilityTheory.measurable_and_setIntegral_condExp`,
  `ProbabilityTheory.ae_eq_condExp_of_measurable_setIntegral_eq`,
  `ProbabilityTheory.kolmogorov_condExp_exists_unique`,
  `ProbabilityTheory.rnDeriv_trim_withDensityv_ae_eq_condExp`.
* Definition 4.8 and discussion (lines 428–435, tower property of conditional expectation):
  `ProbabilityTheory.condExp_tower_of_le`,
  `ProbabilityTheory.condExp_absorb_of_le`.

-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2407_11914

/-! ### 1. Simple random variables and pointwise approximation -/

section SimpleRandomVariables

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued function on a measurable space can be written as a positive-length finite linear
combination of indicator functions of measurable events if and only if it is the coercion of a
simple function `SimpleFunc Ω ℝ`. -/
theorem exists_pos_sum_indicator_iff_simpleFunc (X : Ω → ℝ) :
    (∃ n : ℕ, 0 < n ∧ ∃ (c : Fin n → ℝ) (A : Fin n → Set Ω),
      (∀ i, MeasurableSet (A i)) ∧ X = fun ω ↦ ∑ i, c i * (A i).indicator 1 ω) ↔
      ∃ s : SimpleFunc Ω ℝ, (s : Ω → ℝ) = X := by
  constructor
  · rintro ⟨n, _, c, A, hA, rfl⟩
    let F : Fin n → SimpleFunc Ω ℝ := fun i ↦ (SimpleFunc.const Ω (c i)).restrict (A i)
    have hcoe : ∀ (s : Finset (Fin n)) (ω : Ω),
        ((∑ i ∈ s, F i : SimpleFunc Ω ℝ) : Ω → ℝ) ω = ∑ i ∈ s, F i ω := by
      intro s ω
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    refine ⟨∑ i : Fin n, F i, ?_⟩
    ext ω
    rw [hcoe Finset.univ ω]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [F, SimpleFunc.coe_restrict _ (hA i)]
    by_cases hω : ω ∈ A i <;> simp [hω]
  · rintro ⟨s, rfl⟩
    by_cases hΩ : Nonempty Ω
    · obtain ⟨ω₀⟩ := hΩ
      have hcard : 0 < s.range.card := Finset.card_pos.mpr ⟨s ω₀, s.mem_range_self ω₀⟩
      let e : Fin s.range.card ≃ s.range := s.range.equivFin.symm
      refine ⟨s.range.card, hcard, fun i ↦ (e i : ℝ), fun i ↦ s ⁻¹' {(e i : ℝ)},
        fun i ↦ s.measurableSet_fiber (e i : ℝ), ?_⟩
      ext ω
      let i₀ : Fin s.range.card := e.symm ⟨s ω, s.mem_range_self ω⟩
      have hi₀ : (e i₀ : ℝ) = s ω := by
        simp [i₀]
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne
        have hval_ne : (e i : ℝ) ≠ s ω := by
          intro heq
          apply hne
          apply e.injective
          ext
          exact heq.trans hi₀.symm
        have hnotmem : ω ∉ s ⁻¹' {(e i : ℝ)} := by
          simpa [mem_preimage, mem_singleton_iff] using hval_ne.symm
        simp [hnotmem]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ i₀))
    · rw [not_nonempty_iff] at hΩ
      refine ⟨1, Nat.one_pos, 0, fun _ ↦ ∅, fun _ ↦ MeasurableSet.empty, ?_⟩
      ext ω
      exact hΩ.elim ω

/-- Every nonnegative measurable function `X : Ω → ℝ` is the pointwise limit of a monotone sequence
of nonnegative simple functions `X_seq : ℕ → SimpleFunc Ω ℝ` bounded above pointwise by `X`. -/
theorem exists_monotone_simpleFunc_tendsto_of_nonneg {X : Ω → ℝ}
    (hX : Measurable X) (hX_nonneg : ∀ ω, 0 ≤ X ω) :
    ∃ X_seq : ℕ → SimpleFunc Ω ℝ, Monotone X_seq ∧
      (∀ n ω, 0 ≤ X_seq n ω ∧ X_seq n ω ≤ X ω) ∧
      ∀ ω, Tendsto (fun n ↦ X_seq n ω) atTop (𝓝 (X ω)) := by
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (X ω)
  have hf : Measurable f := hX.ennreal_ofReal
  refine ⟨fun n ↦ (SimpleFunc.eapprox f n).map ENNReal.toReal, ?_, ?_, ?_⟩
  · intro m n hmn ω
    simp only [SimpleFunc.map_apply]
    exact ENNReal.toReal_mono (SimpleFunc.eapprox_lt_top f n ω).ne
      (SimpleFunc.monotone_eapprox f hmn ω)
  · intro n ω
    simp only [SimpleFunc.map_apply]
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hle : SimpleFunc.eapprox f n ω ≤ f ω := by
      rw [← SimpleFunc.iSup_eapprox_apply hf ω]
      exact le_iSup (fun k ↦ (SimpleFunc.eapprox f k : SimpleFunc Ω ℝ≥0∞) ω) n
    calc
      (SimpleFunc.eapprox f n ω).toReal ≤ (f ω).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = X ω := ENNReal.toReal_ofReal (hX_nonneg ω)
  · intro ω
    simp only [SimpleFunc.map_apply]
    have hcont : ContinuousAt ENNReal.toReal (f ω) :=
      ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top
    have htend : Tendsto (fun n ↦ (SimpleFunc.eapprox f n ω).toReal) atTop (𝓝 (f ω).toReal) :=
      hcont.tendsto.comp (SimpleFunc.tendsto_eapprox hf ω)
    rwa [ENNReal.toReal_ofReal (hX_nonneg ω)] at htend

/-- Every measurable function `X : Ω → ℝ` is the pointwise limit of a sequence of simple functions
`X_seq : ℕ → SimpleFunc Ω ℝ` satisfying `|X_seq n ω| ≤ |X ω|` for all `n` and `ω`. -/
theorem exists_simpleFunc_abs_le_and_tendsto {X : Ω → ℝ} (hX : Measurable X) :
    ∃ X_seq : ℕ → SimpleFunc Ω ℝ,
      (∀ n ω, |X_seq n ω| ≤ |X ω|) ∧
      ∀ ω, Tendsto (fun n ↦ X_seq n ω) atTop (𝓝 (X ω)) := by
  obtain ⟨X_pos, _, hpos_bounds, hpos_tend⟩ :=
    exists_monotone_simpleFunc_tendsto_of_nonneg (X := fun ω ↦ max (X ω) 0)
      (hX.max measurable_const) (fun ω ↦ le_max_right _ _)
  obtain ⟨X_neg, _, hneg_bounds, hneg_tend⟩ :=
    exists_monotone_simpleFunc_tendsto_of_nonneg (X := fun ω ↦ max (-X ω) 0)
      (hX.neg.max measurable_const) (fun ω ↦ le_max_right _ _)
  refine ⟨fun n ↦ X_pos n - X_neg n, ?_, ?_⟩
  · intro n ω
    simp only [FunLike.coe_sub, Pi.sub_apply]
    rcases le_or_gt 0 (X ω) with hω | hω
    · have hneg_zero : X_neg n ω = 0 := by
        have hle : X_neg n ω ≤ 0 := by
          simpa [max_eq_right (neg_nonpos.mpr hω)] using (hneg_bounds n ω).2
        exact le_antisymm hle (hneg_bounds n ω).1
      have hpos_le : X_pos n ω ≤ X ω := by
        simpa [max_eq_left hω] using (hpos_bounds n ω).2
      rw [hneg_zero, sub_zero, abs_of_nonneg (hpos_bounds n ω).1, abs_of_nonneg hω]
      exact hpos_le
    · have hpos_zero : X_pos n ω = 0 := by
        have hle : X_pos n ω ≤ 0 := by
          simpa [max_eq_right hω.le] using (hpos_bounds n ω).2
        exact le_antisymm hle (hpos_bounds n ω).1
      have hneg_le : X_neg n ω ≤ -X ω := by
        simpa [max_eq_left (neg_nonneg.mpr hω.le)] using (hneg_bounds n ω).2
      rw [hpos_zero, zero_sub, abs_neg, abs_of_nonneg (hneg_bounds n ω).1, abs_of_neg hω]
      exact hneg_le
  · intro ω
    simp only [FunLike.coe_sub, Pi.sub_apply]
    have hsub := (hpos_tend ω).sub (hneg_tend ω)
    have hdecomp : max (X ω) 0 - max (-X ω) 0 = X ω := posPart_sub_negPart (X ω)
    rwa [hdecomp] at hsub

end SimpleRandomVariables

/-! ### 2. Lebesgue expectation construction and the Cauchy non-integrability example -/

section ExpectationConstruction

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a probability space, the expectation of a finite linear combination of indicator functions of
measurable events equals the corresponding weighted sum of event probabilities. -/
theorem expectation_sum_indicator_prob (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (c : Fin n → ℝ) {A : Fin n → Set Ω} (hA : ∀ i, MeasurableSet (A i)) :
    ∫ ω, (∑ i, c i * (A i).indicator 1 ω) ∂P = ∑ i, c i * P.real (A i) := by
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ c i * (A i).indicator (1 : Ω → ℝ) ω) P := fun i _ ↦
    ((integrable_const (1 : ℝ)).indicator (hA i)).const_mul (c i)
  rw [integral_finsetSum Finset.univ hint]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, integral_indicator (hA i)]
  simp

/-- Along any monotone sequence of simple functions `X_seq` converging pointwise to `X`, the
extended nonnegative expectations `∫⁻ ω, ENNReal.ofReal (X_seq i ω) ∂P` converge in `ℝ≥0∞` to
`∫⁻ ω, ENNReal.ofReal (X ω) ∂P`. -/
theorem tendsto_lintegral_simpleFunc_of_monotone_tendsto (P : Measure Ω)
    {X : Ω → ℝ} {X_seq : ℕ → SimpleFunc Ω ℝ} (hmono : Monotone X_seq)
    (htendsto : ∀ ω, Tendsto (fun n ↦ X_seq n ω) atTop (𝓝 (X ω))) :
    Tendsto (fun i ↦ ∫⁻ ω, ENNReal.ofReal (X_seq i ω) ∂P) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (X ω) ∂P)) := by
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (X_seq n).measurable.ennreal_ofReal.aemeasurable)
    (ae_of_all P fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal (hmono hmn ω))
    (ae_of_all P fun ω ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htendsto ω))

/-- On a finite measure space, for any monotone sequence of nonnegative simple functions `X_seq`
converging pointwise to `X`, the embedded real expectations `ENNReal.ofReal (∫ ω, X_seq i ω ∂P)`
converge in `ℝ≥0∞` to `∫⁻ ω, ENNReal.ofReal (X ω) ∂P`. -/
theorem tendsto_ofReal_integral_simpleFunc_of_monotone_tendsto (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → ℝ} {X_seq : ℕ → SimpleFunc Ω ℝ} (hmono : Monotone X_seq)
    (hseq_nonneg : ∀ n ω, 0 ≤ X_seq n ω)
    (htendsto : ∀ ω, Tendsto (fun n ↦ X_seq n ω) atTop (𝓝 (X ω))) :
    Tendsto (fun i ↦ ENNReal.ofReal (∫ ω, X_seq i ω ∂P)) atTop
      (𝓝 (∫⁻ ω, ENNReal.ofReal (X ω) ∂P)) := by
  have heq : (fun i ↦ ENNReal.ofReal (∫ ω, X_seq i ω ∂P)) =
      fun i ↦ ∫⁻ ω, ENNReal.ofReal (X_seq i ω) ∂P := by
    ext i
    exact ofReal_integral_eq_lintegral_ofReal (X_seq i).integrable_of_isFiniteMeasure
      (ae_of_all P (hseq_nonneg i))
  rw [heq]
  exact tendsto_lintegral_simpleFunc_of_monotone_tendsto P hmono htendsto

/-- For an integrable function `X : Ω → ℝ` and any monotone sequence of nonnegative simple functions
`X_seq` converging pointwise to `X`, the Bochner expectations `∫ ω, X_seq i ω ∂P` converge in `ℝ`
to `∫ ω, X ω ∂P`. -/
theorem tendsto_integral_simpleFunc_of_monotone_tendsto (P : Measure Ω)
    {X : Ω → ℝ} {X_seq : ℕ → SimpleFunc Ω ℝ} (hX : Integrable X P)
    (hmono : Monotone X_seq) (hseq_nonneg : ∀ n ω, 0 ≤ X_seq n ω)
    (htendsto : ∀ ω, Tendsto (fun n ↦ X_seq n ω) atTop (𝓝 (X ω))) :
    Tendsto (fun i ↦ ∫ ω, X_seq i ω ∂P) atTop (𝓝 (∫ ω, X ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖X ω‖)
    (fun n ↦ (X_seq n).measurable.aestronglyMeasurable) hX.norm ?_
    (ae_of_all P htendsto)
  intro n
  refine ae_of_all P fun ω ↦ ?_
  have hle : X_seq n ω ≤ X ω :=
    ge_of_tendsto (htendsto ω) (eventually_atTop.mpr ⟨n, fun m hnm ↦ hmono hnm ω⟩)
  rw [Real.norm_eq_abs, abs_of_nonneg (hseq_nonneg n ω), Real.norm_eq_abs]
  exact hle.trans (le_abs_self (X ω))

end ExpectationConstruction

section PosNegDecomposition

/-- Every real-valued function `X : Ω → ℝ` decomposes pointwise as `X ω = (X ω)⁺ - (X ω)⁻` with
both `(X ω)⁺` and `(X ω)⁻` nonnegative. -/
theorem posPart_sub_negPart_eq {Ω : Type*} (X : Ω → ℝ) (ω : Ω) :
    X ω = (X ω)⁺ - (X ω)⁻ ∧ 0 ≤ (X ω)⁺ ∧ 0 ≤ (X ω)⁻ :=
  ⟨(posPart_sub_negPart (X ω)).symm, posPart_nonneg (X ω), negPart_nonneg (X ω)⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A real-valued function `X : Ω → ℝ` is Bochner integrable with respect to `P` if and only if it
is `P`-almost-everywhere strongly measurable and both extended nonnegative integrals
`∫⁻ ω, ENNReal.ofReal ((X ω)⁺) ∂P` and `∫⁻ ω, ENNReal.ofReal ((X ω)⁻) ∂P` are finite. -/
theorem integrable_iff_lintegral_posPart_negPart_lt_top (P : Measure Ω) (X : Ω → ℝ) :
    Integrable X P ↔
      AEStronglyMeasurable X P ∧
        (∫⁻ ω, ENNReal.ofReal ((X ω)⁺) ∂P) < ⊤ ∧
        (∫⁻ ω, ENNReal.ofReal ((X ω)⁻) ∂P) < ⊤ := by
  rw [Integrable, HasFiniteIntegral]
  refine and_congr_right fun hX ↦ ?_
  have hnorm_eq : (fun ω ↦ ‖X ω‖ₑ) =
      fun ω ↦ ENNReal.ofReal ((X ω)⁺) + ENNReal.ofReal ((X ω)⁻) := by
    ext ω
    rw [Real.eNorm_eq_ofReal_abs, ← posPart_add_negPart (X ω),
      ENNReal.ofReal_add (posPart_nonneg (X ω)) (negPart_nonneg (X ω))]
  have hpos_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal ((X ω)⁺)) P :=
    ((continuous_id.sup continuous_const).comp_aestronglyMeasurable hX).aemeasurable.ennreal_ofReal
  rw [hnorm_eq, lintegral_add_left' hpos_meas, ENNReal.add_lt_top]

/-- For an integrable real-valued function `X : Ω → ℝ`, its Bochner expectation equals the
difference of the expectations of its positive and negative parts. -/
theorem integral_eq_integral_posPart_sub_negPart (P : Measure Ω) {X : Ω → ℝ}
    (hX : Integrable X P) :
    ∫ ω, X ω ∂P = (∫ ω, (X ω)⁺ ∂P) - ∫ ω, (X ω)⁻ ∂P := by
  have hpos : Integrable (fun ω ↦ (X ω)⁺) P := hX.sup (integrable_zero Ω ℝ P)
  have hneg : Integrable (fun ω ↦ (X ω)⁻) P := hX.neg.sup (integrable_zero Ω ℝ P)
  have hfun : X = (fun ω ↦ (X ω)⁺ - (X ω)⁻) := funext fun ω ↦ (posPart_sub_negPart (X ω)).symm
  conv_lhs => rw [hfun]
  exact integral_sub hpos hneg

end PosNegDecomposition

/-! ### 3. Cauchy random variable with infinite positive and negative expectations -/

section CauchyCounterexample

/-- The standard Cauchy distribution `cauchyMeasure 0 1` on `ℝ` has Lebesgue density
`x ↦ ENNReal.ofReal ((π * (1 + x ^ 2))⁻¹)`. -/
theorem cauchyMeasure_zero_one_eq_withDensity :
    cauchyMeasure 0 1 =
      volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal ((Real.pi * (1 + x ^ 2))⁻¹)) := by
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
  congr 1
  ext x
  rw [cauchyPDF_def, cauchyPDFReal_def]
  congr 1
  simp [mul_comm, add_comm]

private lemma lintegral_posPart_cauchyMeasure_eq_top (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x⁺) ∂cauchyMeasure x₀ γ) = ⊤ := by
  have hmeas_pos : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x⁺)) :=
    (measurable_id.max measurable_const).ennreal_ofReal
  rw [cauchyMeasure_of_scale_ne_zero x₀ hγ,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_cauchyPDF x₀ γ).aemeasurable
      hmeas_pos.aemeasurable]
  by_contra hne_top
  have hlt_top : (∫⁻ x : ℝ, cauchyPDF x₀ γ x * ENNReal.ofReal (x⁺)) < ⊤ :=
    lt_top_iff_ne_top.mpr hne_top
  let g : ℝ → ℝ := fun x ↦ cauchyPDFReal x₀ γ x * x⁺
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (cauchyPDF_pos x₀ hγ x).le (posPart_nonneg x)
  have hg_meas : Measurable g :=
    (measurable_cauchyPDFReal x₀ γ).mul (measurable_id.sup measurable_const)
  have hg_eq : (fun x : ℝ ↦ cauchyPDF x₀ γ x * ENNReal.ofReal (x⁺)) =
      fun x ↦ ENNReal.ofReal (g x) := by
    ext x
    rw [cauchyPDF_def, ← ENNReal.ofReal_mul (cauchyPDF_pos x₀ hγ x).le]
  rw [hg_eq] at hlt_top
  have hg_int : Integrable g volume := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (hg_nonneg _)] using hlt_top
  let a : ℝ := max 1 (max |x₀| (γ : ℝ))
  let c : ℝ := Real.pi⁻¹ * (γ : ℝ)
  have hγpos : (0 : ℝ) < γ := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hγ)
  have hc : 0 < c := by positivity
  have hinv : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioi a) volume := by
    refine Integrable.mono' (hg_int.const_mul (5 / c)).integrableOn (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_gt : a < x := hx
    have hx1 : 1 ≤ x := (le_max_left 1 (max |x₀| (γ : ℝ))).trans hx_gt.le
    have hxpos : 0 < x := zero_lt_one.trans_le hx1
    have hx₀ : |x₀| ≤ x :=
      ((le_max_left |x₀| (γ : ℝ)).trans (le_max_right 1 _)).trans hx_gt.le
    have hγx : (γ : ℝ) ≤ x :=
      ((le_max_right |x₀| (γ : ℝ)).trans (le_max_right 1 _)).trans hx_gt.le
    have hdiff_nonneg : 0 ≤ x - x₀ := by linarith [le_abs_self x₀]
    have hdiff_le : x - x₀ ≤ 2 * x := by linarith [neg_abs_le x₀]
    have hdenom : (x - x₀) ^ 2 + (γ : ℝ) ^ 2 ≤ 5 * x ^ 2 := by
      have hsq1 : (x - x₀) ^ 2 ≤ (2 * x) ^ 2 :=
        (sq_le_sq₀ hdiff_nonneg (by positivity)).mpr hdiff_le
      have hsq2 : (γ : ℝ) ^ 2 ≤ x ^ 2 := (sq_le_sq₀ hγpos.le hxpos.le).mpr hγx
      nlinarith
    have hpdf : c / (5 * x ^ 2) ≤ cauchyPDFReal x₀ γ x := by
      rw [cauchyPDFReal_def]
      have hdenom_pos : 0 < (x - x₀) ^ 2 + (γ : ℝ) ^ 2 := by positivity
      simpa only [c, div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) hdenom_pos).mpr hdenom) hc.le
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)]
    have hx_posPart : x⁺ = x := posPart_eq_self.mpr hxpos.le
    dsimp only [g]
    rw [hx_posPart]
    calc
      x⁻¹ = (5 / c) * ((c / (5 * x ^ 2)) * x) := by field_simp
      _ ≤ (5 / c) * (cauchyPDFReal x₀ γ x * x) := by gcongr
  exact not_integrableOn_Ioi_inv hinv

/-- Under any nondegenerate Cauchy distribution `cauchyMeasure x₀ γ` (`γ ≠ 0`), both the positive
part `x⁺` and the negative part `x⁻` have infinite extended expectation `⊤`. -/
theorem lintegral_posPart_and_negPart_cauchy_eq_top (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x⁺) ∂cauchyMeasure x₀ γ) = ⊤ ∧
      (∫⁻ x : ℝ, ENNReal.ofReal (x⁻) ∂cauchyMeasure x₀ γ) = ⊤ := by
  refine ⟨lintegral_posPart_cauchyMeasure_eq_top x₀ hγ, ?_⟩
  have hmeas_pos : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x⁺)) :=
    (measurable_id.max measurable_const).ennreal_ofReal
  have hmeas_neg : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x⁻)) :=
    (measurable_id.neg.max measurable_const).ennreal_ofReal
  rw [cauchyMeasure_of_scale_ne_zero x₀ hγ,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_cauchyPDF x₀ γ).aemeasurable
      hmeas_neg.aemeasurable]
  simp only [Pi.mul_apply]
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun x : ℝ ↦ cauchyPDF x₀ γ x * ENNReal.ofReal (x⁻))
  rw [← hneg]
  have hpoint : (fun x : ℝ ↦ cauchyPDF x₀ γ (-x) * ENNReal.ofReal ((-x)⁻)) =
      fun x ↦ cauchyPDF (-x₀) γ x * ENNReal.ofReal (x⁺) := by
    ext x
    simp only [negPart_neg, cauchyPDF_def, cauchyPDFReal_def]
    congr 4
    ring
  rw [lintegral_congr (congrFun hpoint)]
  have hmul_pos : (fun x : ℝ ↦ cauchyPDF (-x₀) γ x * ENNReal.ofReal (x⁺)) =
      cauchyPDF (-x₀) γ * fun x : ℝ ↦ ENNReal.ofReal (x⁺) := rfl
  rw [hmul_pos,
    ← lintegral_withDensity_eq_lintegral_mul₀ (measurable_cauchyPDF (-x₀) γ).aemeasurable
      hmeas_pos.aemeasurable,
    ← cauchyMeasure_of_scale_ne_zero (-x₀) hγ]
  exact lintegral_posPart_cauchyMeasure_eq_top (-x₀) hγ

/-- The identity random variable is not integrable under any nondegenerate Cauchy distribution
`cauchyMeasure x₀ γ` (`γ ≠ 0`), because its positive and negative parts both have infinite
expectation. -/
theorem not_integrable_id_cauchyMeasure_of_scale_ne_zero (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    ¬ Integrable (id : ℝ → ℝ) (cauchyMeasure x₀ γ) := by
  rw [integrable_iff_lintegral_posPart_negPart_lt_top]
  rintro ⟨_, hpos, _⟩
  simp [(lintegral_posPart_and_negPart_cauchy_eq_top x₀ hγ).1] at hpos

end CauchyCounterexample

/-! ### 4. Kolmogorov's theorem on conditional expectations and the tower rule -/

section ConditionalExpectation

/-- On a probability space `(Ω, m0, P)` with a sub-`σ`-algebra `m ≤ m0`, the conditional expectation
`P[X | m]` of an integrable random variable `X : Ω → ℝ` is `m`-measurable, `P`-integrable, and has
the same integral as `X` over every `m`-measurable event `A`. -/
theorem measurable_and_setIntegral_condExp {Ω : Type*} {m m0 : MeasurableSpace Ω}
    (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) :
    Measurable[m] (P[X | m]) ∧ Integrable (P[X | m]) P ∧
      ∀ A, MeasurableSet[m] A → ∫ ω in A, X ω ∂P = ∫ ω in A, P[X | m] ω ∂P :=
  ⟨stronglyMeasurable_condExp.measurable, integrable_condExp,
    fun _ hA ↦ (setIntegral_condExp hm hX hA).symm⟩

/-- Almost-sure uniqueness in Kolmogorov's characterization of conditional expectation: on a
probability space `(Ω, m0, P)` with `m ≤ m0`, any `m`-measurable `P`-integrable random variable `Y`
satisfying `∫ ω in A, X ω ∂P = ∫ ω in A, Y ω ∂P` for all `m`-measurable sets `A` agrees with
`P[X | m]` almost surely. -/
theorem ae_eq_condExp_of_measurable_setIntegral_eq {Ω : Type*} {m m0 : MeasurableSpace Ω}
    (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : Integrable X P)
    (hY_meas : Measurable[m] Y) (hY_int : Integrable Y P)
    (hset : ∀ A, MeasurableSet[m] A → ∫ ω in A, X ω ∂P = ∫ ω in A, Y ω ∂P) :
    Y =ᵐ[P] P[X | m] :=
  ae_eq_condExp_of_forall_setIntegral_eq hm hX (fun _ _ _ ↦ hY_int.integrableOn)
    (fun A hA _ ↦ (hset A hA).symm) hY_meas.stronglyMeasurable.aestronglyMeasurable

/-- Kolmogorov's theorem on conditional expectations: for an integrable random variable `X : Ω → ℝ`
on a probability space `(Ω, m0, P)` and a sub-`σ`-algebra `m ≤ m0`, `P[X | m]` is `m`-measurable,
integrable, and preserves integrals over all `m`-measurable events, and any `m`-measurable
integrable random variable with the same `m`-event integrals equals `P[X | m]` almost surely. -/
theorem kolmogorov_condExp_exists_unique {Ω : Type*} {m m0 : MeasurableSpace Ω}
    (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) :
    (Measurable[m] (P[X | m]) ∧ Integrable (P[X | m]) P ∧
      ∀ A, MeasurableSet[m] A → ∫ ω in A, X ω ∂P = ∫ ω in A, P[X | m] ω ∂P) ∧
      ∀ Y : Ω → ℝ, Measurable[m] Y → Integrable Y P →
        (∀ A, MeasurableSet[m] A → ∫ ω in A, X ω ∂P = ∫ ω in A, Y ω ∂P) →
        Y =ᵐ[P] P[X | m] :=
  ⟨measurable_and_setIntegral_condExp hm P hX,
    fun _ hY_meas hY_int hset ↦
      ae_eq_condExp_of_measurable_setIntegral_eq hm P hX hY_meas hY_int hset⟩

/-- Radon–Nikodym representation of conditional expectation on a probability space: the signed
measure `(P.withDensityᵥ X).trim hm` assigns `∫ ω in A, X ω ∂P` to every `m`-measurable event `A`,
and its Radon–Nikodym derivative with respect to `P.trim hm` agrees almost surely with `P[X | m]`.
-/
theorem rnDeriv_trim_withDensityv_ae_eq_condExp {Ω : Type*} {m m0 : MeasurableSpace Ω}
    (hm : m ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Integrable X P) :
    (∀ A, MeasurableSet[m] A → ((P.withDensityᵥ X).trim hm) A = ∫ ω in A, X ω ∂P) ∧
      SignedMeasure.rnDeriv ((P.withDensityᵥ X).trim hm) (P.trim hm) =ᵐ[P] P[X | m] :=
  ⟨fun _ hA ↦ hX.withDensityᵥ_trim_eq_integral hm hA, rnDeriv_ae_eq_condExp hX⟩

/-- Tower property of conditional expectation (larger sub-`σ`-algebra first, then smaller): for
sub-`σ`-algebras `mG ≤ mH ≤ m0` on a probability space `(Ω, m0, P)` and any `X : Ω → ℝ`,
conditioning first on `mH` and then on `mG` agrees almost surely with conditioning directly on `mG`.
-/
theorem condExp_tower_of_le {Ω : Type*} {mG mH m0 : MeasurableSpace Ω}
    (hGH : mG ≤ mH) (hHF : mH ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) :
    P[P[X | mH] | mG] =ᵐ[P] P[X | mG] :=
  condExp_condExp_of_le hGH hHF

/-- Tower absorption property of conditional expectation (smaller sub-`σ`-algebra first, then
larger): for sub-`σ`-algebras `mG ≤ mH ≤ m0` on a probability space `(Ω, m0, P)` and any
`X : Ω → ℝ`, conditioning `P[X | mG]` on the larger sub-`σ`-algebra `mH` leaves `P[X | mG]`
unchanged everywhere. -/
theorem condExp_absorb_of_le {Ω : Type*} {mG mH m0 : MeasurableSpace Ω}
    (hGH : mG ≤ mH) (hHF : mH ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ) :
    P[P[X | mG] | mH] = P[X | mG] :=
  condExp_of_stronglyMeasurable hHF (stronglyMeasurable_condExp.mono hGH) integrable_condExp

end ConditionalExpectation

end Papers.arxiv_2407_11914
