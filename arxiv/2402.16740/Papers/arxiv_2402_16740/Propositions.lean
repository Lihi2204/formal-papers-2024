module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorje C. Brody, Lane P. Hughston,
   "Decoherence Implies Information Gain", arXiv:2402.16740 (v1),
   https://arxiv.org/abs/2402.16740v1, DOI: https://doi.org/10.1103/PhysRevResearch.7.L012040.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_16740.Basic
public import Papers.arxiv_2402_16740.Inequalities
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation

/-!
# Conditional Probabilities and Main Decoherence / Information-Gain Propositions

Formalization of the conditional-probability setup and Propositions 1--4 of Brody and Hughston,
"Decoherence Implies Information Gain" (`arXiv:2402.16740v1`), proved under standard Lean axioms.

## Main declarations

- `condProbRV`, `condProbRV_def`, `condProbRV_apply`, `integral_condProbRV_eq`,
  `ae_isProbDist_condProbRV`, `aeLinIndep_condProbRV_fin_two_iff_not_indep`: conditional
  probability variables `P(X = x k | mI)`, tower property, and equivalence with non-independence
  for two-level systems.
- `isProbDist_of_ae_isProbDist_integral`, `integrable_meanDensityMatrix_entry`,
  `integrable_variance_observableOp_stateVector`,
  `integrable_finiteShannonEntropy_of_ae_isProbDist`:
  probability-law and Bochner-integrability guarantees for random pure states.
- `proposition1`, `proposition1_decoherence`, `proposition1_fin_two`: Proposition 1 (conditioning
  on an informative sigma-algebra implies strict off-diagonal decoherence).
- `proposition2`, `proposition2_decoherence`: Proposition 2 (conservation of diagonal probabilities
  in expectation implies strict off-diagonal decoherence).
- `proposition3`, `proposition3_expectationValue_sub_sq`: Proposition 3 (strict reduction of
  observable variance in expectation).
- `proposition4`: Proposition 4 (strict reduction of Shannon entropy in the decoherence basis in
  expectation).

## Source correspondence

In `main.tex` (`arXiv:2402.16740v1`):
- Conditional probabilities and tower property (lines 254--266):
  `condProbRV`, `ae_isProbDist_condProbRV`, `integral_condProbRV_eq`.
- Proposition 1 (lines 237--292): `proposition1`,
  `proposition1_decoherence`, `proposition1_fin_two`.
- Proposition 2 (lines 308--320):
  `proposition2`, `proposition2_decoherence`.
- Proposition 3 (lines 332--359): `proposition3`,
  `proposition3_expectationValue_sub_sq`.
- Proposition 4 (lines 367--398): `proposition4`.

## Formalization Notes

None for Propositions 1--4 under the standing linear-independence and nondegeneracy assumptions;
see `Inequalities.lean` and `SpecialCases.lean` for remarks at lines 252, 281, and 294.
-/

public section

namespace Papers.arxiv_2402_16740

open MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace

section ConditionalProbabilities

variable {ι Ω : Type*}

/-- Conditional probability random variable `P(X = x k | mI) = E[1{X = x k} | mI]`. -/
noncomputable def condProbRV {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ)
    (mI : MeasurableSpace Ω) (X : Ω → ℝ) (x : ι → ℝ) (k : ι) : Ω → ℝ :=
  MeasureTheory.condExp (m := mI) (m₀ := mΩ) P ((X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)))

/-- Function-level unfolding of `condProbRV`. -/
theorem condProbRV_def {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ) (mI : MeasurableSpace Ω)
    (X : Ω → ℝ) (x : ι → ℝ) :
    condProbRV P mI X x = fun k ↦
      MeasureTheory.condExp (m := mI) (m₀ := mΩ) P ((X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ))) := by
  rfl

/-- Pointwise evaluation of `condProbRV`. -/
@[simp]
theorem condProbRV_apply {mΩ : MeasurableSpace Ω} (P : @Measure Ω mΩ) (mI : MeasurableSpace Ω)
    (X : Ω → ℝ) (x : ι → ℝ) (k : ι) :
    condProbRV P mI X x k =
      MeasureTheory.condExp (m := mI) (m₀ := mΩ) P ((X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ))) := by
  rfl

/-- `condProbRV P mI X x k` is `AEStronglyMeasurable` with respect to `P` when `mI ≤ mΩ`. -/
theorem aestronglyMeasurable_condProbRV {mI mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (hmI : mI ≤ mΩ) (X : Ω → ℝ) (x : ι → ℝ) (k : ι) :
    AEStronglyMeasurable (condProbRV P mI X x k) P :=
  (stronglyMeasurable_condExp.mono hmI).aestronglyMeasurable

/-- `condProbRV P mI X x k` is integrable with respect to `P`. -/
theorem integrable_condProbRV {mI mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (X : Ω → ℝ) (x : ι → ℝ) (k : ι) :
    Integrable (condProbRV P mI X x k) P :=
  MeasureTheory.integrable_condExp

/-- `condProbRV P mI X x k` is almost surely nonnegative. -/
theorem condProbRV_nonneg_ae {mI mΩ : MeasurableSpace Ω} (P : Measure Ω) (X : Ω → ℝ)
    (x : ι → ℝ) (k : ι) :
    ∀ᵐ ω ∂P, 0 ≤ condProbRV P mI X x k ω := by
  rw [condProbRV_apply]
  refine MeasureTheory.condExp_nonneg ?_
  exact ae_of_all P fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

private lemma indicator_eq_singleton_sum [Fintype ι] {x : ι → ℝ} (hx : Function.Injective x)
    (X : Ω → ℝ) (hX_range : ∀ ω, X ω ∈ Set.range x) (ω : Ω) :
    ∑ k : ι, (X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)) ω = 1 := by
  classical
  obtain ⟨k₀, hk₀⟩ := hX_range ω
  rw [Finset.sum_eq_single k₀]
  · simp [Set.indicator_of_mem, hk₀]
  · intro k _ hne
    have hmem : ω ∉ X ⁻¹' {x k} := by
      intro hmem
      apply hne
      apply hx
      exact (Set.mem_singleton_iff.mp hmem).symm.trans hk₀.symm
    simp [Set.indicator_of_notMem hmem]
  · intro hk₀'
    exact (hk₀' (Finset.mem_univ k₀)).elim

/-- Conditional probabilities `condProbRV P mI X x k` sum to `1` almost surely. -/
theorem sum_condProbRV_ae_eq_one [Fintype ι] {mI mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hmI : mI ≤ mΩ) {X : Ω → ℝ} (hX : Measurable X)
    {x : ι → ℝ} (hx : Function.Injective x) (hX_range : ∀ ω, X ω ∈ Set.range x) :
    ∀ᵐ ω ∂P, ∑ k : ι, condProbRV P mI X x k ω = 1 := by
  have h_int : ∀ k : ι, Integrable ((X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ))) P := fun k ↦
    (integrable_const (1 : ℝ)).indicator (hX (measurableSet_singleton (x k)))
  have h_sum_cond :
      P[fun ω ↦ ∑ k : ι, (X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)) ω | mI] =ᵐ[P]
        fun ω ↦ ∑ k : ι, condProbRV P mI X x k ω := by
    have h_aux : ∀ s : Finset ι,
        P[fun ω ↦ ∑ k ∈ s, (X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)) ω | mI] =ᵐ[P]
          fun ω ↦ ∑ k ∈ s, condProbRV P mI X x k ω := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp
      | @insert k s hks ih =>
        have h_sum_int : Integrable
            (fun ω ↦ ∑ j ∈ s, (X ⁻¹' {x j}).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
          MeasureTheory.integrable_finsetSum s fun j _ ↦ h_int j
        have h_lhs :
            (fun ω ↦ ∑ j ∈ insert k s, (X ⁻¹' {x j}).indicator (fun _ ↦ (1 : ℝ)) ω) =
              ((X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ))) +
                (fun ω ↦ ∑ j ∈ s, (X ⁻¹' {x j}).indicator (fun _ ↦ (1 : ℝ)) ω) := by
          ext ω
          exact Finset.sum_insert hks
        rw [h_lhs]
        refine (MeasureTheory.condExp_add (h_int k) h_sum_int mI).trans ?_
        filter_upwards [ih] with ω hω
        simp only [Pi.add_apply, Finset.sum_insert hks, condProbRV_apply]
        rw [hω]
        simp [condProbRV_apply]
    exact h_aux Finset.univ
  have h_one : (fun ω ↦ ∑ k : ι, (X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)) ω) =
      fun _ ↦ (1 : ℝ) := by
    ext ω
    exact indicator_eq_singleton_sum hx X hX_range ω
  have h_ce_one : P[fun ω ↦ ∑ k : ι, (X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)) ω | mI] =
      fun _ ↦ (1 : ℝ) := by
    rw [h_one, MeasureTheory.condExp_const hmI (1 : ℝ)]
  filter_upwards [h_sum_cond] with ω hω
  exact hω.symm.trans (congrFun h_ce_one ω)

/-- Almost surely, `k ↦ condProbRV P mI X x k ω` is a finite probability distribution. -/
theorem ae_isProbDist_condProbRV [Fintype ι] {mI mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hmI : mI ≤ mΩ) {X : Ω → ℝ} (hX : Measurable X)
    {x : ι → ℝ} (hx : Function.Injective x) (hX_range : ∀ ω, X ω ∈ Set.range x) :
    ∀ᵐ ω ∂P, IsProbDist (fun k ↦ condProbRV P mI X x k ω) := by
  have h_nonneg : ∀ᵐ ω ∂P, ∀ k : ι, 0 ≤ condProbRV P mI X x k ω :=
    ae_all_iff.mpr fun k ↦ condProbRV_nonneg_ae P X x k
  filter_upwards [h_nonneg, sum_condProbRV_ae_eq_one hmI hX hx hX_range] with ω hn hs
  exact ⟨hn, hs⟩

/-- Tower property: `E[P(X = x k | mI)] = P(X = x k)`. -/
theorem integral_condProbRV_eq {mI mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hmI : mI ≤ mΩ) {X : Ω → ℝ} (hX : Measurable X)
    (x : ι → ℝ) (k : ι) :
    ∫ ω, condProbRV P mI X x k ω ∂P = P.real (X ⁻¹' {x k}) := by
  rw [condProbRV_apply, MeasureTheory.integral_condExp hmI,
    MeasureTheory.integral_indicator (hX (measurableSet_singleton (x k))),
    setIntegral_const, smul_eq_mul, mul_one]

/-- If `condProbRV P mI X x` is almost-surely linearly independent on a nontrivial finite index
type, then `mI` is not independent of the sigma-algebra generated by `X`. -/
theorem not_indep_of_aeLinIndep_condProbRV [Fintype ι] [Nontrivial ι]
    {mI mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (hmI : mI ≤ mΩ)
    {X : Ω → ℝ} (hX : Measurable X) {x : ι → ℝ} (hx : Function.Injective x)
    (hX_range : ∀ ω, X ω ∈ Set.range x)
    (h_indep : AeLinIndep (condProbRV P mI X x) P) :
    ¬ Indep (MeasurableSpace.comap X inferInstance) mI P := by
  intro h_ind
  obtain ⟨k⟩ := (inferInstance : Nonempty ι)
  have h_const : condProbRV P mI X x k =ᵐ[P]
      fun _ ↦ ∫ ω, (X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    rw [condProbRV_apply]
    exact MeasureTheory.condExp_indep_eq hX.comap_le hmI
      ((stronglyMeasurable_const :
          StronglyMeasurable[MeasurableSpace.comap X inferInstance] (fun _ ↦ (1 : ℝ))).indicator
        (MeasurableSet.preimage (measurableSet_singleton (x k)) (comap_measurable X)))
      h_ind
  exact h_indep.not_ae_eq_const (sum_condProbRV_ae_eq_one hmI hX hx hX_range) k
    (∫ ω, (X ⁻¹' {x k}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P) h_const

private lemma preimage_eq_cases_fin_two {X : Ω → ℝ} {x : Fin 2 → ℝ}
    (hX_range : ∀ ω, X ω ∈ Set.range x) (S : Set ℝ) :
    (X ⁻¹' S = ∅) ∨ (X ⁻¹' S = X ⁻¹' {x 0}) ∨ (X ⁻¹' S = X ⁻¹' {x 1}) ∨
      (X ⁻¹' S = Set.univ) := by
  by_cases h0 : x 0 ∈ S <;> by_cases h1 : x 1 ∈ S
  · right; right; right
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := hX_range ω
    fin_cases k
    · exact (show x 0 = X ω from hk) ▸ h0
    · exact (show x 1 = X ω from hk) ▸ h1
  · right; left
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hS ↦ ?_, fun h0' ↦ ?_⟩
    · obtain ⟨k, hk⟩ := hX_range ω
      fin_cases k
      · exact (show x 0 = X ω from hk).symm
      · exact False.elim (h1 ((show x 1 = X ω from hk) ▸ hS))
    · exact h0' ▸ h0
  · right; right; left
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hS ↦ ?_, fun h1' ↦ ?_⟩
    · obtain ⟨k, hk⟩ := hX_range ω
      fin_cases k
      · exact False.elim (h0 ((show x 0 = X ω from hk) ▸ hS))
      · exact (show x 1 = X ω from hk).symm
    · exact h1' ▸ h1
  · left
    ext ω
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    intro hS
    obtain ⟨k, hk⟩ := hX_range ω
    fin_cases k
    · exact h0 ((show x 0 = X ω from hk) ▸ hS)
    · exact h1 ((show x 1 = X ω from hk) ▸ hS)

/-- For a two-level observable (`ι = Fin 2`), non-independence of `mI` and `X` implies almost-sure
linear independence of `condProbRV P mI X x`. -/
theorem aeLinIndep_condProbRV_fin_two_of_not_indep {mI mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hmI : mI ≤ mΩ) {X : Ω → ℝ} (hX : Measurable X)
    {x : Fin 2 → ℝ} (hx : Function.Injective x) (hX_range : ∀ ω, X ω ∈ Set.range x)
    (h_not_indep : ¬ Indep (MeasurableSpace.comap X inferInstance) mI P) :
    AeLinIndep (condProbRV P mI X x) P := by
  have hsum : ∀ᵐ ω ∂P, condProbRV P mI X x 0 ω + condProbRV P mI X x 1 ω = 1 := by
    filter_upwards [sum_condProbRV_ae_eq_one hmI hX hx hX_range] with ω hω
    simpa [Fin.sum_univ_two] using hω
  rw [aeLinIndep_fin_two_iff_not_ae_const hsum]
  have h_const_indep : ∀ k : Fin 2, ∀ c : ℝ,
      ¬ (condProbRV P mI X x k =ᵐ[P] fun _ ↦ c) := by
    intro k c hc
    apply h_not_indep
    have hc_eq : c = P.real (X ⁻¹' {x k}) := by
      have hint := integral_congr_ae hc
      rw [integral_condProbRV_eq hmI hX x k, integral_const, smul_eq_mul,
        MeasureTheory.probReal_univ, one_mul] at hint
      exact hint.symm
    have hp01 : P.real (X ⁻¹' {x 0}) + P.real (X ⁻¹' {x 1}) = 1 := by
      have h01 := integral_congr_ae hsum
      rw [integral_add (integrable_condProbRV P X x 0) (integrable_condProbRV P X x 1),
        integral_condProbRV_eq hmI hX x 0, integral_condProbRV_eq hmI hX x 1,
        integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul] at h01
      exact h01
    have h_ae : ∀ j : Fin 2,
        condProbRV P mI X x j =ᵐ[P] fun _ ↦ P.real (X ⁻¹' {x j}) := by
      intro j
      fin_cases k <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hc hc_eq ⊢
      · simpa [hc_eq] using hc
      · filter_upwards [hc, hsum] with ω hω hs
        have hω0 : condProbRV P mI X x 0 ω = P.real (X ⁻¹' {x 0}) := hω.trans hc_eq
        linarith
      · filter_upwards [hc, hsum] with ω hω hs
        have hω1 : condProbRV P mI X x 1 ω = P.real (X ⁻¹' {x 1}) := hω.trans hc_eq
        linarith
      · simpa [hc_eq] using hc
    have h_ind_k : ∀ j : Fin 2, ∀ B : Set Ω, MeasurableSet[mI] B →
        P (X ⁻¹' {x j} ∩ B) = P (X ⁻¹' {x j}) * P B := by
      intro j B hB
      have h_int_ind : Integrable ((X ⁻¹' {x j}).indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator (hX (measurableSet_singleton (x j)))
      have h_set := MeasureTheory.setIntegral_condExp hmI h_int_ind hB
      rw [← condProbRV_apply] at h_set
      have h_lhs : ∫ ω in B, condProbRV P mI X x j ω ∂P = P.real (X ⁻¹' {x j}) * P.real B := by
        rw [setIntegral_congr_ae (hmI B hB) (by
          filter_upwards [h_ae j] with ω hω _
          exact hω)]
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      have h_rhs : ∫ ω in B, (X ⁻¹' {x j}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
          P.real (X ⁻¹' {x j} ∩ B) := by
        rw [MeasureTheory.setIntegral_indicator (hX (measurableSet_singleton (x j))),
          setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
      have h_real : P.real (X ⁻¹' {x j} ∩ B) = P.real (X ⁻¹' {x j}) * P.real B := by
        calc
          P.real (X ⁻¹' {x j} ∩ B) = ∫ ω in B, (X ⁻¹' {x j}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
            h_rhs.symm
          _ = ∫ ω in B, condProbRV P mI X x j ω ∂P := h_set.symm
          _ = P.real (X ⁻¹' {x j}) * P.real B := h_lhs
      have h_real' : (P (X ⁻¹' {x j} ∩ B)).toReal = (P (X ⁻¹' {x j}) * P B).toReal := by
        simpa [Measure.real, ENNReal.toReal_mul] using h_real
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _)
        (ENNReal.mul_ne_top (measure_ne_top P _) (measure_ne_top P _))).mp h_real'
    rw [ProbabilityTheory.Indep_iff]
    rintro t₁ t₂ ⟨S, _, rfl⟩ ht₂
    rcases preimage_eq_cases_fin_two hX_range S with h_eq | h_eq | h_eq | h_eq
    · rw [h_eq, Set.empty_inter, measure_empty, zero_mul]
    · rw [h_eq]
      exact h_ind_k 0 t₂ ht₂
    · rw [h_eq]
      exact h_ind_k 1 t₂ ht₂
    · rw [h_eq, Set.univ_inter, measure_univ, one_mul]
  exact ⟨fun ⟨c, hc⟩ ↦ h_const_indep 0 c hc, fun ⟨c, hc⟩ ↦ h_const_indep 1 c hc⟩

/-- For a two-level observable (`ι = Fin 2`), almost-sure linear independence of
`condProbRV P mI X x` is equivalent to non-independence of `mI` and `X`. -/
theorem aeLinIndep_condProbRV_fin_two_iff_not_indep {mI mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hmI : mI ≤ mΩ) {X : Ω → ℝ} (hX : Measurable X)
    {x : Fin 2 → ℝ} (hx : Function.Injective x) (hX_range : ∀ ω, X ω ∈ Set.range x) :
    AeLinIndep (condProbRV P mI X x) P ↔
      ¬ Indep (MeasurableSpace.comap X inferInstance) mI P :=
  ⟨not_indep_of_aeLinIndep_condProbRV hmI hX hx hX_range,
   aeLinIndep_condProbRV_fin_two_of_not_indep hmI hX hx hX_range⟩

end ConditionalProbabilities

section MainPropositions

variable {ι H Ω : Type*}

private lemma integrable_coord_of_ae_isProbDist [Fintype ι] [MeasurableSpace Ω]
    {π : ι → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω)) (hπm : ∀ k, AEStronglyMeasurable (π k) P)
    (k : ι) :
    Integrable (π k) P := by
  refine Integrable.of_bound (hπm k) 1 ?_
  filter_upwards [hπ] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (hω.nonneg k)]
  exact hω.le_one k

/-- If `k ↦ π k ω` is almost surely a probability distribution on a probability space and
`∫ ω, π k ω ∂P = p k` for every `k`, then `p` is a probability distribution. -/
theorem isProbDist_of_ae_isProbDist_integral [Fintype ι] [MeasurableSpace Ω]
    {π : ι → Ω → ℝ} {p : ι → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω)) (hπm : ∀ k, AEStronglyMeasurable (π k) P)
    (h_mean : ∀ k, ∫ ω, π k ω ∂P = p k) :
    IsProbDist p := by
  have hπ_int : ∀ k : ι, Integrable (π k) P := integrable_coord_of_ae_isProbDist hπ hπm
  refine ⟨fun k ↦ ?_, ?_⟩
  · rw [← h_mean k]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hπ] with ω hω
    exact hω.nonneg k
  · simp_rw [← h_mean]
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hπ_int k]
    have hsum1 : (fun ω ↦ ∑ k : ι, π k ω) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hπ] with ω hω
      exact hω.sum_eq_one
    rw [integral_congr_ae hsum1, integral_const, smul_eq_mul, MeasureTheory.probReal_univ,
      one_mul]

/-- Each `(i, j)` matrix-element integrand of `meanDensityMatrix` is integrable when `π` is
almost surely a probability distribution and `π`, `φ` are `AEStronglyMeasurable`. -/
theorem integrable_meanDensityMatrix_entry [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H)
    {π φ : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω))
    (hπm : ∀ k, AEStronglyMeasurable (π k) P)
    (hφm : ∀ k, AEStronglyMeasurable (φ k) P) (i j : ι) :
    Integrable (fun ω ↦
      pureDensityMatrix b (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) i j) P := by
  have h_meas : ∀ k : ι, AEStronglyMeasurable
      (fun ω ↦ ⟪b k, stateVector b (fun m ↦ π m ω) (fun m ↦ φ m ω)⟫_ℂ) P := by
    intro k
    simp_rw [inner_basis_stateVector]
    have h1 : AEStronglyMeasurable (fun ω ↦ (Real.sqrt (π k ω) : ℂ)) P :=
      (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable (hπm k)
    have h2 : AEStronglyMeasurable (fun ω ↦ Complex.exp (Complex.I * (φ k ω : ℂ))) P :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).comp_aestronglyMeasurable (hφm k)
    exact h1.mul h2
  have h_meas_entry : AEStronglyMeasurable
      (fun ω ↦ pureDensityMatrix b (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) i j) P := by
    simp_rw [pureDensityMatrix_apply]
    exact (h_meas i).mul (h_meas j).star
  refine Integrable.of_bound h_meas_entry 1 ?_
  filter_upwards [hπ] with ω hω
  rw [norm_pureDensityMatrix_stateVector_apply b hω.nonneg]
  refine Real.sqrt_le_one.mpr ?_
  nlinarith [hω.nonneg i, hω.le_one i, hω.nonneg j, hω.le_one j]

/-- The random observable variance `ω ↦ QuantumInformation.variance (observableOp b x) |Ψ(ω)⟩`
is integrable when `π` is almost surely a probability distribution and `AEStronglyMeasurable`. -/
theorem integrable_variance_observableOp_stateVector [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H) (x : ι → ℝ)
    {π φ : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω))
    (hπm : ∀ k, AEStronglyMeasurable (π k) P) :
    Integrable (fun ω ↦ QuantumInformation.variance (observableOp b x)
      (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω))) P := by
  have hae : (fun ω ↦ QuantumInformation.variance (observableOp b x)
      (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω))) =ᵐ[P]
      fun ω ↦ (∑ k : ι, π k ω * x k ^ 2) - (∑ k : ι, π k ω * x k) ^ 2 := by
    filter_upwards [hπ] with ω hω
    exact variance_observableOp_stateVector b x hω (fun k ↦ φ k ω)
  refine Integrable.congr ?_ hae.symm
  have hπ_int : ∀ k : ι, Integrable (π k) P := integrable_coord_of_ae_isProbDist hπ hπm
  have h1 : Integrable (fun ω ↦ ∑ k : ι, π k ω * x k ^ 2) P :=
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (hπ_int k).mul_const (x k ^ 2)
  have hW_fn : (∑ k : ι, fun ω ↦ π k ω * x k) = fun ω ↦ ∑ k : ι, π k ω * x k := by
    ext ω
    simp
  have hW_meas : AEStronglyMeasurable (fun ω ↦ ∑ k : ι, π k ω * x k) P :=
    hW_fn ▸ Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦ (hπm k).mul_const (x k)
  have h2 : Integrable (fun ω ↦ (∑ k : ι, π k ω * x k) ^ 2) P := by
    refine Integrable.of_bound (hW_meas.pow 2) ((∑ k : ι, |x k|) ^ 2) ?_
    filter_upwards [hπ] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    have hbd : |∑ k : ι, π k ω * x k| ≤ ∑ k : ι, |x k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hω.nonneg k)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hω.le_one k)
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  exact h1.sub h2

/-- The random Shannon entropy `ω ↦ finiteShannonEntropy (fun k ↦ π k ω)` is integrable when
`π` is almost surely a probability distribution and `AEStronglyMeasurable`. -/
theorem integrable_finiteShannonEntropy_of_ae_isProbDist [Fintype ι] [MeasurableSpace Ω]
    {π : ι → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω))
    (hπm : ∀ k, AEStronglyMeasurable (π k) P) :
    Integrable (fun ω ↦ InformationTheory.finiteShannonEntropy (fun k ↦ π k ω)) P := by
  have heq : (fun ω ↦ InformationTheory.finiteShannonEntropy (fun k ↦ π k ω)) =
      fun ω ↦ ∑ k : ι, Real.negMulLog (π k ω) := by
    ext ω
    exact InformationTheory.finiteShannonEntropy_eq_sum_negMulLog _
  rw [heq]
  refine MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ ?_
  have h_meas : AEStronglyMeasurable (fun ω ↦ Real.negMulLog (π k ω)) P :=
    Real.continuous_negMulLog.comp_aestronglyMeasurable (hπm k)
  refine Integrable.of_bound h_meas 1 ?_
  filter_upwards [hπ] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg (hω.nonneg k) (hω.le_one k))]
  linarith [Real.negMulLog_le_one_sub_self (hω.nonneg k), hω.nonneg k]

/-- Proposition 2 (`\label{basic inequality}` via `\label{mean condition}`): if the random
probabilities `π` satisfy `E[π k] = p k` and are almost-surely linearly independent, then every
off-diagonal entry of the mean density matrix satisfies
`‖ρ_{ij}‖ ≤ E[√(π_i π_j)] < √(p_i p_j) = ‖r_{ij}‖`. -/
theorem proposition2 [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H) {π φ : ι → Ω → ℝ} {p : ι → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω))
    (hπm : ∀ k, AEStronglyMeasurable (π k) P)
    (hφm : ∀ k, AEStronglyMeasurable (φ k) P)
    (h_indep : AeLinIndep π P)
    (h_mean : ∀ k, ∫ ω, π k ω ∂P = p k) (θ : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    ‖meanDensityMatrix b π φ P i j‖ ≤ ∫ ω, Real.sqrt (π i ω * π j ω) ∂P ∧
      ∫ ω, Real.sqrt (π i ω * π j ω) ∂P < Real.sqrt (p i * p j) ∧
      Real.sqrt (p i * p j) = ‖pureDensityMatrix b (stateVector b p θ) i j‖ := by
  have hp : IsProbDist p := isProbDist_of_ae_isProbDist_integral hπ hπm h_mean
  have hπ_nonneg : ∀ k : ι, ∀ᵐ ω ∂P, 0 ≤ π k ω := fun k ↦ by
    filter_upwards [hπ] with ω hω
    exact hω.nonneg k
  have hπ_int : ∀ k : ι, Integrable (π k) P := integrable_coord_of_ae_isProbDist hπ hπm
  let Z : Ω → ℂ := fun ω ↦
    pureDensityMatrix b (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) i j
  have hZ_int : Integrable Z P := integrable_meanDensityMatrix_entry b hπ hπm hφm i j
  have h_norm_le : ‖∫ ω, Z ω ∂P‖ ≤ ∫ ω, ‖Z ω‖ ∂P := by
    by_cases hI : ∫ ω, Z ω ∂P = 0
    · rw [hI, norm_zero]
      exact integral_nonneg fun ω ↦ norm_nonneg (Z ω)
    · set I : ℂ := ∫ ω, Z ω ∂P
      have hI_ne : ‖I‖ ≠ 0 := norm_ne_zero_iff.mpr hI
      let u : ℂ := I / (‖I‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        simp only [u, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg I)]
        exact div_self hI_ne
      have hI_eq : I = (‖I‖ : ℂ) * u := by
        simp only [u]
        have hcast : (‖I‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hI_ne
        field_simp [hcast]
      have hu_star : u * star u = 1 := by
        have hnsq : (Complex.normSq u : ℂ) = 1 := by
          rw [Complex.normSq_eq_norm_sq, hu_norm]
          norm_num
        rw [Complex.normSq_eq_conj_mul_self] at hnsq
        simpa [RCLike.star_def, mul_comm] using hnsq
      have hI_star : (I * star u).re = ‖I‖ := by
        nth_rw 1 [hI_eq]
        rw [mul_assoc, hu_star, mul_one, Complex.ofReal_re]
      have h_norm_eq : ‖I‖ = ∫ ω, (Z ω * star u).re ∂P := by
        have h_comm : (∫ ω, Z ω * star u ∂P).re = ∫ ω, (Z ω * star u).re ∂P :=
          (Complex.reCLM.integral_comp_comm (hZ_int.mul_const (star u))).symm
        rw [← h_comm, MeasureTheory.integral_mul_const, show ∫ ω, Z ω ∂P = I from rfl, hI_star]
      rw [show ‖∫ ω, Z ω ∂P‖ = ‖I‖ from rfl, h_norm_eq]
      refine integral_mono (Complex.reCLM.integrable_comp (hZ_int.mul_const (star u)))
        hZ_int.norm fun ω ↦ ?_
      calc
        (Z ω * star u).re ≤ ‖Z ω * star u‖ := Complex.re_le_norm _
        _ = ‖Z ω‖ * ‖star u‖ := norm_mul _ _
        _ = ‖Z ω‖ := by simp [hu_norm]
  have h_left : ‖meanDensityMatrix b π φ P i j‖ ≤ ∫ ω, Real.sqrt (π i ω * π j ω) ∂P := by
    rw [meanDensityMatrix_apply]
    refine h_norm_le.trans_eq ?_
    refine integral_congr_ae ?_
    filter_upwards [hπ] with ω hω
    exact norm_pureDensityMatrix_stateVector_apply b hω.nonneg (fun k ↦ φ k ω) i j
  have h_mid : ∫ ω, Real.sqrt (π i ω * π j ω) ∂P < Real.sqrt (p i * p j) := by
    rw [← h_mean i, ← h_mean j]
    exact integral_sqrt_mul_lt_sqrt_integral_mul hij (hπ_nonneg i) (hπ_nonneg j)
      (hπ_int i) (hπ_int j) h_indep
  have h_right : Real.sqrt (p i * p j) = ‖pureDensityMatrix b (stateVector b p θ) i j‖ :=
    (norm_pureDensityMatrix_stateVector_apply b hp.nonneg θ i j).symm
  exact ⟨h_left, h_mid, h_right⟩

/-- Strict off-diagonal decoherence corollary of Proposition 2: `‖ρ_{ij}‖ < ‖r_{ij}‖`. -/
theorem proposition2_decoherence [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H) {π φ : ι → Ω → ℝ} {p : ι → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω))
    (hπm : ∀ k, AEStronglyMeasurable (π k) P)
    (hφm : ∀ k, AEStronglyMeasurable (φ k) P)
    (h_indep : AeLinIndep π P)
    (h_mean : ∀ k, ∫ ω, π k ω ∂P = p k) (θ : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    ‖meanDensityMatrix b π φ P i j‖ < ‖pureDensityMatrix b (stateVector b p θ) i j‖ := by
  obtain ⟨h1, h2, h3⟩ := proposition2 b hπ hπm hφm h_indep h_mean θ hij
  linarith

/-- Proposition 1: when `π_k = P(X = x_k | mI)` is formed by
conditioning on an information sigma-algebra `mI ≤ mΩ` and is almost-surely linearly independent,
the mean density matrix exhibits strict off-diagonal decoherence relative to the initial state
with probabilities `p_k = P(X = x_k)`. -/
theorem proposition1 [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {mI mΩ : MeasurableSpace Ω} (b : OrthonormalBasis ι ℂ H) (P : Measure Ω)
    [IsProbabilityMeasure P] (hmI : mI ≤ mΩ) {X : Ω → ℝ} (hX : Measurable X)
    {x : ι → ℝ} (hx : Function.Injective x) (hX_range : ∀ ω, X ω ∈ Set.range x)
    (φ : ι → Ω → ℝ) (hφm : ∀ k, AEStronglyMeasurable (φ k) P)
    (h_indep : AeLinIndep (condProbRV P mI X x) P)
    (θ : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    ‖meanDensityMatrix b (condProbRV P mI X x) φ P i j‖ ≤
        ∫ ω, Real.sqrt (condProbRV P mI X x i ω * condProbRV P mI X x j ω) ∂P ∧
      ∫ ω, Real.sqrt (condProbRV P mI X x i ω * condProbRV P mI X x j ω) ∂P <
        Real.sqrt (P.real (X ⁻¹' {x i}) * P.real (X ⁻¹' {x j})) ∧
      Real.sqrt (P.real (X ⁻¹' {x i}) * P.real (X ⁻¹' {x j})) =
        ‖pureDensityMatrix b (stateVector b (fun k ↦ P.real (X ⁻¹' {x k})) θ) i j‖ :=
  proposition2 b (ae_isProbDist_condProbRV hmI hX hx hX_range)
    (fun k ↦ aestronglyMeasurable_condProbRV hmI X x k) hφm h_indep
    (fun k ↦ integral_condProbRV_eq hmI hX x k) θ hij

/-- Strict off-diagonal decoherence corollary of Proposition 1: `‖ρ_{ij}‖ < ‖r_{ij}‖`. -/
theorem proposition1_decoherence [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {mI mΩ : MeasurableSpace Ω} (b : OrthonormalBasis ι ℂ H) (P : Measure Ω)
    [IsProbabilityMeasure P] (hmI : mI ≤ mΩ) {X : Ω → ℝ} (hX : Measurable X)
    {x : ι → ℝ} (hx : Function.Injective x) (hX_range : ∀ ω, X ω ∈ Set.range x)
    (φ : ι → Ω → ℝ) (hφm : ∀ k, AEStronglyMeasurable (φ k) P)
    (h_indep : AeLinIndep (condProbRV P mI X x) P)
    (θ : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    ‖meanDensityMatrix b (condProbRV P mI X x) φ P i j‖ <
      ‖pureDensityMatrix b (stateVector b (fun k ↦ P.real (X ⁻¹' {x k})) θ) i j‖ := by
  obtain ⟨h1, h2, h3⟩ := proposition1 b P hmI hX hx hX_range φ hφm h_indep θ hij
  linarith

/-- Two-level specialization of Proposition 1: for `ι = Fin 2`, assuming only that `mI` is not
independent of `X` automatically implies `AeLinIndep` and hence strict decoherence. -/
theorem proposition1_fin_two [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {mI mΩ : MeasurableSpace Ω} (b : OrthonormalBasis (Fin 2) ℂ H) (P : Measure Ω)
    [IsProbabilityMeasure P] (hmI : mI ≤ mΩ) {X : Ω → ℝ} (hX : Measurable X)
    {x : Fin 2 → ℝ} (hx : Function.Injective x) (hX_range : ∀ ω, X ω ∈ Set.range x)
    (φ : Fin 2 → Ω → ℝ) (hφm : ∀ k, AEStronglyMeasurable (φ k) P)
    (h_not_indep : ¬ Indep (MeasurableSpace.comap X inferInstance) mI P)
    (θ : Fin 2 → ℝ) {i j : Fin 2} (hij : i ≠ j) :
    ‖meanDensityMatrix b (condProbRV P mI X x) φ P i j‖ <
      ‖pureDensityMatrix b (stateVector b (fun k ↦ P.real (X ⁻¹' {x k})) θ) i j‖ :=
  proposition1_decoherence b P hmI hX hx hX_range φ hφm
    (aeLinIndep_condProbRV_fin_two_of_not_indep hmI hX hx hX_range h_not_indep) θ hij

/-- Proposition 3: under the mean condition `E[π k] = p k` and
almost-sure linear independence of `π` for a nontrivial nondegenerate observable `observableOp b x`,
the expected quantum variance of `observableOp b x` strictly decreases. -/
theorem proposition3 [Fintype ι] [Nontrivial ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [MeasurableSpace Ω] (b : OrthonormalBasis ι ℂ H) {x : ι → ℝ} (hx : Function.Injective x)
    {π : ι → Ω → ℝ} (φ : ι → Ω → ℝ) {p : ι → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω)) (hπm : ∀ k, AEStronglyMeasurable (π k) P)
    (h_indep : AeLinIndep π P) (h_mean : ∀ k, ∫ ω, π k ω ∂P = p k) (θ : ι → ℝ) :
    ∫ ω, QuantumInformation.variance (observableOp b x)
        (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) ∂P <
      QuantumInformation.variance (observableOp b x) (stateVector b p θ) := by
  have hp : IsProbDist p := isProbDist_of_ae_isProbDist_integral hπ hπm h_mean
  let W : Ω → ℝ := fun ω ↦ ∑ k : ι, π k ω * x k
  have hπ_int : ∀ k : ι, Integrable (π k) P := integrable_coord_of_ae_isProbDist hπ hπm
  have hW_fn : (∑ k : ι, fun ω ↦ π k ω * x k) = W := by
    ext ω
    simp [W]
  have hW_meas : AEStronglyMeasurable W P :=
    hW_fn ▸ Finset.aestronglyMeasurable_sum Finset.univ fun k _ ↦ (hπm k).mul_const (x k)
  have hW_mem : MemLp W 2 P := by
    refine MemLp.of_bound hW_meas (∑ k : ι, |x k|) ?_
    filter_upwards [hπ] with ω hω
    change |∑ k : ι, π k ω * x k| ≤ ∑ k : ι, |x k|
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hω.nonneg k)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hω.le_one k)
  have hW_not_const : ¬ ∃ c : ℝ, W =ᵐ[P] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    let d : ι → ℝ := fun k ↦ x k - c
    have hd_ae : ∀ᵐ ω ∂P, ∑ k : ι, d k * π k ω = 0 := by
      filter_upwards [hc, hπ] with ω hω hprob
      have hsplit : ∑ k : ι, d k * π k ω =
          (∑ k : ι, π k ω * x k) - c * ∑ k : ι, π k ω := by
        simp only [d, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      rw [hsplit]
      change W ω - c * ∑ k : ι, π k ω = 0
      rw [hω, hprob.sum_eq_one, mul_one, sub_self]
    have hd0 : d = 0 := (aeLinIndep_iff π P).mp h_indep d hd_ae
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    have hi : x i - c = 0 := congrFun hd0 i
    have hj : x j - c = 0 := congrFun hd0 j
    exact hij (hx (by linarith))
  have hW_sq_lt : (∫ ω, W ω ∂P) ^ 2 < ∫ ω, W ω ^ 2 ∂P :=
    sq_integral_lt_integral_sq hW_mem hW_not_const
  have hW_mean : ∫ ω, W ω ∂P = ∑ k : ι, p k * x k := by
    change ∫ ω, ∑ k : ι, π k ω * x k ∂P = ∑ k : ι, p k * x k
    rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ (hπ_int k).mul_const (x k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_mul_const, h_mean k]
  have hX2_int : Integrable (fun ω ↦ ∑ k : ι, π k ω * x k ^ 2) P :=
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ (hπ_int k).mul_const (x k ^ 2)
  have hX2_mean : ∫ ω, (∑ k : ι, π k ω * x k ^ 2) ∂P = ∑ k : ι, p k * x k ^ 2 := by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ (hπ_int k).mul_const (x k ^ 2)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MeasureTheory.integral_mul_const, h_mean k]
  have hae_var : (fun ω ↦ QuantumInformation.variance (observableOp b x)
      (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω))) =ᵐ[P]
      fun ω ↦ (∑ k : ι, π k ω * x k ^ 2) - W ω ^ 2 := by
    filter_upwards [hπ] with ω hω
    exact variance_observableOp_stateVector b x hω (fun k ↦ φ k ω)
  rw [integral_congr_ae hae_var,
    integral_sub hX2_int hW_mem.integrable_sq, hX2_mean,
    variance_observableOp_stateVector b x hp θ, ← hW_mean]
  linarith

/-- Explicit expectation-value formulation of Proposition 3:
`E[⟨Ψ | X^2 | Ψ⟩ - ⟨Ψ | X | Ψ⟩^2] < ⟨ψ_0 | X^2 | ψ_0⟩ - ⟨ψ_0 | X | ψ_0⟩^2`. -/
theorem proposition3_expectationValue_sub_sq [Fintype ι] [Nontrivial ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (b : OrthonormalBasis ι ℂ H) {x : ι → ℝ} (hx : Function.Injective x)
    {π : ι → Ω → ℝ} (φ : ι → Ω → ℝ) {p : ι → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω)) (hπm : ∀ k, AEStronglyMeasurable (π k) P)
    (h_indep : AeLinIndep π P) (h_mean : ∀ k, ∫ ω, π k ω ∂P = p k) (θ : ι → ℝ) :
    ∫ ω, (QuantumInformation.expectationValue ((observableOp b x) ∘ₗ (observableOp b x))
        (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) -
      QuantumInformation.expectationValue (observableOp b x)
        (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) ^ 2) ∂P <
      QuantumInformation.expectationValue ((observableOp b x) ∘ₗ (observableOp b x))
          (stateVector b p θ) -
        QuantumInformation.expectationValue (observableOp b x) (stateVector b p θ) ^ 2 := by
  have hp : IsProbDist p := isProbDist_of_ae_isProbDist_integral hπ hπm h_mean
  have hae : (fun ω ↦ QuantumInformation.expectationValue ((observableOp b x) ∘ₗ (observableOp b x))
        (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) -
      QuantumInformation.expectationValue (observableOp b x)
        (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) ^ 2) =ᵐ[P]
      fun ω ↦ QuantumInformation.variance (observableOp b x)
        (stateVector b (fun k ↦ π k ω) (fun k ↦ φ k ω)) := by
    filter_upwards [hπ] with ω hω
    have hnorm := isNormalizedState_stateVector b hω (fun k ↦ φ k ω)
    exact (hnorm.variance_eq_expectationValue_comp_self_sub_sq
      (isSymmetric_observableOp b x)).symm
  rw [integral_congr_ae hae,
    ← (isNormalizedState_stateVector b hp θ).variance_eq_expectationValue_comp_self_sub_sq
      (isSymmetric_observableOp b x)]
  exact proposition3 b hx φ hπ hπm h_indep h_mean θ

/-- Proposition 4 (Shannon entropy reduction in the decoherence basis): under the mean condition
`E[π k] = p k` and almost-sure linear independence of `π`, the expected Shannon entropy in the
`b`-basis strictly decreases: `E[H^{Shan}(π)] < H^{Shan}(p)`. -/
theorem proposition4 [Fintype ι] [Nontrivial ι] [MeasurableSpace Ω]
    {π : ι → Ω → ℝ} {p : ι → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hπ : ∀ᵐ ω ∂P, IsProbDist (fun k ↦ π k ω)) (hπm : ∀ k, AEStronglyMeasurable (π k) P)
    (h_indep : AeLinIndep π P) (h_mean : ∀ k, ∫ ω, π k ω ∂P = p k) :
    ∫ ω, InformationTheory.finiteShannonEntropy (fun k ↦ π k ω) ∂P <
      InformationTheory.finiteShannonEntropy p := by
  have h_sum1 : ∀ᵐ ω ∂P, ∑ k : ι, π k ω = 1 := by
    filter_upwards [hπ] with ω hω
    exact hω.sum_eq_one
  have hπ_int : ∀ k : ι, Integrable (π k) P := integrable_coord_of_ae_isProbDist hπ hπm
  have h_negMul_int : ∀ k : ι, Integrable (fun ω ↦ Real.negMulLog (π k ω)) P := by
    intro k
    refine Integrable.of_bound (Real.continuous_negMulLog.comp_aestronglyMeasurable (hπm k))
      1 ?_
    filter_upwards [hπ] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg (hω.nonneg k) (hω.le_one k))]
    linarith [Real.negMulLog_le_one_sub_self (hω.nonneg k), hω.nonneg k]
  have h_lt_k : ∀ k : ι, ∫ ω, Real.negMulLog (π k ω) ∂P < Real.negMulLog (p k) := by
    intro k
    rw [← h_mean k]
    have hk_nonneg : ∀ᵐ ω ∂P, 0 ≤ π k ω := by
      filter_upwards [hπ] with ω hω
      exact hω.nonneg k
    have hk_not_const : ¬ ∃ c : ℝ, π k =ᵐ[P] fun _ ↦ c := by
      rintro ⟨c, hc⟩
      exact h_indep.not_ae_eq_const h_sum1 k c hc
    exact integral_negMulLog_lt_of_not_ae_const hk_nonneg (hπ_int k) (h_negMul_int k) hk_not_const
  have heq : (fun ω ↦ InformationTheory.finiteShannonEntropy (fun k ↦ π k ω)) =
      fun ω ↦ ∑ k : ι, Real.negMulLog (π k ω) := by
    ext ω
    exact InformationTheory.finiteShannonEntropy_eq_sum_negMulLog _
  rw [heq, MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ h_negMul_int k,
    InformationTheory.finiteShannonEntropy_eq_sum_negMulLog]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ h_lt_k k

end MainPropositions

end Papers.arxiv_2402_16740
