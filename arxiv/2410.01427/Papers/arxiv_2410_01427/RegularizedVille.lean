module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Regularized e-processes:
   Anytime valid inference with knowledge-based efficiency gains", arXiv:2410.01427 (v2),
   https://arxiv.org/abs/2410.01427, DOI: https://doi.org/10.3150/25-bej1939. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2410_01427.Regularizer

import TauCeti.Probability.Process.StoppedValue

/-!
# Regularized Ville's Inequality, Anytime-Valid Testing, Contours, and Confidence Regions

Regularized Ville's inequality under induced upper joint distributions, anytime-valid composite
hypothesis testing, canonical capped reciprocal e-possibilistic contours, and regularized
confidence region non-coverage and coverage bounds (`arXiv:2410.01427v2`).

## Main declarations

- `Papers.arxiv_2410_01427.upperJointLIntegral_stoppedRegEProcess_le_one`,
  `Papers.arxiv_2410_01427.upperJointProbReal_stoppedRegEProcess_gt_inv_le`,
  `Papers.arxiv_2410_01427.upperJointProbReal_stoppedRegEProcess_inv_le`,
  `Papers.arxiv_2410_01427.upperJointProbReal_test_reject_gt_le_min`,
  `Papers.arxiv_2410_01427.upperJointProbReal_vacuous_test_reject_gt`.
- `Papers.arxiv_2410_01427.capInvContour`, `Papers.arxiv_2410_01427.ePossContour`,
  `Papers.arxiv_2410_01427.regEPossContour`, `Papers.arxiv_2410_01427.regConfidenceRegion`,
  `Papers.arxiv_2410_01427.strictRegConfidenceRegion`,
  `Papers.arxiv_2410_01427.lowerJointProbReal`,
  `Papers.arxiv_2410_01427.upperJointProbReal_notMem_regConfidenceRegion_le`,
  `Papers.arxiv_2410_01427.upperJointProbReal_regEPossContour_le`,
  `Papers.arxiv_2410_01427.one_sub_le_lowerJointProbReal_mem_regConfidenceRegion`.

## Source correspondence

Reference: `imeval.tex` (`arXiv:2410.01427v2`):
- `\label{SS:reg.ville}`, `\eqref{eq:reg.ville0}`,
  `\eqref{eq:reg.ville}`, `\eqref{eq:reg.noncvg}`,
  `\eqref{eq:contour.reg}`, `\eqref{eq:strong.valid}`:
  `upperJointLIntegral_stoppedRegEProcess_le_one`,
  `upperJointProbReal_stoppedRegEProcess_gt_inv_le`,
  `upperJointProbReal_stoppedRegEProcess_inv_le`, `upperJointProbReal_test_reject_gt_le_min`,
  `capInvContour`, `ePossContour`, `regEPossContour`, `regConfidenceRegion`,
  `strictRegConfidenceRegion`, `upperJointProbReal_notMem_regConfidenceRegion_le`,
  `upperJointProbReal_regEPossContour_le`, `one_sub_le_lowerJointProbReal_mem_regConfidenceRegion`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_01427

/-! ### 4. Regularized Ville's inequality, testing, confidence regions, and contours -/

section RegularizedVille

section VilleCore
variable {S Ω Θ : Type*} [mS : MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Θ]
  {ℱ : Filtration ℕ mS} {P : Ω → Measure S} {f : Ω → Θ} {𝒬 : Set (Measure Θ)}

/-- **Regularized Stopped Expectation Bound**: for measurable `f`, `IsRegularizer 𝒬 ρ`, e-processes
`E (f ω)` under `P ω`, and stopping time `τ`, `upperJointLIntegral P f 𝒬 (stoppedRegEProcess ...) ≤
1`. -/
theorem upperJointLIntegral_stoppedRegEProcess_le_one (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    upperJointLIntegral P f 𝒬 (fun z ω ↦ stoppedRegEProcess ρ E τ z (f ω)) ≤ 1 := by
  simp_rw [stoppedRegEProcess_apply]
  refine upperJointLIntegral_factorized_le_one (P := P)
    (e := fun z θ ↦ ENNReal.ofReal ({z' | τ z' ≠ ⊤}.indicator (stoppedValue (E θ) τ) z))
    hf hρ.measurable (fun _ hQ ↦ hρ.lintegral_le_one hQ) fun ω ↦ ?_
  have hvar := (hE ω).isEVariable_stoppedValue_indicator hτ
  rw [← ofReal_integral_eq_lintegral_ofReal hvar.integrable hvar.ae_nonneg]
  exact ENNReal.ofReal_le_one.mpr hvar.integral_le_one

/-- **Regularized Ville Inequality (`ℝ≥0∞`, `≥` form)** for all `0 ≤ α`. -/
theorem upperJointProb_stoppedRegEProcess_inv_le (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProb P f 𝒬 {p | (ENNReal.ofReal α)⁻¹ ≤ stoppedRegEProcess ρ E τ p.1 (f p.2)} ≤
      ENNReal.ofReal α :=
  upperJointProb_inv_le_of_upperJointLIntegral_le_one
    (upperJointLIntegral_stoppedRegEProcess_le_one hf hρ hE hτ) hα

/-- **Regularized Ville Inequality (`ℝ≥0∞`, `>` form)** for all `0 ≤ α`. -/
theorem upperJointProb_stoppedRegEProcess_gt_inv_le (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProb P f 𝒬 {p | (ENNReal.ofReal α)⁻¹ < stoppedRegEProcess ρ E τ p.1 (f p.2)} ≤
      ENNReal.ofReal α :=
  upperJointProb_gt_inv_le_of_upperJointLIntegral_le_one
    (upperJointLIntegral_stoppedRegEProcess_le_one hf hρ hE hτ) hα

/-- **Regularized Ville Inequality (`≥` form)** for all `0 ≤ α` (including `α ∈ [0, 1]`). -/
theorem upperJointProbReal_stoppedRegEProcess_inv_le (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProbReal P f 𝒬
      {p | (ENNReal.ofReal α)⁻¹ ≤ stoppedRegEProcess ρ E τ p.1 (f p.2)} ≤ α :=
  upperJointProbReal_inv_le_of_upperJointLIntegral_le_one
    (upperJointLIntegral_stoppedRegEProcess_le_one hf hρ hE hτ) hα

/-- **Regularized Ville Inequality (`>` form)** for all `0 ≤ α` (including `α ∈ [0, 1]`). -/
theorem upperJointProbReal_stoppedRegEProcess_gt_inv_le (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProbReal P f 𝒬
      {p | (ENNReal.ofReal α)⁻¹ < stoppedRegEProcess ρ E τ p.1 (f p.2)} ≤ α :=
  upperJointProbReal_gt_inv_le_of_upperJointLIntegral_le_one
    (upperJointLIntegral_stoppedRegEProcess_le_one hf hρ hE hτ) hα

/-- Finite-horizon (`N : S → ℕ`) regularized stopped expectation bound. -/
theorem upperJointLIntegral_regularizedEProcess_le_one (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {N : S → ℕ} (hN : IsStoppingTime ℱ (fun z ↦ (N z : WithTop ℕ))) :
    upperJointLIntegral P f 𝒬 (fun z ω ↦ regularizedEProcess ρ E (N z) z (f ω)) ≤ 1 := by
  simpa only [stoppedRegEProcess_coe_nat] using
    upperJointLIntegral_stoppedRegEProcess_le_one hf hρ hE hN

/-- Finite-horizon stopping time (`N : S → ℕ`) specialization of regularized Ville (`≥`). -/
theorem upperJointProbReal_regularizedEProcess_inv_le (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {N : S → ℕ} (hN : IsStoppingTime ℱ (fun z ↦ (N z : WithTop ℕ))) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProbReal P f 𝒬
      {p | (ENNReal.ofReal α)⁻¹ ≤ regularizedEProcess ρ E (N p.1) p.1 (f p.2)} ≤ α := by
  simpa only [stoppedRegEProcess_coe_nat] using
    upperJointProbReal_stoppedRegEProcess_inv_le hf hρ hE hN hα

/-- Finite-horizon stopping time (`N : S → ℕ`) specialization of regularized Ville (`>`). -/
theorem upperJointProbReal_regularizedEProcess_gt_inv_le (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {N : S → ℕ} (hN : IsStoppingTime ℱ (fun z ↦ (N z : WithTop ℕ))) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProbReal P f 𝒬
      {p | (ENNReal.ofReal α)⁻¹ < regularizedEProcess ρ E (N p.1) p.1 (f p.2)} ≤ α := by
  simpa only [stoppedRegEProcess_coe_nat] using
    upperJointProbReal_stoppedRegEProcess_gt_inv_le hf hρ hE hN hα

/-- **Anytime-Valid Regularized Type I Error Control (`>` rejection)** for arbitrary `H : Set Θ`. -/
theorem upperJointProbReal_test_reject_gt_le (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (H : Set Θ) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProbReal P f 𝒬
      {p | f p.2 ∈ H ∧ (ENNReal.ofReal α)⁻¹ < ⨅ θ ∈ H, stoppedRegEProcess ρ E τ p.1 θ} ≤ α := by
  rw [upperJointProbReal_apply]
  have hsub : {p : S × Ω | f p.2 ∈ H ∧
      (ENNReal.ofReal α)⁻¹ < ⨅ θ ∈ H, stoppedRegEProcess ρ E τ p.1 θ} ⊆
      {p : S × Ω | (ENNReal.ofReal α)⁻¹ < stoppedRegEProcess ρ E τ p.1 (f p.2)} := fun p hp ↦
    hp.2.trans_le (biInf_le (fun θ ↦ stoppedRegEProcess ρ E τ p.1 θ) hp.1)
  exact ENNReal.toReal_le_of_le_ofReal hα
    ((upperJointProb_mono_set hsub).trans
      (upperJointProb_stoppedRegEProcess_gt_inv_le hf hρ hE hτ hα))

/-- **Anytime-Valid Regularized Type I Error Control (`≥` rejection)** for arbitrary `H : Set Θ`. -/
theorem upperJointProbReal_test_reject_ge_le (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (H : Set Θ) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProbReal P f 𝒬
      {p | f p.2 ∈ H ∧ (ENNReal.ofReal α)⁻¹ ≤ ⨅ θ ∈ H, stoppedRegEProcess ρ E τ p.1 θ} ≤ α := by
  rw [upperJointProbReal_apply]
  have hsub : {p : S × Ω | f p.2 ∈ H ∧
      (ENNReal.ofReal α)⁻¹ ≤ ⨅ θ ∈ H, stoppedRegEProcess ρ E τ p.1 θ} ⊆
      {p : S × Ω | (ENNReal.ofReal α)⁻¹ ≤ stoppedRegEProcess ρ E τ p.1 (f p.2)} := fun p hp ↦
    hp.2.trans (biInf_le (fun θ ↦ stoppedRegEProcess ρ E τ p.1 θ) hp.1)
  exact ENNReal.toReal_le_of_le_ofReal hα
    ((upperJointProb_mono_set hsub).trans
      (upperJointProb_stoppedRegEProcess_inv_le hf hρ hE hτ hα))

/-- **Sharpened Prior-Plausibility Type I Error Bound (`>`)**: bounded by `min α (upperProb 𝒬 H)`
for measurable `H`. -/
theorem upperJointProbReal_test_reject_gt_le_min (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hf : Measurable f) (hne : 𝒬.Nonempty) (hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {H : Set Θ} (hH : MeasurableSet H) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProbReal P f 𝒬
      {p | f p.2 ∈ H ∧ (ENNReal.ofReal α)⁻¹ < ⨅ θ ∈ H, stoppedRegEProcess ρ E τ p.1 θ} ≤
        min α (upperProb 𝒬 H) := by
  refine le_min (upperJointProbReal_test_reject_gt_le hf hρ hE hτ H hα) ?_
  have hsub : {p : S × Ω | f p.2 ∈ H ∧
      (ENNReal.ofReal α)⁻¹ < ⨅ θ ∈ H, stoppedRegEProcess ρ E τ p.1 θ} ⊆
      {p : S × Ω | f p.2 ∈ H} := fun _ hp ↦ hp.1
  exact (upperJointProbReal_mono_set hP hsub).trans
    (upperJointProbReal_preimage_le_upperProb hP hf hne hQprob hH)

/-- **Sharpened Prior-Plausibility Type I Error Bound (`≥`)**: bounded by `min α (upperProb 𝒬 H)`
for measurable `H`. -/
theorem upperJointProbReal_test_reject_ge_le_min (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hf : Measurable f) (hne : 𝒬.Nonempty) (hQprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {H : Set Θ} (hH : MeasurableSet H) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProbReal P f 𝒬
      {p | f p.2 ∈ H ∧ (ENNReal.ofReal α)⁻¹ ≤ ⨅ θ ∈ H, stoppedRegEProcess ρ E τ p.1 θ} ≤
        min α (upperProb 𝒬 H) := by
  refine le_min (upperJointProbReal_test_reject_ge_le hf hρ hE hτ H hα) ?_
  have hsub : {p : S × Ω | f p.2 ∈ H ∧
      (ENNReal.ofReal α)⁻¹ ≤ ⨅ θ ∈ H, stoppedRegEProcess ρ E τ p.1 θ} ⊆
      {p : S × Ω | f p.2 ∈ H} := fun _ hp ↦ hp.1
  exact (upperJointProbReal_mono_set hP hsub).trans
    (upperJointProbReal_preimage_le_upperProb hP hf hne hQprob hH)

/-- **Vacuous-Prior Supremum-Over-the-Null Recovery**: with `ρ = 1` and `∀ ω, Measure.dirac (f ω)
∈ 𝒬`, the generalized Type I error equals the frequentist supremum over `{ω | f ω ∈ H}` whenever the
rejection event is measurable. -/
theorem upperJointProbReal_vacuous_test_reject_gt [MeasurableSingletonClass Ω]
    (hP : ∀ ω, IsProbabilityMeasure (P ω)) (hf : Measurable f)
    (hvac : ∀ ω : Ω, Measure.dirac (f ω) ∈ 𝒬) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (H : Set Θ) (α : ℝ)
    (hmeas : MeasurableSet {z : S | (ENNReal.ofReal α)⁻¹ < ⨅ θ ∈ H, stoppedRegEProcess 1 E τ z θ}) :
    upperJointProbReal P f 𝒬
      {p | f p.2 ∈ H ∧ (ENNReal.ofReal α)⁻¹ < ⨅ θ ∈ H, stoppedRegEProcess 1 E τ p.1 θ} =
      ⨆ ω ∈ {ω : Ω | f ω ∈ H}, (P ω).real
        {z : S | (ENNReal.ofReal α)⁻¹ <
          ⨅ θ ∈ H, ENNReal.ofReal ({z' | τ z' ≠ ⊤}.indicator (stoppedValue (E θ) τ) z)} := by
  rw [upperJointProbReal_vacuous_conj hP hf hvac H hmeas]; simp_rw [stoppedRegEProcess_one_left]

end VilleCore

section SampleMeasurable
variable {S Θ : Type*} [mS : MeasurableSpace S] {ℱ : Filtration ℕ mS}

/-- Sample-space measurability of `z ↦ stoppedRegEProcess ρ E τ z θ`. -/
theorem measurable_stoppedRegEProcess_right (ρ : Θ → ℝ≥0∞) {E : Θ → ℕ → S → ℝ} {θ : Θ}
    (hadp : StronglyAdapted ℱ (E θ)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Measurable (fun z ↦ stoppedRegEProcess ρ E τ z θ) := by
  have hm : Measurable ({z' | τ z' ≠ ⊤}.indicator (stoppedValue (E θ) τ)) :=
    (measurable_stoppedValue_of_countable
      (fun n ↦ (hadp n).measurable.mono (ℱ.le n) le_rfl) hτ.measurable').indicator
      hτ.measurableSet_eq_top.compl
  simpa only [stoppedRegEProcess_def] using hm.ennreal_ofReal.const_mul (ρ θ)

/-- Sample-space measurability of `z ↦ ⨅ θ ∈ H, stoppedRegEProcess ρ E τ z θ`. -/
theorem measurable_biInf_stoppedRegEProcess (ρ : Θ → ℝ≥0∞) {E : Θ → ℕ → S → ℝ} {H : Set Θ}
    (hHc : H.Countable) (hadp : ∀ θ ∈ H, StronglyAdapted ℱ (E θ)) {τ : S → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) : Measurable (fun z ↦ ⨅ θ ∈ H, stoppedRegEProcess ρ E τ z θ) := by
  have : Countable H := hHc.to_subtype
  have heq : (fun z ↦ ⨅ θ ∈ H, stoppedRegEProcess ρ E τ z θ) =
      fun z ↦ ⨅ u : H, stoppedRegEProcess ρ E τ z u.1 := by
    ext z; exact (iInf_subtype (p := (· ∈ H))
      (f := fun u ↦ stoppedRegEProcess ρ E τ z u.1)).symm
  exact heq ▸ Measurable.iInf fun u ↦ measurable_stoppedRegEProcess_right ρ (hadp u.1 u.2) hτ

/-- Countable-`H` vacuous-prior Type I error recovery. -/
theorem upperJointProbReal_vacuous_test_reject_gt_of_countable {Ω : Type*}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace Θ]
    {P : Ω → Measure S} {f : Ω → Θ} {𝒬 : Set (Measure Θ)}
    (hP : ∀ ω, IsProbabilityMeasure (P ω)) (hf : Measurable f)
    (hvac : ∀ ω : Ω, Measure.dirac (f ω) ∈ 𝒬) {E : Θ → ℕ → S → ℝ} {H : Set Θ} (hHc : H.Countable)
    (hadp : ∀ θ ∈ H, StronglyAdapted ℱ (E θ)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    (α : ℝ) :
    upperJointProbReal P f 𝒬
      {p | f p.2 ∈ H ∧ (ENNReal.ofReal α)⁻¹ < ⨅ θ ∈ H, stoppedRegEProcess 1 E τ p.1 θ} =
      ⨆ ω ∈ {ω : Ω | f ω ∈ H}, (P ω).real
        {z : S | (ENNReal.ofReal α)⁻¹ <
          ⨅ θ ∈ H, ENNReal.ofReal ({z' | τ z' ≠ ⊤}.indicator (stoppedValue (E θ) τ) z)} :=
  upperJointProbReal_vacuous_test_reject_gt hP hf hvac E τ H α
    (measurableSet_lt measurable_const (measurable_biInf_stoppedRegEProcess 1 hHc hadp hτ))

end SampleMeasurable

section ContoursAndConfidence

/-- **Canonical zero-junk capped-reciprocal contour transform** `e ↦ (min 1 e⁻¹).toReal`. -/
noncomputable def capInvContour (e : ℝ≥0∞) : ℝ := (min 1 e⁻¹).toReal
/-- Function-level unfolding of `capInvContour`. -/
theorem capInvContour_def : capInvContour = fun e : ℝ≥0∞ ↦ (min 1 e⁻¹).toReal := by rfl
/-- Pointwise evaluation of `capInvContour`. -/
@[simp, grind =] theorem capInvContour_apply (e : ℝ≥0∞) :
    capInvContour e = (min 1 e⁻¹).toReal := by rfl
/-- Exact `ENNReal.ofReal` round-trip `ENNReal.ofReal (capInvContour e) = min 1 e⁻¹`. -/
theorem ofReal_capInvContour (e : ℝ≥0∞) : ENNReal.ofReal (capInvContour e) = min 1 e⁻¹ :=
  ENNReal.ofReal_toReal ((min_le_left 1 e⁻¹).trans_lt ENNReal.one_lt_top).ne
/-- Nonnegativity of `capInvContour`. -/
theorem capInvContour_nonneg (e : ℝ≥0∞) : 0 ≤ capInvContour e := ENNReal.toReal_nonneg
/-- Unit upper bound `capInvContour e ≤ 1`. -/
theorem capInvContour_le_one (e : ℝ≥0∞) : capInvContour e ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)
/-- Antitonicity of `capInvContour` on `ℝ≥0∞`. -/
theorem capInvContour_antitone : Antitone capInvContour := fun e₁ _ hle ↦
  ENNReal.toReal_mono ((min_le_left 1 e₁⁻¹).trans_lt ENNReal.one_lt_top).ne
    (min_le_min_left 1 (ENNReal.inv_le_inv.mpr hle))
/-- Borel measurability of `capInvContour`. -/
theorem measurable_capInvContour : Measurable capInvContour := capInvContour_antitone.measurable
/-- Evaluation `capInvContour 0 = 1`. -/
theorem capInvContour_zero : capInvContour 0 = 1 := by simp [capInvContour_apply]
/-- Evaluation `capInvContour 1 = 1`. -/
theorem capInvContour_one : capInvContour 1 = 1 := by simp [capInvContour_apply]
/-- Evaluation `capInvContour ⊤ = 0`. -/
theorem capInvContour_top : capInvContour ⊤ = 0 := by simp [capInvContour_apply]
/-- Characterization `capInvContour e = 1 ↔ e ≤ 1`. -/
theorem capInvContour_eq_one_iff {e : ℝ≥0∞} : capInvContour e = 1 ↔ e ≤ 1 :=
  ⟨fun h ↦ by
    have h1 := congrArg ENNReal.ofReal h
    rw [ofReal_capInvContour, ENNReal.ofReal_one, min_eq_left_iff, ← inv_one (G := ℝ≥0∞),
      ENNReal.inv_le_inv] at h1
    exact h1,
    fun h ↦ by
      have h1 : (1 : ℝ≥0∞) ≤ e⁻¹ := (inv_one (G := ℝ≥0∞)).symm ▸ ENNReal.inv_le_inv.mpr h
      rw [capInvContour_apply, min_eq_left h1, ENNReal.toReal_one]⟩
/-- Characterization `capInvContour e = 0 ↔ e = ⊤`. -/
theorem capInvContour_eq_zero_iff {e : ℝ≥0∞} : capInvContour e = 0 ↔ e = ⊤ :=
  ⟨fun h ↦ by
    have h0 := congrArg ENNReal.ofReal h
    rw [ofReal_capInvContour, ENNReal.ofReal_zero] at h0
    rcases min_cases (1 : ℝ≥0∞) e⁻¹ with ⟨h1, _⟩ | ⟨he, _⟩
    · exact absurd (h1 ▸ h0) one_ne_zero
    · exact ENNReal.inv_eq_zero.mp (he ▸ h0),
    fun h ↦ h ▸ capInvContour_top⟩
/-- Sublevel characterization `capInvContour e ≤ α ↔ (ENNReal.ofReal α)⁻¹ ≤ e` for `α ∈ [0, 1)`. -/
theorem capInvContour_le_iff_of_lt_one {e : ℝ≥0∞} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    capInvContour e ≤ α ↔ (ENNReal.ofReal α)⁻¹ ≤ e := by
  rw [← ENNReal.ofReal_le_ofReal_iff hα0, ofReal_capInvContour]
  have hlt1 : ENNReal.ofReal α < 1 := ENNReal.ofReal_lt_one.mpr hα1
  have hmin : min (1 : ℝ≥0∞) e⁻¹ ≤ ENNReal.ofReal α ↔ e⁻¹ ≤ ENNReal.ofReal α :=
    ⟨fun h ↦ (min_cases (1 : ℝ≥0∞) e⁻¹).elim
      (fun ⟨hm, _⟩ ↦ absurd (hm ▸ h) (not_le_of_gt hlt1)) (fun ⟨hm, _⟩ ↦ hm ▸ h),
      fun h ↦ (min_le_right 1 e⁻¹).trans h⟩
  rw [hmin, ← ENNReal.inv_le_inv, inv_inv]
/-- Complete sublevel characterization of `capInvContour e ≤ α` for all `α ∈ [0, 1]`. -/
theorem capInvContour_le_iff {e : ℝ≥0∞} {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    capInvContour e ≤ α ↔ α = 1 ∨ (ENNReal.ofReal α)⁻¹ ≤ e := by
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ capInvContour_le_one e⟩
  · rw [capInvContour_le_iff_of_lt_one hα.1 hlt]; exact (or_iff_right hlt.ne).symm
/-- Strict superlevel `α < capInvContour e ↔ e < (ENNReal.ofReal α)⁻¹` for `α ∈ [0, 1)`. -/
theorem lt_capInvContour_iff_of_lt_one {e : ℝ≥0∞} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    α < capInvContour e ↔ e < (ENNReal.ofReal α)⁻¹ := by
  rw [← not_le, capInvContour_le_iff_of_lt_one hα0 hα1, not_le]
/-- Complete strict superlevel characterization of `α < capInvContour e` on `[0, 1]`. -/
theorem lt_capInvContour_iff {e : ℝ≥0∞} {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    α < capInvContour e ↔ α < 1 ∧ e < (ENNReal.ofReal α)⁻¹ := by
  rw [← not_le, capInvContour_le_iff hα]; push Not
  exact and_congr_left fun _ ↦ ⟨fun hne ↦ lt_of_le_of_ne hα.2 hne, ne_of_lt⟩

section ContourRegions
variable {Θ S : Type*}

/-- **Unregularized e-possibilistic contour** `π_z^E(θ) = capInvContour (stoppedRegEProcess 1 E τ z
θ)`. -/
noncomputable def ePossContour (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S) (θ : Θ) : ℝ :=
  capInvContour (stoppedRegEProcess 1 E τ z θ)
/-- Function-level unfolding of `ePossContour`. -/
theorem ePossContour_def (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) :
    ePossContour E τ = fun z θ ↦ capInvContour (stoppedRegEProcess 1 E τ z θ) := by rfl
/-- Pointwise evaluation of `ePossContour`. -/
@[simp, grind =] theorem ePossContour_apply (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (z : S) (θ : Θ) : ePossContour E τ z θ = capInvContour (stoppedRegEProcess 1 E τ z θ) := by rfl
/-- **Regularized e-possibilistic contour** `π_z^{E × ρ}(θ) = capInvContour (stoppedRegEProcess ρ E
τ z θ)`. -/
noncomputable def regEPossContour (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (z : S) (θ : Θ) : ℝ :=
  capInvContour (stoppedRegEProcess ρ E τ z θ)
/-- Function-level unfolding of `regEPossContour`. -/
theorem regEPossContour_def (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) :
    regEPossContour ρ E τ = fun z θ ↦ capInvContour (stoppedRegEProcess ρ E τ z θ) := by rfl
/-- Pointwise evaluation of `regEPossContour`. -/
@[simp, grind =] theorem regEPossContour_apply (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (z : S) (θ : Θ) :
    regEPossContour ρ E τ z θ = capInvContour (stoppedRegEProcess ρ E τ z θ) := by rfl
/-- At `ρ = 1`, `regEPossContour 1 E τ` equals `ePossContour E τ`. -/
theorem regEPossContour_one_left (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) :
    regEPossContour 1 E τ = ePossContour E τ := by rfl
/-- Every `regEPossContour ρ E τ z` is a sub-possibility contour. -/
theorem isSubPossibilityContour_regEPossContour (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (z : S) : IsSubPossibilityContour (regEPossContour ρ E τ z) := fun _ ↦
  ⟨capInvContour_nonneg _, capInvContour_le_one _⟩
/-- Every `ePossContour E τ z` is a sub-possibility contour. -/
theorem isSubPossibilityContour_ePossContour (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S) :
    IsSubPossibilityContour (ePossContour E τ z) :=
  isSubPossibilityContour_regEPossContour 1 E τ z
/-- **Regularized confidence region (`≤` convention)**:
`C_α^{reg}(z) = {θ | stoppedRegEProcess ρ E τ z θ ≤ (ENNReal.ofReal α)⁻¹}`. -/
def regConfidenceRegion (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (α : ℝ) (z : S) : Set Θ :=
  {θ | stoppedRegEProcess ρ E τ z θ ≤ (ENNReal.ofReal α)⁻¹}
/-- Set-level unfolding of `regConfidenceRegion`. -/
theorem regConfidenceRegion_def (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (α : ℝ) (z : S) : regConfidenceRegion ρ E τ α z =
      {θ | stoppedRegEProcess ρ E τ z θ ≤ (ENNReal.ofReal α)⁻¹} := by rfl
/-- Membership characterization for `regConfidenceRegion`. -/
@[simp, grind =] theorem mem_regConfidenceRegion_iff {ρ : Θ → ℝ≥0∞} {E : Θ → ℕ → S → ℝ}
    {τ : S → WithTop ℕ} {α : ℝ} {z : S} {θ : Θ} :
    θ ∈ regConfidenceRegion ρ E τ α z ↔
      stoppedRegEProcess ρ E τ z θ ≤ (ENNReal.ofReal α)⁻¹ := by rfl
/-- **Strict contour-superlevel regularized confidence region**:
`C_α^{E × ρ}(z) = {θ | α < regEPossContour ρ E τ z θ}`. -/
def strictRegConfidenceRegion (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (α : ℝ) (z : S) : Set Θ :=
  {θ | α < regEPossContour ρ E τ z θ}
/-- Set-level unfolding of `strictRegConfidenceRegion`. -/
theorem strictRegConfidenceRegion_def (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ)
    (α : ℝ) (z : S) : strictRegConfidenceRegion ρ E τ α z =
      {θ | α < regEPossContour ρ E τ z θ} := by rfl
/-- Membership characterization for `strictRegConfidenceRegion`. -/
@[simp, grind =] theorem mem_strictRegConfidenceRegion_iff {ρ : Θ → ℝ≥0∞} {E : Θ → ℕ → S → ℝ}
    {τ : S → WithTop ℕ} {α : ℝ} {z : S} {θ : Θ} :
    θ ∈ strictRegConfidenceRegion ρ E τ α z ↔ α < regEPossContour ρ E τ z θ := by rfl
/-- For `α ∈ [0, 1)`, `strictRegConfidenceRegion` equals
`{θ | stoppedRegEProcess ρ E τ z θ < (ENNReal.ofReal α)⁻¹}`. -/
theorem strictRegConfidenceRegion_eq_setOf_lt_inv (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (z : S) :
    strictRegConfidenceRegion ρ E τ α z =
      {θ | stoppedRegEProcess ρ E τ z θ < (ENNReal.ofReal α)⁻¹} := by
  ext θ; rw [mem_strictRegConfidenceRegion_iff, regEPossContour_apply,
    lt_capInvContour_iff_of_lt_one hα0 hα1, mem_ofPred_eq]
/-- Inclusion `strictRegConfidenceRegion ρ E τ α z ⊆ regConfidenceRegion ρ E τ α z`. -/
theorem strictRegConfidenceRegion_subset_regConfidenceRegion (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (α : ℝ) (z : S) :
    strictRegConfidenceRegion ρ E τ α z ⊆ regConfidenceRegion ρ E τ α z := fun θ hθ ↦ by
  rw [mem_strictRegConfidenceRegion_iff, regEPossContour_apply] at hθ
  rw [mem_regConfidenceRegion_iff]
  rcases lt_trichotomy α 0 with hneg | rfl | hpos
  · simp [ENNReal.ofReal_of_nonpos hneg.le]
  · exact ((lt_capInvContour_iff_of_lt_one le_rfl zero_lt_one).mp hθ).le
  · rcases lt_or_ge α 1 with hlt1 | hge1
    · exact ((lt_capInvContour_iff_of_lt_one hpos.le hlt1).mp hθ).le
    · exact absurd hθ (not_lt_of_ge ((capInvContour_le_one _).trans hge1))

end ContourRegions

/-- **Induced lower joint probability** `1 - upperJointProbReal P f 𝒬 Eᶜ`. -/
noncomputable def lowerJointProbReal {S Ω Θ : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    [MeasurableSpace Θ] (P : Ω → Measure S) (f : Ω → Θ) (𝒬 : Set (Measure Θ))
    (E : Set (S × Ω)) : ℝ :=
  1 - upperJointProbReal P f 𝒬 Eᶜ
/-- Function-level unfolding of `lowerJointProbReal`. -/
theorem lowerJointProbReal_def {S Ω Θ : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    [MeasurableSpace Θ] (P : Ω → Measure S) (f : Ω → Θ) (𝒬 : Set (Measure Θ)) :
    lowerJointProbReal P f 𝒬 = fun E ↦ 1 - upperJointProbReal P f 𝒬 Eᶜ := by rfl
/-- Pointwise evaluation of `lowerJointProbReal`. -/
@[simp, grind =] theorem lowerJointProbReal_apply {S Ω Θ : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] [MeasurableSpace Θ] (P : Ω → Measure S) (f : Ω → Θ) (𝒬 : Set (Measure Θ))
    (E : Set (S × Ω)) : lowerJointProbReal P f 𝒬 E = 1 - upperJointProbReal P f 𝒬 Eᶜ := by rfl

section CoverageBounds
variable {S Ω Θ : Type*} [mS : MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Θ]
  {ℱ : Filtration ℕ mS} {P : Ω → Measure S} {f : Ω → Θ} {𝒬 : Set (Measure Θ)}

/-- **Regularized Non-Coverage Bound (`regConfidenceRegion`)** for all `0 ≤ α`. -/
theorem upperJointProbReal_notMem_regConfidenceRegion_le (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : 0 ≤ α) :
    upperJointProbReal P f 𝒬 {p | f p.2 ∉ regConfidenceRegion ρ E τ α p.1} ≤ α := by
  have heq : {p : S × Ω | f p.2 ∉ regConfidenceRegion ρ E τ α p.1} =
      {p : S × Ω | (ENNReal.ofReal α)⁻¹ < stoppedRegEProcess ρ E τ p.1 (f p.2)} := by
    ext p; rw [mem_ofPred_eq, mem_regConfidenceRegion_iff, not_le, mem_ofPred_eq]
  rw [heq]; exact upperJointProbReal_stoppedRegEProcess_gt_inv_le hf hρ hE hτ hα

/-- **Strong Anytime Validity of `regEPossContour`** for all `α ∈ [0, 1]` when every
`P ω` is a probability measure. -/
theorem upperJointProbReal_regEPossContour_le (hP : ∀ ω, IsProbabilityMeasure (P ω))
    (hf : Measurable f) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ}
    (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω)) {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    upperJointProbReal P f 𝒬 {p | regEPossContour ρ E τ p.1 (f p.2) ≤ α} ≤ α := by
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · exact upperJointProbReal_le_one hP f 𝒬 _
  · have heq : {p : S × Ω | regEPossContour ρ E τ p.1 (f p.2) ≤ α} =
        {p : S × Ω | (ENNReal.ofReal α)⁻¹ ≤ stoppedRegEProcess ρ E τ p.1 (f p.2)} := by
      ext p
      rw [mem_ofPred_eq, regEPossContour_apply, capInvContour_le_iff_of_lt_one hα.1 hlt,
        mem_ofPred_eq]
    rw [heq]; exact upperJointProbReal_stoppedRegEProcess_inv_le hf hρ hE hτ hα.1

/-- **Regularized Non-Coverage Bound (`strictRegConfidenceRegion`)** on `[0, 1]`. -/
theorem upperJointProbReal_notMem_strictRegConfidenceRegion_le
    (hP : ∀ ω, IsProbabilityMeasure (P ω)) (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    upperJointProbReal P f 𝒬 {p | f p.2 ∉ strictRegConfidenceRegion ρ E τ α p.1} ≤ α := by
  have heq : {p : S × Ω | f p.2 ∉ strictRegConfidenceRegion ρ E τ α p.1} =
      {p : S × Ω | regEPossContour ρ E τ p.1 (f p.2) ≤ α} := by
    ext p; rw [mem_ofPred_eq, mem_strictRegConfidenceRegion_iff, not_lt, mem_ofPred_eq]
  rw [heq]; exact upperJointProbReal_regEPossContour_le hP hf hρ hE hτ hα

/-- **Lower Joint Coverage Bound (`≥ 1 - α`)** for `regConfidenceRegion` and all `0 ≤ α`. -/
theorem one_sub_le_lowerJointProbReal_mem_regConfidenceRegion (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ lowerJointProbReal P f 𝒬 {p | f p.2 ∈ regConfidenceRegion ρ E τ α p.1} := by
  rw [lowerJointProbReal_apply]
  have hc : {p : S × Ω | f p.2 ∈ regConfidenceRegion ρ E τ α p.1}ᶜ =
      {p : S × Ω | f p.2 ∉ regConfidenceRegion ρ E τ α p.1} := rfl
  rw [hc]; linarith [upperJointProbReal_notMem_regConfidenceRegion_le hf hρ hE hτ hα]

/-- **Lower Joint Coverage Bound (`≥ 1 - α`)** for `strictRegConfidenceRegion` on `[0, 1]`. -/
theorem one_sub_le_lowerJointProbReal_mem_strictRegConfidenceRegion
    (hP : ∀ ω, IsProbabilityMeasure (P ω)) (hf : Measurable f) {ρ : Θ → ℝ≥0∞}
    (hρ : IsRegularizer 𝒬 ρ) {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    1 - α ≤ lowerJointProbReal P f 𝒬 {p | f p.2 ∈ strictRegConfidenceRegion ρ E τ α p.1} := by
  rw [lowerJointProbReal_apply]
  have hc : {p : S × Ω | f p.2 ∈ strictRegConfidenceRegion ρ E τ α p.1}ᶜ =
      {p : S × Ω | f p.2 ∉ strictRegConfidenceRegion ρ E τ α p.1} := rfl
  rw [hc]; linarith [upperJointProbReal_notMem_strictRegConfidenceRegion_le hP hf hρ hE hτ hα]

end CoverageBounds

/-- **Vacuous Frequentist Non-Coverage Bound**: for `ρ = 1` and `0 ≤ α`,
`⨆ ω, (P ω).real {z | f ω ∉ regConfidenceRegion 1 E τ α z} ≤ α`. -/
theorem iSup_measureReal_notMem_regConfidenceRegion_one_le
    {S Ω Θ : Type*} [mS : MeasurableSpace S] {ℱ : Filtration ℕ mS} {P : Ω → Measure S}
    {f : Ω → Θ} {E : Θ → ℕ → S → ℝ} (hE : ∀ ω, IsEProcess (E (f ω)) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : 0 ≤ α) :
    (⨆ ω : Ω, (P ω).real {z | f ω ∉ regConfidenceRegion 1 E τ α z}) ≤ α := by
  rcases isEmpty_or_nonempty Ω with _ | _
  · simp [hα]
  · refine ciSup_le fun ω ↦ ?_
    rcases eq_or_lt_of_le hα with rfl | hpos
    · have hemp : {z : S | f ω ∉ regConfidenceRegion 1 E τ 0 z} = ∅ := by
        ext z; simp [regConfidenceRegion_def]
      rw [hemp, measureReal_empty]
    · have hvar := (hE ω).isEVariable_stoppedValue_indicator hτ
      have hsub : {z : S | f ω ∉ regConfidenceRegion 1 E τ α z} ⊆
          {z : S | 1 / α ≤ {z' | τ z' ≠ ⊤}.indicator (stoppedValue (E (f ω)) τ) z} := by
        intro z hz; simp only [mem_ofPred_eq, mem_regConfidenceRegion_iff,
          stoppedRegEProcess_one_left, not_le] at hz ⊢
        rw [← ENNReal.ofReal_inv_of_pos hpos, ← one_div] at hz
        exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (one_div_pos.mpr hpos).le).mp hz).le
      exact (measureReal_mono hsub
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hvar.measure_one_div_le hpos))).trans
        (hvar.measureReal_one_div_le hpos)

/-- **Uniformly-Randomized Markov Inequality (Ramdas–Manole, `imeval.tex` Sec. 3.4)**: if `X ≥ 0`
(`P`-a.e., integrable) and `U` (`IsPVariable U P`) are independent under `P`, then for every
`0 < a`, `P.real {s | a⁻¹ ≤ X s / U s} ≤ a * ∫ s, X s ∂P`. -/
theorem measureReal_div_ge_inv_le_mul_integral_of_indepFun {S : Type*} [MeasurableSpace S]
    {P : Measure S} [IsProbabilityMeasure P] {X U : S → ℝ} (hX : Integrable X P)
    (hX0 : 0 ≤ᵐ[P] X) (hU : IsPVariable U P) (hind : IndepFun X U P) {a : ℝ} (ha : 0 < a) :
    P.real {s | a⁻¹ ≤ X s / U s} ≤ a * ∫ s, X s ∂P := by
  let E_good : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 < p.2 ∧ p.2 ≤ 1 ∧ p.2 ≤ a * p.1}
  have hE_meas : MeasurableSet E_good :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_le measurable_snd measurable_const).inter
          (measurableSet_le measurable_snd (measurable_fst.const_mul a))))
  have hae_sub : ({s : S | a⁻¹ ≤ X s / U s} : Set S) ≤ᵐ[P] (fun s ↦ (X s, U s)) ⁻¹' E_good := by
    filter_upwards [hX0, hU.ae_pos, hU.ae_le_one] with s hsX hsU0 hsU1 hdiv
    refine ⟨hsX, hsU0, hsU1, ?_⟩
    have hmul := (le_div_iff₀ hsU0).mp hdiv
    calc U s = a * (a⁻¹ * U s) := by field_simp [ha.ne']
      _ ≤ a * X s := mul_le_mul_of_nonneg_left hmul ha.le
  have hP_le : P {s | a⁻¹ ≤ X s / U s} ≤ ((P.map X).prod (P.map U)) E_good := by
    have h1 : P {s | a⁻¹ ≤ X s / U s} ≤ P ((fun s ↦ (X s, U s)) ⁻¹' E_good) :=
      measure_mono_ae hae_sub
    have hpair : AEMeasurable (fun s ↦ (X s, U s)) P := hX.1.aemeasurable.prodMk hU.aemeasurable
    have h2 : P ((fun s ↦ (X s, U s)) ⁻¹' E_good) =
        (P.map (fun s ↦ (X s, U s))) E_good :=
      (Measure.map_apply_of_aemeasurable hpair hE_meas).symm
    rw [hind.map_prod_eq_prod_map_map hX.1.aemeasurable hU.aemeasurable] at h2
    exact h1.trans_eq h2
  have hprod_eq : ((P.map X).prod (P.map U)) E_good =
      ∫⁻ x, (P.map U) (Prod.mk x ⁻¹' E_good) ∂(P.map X) := by
    have : SFinite (P.map U) := by
      have : IsProbabilityMeasure (P.map U) :=
        (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
      infer_instance
    exact Measure.prod_apply hE_meas
  have hslice_le : ∀ x : ℝ,
      (P.map U) (Prod.mk x ⁻¹' E_good) ≤ ENNReal.ofReal (a * x) := fun x ↦ by
    by_cases hx : 0 ≤ x
    · let t : ℝ := min 1 (a * x)
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (mul_nonneg ha.le hx), min_le_left _ _⟩
      have hsub : Prod.mk x ⁻¹' E_good ⊆ Iic t := fun u hu ↦ le_min hu.2.2.1 hu.2.2.2
      calc (P.map U) (Prod.mk x ⁻¹' E_good)
          ≤ (P.map U) (Iic t) := measure_mono hsub
        _ = P {s | U s ≤ t} := Measure.map_apply_of_aemeasurable hU.aemeasurable measurableSet_Iic
        _ = ENNReal.ofReal (P.real {s | U s ≤ t}) := (ofReal_measureReal (measure_ne_top P _)).symm
        _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal (hU.measureReal_le ht)
        _ ≤ ENNReal.ofReal (a * x) := ENNReal.ofReal_le_ofReal (min_le_right 1 (a * x))
    · have hemp : Prod.mk x ⁻¹' E_good = ∅ :=
        eq_empty_of_forall_notMem fun _ hu ↦ hx hu.1
      rw [hemp, measure_empty]; exact zero_le
  have hint_le : ∫⁻ x, (P.map U) (Prod.mk x ⁻¹' E_good) ∂(P.map X) ≤
      ENNReal.ofReal (a * ∫ s, X s ∂P) := by
    calc ∫⁻ x, (P.map U) (Prod.mk x ⁻¹' E_good) ∂(P.map X)
        ≤ ∫⁻ x, ENNReal.ofReal (a * x) ∂(P.map X) := lintegral_mono hslice_le
      _ = ∫⁻ s, ENNReal.ofReal (a * X s) ∂P :=
          lintegral_map' ((measurable_id.const_mul a).ennreal_ofReal).aemeasurable hX.1.aemeasurable
      _ = ENNReal.ofReal (∫ s, a * X s ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal (hX.const_mul a)
            (hX0.mono fun _ hs ↦ mul_nonneg ha.le hs)).symm
      _ = ENNReal.ofReal (a * ∫ s, X s ∂P) := by rw [integral_const_mul]
  have hnn : 0 ≤ a * ∫ s, X s ∂P := mul_nonneg ha.le (integral_nonneg_of_ae hX0)
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hnn ((hP_le.trans_eq hprod_eq).trans hint_le)

end ContoursAndConfidence
end RegularizedVille


end Papers.arxiv_2410_01427
