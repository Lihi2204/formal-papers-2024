module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Martin, "Regularized e-processes:
   Anytime valid inference with knowledge-based efficiency gains", arXiv:2410.01427 (v4),
   https://arxiv.org/abs/2410.01427, DOI: https://doi.org/10.3150/25-bej1939. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.InferentialModel.ChoquetDuality
public import PaperLib.Statistics.Sequential.Calibrator
public import Papers.arxiv_2410_01427.Pullback

import TauCeti.Probability.Process.StoppedValue

/-!
# Composite E-Processes, Credal Regularizers, and Possibilistic Contour Calibration

Composite e-processes by countable fiber infimum along `f : Ω → Θ`, extended-real prior
regularizers (`ρ : Θ → ℝ≥0∞`), stopped regularized e-processes, and possibilistic contour
calibration (`arXiv:2410.01427v4`).

## Main declarations

- `Papers.arxiv_2410_01427.fiberInfEProcess`,
  `Papers.arxiv_2410_01427.isEProcess_fiberInfEProcess`,
  `Papers.arxiv_2410_01427.iSup_integral_stoppedValue_indicator_le_one`,
  `Papers.arxiv_2410_01427.iSup_measureReal_stoppedValue_indicator_ge_inv_le`.
- `Papers.arxiv_2410_01427.IsRegularizer`, `Papers.arxiv_2410_01427.IsAdmissibleRegularizer`,
  `Papers.arxiv_2410_01427.IsNontrivialRegularizer`,
  `Papers.arxiv_2410_01427.regularizedEProcess`, `Papers.arxiv_2410_01427.stoppedRegEProcess`.
- `Papers.arxiv_2410_01427.calibratedRegularizer`,
  `Papers.arxiv_2410_01427.possChoquetLIntegral_calibratedRegularizer_le_one`,
  `Papers.arxiv_2410_01427.isRegularizer_possCredalSet_calibratedRegularizer`,
  `Papers.arxiv_2410_01427.isRegularizer_possCredalSet_vovkWang`,
  `Papers.arxiv_2410_01427.exists_nontrivial_isRegularizer_and_isNontrivialRegularizer`.

## Source correspondence

Reference: `imeval.tex` (`arXiv:2410.01427v4`):
- `\label{SS:eprocess}`, `\eqref{eq:eval.bound}`, `\eqref{eq:ville}`: `fiberInfEProcess`,
  `isEProcess_fiberInfEProcess`, `iSup_integral_stoppedValue_indicator_le_one`,
  `iSup_measureReal_stoppedValue_indicator_ge_inv_le`.
- `\label{def:regularizer}`, `\eqref{eq:reg.eprocess}`: `IsRegularizer`,
  `IsAdmissibleRegularizer`, `IsNontrivialRegularizer`, `regularizedEProcess`,
  `stoppedRegEProcess`.
- `\label{SS:possibilistic.case}`, `\eqref{eq:calibrate}`, `\eqref{eq:regularizer}`,
  `\label{prop:prior.reg}`: `calibratedRegularizer`,
  `possChoquetLIntegral_calibratedRegularizer_le_one`,
  `isRegularizer_possCredalSet_calibratedRegularizer`, `isRegularizer_possCredalSet_vovkWang`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_01427

/-! ### 1. Composite e-processes by fiber infimum -/

section CompositeEProcess
variable {Ω Θ S : Type*}

/-- **Countable-fiber infimum e-process** along `f : Ω → Θ`, clamping coordinates at `0`. -/
noncomputable def fiberInfEProcess (f : Ω → Θ) (E : Ω → ℕ → S → ℝ) (θ : Θ) (n : ℕ) (z : S) : ℝ :=
  ⨅ ω : {ω // f ω = θ}, max 0 (E ω.1 n z)
/-- Function-level unfolding of `fiberInfEProcess`. -/
theorem fiberInfEProcess_def (f : Ω → Θ) (E : Ω → ℕ → S → ℝ) :
    fiberInfEProcess f E = fun θ n z ↦ ⨅ ω : {ω // f ω = θ}, max 0 (E ω.1 n z) := by rfl
/-- Pointwise evaluation of `fiberInfEProcess`. -/
@[simp, grind =] theorem fiberInfEProcess_apply (f : Ω → Θ) (E : Ω → ℕ → S → ℝ)
    (θ : Θ) (n : ℕ) (z : S) :
    fiberInfEProcess f E θ n z = ⨅ ω : {ω // f ω = θ}, max 0 (E ω.1 n z) := by rfl
/-- Pointwise nonnegativity of `fiberInfEProcess`. -/
theorem fiberInfEProcess_nonneg (f : Ω → Θ) (E : Ω → ℕ → S → ℝ) (θ : Θ) (n : ℕ) (z : S) :
    0 ≤ fiberInfEProcess f E θ n z := by
  rw [fiberInfEProcess_apply]; rcases isEmpty_or_nonempty {ω // f ω = θ} with _ | _
  · simp
  · exact le_ciInf fun u ↦ le_max_left 0 (E u.1 n z)
/-- Fiberwise domination `fiberInfEProcess f E θ n z ≤ max 0 (E ω n z)` whenever `f ω = θ`. -/
theorem fiberInfEProcess_le_max {f : Ω → Θ} (E : Ω → ℕ → S → ℝ) {ω : Ω} {θ : Θ} (hω : f ω = θ)
    (n : ℕ) (z : S) : fiberInfEProcess f E θ n z ≤ max 0 (E ω n z) := by
  rw [fiberInfEProcess_apply]
  have hbdd : BddBelow (range fun u : {ω' // f ω' = θ} ↦ max 0 (E u.1 n z)) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact le_max_left 0 _⟩
  exact ciInf_le hbdd ⟨ω, hω⟩

section FilteredComposite
variable [mS : MeasurableSpace S] {ℱ : Filtration ℕ mS} {P : Ω → Measure S} {f : Ω → Θ}

/-- **Composite fiber domination**: if `E_θ θ` is strongly `ℱ`-adapted, nonnegative, and dominated
`P ω`-a.e. by an e-process `E ω` on `{ω | f ω = θ}`, then `E_θ θ` is an e-process under `P ω`. -/
theorem isEProcess_of_fiber_ae_le {E : Ω → ℕ → S → ℝ} {E_θ : Θ → ℕ → S → ℝ} {θ : Θ}
    (hadp : StronglyAdapted ℱ (E_θ θ)) (hnn : ∀ n z, 0 ≤ E_θ θ n z)
    (hE : ∀ ω', f ω' = θ → IsEProcess (E ω') ℱ (P ω'))
    (hle : ∀ ω', f ω' = θ → ∀ n, E_θ θ n ≤ᵐ[P ω'] E ω' n) {ω : Ω} (hω : f ω = θ) :
    IsEProcess (E_θ θ) ℱ (P ω) :=
  (hE ω hω).mono hadp (fun n ↦ Eventually.of_forall (hnn n)) (hle ω hω)
/-- Strong `ℱ`-adaptedness of `fiberInfEProcess f E θ` over a countable fiber `{ω // f ω = θ}`. -/
theorem stronglyAdapted_fiberInfEProcess {E : Ω → ℕ → S → ℝ} {θ : Θ}
    [Countable {ω // f ω = θ}] (hadp : ∀ ω, f ω = θ → StronglyAdapted ℱ (E ω)) :
    StronglyAdapted ℱ (fiberInfEProcess f E θ) := fun n ↦
  (Measurable.iInf fun u : {ω // f ω = θ} ↦
    measurable_const.max (hadp u.1 u.2 n).measurable).stronglyMeasurable
/-- Over a countable fiber `{ω // f ω = θ}`, `fiberInfEProcess f E θ` is an e-process under `P ω`
whenever `f ω = θ` and every `E ω'` on the fiber is an e-process under `P ω'`. -/
theorem isEProcess_fiberInfEProcess {E : Ω → ℕ → S → ℝ} {θ : Θ} [Countable {ω // f ω = θ}]
    (hE : ∀ ω', f ω' = θ → IsEProcess (E ω') ℱ (P ω')) {ω : Ω} (hω : f ω = θ) :
    IsEProcess (fiberInfEProcess f E θ) ℱ (P ω) := by
  refine isEProcess_of_fiber_ae_le
    (stronglyAdapted_fiberInfEProcess fun ω' hω' ↦ (hE ω' hω').stronglyAdapted)
    (fiberInfEProcess_nonneg f E θ) hE (fun ω' hω' n ↦ ?_) hω
  filter_upwards [(hE ω' hω').ae_nonneg n] with z hz
  exact (fiberInfEProcess_le_max E hω' n z).trans_eq (max_eq_right hz)

private lemma biSup_le_of_nonneg {ι : Type*} {s : Set ι} {g : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ i ∈ s, g i ≤ c) : (⨆ i ∈ s, g i) ≤ c := by
  let φ : ι → ℝ := fun i ↦ ⨆ (_ : i ∈ s), g i
  have hφ_le : ∀ i, φ i ≤ c := fun i ↦ by
    by_cases hi : i ∈ s
    · simp only [φ, ciSup_pos hi]; exact hle i hi
    · simp [φ, hi, hc]
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [hc]
  · exact ciSup_le hφ_le

/-- **Composite Stopped E-Value Bound**: if `E_θ θ` is an e-process under `P ω` whenever `f ω = θ`,
then the fiber supremum of stopped expectations is at most `1`. -/
theorem iSup_integral_stoppedValue_indicator_le_one {E_θ : Θ → ℕ → S → ℝ} {θ : Θ}
    (hE : ∀ ω, f ω = θ → IsEProcess (E_θ θ) ℱ (P ω)) {τ : S → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) :
    (⨆ ω ∈ {ω | f ω = θ},
      ∫ z, {z' | τ z' ≠ ⊤}.indicator (stoppedValue (E_θ θ) τ) z ∂(P ω)) ≤ 1 :=
  biSup_le_of_nonneg zero_le_one
    (fun ω hω ↦ ((hE ω hω).isEVariable_stoppedValue_indicator hτ).integral_le_one)

/-- **Composite Ville Inequality**: if `E_θ θ` is an e-process under `P ω` whenever `f ω = θ`, then
for every `ℱ`-stopping time `τ` and `0 < α`, the fiber supremum of tail probabilities at `1 / α`
is at most `α`. -/
theorem iSup_measureReal_stoppedValue_indicator_ge_inv_le {E_θ : Θ → ℕ → S → ℝ} {θ : Θ}
    (hE : ∀ ω, f ω = θ → IsEProcess (E_θ θ) ℱ (P ω)) {τ : S → WithTop ℕ}
    (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : 0 < α) :
    (⨆ ω ∈ {ω | f ω = θ},
      (P ω).real {z | 1 / α ≤ {z' | τ z' ≠ ⊤}.indicator (stoppedValue (E_θ θ) τ) z}) ≤ α :=
  biSup_le_of_nonneg hα.le
    (fun ω hω ↦ ((hE ω hω).isEVariable_stoppedValue_indicator hτ).measureReal_one_div_le hα)

/-- Composite stopped expectation bound for `fiberInfEProcess` over a countable fiber. -/
theorem iSup_integral_fiberInfEProcess_stopped_le_one {E : Ω → ℕ → S → ℝ} {θ : Θ}
    [Countable {ω // f ω = θ}] (hE : ∀ ω, f ω = θ → IsEProcess (E ω) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    (⨆ ω ∈ {ω | f ω = θ},
      ∫ z, {z' | τ z' ≠ ⊤}.indicator (stoppedValue (fiberInfEProcess f E θ) τ) z ∂(P ω)) ≤ 1 :=
  iSup_integral_stoppedValue_indicator_le_one (fun _ hω ↦ isEProcess_fiberInfEProcess hE hω) hτ

/-- Composite Ville inequality for `fiberInfEProcess` over a countable fiber. -/
theorem iSup_measureReal_fiberInfEProcess_stopped_ge_inv_le {E : Ω → ℕ → S → ℝ} {θ : Θ}
    [Countable {ω // f ω = θ}] (hE : ∀ ω, f ω = θ → IsEProcess (E ω) ℱ (P ω))
    {τ : S → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {α : ℝ} (hα : 0 < α) :
    (⨆ ω ∈ {ω | f ω = θ}, (P ω).real
      {z | 1 / α ≤ {z' | τ z' ≠ ⊤}.indicator (stoppedValue (fiberInfEProcess f E θ) τ) z}) ≤ α :=
  iSup_measureReal_stoppedValue_indicator_ge_inv_le
    (fun _ hω ↦ isEProcess_fiberInfEProcess hE hω) hτ hα

end FilteredComposite
end CompositeEProcess

/-! ### 2. Extended-real regularizers, admissibility, non-triviality, and regularized e-processes -/

section RegularizerDefs

section CredalRegularizer
variable {Θ : Type*} [MeasurableSpace Θ] {𝒬 : Set (Measure Θ)}

/-- A **regularizer** relative to `𝒬 : Set (Measure Θ)` is a measurable function `ρ : Θ → ℝ≥0∞`
satisfying `⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q ≤ 1`. -/
def IsRegularizer (𝒬 : Set (Measure Θ)) (ρ : Θ → ℝ≥0∞) : Prop :=
  Measurable ρ ∧ ⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q ≤ 1
/-- Predicate-level unfolding of `IsRegularizer`. -/
theorem isRegularizer_def (𝒬 : Set (Measure Θ)) (ρ : Θ → ℝ≥0∞) :
    IsRegularizer 𝒬 ρ = (Measurable ρ ∧ ⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q ≤ 1) := by rfl
/-- Characterization of `IsRegularizer` by measurability and credal upper expectation `≤ 1`. -/
@[simp, grind =] theorem isRegularizer_iff {ρ : Θ → ℝ≥0∞} :
    IsRegularizer 𝒬 ρ ↔ Measurable ρ ∧ ⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q ≤ 1 := by rfl
/-- Every regularizer `ρ` relative to `𝒬` is measurable. -/
protected lemma IsRegularizer.measurable {ρ : Θ → ℝ≥0∞} (h : IsRegularizer 𝒬 ρ) : Measurable ρ :=
  h.1
/-- Credal supremum bound `⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q ≤ 1` for a regularizer `ρ`. -/
lemma IsRegularizer.iSup_lintegral_le_one {ρ : Θ → ℝ≥0∞} (h : IsRegularizer 𝒬 ρ) :
    ⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q ≤ 1 := h.2
/-- Every `Q ∈ 𝒬` assigns Lebesgue integral at most `1` to a regularizer `ρ`. -/
lemma IsRegularizer.lintegral_le_one {ρ : Θ → ℝ≥0∞} (h : IsRegularizer 𝒬 ρ) {Q : Measure Θ}
    (hQ : Q ∈ 𝒬) : ∫⁻ θ, ρ θ ∂Q ≤ 1 := (le_biSup (fun Q' ↦ ∫⁻ θ, ρ θ ∂Q') hQ).trans h.2
/-- Under any `Q ∈ 𝒬`, a regularizer `ρ` satisfies `Q {θ | ρ θ = ⊤} = 0`. -/
theorem IsRegularizer.measure_eq_top_eq_zero {ρ : Θ → ℝ≥0∞} (h : IsRegularizer 𝒬 ρ)
    {Q : Measure Θ} (hQ : Q ∈ 𝒬) : Q {θ | ρ θ = ⊤} = 0 := by
  by_contra hne
  have hle := mul_meas_ge_le_lintegral₀ (μ := Q) h.1.aemeasurable ⊤
  have hset : {θ | ⊤ ≤ ρ θ} = {θ | ρ θ = ⊤} := by ext θ; simp [top_le_iff]
  rw [hset, ENNReal.top_mul hne] at hle
  exact ENNReal.one_ne_top (top_le_iff.mp (hle.trans (h.lintegral_le_one hQ)))
/-- Downward closure of `IsRegularizer` for measurable `ρ₁ ≤ ρ₂`. -/
protected theorem IsRegularizer.mono {ρ₁ ρ₂ : Θ → ℝ≥0∞} (h₂ : IsRegularizer 𝒬 ρ₂)
    (hm₁ : Measurable ρ₁) (hle : ρ₁ ≤ ρ₂) : IsRegularizer 𝒬 ρ₁ :=
  ⟨hm₁, (iSup₂_mono fun _ _ ↦ lintegral_mono hle).trans h₂.2⟩
/-- An **admissible regularizer** relative to `𝒬` is a measurable function `ρ : Θ → ℝ≥0∞` whose
credal upper expectation equals `1`. -/
def IsAdmissibleRegularizer (𝒬 : Set (Measure Θ)) (ρ : Θ → ℝ≥0∞) : Prop :=
  Measurable ρ ∧ ⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q = 1
/-- Predicate-level unfolding of `IsAdmissibleRegularizer`. -/
theorem isAdmissibleRegularizer_def (𝒬 : Set (Measure Θ)) (ρ : Θ → ℝ≥0∞) :
    IsAdmissibleRegularizer 𝒬 ρ = (Measurable ρ ∧ ⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q = 1) := by rfl
/-- Characterization of `IsAdmissibleRegularizer` by measurability and unit credal supremum. -/
@[simp, grind =] theorem isAdmissibleRegularizer_iff {ρ : Θ → ℝ≥0∞} :
    IsAdmissibleRegularizer 𝒬 ρ ↔ Measurable ρ ∧ ⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q = 1 := by rfl
/-- Every admissible regularizer `ρ` relative to `𝒬` is measurable. -/
protected lemma IsAdmissibleRegularizer.measurable {ρ : Θ → ℝ≥0∞}
    (h : IsAdmissibleRegularizer 𝒬 ρ) : Measurable ρ := h.1
/-- Credal supremum identity `⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q = 1` for an admissible regularizer `ρ`. -/
lemma IsAdmissibleRegularizer.iSup_lintegral_eq_one {ρ : Θ → ℝ≥0∞}
    (h : IsAdmissibleRegularizer 𝒬 ρ) : ⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q = 1 := h.2
/-- Every admissible regularizer relative to `𝒬` is a regularizer relative to `𝒬`. -/
protected lemma IsAdmissibleRegularizer.isRegularizer {ρ : Θ → ℝ≥0∞}
    (h : IsAdmissibleRegularizer 𝒬 ρ) : IsRegularizer 𝒬 ρ := ⟨h.1, h.2.le⟩
/-- `ρ : Θ → ℝ≥0∞` is **nontrivial** relative to `𝒬` if `0 < upperProb 𝒬 {θ | 1 < ρ θ}`. -/
def IsNontrivialRegularizer (𝒬 : Set (Measure Θ)) (ρ : Θ → ℝ≥0∞) : Prop :=
  0 < upperProb 𝒬 {θ | 1 < ρ θ}
/-- Predicate-level unfolding of `IsNontrivialRegularizer`. -/
theorem isNontrivialRegularizer_def (𝒬 : Set (Measure Θ)) (ρ : Θ → ℝ≥0∞) :
    IsNontrivialRegularizer 𝒬 ρ = (0 < upperProb 𝒬 {θ | 1 < ρ θ}) := by rfl
/-- Characterization of `IsNontrivialRegularizer` via `0 < upperProb 𝒬 {θ | 1 < ρ θ}`. -/
@[simp, grind =] theorem isNontrivialRegularizer_iff {ρ : Θ → ℝ≥0∞} :
    IsNontrivialRegularizer 𝒬 ρ ↔ 0 < upperProb 𝒬 {θ | 1 < ρ θ} := by rfl
/-- Over a probability credal family `𝒬`, `IsNontrivialRegularizer 𝒬 ρ` holds iff some `Q ∈ 𝒬`
assigns positive probability to `{θ | 1 < ρ θ}`. -/
theorem isNontrivialRegularizer_iff_exists_pos (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    {ρ : Θ → ℝ≥0∞} : IsNontrivialRegularizer 𝒬 ρ ↔ ∃ Q ∈ 𝒬, 0 < Q.real {θ | 1 < ρ θ} := by
  rw [isNontrivialRegularizer_iff, upperProb_apply]
  rcases 𝒬.eq_empty_or_nonempty with rfl | hne
  · simp
  · rw [lt_csSup_iff (bddAbove_image_measureReal hprob _) (hne.image _)]
    simp only [mem_image, exists_exists_and_eq_and]
/-- Every measurable function bounded above by `1` is a regularizer over a probability credal
family. -/
theorem isRegularizer_of_le_one (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) {ρ : Θ → ℝ≥0∞}
    (hm : Measurable ρ) (hle : ∀ θ, ρ θ ≤ 1) : IsRegularizer 𝒬 ρ := by
  refine ⟨hm, iSup₂_le fun Q hQ ↦ ?_⟩
  have := hprob Q hQ; exact (lintegral_mono hle).trans_eq (by simp)
/-- The constant function `1` is a regularizer over any probability credal family `𝒬`. -/
theorem isRegularizer_const_one (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) : IsRegularizer 𝒬 1 :=
  isRegularizer_of_le_one hprob measurable_const fun _ ↦ le_rfl
/-- The constant function `1` is admissible over any nonempty probability credal family `𝒬`. -/
theorem isAdmissibleRegularizer_const_one (hne : 𝒬.Nonempty)
    (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) : IsAdmissibleRegularizer 𝒬 1 := by
  refine ⟨measurable_const, le_antisymm (isRegularizer_const_one hprob).2 ?_⟩
  obtain ⟨Q, hQ⟩ := hne; have := hprob Q hQ
  exact (by simp : (1 : ℝ≥0∞) = ∫⁻ _, (1 : ℝ≥0∞) ∂Q).trans_le
    (le_biSup (fun Q' ↦ ∫⁻ _, (1 : ℝ≥0∞) ∂Q') hQ)
/-- **Vacuous-Prior Upper Expectation Identity**: when `𝒬` consists of probability measures and
contains all point masses `Measure.dirac θ`, `⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q = ⨆ θ, ρ θ`. -/
theorem iSup_lintegral_eq_iSup_of_dirac_mem (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    (hdirac : ∀ θ, Measure.dirac θ ∈ 𝒬) {ρ : Θ → ℝ≥0∞} (hm : Measurable ρ) :
    (⨆ Q ∈ 𝒬, ∫⁻ θ, ρ θ ∂Q) = ⨆ θ, ρ θ := by
  refine le_antisymm (iSup₂_le fun Q hQ ↦ ?_) (iSup_le fun θ ↦
    (lintegral_dirac' θ hm).symm.trans_le (le_biSup (fun Q ↦ ∫⁻ x, ρ x ∂Q) (hdirac θ)))
  have := hprob Q hQ; exact (lintegral_mono fun θ ↦ le_iSup ρ θ).trans_eq (by simp)
/-- **Vacuous-Prior Regularizer Characterization**: when `𝒬` consists of probability measures and
contains every Dirac point mass, `IsRegularizer 𝒬 ρ ↔ Measurable ρ ∧ ∀ θ, ρ θ ≤ 1`. -/
theorem isRegularizer_iff_le_one_of_dirac_mem (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    (hdirac : ∀ θ, Measure.dirac θ ∈ 𝒬) {ρ : Θ → ℝ≥0∞} :
    IsRegularizer 𝒬 ρ ↔ Measurable ρ ∧ ∀ θ, ρ θ ≤ 1 := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hm, hle⟩ ↦ isRegularizer_of_le_one hprob hm hle⟩
  have hsup := h.2
  rwa [iSup_lintegral_eq_iSup_of_dirac_mem hprob hdirac h.1, iSup_le_iff] at hsup
/-- Under a vacuous prior containing all point masses, no regularizer can be nontrivial. -/
theorem not_isNontrivialRegularizer_of_dirac_mem (hprob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q)
    (hdirac : ∀ θ, Measure.dirac θ ∈ 𝒬) {ρ : Θ → ℝ≥0∞} (hρ : IsRegularizer 𝒬 ρ) :
    ¬ IsNontrivialRegularizer 𝒬 ρ := by
  have hle := ((isRegularizer_iff_le_one_of_dirac_mem hprob hdirac).mp hρ).2
  have hemp : {θ | 1 < ρ θ} = ∅ := eq_empty_of_forall_notMem fun θ hθ ↦ not_lt_of_ge (hle θ) hθ
  rw [isNontrivialRegularizer_iff, hemp, upperProb_empty]; exact lt_irrefl 0
/-- **Bridge between `IsRegularizer` and real `IsEVariable`**: for measurable nonnegative
`r : Θ → ℝ`, `fun θ ↦ ENNReal.ofReal (r θ)` is a regularizer over `𝒬` iff `r` is an e-variable
under every `Q ∈ 𝒬`. -/
theorem isRegularizer_ofReal_iff_forall_isEVariable {r : Θ → ℝ} (hm : Measurable r)
    (hnn : ∀ θ, 0 ≤ r θ) :
    IsRegularizer 𝒬 (fun θ ↦ ENNReal.ofReal (r θ)) ↔ ∀ Q ∈ 𝒬, IsEVariable r Q := by
  rw [isRegularizer_iff, and_iff_right hm.ennreal_ofReal, iSup₂_le_iff]
  refine forall₂_congr fun Q _ ↦ ?_; rw [isEVariable_iff]
  refine ⟨fun hle ↦ ?_, fun ⟨hint, hae, hint_le⟩ ↦ ?_⟩
  · have hint : Integrable r Q := ⟨hm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)).mpr
        (hle.trans_lt ENNReal.one_lt_top)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)] at hle
    exact ⟨hint, Eventually.of_forall hnn, ENNReal.ofReal_le_one.mp hle⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hint hae]
    exact ENNReal.ofReal_le_one.mpr hint_le

end CredalRegularizer

section RegProcessDefs
variable {Θ S : Type*}

/-- **Unstopped regularized e-process** `ρ θ * ENNReal.ofReal (E θ n z)` in `ℝ≥0∞`. -/
noncomputable def regularizedEProcess (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (n : ℕ) (z : S) (θ : Θ) : ℝ≥0∞ :=
  ρ θ * ENNReal.ofReal (E θ n z)
/-- Function-level unfolding of `regularizedEProcess`. -/
theorem regularizedEProcess_def (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) :
    regularizedEProcess ρ E = fun n z θ ↦ ρ θ * ENNReal.ofReal (E θ n z) := by rfl
/-- Pointwise evaluation of `regularizedEProcess`. -/
@[simp, grind =] theorem regularizedEProcess_apply (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (n : ℕ) (z : S) (θ : Θ) :
    regularizedEProcess ρ E n z θ = ρ θ * ENNReal.ofReal (E θ n z) := by rfl
/-- **Stopped regularized e-process** at `τ : S → WithTop ℕ`, guarded on `{z' | τ z' ≠ ⊤}`. -/
noncomputable def stoppedRegEProcess (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (z : S) (θ : Θ) : ℝ≥0∞ :=
  ρ θ * ENNReal.ofReal ({z' | τ z' ≠ ⊤}.indicator (stoppedValue (E θ) τ) z)
/-- Function-level unfolding of `stoppedRegEProcess`. -/
theorem stoppedRegEProcess_def (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) :
    stoppedRegEProcess ρ E τ =
      fun z θ ↦ ρ θ * ENNReal.ofReal ({z' | τ z' ≠ ⊤}.indicator (stoppedValue (E θ) τ) z) := by rfl
/-- Pointwise evaluation of `stoppedRegEProcess`. -/
@[simp, grind =] theorem stoppedRegEProcess_apply (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ)
    (τ : S → WithTop ℕ) (z : S) (θ : Θ) :
    stoppedRegEProcess ρ E τ z θ =
      ρ θ * ENNReal.ofReal ({z' | τ z' ≠ ⊤}.indicator (stoppedValue (E θ) τ) z) := by rfl
/-- At a finite integer-valued stopping time `N : S → ℕ`, `stoppedRegEProcess` equals
`regularizedEProcess ρ E (N z) z θ`. -/
theorem stoppedRegEProcess_coe_nat (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (N : S → ℕ) (z : S)
    (θ : Θ) : stoppedRegEProcess ρ E (fun z' ↦ (N z' : WithTop ℕ)) z θ =
      regularizedEProcess ρ E (N z) z θ := by
  have hmem : z ∈ {z' : S | (N z' : WithTop ℕ) ≠ ⊤} := WithTop.coe_ne_top
  rw [stoppedRegEProcess_apply, regularizedEProcess_apply, indicator_of_mem hmem]; rfl
/-- Specialization of `stoppedRegEProcess` at a constant horizon `n : ℕ`. -/
theorem stoppedRegEProcess_const (ρ : Θ → ℝ≥0∞) (E : Θ → ℕ → S → ℝ) (n : ℕ) (z : S) (θ : Θ) :
    stoppedRegEProcess ρ E (fun _ ↦ (n : WithTop ℕ)) z θ = regularizedEProcess ρ E n z θ :=
  stoppedRegEProcess_coe_nat ρ E (fun _ ↦ n) z θ
/-- Specialization of `stoppedRegEProcess` to the vacuous unit regularizer `ρ = 1`. -/
theorem stoppedRegEProcess_one_left (E : Θ → ℕ → S → ℝ) (τ : S → WithTop ℕ) (z : S) (θ : Θ) :
    stoppedRegEProcess 1 E τ z θ =
      ENNReal.ofReal ({z' | τ z' ≠ ⊤}.indicator (stoppedValue (E θ) τ) z) := by
  simp [stoppedRegEProcess_apply]

end RegProcessDefs
end RegularizerDefs

/-! ### 3. Possibilistic regularizers and contour calibration -/

section PossibilisticRegularizer

/-- **Calibrated possibilistic regularizer** `ρ(θ) = (γ (q θ))⁻¹` induced by `q : Θ → ℝ` and
`γ : ℝ → ℝ≥0∞`. -/
noncomputable def calibratedRegularizer {Θ : Type*} (γ : ℝ → ℝ≥0∞) (q : Θ → ℝ) (θ : Θ) : ℝ≥0∞ :=
  (γ (q θ))⁻¹
/-- Function-level unfolding of `calibratedRegularizer`. -/
theorem calibratedRegularizer_def {Θ : Type*} (γ : ℝ → ℝ≥0∞) (q : Θ → ℝ) :
    calibratedRegularizer γ q = fun θ ↦ (γ (q θ))⁻¹ := by rfl
/-- Pointwise evaluation of `calibratedRegularizer`. -/
@[simp, grind =] theorem calibratedRegularizer_apply {Θ : Type*} (γ : ℝ → ℝ≥0∞) (q : Θ → ℝ)
    (θ : Θ) : calibratedRegularizer γ q θ = (γ (q θ))⁻¹ := by rfl
/-- **Possibilistic Prior Regularizer Bound (Choquet form)**: for any sub-possibility contour `q`
and reciprocal calibrator `γ`, `possChoquetLIntegral q (calibratedRegularizer γ q) ≤ 1`. -/
theorem possChoquetLIntegral_calibratedRegularizer_le_one {Θ : Type*} {q : Θ → ℝ}
    (hq : IsSubPossibilityContour q) {γ : ℝ → ℝ≥0∞} (hγ : IsReciprocalCalibrator γ) :
    possChoquetLIntegral q (calibratedRegularizer γ q) ≤ 1 := by
  rw [possChoquetLIntegral_apply]
  refine (setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_).trans hγ.setLIntegral_inv_Ioo_le_one
  refine iSup₂_le fun θ (hsq : s < q θ) ↦ ?_; rw [calibratedRegularizer_apply]
  exact ENNReal.inv_le_inv.mpr
    (hγ.monotoneOn ⟨hs.1.le, hs.2.le⟩ ⟨(hs.1.trans hsq).le, hq.le_one θ⟩ hsq.le)
/-- Choquet upper-expectation bound `≤ 1` for Vovk–Wang calibrated possibilistic regularizers. -/
theorem possChoquetLIntegral_vovkWang_calibratedRegularizer_le_one {Θ : Type*} {q : Θ → ℝ}
    (hq : IsSubPossibilityContour q) {κ : ℝ} (hκ : 0 < κ) :
    possChoquetLIntegral q (calibratedRegularizer (vovkWangRecipCalibrator κ) q) ≤ 1 :=
  possChoquetLIntegral_calibratedRegularizer_le_one hq
    (isAdmissibleReciprocalCalibrator_vovkWangRecipCalibrator hκ).isReciprocalCalibrator

section MeasurablePossibilistic
variable {Θ : Type*} [MeasurableSpace Θ] {q : Θ → ℝ}

/-- Measurability of `calibratedRegularizer γ q` for measurable sub-possibility contour `q` and `γ`
monotone on `[0, 1]`. -/
theorem measurable_calibratedRegularizer {γ : ℝ → ℝ≥0∞} (hγ : MonotoneOn γ (Icc 0 1))
    (hq : IsSubPossibilityContour q) (hqm : Measurable q) :
    Measurable (calibratedRegularizer γ q) := by
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min x 1)
  have hclamp_mem : ∀ x, clamp x ∈ Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hanti : Antitone (fun x ↦ (γ (clamp x))⁻¹) := fun x y hxy ↦
    ENNReal.inv_le_inv.mpr
      (hγ (hclamp_mem x) (hclamp_mem y) (max_le_max_left 0 (min_le_min_right 1 hxy)))
  have heq : calibratedRegularizer γ q = (fun x ↦ (γ (clamp x))⁻¹) ∘ q := by
    ext θ; simp only [calibratedRegularizer_apply, comp_apply, clamp,
      min_eq_left (hq.le_one θ), max_eq_right (hq.nonneg θ)]
  exact heq ▸ hanti.measurable.comp hqm
/-- **Possibilistic Prior Regularizer Theorem (Credal form)**: for any measurable sub-possibility
contour `q` and reciprocal calibrator `γ`,
`IsRegularizer (possCredalSet q) (calibratedRegularizer γ q)`. -/
theorem isRegularizer_possCredalSet_calibratedRegularizer (hq : IsSubPossibilityContour q)
    (hqm : Measurable q) {γ : ℝ → ℝ≥0∞} (hγ : IsReciprocalCalibrator γ) :
    IsRegularizer (possCredalSet q) (calibratedRegularizer γ q) := by
  have hm := measurable_calibratedRegularizer hγ.monotoneOn hq hqm
  exact ⟨hm, iSup₂_le fun _ hQ ↦
    (lintegral_le_possChoquetLIntegral_of_mem_possCredalSet hq hQ hm).trans
      (possChoquetLIntegral_calibratedRegularizer_le_one hq hγ)⟩
/-- Possibilistic regularizer bound specialized to normalized possibility contours. -/
theorem isRegularizer_possCredalSet_calibratedRegularizer_of_isNormalPossibilityContour
    (hq : IsNormalPossibilityContour q) (hqm : Measurable q) {γ : ℝ → ℝ≥0∞}
    (hγ : IsReciprocalCalibrator γ) :
    IsRegularizer (possCredalSet q) (calibratedRegularizer γ q) :=
  isRegularizer_possCredalSet_calibratedRegularizer hq.isSubPossibilityContour hqm hγ
/-- Credal-Choquet envelope identity for `calibratedRegularizer γ q`. -/
theorem iSup_lintegral_possCredalSet_calibratedRegularizer (hq : IsNormalPossibilityContour q)
    (hqm : Measurable q) {γ : ℝ → ℝ≥0∞} (hγ : MonotoneOn γ (Icc 0 1)) :
    (⨆ Q ∈ possCredalSet q, ∫⁻ θ, calibratedRegularizer γ q θ ∂Q) =
      possChoquetLIntegral q (calibratedRegularizer γ q) :=
  iSup_lintegral_possCredalSet_eq_possChoquetLIntegral hq hqm
    (measurable_calibratedRegularizer hγ hq.isSubPossibilityContour hqm)
/-- **Vovk–Wang Possibilistic Regularizer**: for `0 < κ` and measurable sub-possibility contour `q`,
`calibratedRegularizer (vovkWangRecipCalibrator κ) q` is a regularizer for `possCredalSet q`. -/
theorem isRegularizer_possCredalSet_vovkWang (hq : IsSubPossibilityContour q) (hqm : Measurable q)
    {κ : ℝ} (hκ : 0 < κ) :
    IsRegularizer (possCredalSet q) (calibratedRegularizer (vovkWangRecipCalibrator κ) q) :=
  isRegularizer_possCredalSet_calibratedRegularizer hq hqm
    (isAdmissibleReciprocalCalibrator_vovkWangRecipCalibrator hκ).isReciprocalCalibrator

end MeasurablePossibilistic
end PossibilisticRegularizer


/-! ### 6. Domain-authentic `[Nontrivial]` witnesses on `Bool` -/

section Witnesses

/-- Nontrivial positive and negative witnesses on `Bool` separating `IsRegularizer`,
`IsAdmissibleRegularizer`, and `IsNontrivialRegularizer` over a probability credal family. -/
theorem exists_nontrivial_isRegularizer_and_isNontrivialRegularizer :
    Nontrivial Bool ∧
      ∃ (𝒬 : Set (Measure Bool)) (ρ₁ ρ₂ ρ₃ : Bool → ℝ≥0∞),
        𝒬.Nonempty ∧ (∀ Q ∈ 𝒬, IsProbabilityMeasure Q) ∧
        IsAdmissibleRegularizer 𝒬 ρ₁ ∧ IsRegularizer 𝒬 ρ₁ ∧ IsNontrivialRegularizer 𝒬 ρ₁ ∧
        IsRegularizer 𝒬 ρ₂ ∧ ¬ IsNontrivialRegularizer 𝒬 ρ₂ ∧
        IsNontrivialRegularizer 𝒬 ρ₃ ∧ ¬ IsRegularizer 𝒬 ρ₃ := by
  let Q₀ : Measure Bool :=
    ENNReal.ofReal (1 / 4) • Measure.dirac true + ENNReal.ofReal (3 / 4) • Measure.dirac false
  have hQ₀_prob : IsProbabilityMeasure Q₀ := by
    refine ⟨?_⟩; simp only [Q₀, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have : IsProbabilityMeasure Q₀ := hQ₀_prob
  let 𝒬 : Set (Measure Bool) := {Q₀}
  let ρ₁ : Bool → ℝ≥0∞ := fun b ↦ if b then ENNReal.ofReal 4 else 0
  let ρ₂ : Bool → ℝ≥0∞ := fun _ ↦ 1
  let ρ₃ : Bool → ℝ≥0∞ := fun _ ↦ 2
  have hQ₀_true : Q₀ {true} = ENNReal.ofReal (1 / 4) := by simp [Q₀]
  have hadm₁ : IsAdmissibleRegularizer 𝒬 ρ₁ := by
    refine ⟨measurable_of_countable _, ?_⟩
    rw [iSup_singleton, lintegral_fintype, Fintype.sum_bool]
    simp only [ρ₁, ↓reduceIte, Bool.false_eq_true, zero_mul, add_zero, hQ₀_true]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hnt₁ : IsNontrivialRegularizer 𝒬 ρ₁ := by
    rw [isNontrivialRegularizer_iff, upperProb_singleton]
    have hset : {b : Bool | 1 < ρ₁ b} = {true} := by
      ext b; cases b <;> simp [ρ₁]
    rw [hset, measureReal_def, hQ₀_true, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hreg₂ : IsRegularizer 𝒬 ρ₂ := isRegularizer_const_one (by rintro Q rfl; exact hQ₀_prob)
  have hnot_nt₂ : ¬ IsNontrivialRegularizer 𝒬 ρ₂ := by
    rw [isNontrivialRegularizer_iff]
    have hemp : {b : Bool | 1 < ρ₂ b} = ∅ := by ext b; simp [ρ₂]
    rw [hemp, upperProb_empty]; exact lt_irrefl 0
  have hnt₃ : IsNontrivialRegularizer 𝒬 ρ₃ := by
    rw [isNontrivialRegularizer_iff, upperProb_singleton]
    have huniv : {b : Bool | 1 < ρ₃ b} = univ := by ext b; simp [ρ₃]
    rw [huniv, probReal_univ]; exact zero_lt_one
  have hnot_reg₃ : ¬ IsRegularizer 𝒬 ρ₃ := by
    intro hreg; have hle := hreg.lintegral_le_one (mem_singleton Q₀)
    have hval : ∫⁻ _ : Bool, (2 : ℝ≥0∞) ∂Q₀ = 2 := by
      rw [lintegral_const, measure_univ, mul_one]
    change ∫⁻ _ : Bool, (2 : ℝ≥0∞) ∂Q₀ ≤ 1 at hle; rw [hval] at hle; norm_num at hle
  exact ⟨inferInstance, 𝒬, ρ₁, ρ₂, ρ₃, singleton_nonempty Q₀, by rintro Q rfl; exact hQ₀_prob,
    hadm₁, hadm₁.isRegularizer, hnt₁, hreg₂, hnot_nt₂, hnt₃, hnot_reg₃⟩

end Witnesses

end Papers.arxiv_2410_01427
