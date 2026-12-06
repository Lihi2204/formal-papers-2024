module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ghurumuruhan Ganesan, "Classification and Regression Error Bounds for Inhomogenous Data With
Applications to Wireless Networks", arXiv:2404.02262 (v1), https://arxiv.org/abs/2404.02262.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2404_02262.Defs
public import Papers.arxiv_2404_02262.RegressionModel

/-!
# Inhomogeneous Classification Model and Error Decomposition (`arXiv:2404.02262v1`, Section 3)

Formalizes the inhomogeneous binary classification data stream model, $k$-NN decision rule,
Bayes classifier rule, step and average classification error probabilities, Bayes error $L^*$,
optimal infimum $E^*$, universal infimum $U^*$, and integral error decompositions from Section 3
(*Classification of Inhomogenous Data*, Section 3, lines 183–223 & 332–350) of
Ghurumuruhan Ganesan (`arXiv:2404.02262v1`).

## Main declarations

- `inhomLabelJointMeasure`, `inhomLabelJointMeasure_real_prod_singleton_one`,
  `inhomLabelJointMeasure_real_prod_singleton_zero`: single-sample joint law of `(X_i, Y_i)`
  satisfying Equation (3.1).
- `inhomDataStreamMeasure`, `streamPrefix`,
  `inhomDataStreamMeasure_real_prefix_eval_eq_integral`:
  infinite independent data stream law and prefix-evaluation conditioning identity.
- `ClassifierRule`, `knnDecision`, `knnDecision_eq_zero_iff`, `knnDecision_eq_one_iff`,
  `knnClassifierRule`, `knnClassifierRule_predict`, `knnClassifierRule_predict_eq_zero_iff`,
  `knnClassifierRule_predict_eq_one_iff`: measurable classification rules and the $k$-NN
  majority classification rule (Equation (3.2)).
- `classStepError`, `classPredProb`, `classPointwiseError`, `classAvgError`,
  `optimalClassErrorInf`, `universalClassErrorInf`, `IsUniversallyConsistentClassifier`,
  `bayesClassError`, `bayesClassifierRule`, `classStepError_bayesClassifierRule_eq_bayesClassError`:
  error metrics, Bayes classifier optimality, and infima (Equations (3.3)–(3.5), (3.20)–(3.23)).
- `classStepError_eq_add_misclass_probs`, `classStepError_eq_integral_classPointwiseError`,
  `classAvgError_eq_integral_inhomCesaroMean`, `optimalClassErrorInf_le_universalClassErrorInf`:
  error decompositions and the ordering `E^* ≤ U^*`.

## Source correspondence

- `main.tex` (`arXiv:2404.02262v1`), Section 3:
  - Equation (3.1) (lines 184–190):
    `inhomLabelJointMeasure_real_prod_singleton_one`,
    `inhomLabelJointMeasure_real_prod_singleton_zero`.
  - Equation (3.2) (lines 198–206): `ClassifierRule`, `knnDecision`,
    `knnDecision_eq_zero_iff`, `knnDecision_eq_one_iff`, `knnClassifierRule`,
    `knnClassifierRule_predict_eq_zero_iff`, `knnClassifierRule_predict_eq_one_iff`.
  - Equations (3.3)–(3.5) (lines 208–222): `classStepError`, `bayesClassError`,
    `bayesClassifierRule`, `classStepError_bayesClassifierRule_eq_bayesClassError`, `classAvgError`,
    `optimalClassErrorInf`, `universalClassErrorInf`, `IsUniversallyConsistentClassifier`.
  - Equations (3.20)–(3.23) (lines 332–350): `classStepError_eq_add_misclass_probs`,
    `classStepError_eq_integral_classPointwiseError`, `classPointwiseError`,
    `classAvgError_eq_integral_inhomCesaroMean`.

## Formalization notes

Uses standard deterministic tie-breaking `2 * N₁ ≤ k` in Eq. (3.2) and `0`-indexed streams.
-/

public section

namespace Papers.arxiv_2404_02262

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

local notation "ℝ^" d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Inhomogeneous classification data model and Equation (3.1) -/

section InhomDataModel

variable {d : ℕ} (μ : Measure (ℝ^d))

/-- Single-sample joint distribution of `(X_i, Y_i)` on `EuclideanSpace ℝ (Fin d) × Fin 2` with
marginal `X_i ~ μ` and conditional label probability `ℙ(Y_i = 1 | X_i = x) = h x`. -/
@[nolint defsWithUnderscore]
noncomputable def inhomLabelJointMeasure (h : ℝ^d → ℝ) : Measure (ℝ^d × Fin 2) :=
  (μ.withDensity (fun x ↦ ENNReal.ofReal (1 - h x))).map (fun x ↦ (x, (0 : Fin 2))) +
    (μ.withDensity (fun x ↦ ENNReal.ofReal (h x))).map (fun x ↦ (x, (1 : Fin 2)))

/-- Definitional expansion of `inhomLabelJointMeasure`. -/
theorem inhomLabelJointMeasure_def (h : ℝ^d → ℝ) :
    inhomLabelJointMeasure μ h =
      (μ.withDensity (fun x ↦ ENNReal.ofReal (1 - h x))).map (fun x ↦ (x, (0 : Fin 2))) +
        (μ.withDensity (fun x ↦ ENNReal.ofReal (h x))).map (fun x ↦ (x, (1 : Fin 2))) := by rfl

/-- `inhomLabelJointMeasure μ h` is `SFinite` whenever `μ` is `SFinite`. -/
theorem sfinite_inhomLabelJointMeasure [SFinite μ] (h : ℝ^d → ℝ) :
    SFinite (inhomLabelJointMeasure μ h) := by
  rw [inhomLabelJointMeasure_def]
  infer_instance

/-- Evaluation of `inhomLabelJointMeasure μ h` on a measurable set `s : Set (ℝ^d × Fin 2)`. -/
@[simp, grind =]
theorem inhomLabelJointMeasure_apply (h : ℝ^d → ℝ) {s : Set (ℝ^d × Fin 2)} (hs : MeasurableSet s) :
    inhomLabelJointMeasure μ h s =
      μ.withDensity (fun x ↦ ENNReal.ofReal (1 - h x)) {x | (x, (0 : Fin 2)) ∈ s} +
        μ.withDensity (fun x ↦ ENNReal.ofReal (h x)) {x | (x, (1 : Fin 2)) ∈ s} := by
  have hm0 : Measurable (fun x : ℝ^d ↦ (x, (0 : Fin 2))) := measurable_id.prodMk measurable_const
  have hm1 : Measurable (fun x : ℝ^d ↦ (x, (1 : Fin 2))) := measurable_id.prodMk measurable_const
  rw [inhomLabelJointMeasure_def, add_apply, Measure.map_apply hm0 hs, Measure.map_apply hm1 hs]
  rfl

/-- The first-coordinate marginal of `inhomLabelJointMeasure μ h` is `μ` whenever `h` is
measurable and `[0, 1]`-valued. -/
theorem map_fst_inhomLabelJointMeasure {h : ℝ^d → ℝ}
    (hh_meas : Measurable h) (hh_mem : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    (inhomLabelJointMeasure μ h).map Prod.fst = μ := by
  have hm0 : Measurable (fun x : ℝ^d ↦ (x, (0 : Fin 2))) := measurable_id.prodMk measurable_const
  have hm1 : Measurable (fun x : ℝ^d ↦ (x, (1 : Fin 2))) := measurable_id.prodMk measurable_const
  rw [inhomLabelJointMeasure_def, Measure.map_add _ _ measurable_fst,
    Measure.map_map measurable_fst hm0, Measure.map_map measurable_fst hm1]
  change (μ.withDensity (fun x ↦ ENNReal.ofReal (1 - h x))).map id +
    (μ.withDensity (fun x ↦ ENNReal.ofReal (h x))).map id = μ
  rw [Measure.map_id, Measure.map_id, ← withDensity_add_left (by fun_prop)]
  have hsum : (fun x ↦ ENNReal.ofReal (1 - h x)) + (fun x ↦ ENNReal.ofReal (h x)) = 1 := by
    ext x
    simp only [Pi.add_apply, Pi.one_apply]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hh_mem x).2) (hh_mem x).1, sub_add_cancel,
      ENNReal.ofReal_one]
  rw [hsum, withDensity_one]

/-- `inhomLabelJointMeasure μ h` is a probability measure when `μ` is a probability measure and
`h` is measurable and `[0, 1]`-valued. -/
theorem isProbabilityMeasure_inhomLabelJointMeasure [IsProbabilityMeasure μ]
    {h : ℝ^d → ℝ} (hh_meas : Measurable h) (hh_mem : ∀ x, h x ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (inhomLabelJointMeasure μ h) := by
  refine ⟨?_⟩
  have hmap := congrArg (fun ν : Measure (ℝ^d) ↦ ν Set.univ)
    (map_fst_inhomLabelJointMeasure μ hh_meas hh_mem)
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at hmap
  exact hmap.trans measure_univ

/-- Expectation formula for bounded measurable functions `F : ℝ^d × Fin 2 → ℝ` against
`inhomLabelJointMeasure μ h`. -/
theorem integral_inhomLabelJointMeasure [IsProbabilityMeasure μ]
    {h : ℝ^d → ℝ} (hh_meas : Measurable h) (hh_mem : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    {F : ℝ^d × Fin 2 → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ M : ℝ, ∀ z, |F z| ≤ M) :
    ∫ z, F z ∂(inhomLabelJointMeasure μ h) =
      ∫ x, ((1 - h x) * F (x, 0) + h x * F (x, 1)) ∂μ := by
  have : IsProbabilityMeasure (inhomLabelJointMeasure μ h) :=
    isProbabilityMeasure_inhomLabelJointMeasure μ hh_meas hh_mem
  rcases hF_bdd with ⟨M, hM⟩
  have hF_int : Integrable F (inhomLabelJointMeasure μ h) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable M
      (ae_of_all _ fun z ↦ by simpa [norm_eq_abs] using hM z)
  rw [inhomLabelJointMeasure_def] at hF_int ⊢
  rcases integrable_add_measure.mp hF_int with ⟨hF0, hF1⟩
  have hm0 : Measurable (fun x : ℝ^d ↦ (x, (0 : Fin 2))) := measurable_id.prodMk measurable_const
  have hm1 : Measurable (fun x : ℝ^d ↦ (x, (1 : Fin 2))) := measurable_id.prodMk measurable_const
  rw [integral_add_measure hF0 hF1, integral_map hm0.aemeasurable hF_meas.aestronglyMeasurable,
    integral_map hm1.aemeasurable hF_meas.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have h0_eq : ∀ x, (ENNReal.ofReal (1 - h x)).toReal • F (x, 0) = (1 - h x) * F (x, 0) :=
    fun x ↦ by rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (hh_mem x).2), smul_eq_mul]
  have h1_eq : ∀ x, (ENNReal.ofReal (h x)).toReal • F (x, 1) = h x * F (x, 1) :=
    fun x ↦ by rw [ENNReal.toReal_ofReal (hh_mem x).1, smul_eq_mul]
  simp_rw [h0_eq, h1_eq]
  have hint0 : Integrable (fun x ↦ (1 - h x) * F (x, 0)) μ :=
    Integrable.of_bound (by fun_prop) M (ae_of_all _ fun x ↦ by
      rw [norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hh_mem x).2)]
      nlinarith [abs_nonneg (F (x, 0)), (hh_mem x).1, hM (x, 0)])
  have hint1 : Integrable (fun x ↦ h x * F (x, 1)) μ :=
    Integrable.of_bound (by fun_prop) M (ae_of_all _ fun x ↦ by
      rw [norm_eq_abs, abs_mul, abs_of_nonneg (hh_mem x).1]
      nlinarith [abs_nonneg (F (x, 1)), (hh_mem x).2, hM (x, 1)])
  rw [← integral_add hint0 hint1]

/-- **Joint probability identity for label `1`**:
`ℙ(Y_i = 1, X_i ∈ A) = ∫ x in A, h_i(x) ∂μ`. -/
theorem inhomLabelJointMeasure_real_prod_singleton_one [IsProbabilityMeasure μ]
    {h : ℝ^d → ℝ} (hh_meas : Measurable h) (hh_mem : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    {A : Set (ℝ^d)} (hA : MeasurableSet A) :
    (inhomLabelJointMeasure μ h).real (A ×ˢ {(1 : Fin 2)}) = ∫ x in A, h x ∂μ := by
  have : IsProbabilityMeasure (inhomLabelJointMeasure μ h) :=
    isProbabilityMeasure_inhomLabelJointMeasure μ hh_meas hh_mem
  have hs : MeasurableSet (A ×ˢ {(1 : Fin 2)}) := hA.prod (measurableSet_singleton _)
  rw [← integral_indicator_one hs, integral_inhomLabelJointMeasure μ hh_meas hh_mem
      (F := (A ×ˢ {(1 : Fin 2)}).indicator (1 : ℝ^d × Fin 2 → ℝ)) (measurable_const.indicator hs)
      ⟨1, fun z ↦ by by_cases hz : z ∈ A ×ˢ {(1 : Fin 2)} <;> simp [hz]⟩, ← integral_indicator hA]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])

/-- **Joint probability identity for label `0`**:
`ℙ(Y_i = 0, X_i ∈ A) = ∫ x in A, (1 - h_i(x)) ∂μ`. -/
theorem inhomLabelJointMeasure_real_prod_singleton_zero [IsProbabilityMeasure μ]
    {h : ℝ^d → ℝ} (hh_meas : Measurable h) (hh_mem : ∀ x, h x ∈ Icc (0 : ℝ) 1)
    {A : Set (ℝ^d)} (hA : MeasurableSet A) :
    (inhomLabelJointMeasure μ h).real (A ×ˢ {(0 : Fin 2)}) = ∫ x in A, (1 - h x) ∂μ := by
  have : IsProbabilityMeasure (inhomLabelJointMeasure μ h) :=
    isProbabilityMeasure_inhomLabelJointMeasure μ hh_meas hh_mem
  have hs : MeasurableSet (A ×ˢ {(0 : Fin 2)}) := hA.prod (measurableSet_singleton _)
  rw [← integral_indicator_one hs, integral_inhomLabelJointMeasure μ hh_meas hh_mem
      (F := (A ×ˢ {(0 : Fin 2)}).indicator (1 : ℝ^d × Fin 2 → ℝ)) (measurable_const.indicator hs)
      ⟨1, fun z ↦ by by_cases hz : z ∈ A ×ˢ {(0 : Fin 2)} <;> simp [hz]⟩, ← integral_indicator hA]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by by_cases hx : x ∈ A <;> simp [hx])

/-- Infinite independent product measure on `ℕ → EuclideanSpace ℝ (Fin d) × Fin 2` for an
inhomogeneous data stream `{(X_i, Y_i)}`. -/
@[nolint defsWithUnderscore]
noncomputable def inhomDataStreamMeasure (h : ℕ → ℝ^d → ℝ) : Measure (ℕ → ℝ^d × Fin 2) :=
  Measure.infinitePi (fun i : ℕ ↦ inhomLabelJointMeasure μ (h i))

local notation "ℙstream" => inhomDataStreamMeasure

/-- Definitional expansion of `inhomDataStreamMeasure`. -/
theorem inhomDataStreamMeasure_def (h : ℕ → ℝ^d → ℝ) :
    ℙstream μ h = Measure.infinitePi (fun i : ℕ ↦ inhomLabelJointMeasure μ (h i)) := by rfl

/-- Cylinder-set evaluation of `inhomDataStreamMeasure μ h`. -/
@[simp, grind =]
theorem inhomDataStreamMeasure_pi [IsProbabilityMeasure μ]
    {h : ℕ → ℝ^d → ℝ} (hh_meas : ∀ i, Measurable (h i))
    (hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1) {s : Finset ℕ}
    {t : ℕ → Set (ℝ^d × Fin 2)} (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    ℙstream μ h (Set.pi s t) = ∏ i ∈ s, inhomLabelJointMeasure μ (h i) (t i) := by
  have : ∀ i, IsProbabilityMeasure (inhomLabelJointMeasure μ (h i)) :=
    fun i ↦ isProbabilityMeasure_inhomLabelJointMeasure μ (hh_meas i) (hh_mem i)
  exact Measure.infinitePi_pi _ ht

/-- `inhomDataStreamMeasure μ h` is a probability measure. -/
theorem isProbabilityMeasure_inhomDataStreamMeasure [IsProbabilityMeasure μ]
    {h : ℕ → ℝ^d → ℝ} (hh_meas : ∀ i, Measurable (h i)) (hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (ℙstream μ h) := by
  have := fun i ↦ isProbabilityMeasure_inhomLabelJointMeasure μ (hh_meas i) (hh_mem i)
  rw [inhomDataStreamMeasure_def]; infer_instance

/-- Coordinate projections `ω ↦ ω i` are mutually independent under `inhomDataStreamMeasure μ
h`. -/
theorem iIndepFun_eval_inhomDataStreamMeasure [IsProbabilityMeasure μ]
    {h : ℕ → ℝ^d → ℝ} (hh_meas : ∀ i, Measurable (h i)) (hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1) :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ^d × Fin 2) ↦ ω i) (ℙstream μ h) := by
  have := fun i ↦ isProbabilityMeasure_inhomLabelJointMeasure μ (hh_meas i) (hh_mem i)
  rw [inhomDataStreamMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ z ↦ z) fun _ ↦ measurable_id

/-- Evaluation at step `i` is measure-preserving from `inhomDataStreamMeasure μ h` to
`inhomLabelJointMeasure μ (h i)`. -/
theorem measurePreserving_eval_inhomDataStreamMeasure [IsProbabilityMeasure μ]
    {h : ℕ → ℝ^d → ℝ} (hh_meas : ∀ i, Measurable (h i))
    (hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1) (i : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ^d × Fin 2 ↦ ω i)
      (ℙstream μ h) (inhomLabelJointMeasure μ (h i)) := by
  have := fun j ↦ isProbabilityMeasure_inhomLabelJointMeasure μ (hh_meas j) (hh_mem j)
  rw [inhomDataStreamMeasure_def]; exact measurePreserving_eval_infinitePi _ i

/-- Feature evaluation `ω ↦ (ω i).1` at step `i` is measure-preserving to `μ`. -/
theorem measurePreserving_fst_eval_inhomDataStreamMeasure [IsProbabilityMeasure μ]
    {h : ℕ → ℝ^d → ℝ} (hh_meas : ∀ i, Measurable (h i))
    (hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1) (i : ℕ) :
    MeasurePreserving (fun ω : ℕ → ℝ^d × Fin 2 ↦ (ω i).1) (ℙstream μ h) μ :=
  (MeasurePreserving.mk measurable_fst
    (map_fst_inhomLabelJointMeasure μ (hh_meas i) (hh_mem i))).comp
    (measurePreserving_eval_inhomDataStreamMeasure μ hh_meas hh_mem i)

end InhomDataModel

local notation "ℙstream" => inhomDataStreamMeasure

/-! ### 2. Classification rules, $k$-NN rule, error probabilities, Bayes error, and $E^*, U^*$ -/

section ClassificationRulesAndErrorBounds

/-- Extraction of the first `n` samples `(ω 0, …, ω (n - 1))` from an infinite data stream. -/
@[nolint defsWithUnderscore]
def streamPrefix {α : Type*} (n : ℕ) (ω : ℕ → α) : Fin n → α := fun i ↦ ω i.val

/-- Function-level definitional expansion of `streamPrefix`. -/
theorem streamPrefix_def {α : Type*} (n : ℕ) :
    streamPrefix (α := α) n = fun ω (i : Fin n) ↦ ω i.val := by rfl

/-- Pointwise evaluation of `streamPrefix n ω i`. -/
@[simp, grind =]
theorem streamPrefix_apply {α : Type*} (n : ℕ) (ω : ℕ → α) (i : Fin n) :
    streamPrefix n ω i = ω i.val := by rfl

/-- `streamPrefix n` is measurable on product spaces. -/
@[fun_prop]
theorem measurable_streamPrefix {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (streamPrefix (α := α) n) := by rw [streamPrefix_def]; fun_prop

/-- Conditioning identity separating the `n`-sample prefix `streamPrefix n ω` from the independent
`(n + 1)`-st sample `ω n` under `inhomDataStreamMeasure μ h`. -/
theorem inhomDataStreamMeasure_real_prefix_eval_eq_integral {d : ℕ}
    (μ : Measure (ℝ^d)) [IsProbabilityMeasure μ] {h : ℕ → ℝ^d → ℝ} (hh_meas : ∀ i, Measurable (h i))
    (hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1) (n : ℕ)
    {s : Set ((Fin n → ℝ^d × Fin 2) × (ℝ^d × Fin 2))} (hs : MeasurableSet s) :
    (ℙstream μ h).real {ω | (streamPrefix n ω, ω n) ∈ s} =
      ∫ x, ((1 - h n x) *
        (ℙstream μ h).real {ω | (streamPrefix n ω, (x, (0 : Fin 2))) ∈ s} + h n x *
        (ℙstream μ h).real {ω | (streamPrefix n ω, (x, (1 : Fin 2))) ∈ s}) ∂μ := by
  have := isProbabilityMeasure_inhomDataStreamMeasure μ hh_meas hh_mem
  have : IsProbabilityMeasure ((ℙstream μ h).map (streamPrefix n)) :=
    ⟨by rw [Measure.map_apply (measurable_streamPrefix n) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have := isProbabilityMeasure_inhomLabelJointMeasure μ (hh_meas n) (hh_mem n)
  have := sfinite_inhomLabelJointMeasure μ (h n)
  have hmap_test : (ℙstream μ h).map (fun ω ↦ ω n) = inhomLabelJointMeasure μ (h n) :=
    (measurePreserving_eval_inhomDataStreamMeasure μ hh_meas hh_mem n).map_eq
  have hind : IndepFun (streamPrefix n) (fun ω : ℕ → ℝ^d × Fin 2 ↦ ω n) (ℙstream μ h) := by
    have hfin := (iIndepFun_eval_inhomDataStreamMeasure μ hh_meas hh_mem).indepFun_finset
      (Finset.range n) {n} (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self)
      (fun i ↦ by fun_prop)
    exact hfin.comp (by fun_prop : Measurable fun (u : Finset.range n → ℝ^d × Fin 2) (i : Fin n) ↦
      u ⟨i.val, Finset.mem_range.mpr i.isLt⟩)
      (by fun_prop : Measurable fun v : ({n} : Finset ℕ) → ℝ^d × Fin 2 ↦
        v ⟨n, Finset.mem_singleton_self n⟩)
  have hprod : (ℙstream μ h).map (fun ω ↦ (streamPrefix n ω, ω n)) =
        ((ℙstream μ h).map (streamPrefix n)).prod (inhomLabelJointMeasure μ (h n)) := by
    rw [hind.map_prod_eq_prod_map_map (measurable_streamPrefix n).aemeasurable
      (measurable_pi_apply n).aemeasurable, hmap_test]
  have h1 : (ℙstream μ h).real {ω | (streamPrefix n ω, ω n) ∈ s} =
        (((ℙstream μ h).map (streamPrefix n)).prod (inhomLabelJointMeasure μ (h n))).real s := by
    rw [← hprod, map_measureReal_apply ((measurable_streamPrefix n).prodMk (measurable_pi_apply n))
      hs]; rfl
  have h2 : (((ℙstream μ h).map (streamPrefix n)).prod (inhomLabelJointMeasure μ (h n))).real s =
        ∫ z, ((ℙstream μ h).map (streamPrefix n)).real
          ((fun u ↦ (u, z)) ⁻¹' s) ∂(inhomLabelJointMeasure μ (h n)) := by
    rw [measureReal_def, Measure.prod_apply_symm hs,
      ← integral_toReal (measurable_measure_prodMk_right hs).aemeasurable
        (ae_of_all _ fun _ ↦ measure_lt_top _ _)]; rfl
  rw [h1, h2, integral_inhomLabelJointMeasure μ (hh_meas n) (hh_mem n)
    (F := fun z ↦ ((ℙstream μ h).map (streamPrefix n)).real ((fun u ↦ (u, z)) ⁻¹' s))
    (measurable_measure_prodMk_right hs).ennreal_toReal
    ⟨1, fun z ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one⟩]
  congr 1; ext x
  have hslice : ∀ k : Fin 2, ((ℙstream μ h).map (streamPrefix n)).real ((fun u ↦ (u, (x, k))) ⁻¹' s)
      = (ℙstream μ h).real {ω | (streamPrefix n ω, (x, k)) ∈ s} := fun k ↦ by
    rw [map_measureReal_apply (measurable_streamPrefix n) (measurable_prodMk_right hs)]; rfl
  rw [hslice 0, hslice 1]

/-- A classification rule on `ℝ^d`: a sequence of deterministic measurable
functions `predict n` taking `n` training pairs `(X_1, Y_1), …, (X_n, Y_n)` and a test query
point `x ∈ ℝ^d` to a binary prediction in `Fin 2`. -/
structure ClassifierRule (d : ℕ) where
  /-- Prediction function at sample size `n`, taking `n` labeled training pairs and a query point
  `x ∈ ℝ^d` to a binary label in `Fin 2`. -/
  predict : ∀ n : ℕ, (Fin n → ℝ^d × Fin 2) → ℝ^d → Fin 2
  /-- Joint measurability of the prediction map in the training sample and query point. -/
  measurable_predict : ∀ n : ℕ, Measurable (Function.uncurry (predict n))

attribute [nolint defsWithUnderscore] ClassifierRule.predict

/-- Constant-zero default inhabitant for `ClassifierRule d`. -/
@[nolint defsWithUnderscore]
scoped instance instInhabitedClassifierRule {d : ℕ} : Inhabited (ClassifierRule d) :=
  ⟨⟨fun _ _ _ ↦ 0, fun _ ↦ measurable_const⟩⟩

/-- Measurability of `u ↦ g.predict n u x` for a fixed query point `x : ℝ^d`. -/
@[fun_prop]
theorem ClassifierRule.measurable_predict_left {d : ℕ} (g : ClassifierRule d) (n : ℕ)
    (x : ℝ^d) : Measurable (fun u : Fin n → ℝ^d × Fin 2 ↦ g.predict n u x) :=
  (g.measurable_predict n).comp (measurable_id.prodMk measurable_const)

/-- **The $k$-nearest neighbours majority decision rule**: output `0` if `N₁ ≤ k / 2`
(equivalently `2 * N₁ ≤ k`) and `1` otherwise. -/
@[nolint defsWithUnderscore]
def knnDecision (k N₁ : ℕ) : Fin 2 := if 2 * N₁ ≤ k then 0 else 1

/-- Function-level definitional expansion of `knnDecision`. -/
theorem knnDecision_def (k : ℕ) :
    knnDecision k = fun N₁ : ℕ ↦ if 2 * N₁ ≤ k then (0 : Fin 2) else 1 := by rfl

/-- Pointwise evaluation of `knnDecision k N₁`. -/
@[simp, grind =]
theorem knnDecision_apply (k N₁ : ℕ) : knnDecision k N₁ = if 2 * N₁ ≤ k then 0 else 1 := by rfl

/-- `knnDecision k N₁ = 0` holds if and only if `(N₁ : ℝ) ≤ (k : ℝ) / 2`. -/
theorem knnDecision_eq_zero_iff (k N₁ : ℕ) :
    knnDecision k N₁ = 0 ↔ (N₁ : ℝ) ≤ (k : ℝ) / 2 := by
  rw [knnDecision_apply]; split_ifs with h
  · simp only [true_iff]; linarith [show (2 : ℝ) * (N₁ : ℝ) ≤ (k : ℝ) by exact_mod_cast h]
  · simp only [one_ne_zero, false_iff, not_le]
    linarith [show (k : ℝ) < (2 : ℝ) * (N₁ : ℝ) by exact_mod_cast not_le.mp h]

/-- `knnDecision k N₁ = 1` holds if and only if `(k : ℝ) / 2 < (N₁ : ℝ)`. -/
theorem knnDecision_eq_one_iff (k N₁ : ℕ) :
    knnDecision k N₁ = 1 ↔ (k : ℝ) / 2 < (N₁ : ℝ) := by
  rw [knnDecision_apply]; split_ifs with h
  · simp only [zero_ne_one, false_iff, not_lt]
    linarith [show (2 : ℝ) * (N₁ : ℝ) ≤ (k : ℝ) by exact_mod_cast h]
  · simp only [true_iff]; linarith [show (k : ℝ) < (2 : ℝ) * (N₁ : ℝ) by exact_mod_cast not_le.mp h]

/-- **The $k$-nearest neighbours classification rule**: counts the number `N₁` of label-`1`
training points among the `k n` tie-broken Euclidean nearest neighbours of `x` and applies
`knnDecision (k n) N₁`. -/
@[nolint defsWithUnderscore]
noncomputable def knnClassifierRule (d : ℕ) (k : ℕ → ℕ) : ClassifierRule d where
  predict n u x :=
    knnDecision (k n)
      ((knnIndexSet (k n) (fun j ↦ (u j).1) x).filter (fun i ↦ (u i).2 = 1)).card
  measurable_predict n := by
    classical
    refine (measurable_of_countable (knnDecision (k n))).comp ?_
    have hrew : (fun p : (Fin n → ℝ^d × Fin 2) × ℝ^d ↦
          ((knnIndexSet (k n) (fun j ↦ (p.1 j).1) p.2).filter (fun i ↦ (p.1 i).2 = 1)).card) =
        fun p ↦ ∑ i : Fin n,
          if knnRank (fun j ↦ (p.1 j).1) p.2 i < k n ∧ (p.1 i).2 = 1 then 1 else 0 := by
      ext p; rw [knnIndexSet_apply, Finset.filter_filter, Finset.card_filter]
    rw [hrew]; refine Finset.measurable_sum _ fun i _ ↦ ?_
    have hrank : Measurable (fun p : (Fin n → ℝ^d × Fin 2) × ℝ^d ↦
        knnRank (fun j ↦ (p.1 j).1) p.2 i) := by
      have hcast : (fun p : (Fin n → ℝ^d × Fin 2) × ℝ^d ↦ knnRank (fun j ↦ (p.1 j).1) p.2 i) =
          fun p ↦ ∑ j : Fin n, if dist (p.1 j).1 p.2 < dist (p.1 i).1 p.2 ∨
            (dist (p.1 j).1 p.2 = dist (p.1 i).1 p.2 ∧ j < i) then 1 else 0 := by
        ext p; rw [knnRank_apply, Finset.card_filter]
      rw [hcast]; refine Finset.measurable_sum _ fun j _ ↦ ?_
      have hd : ∀ m : Fin n, Measurable fun p : (Fin n → ℝ^d × Fin 2) × ℝ^d ↦ dist (p.1 m).1 p.2 :=
        fun m ↦ (((measurable_pi_apply m).comp measurable_fst).fst).dist measurable_snd
      exact Measurable.ite ((measurableSet_lt (hd j) (hd i)).union
        ((measurableSet_eq_fun (hd j) (hd i)).inter (MeasurableSet.const (j < i))))
        measurable_const measurable_const
    exact Measurable.ite ((measurableSet_lt hrank measurable_const).inter
      ((((measurable_pi_apply i).comp measurable_fst).snd) (measurableSet_singleton 1)))
      measurable_const measurable_const

/-- Pointwise evaluation of `(knnClassifierRule d k).predict n u x`. -/
@[simp, grind =] theorem knnClassifierRule_predict (d : ℕ) (k : ℕ → ℕ) (n : ℕ)
    (u : Fin n → ℝ^d × Fin 2) (x : ℝ^d) : (knnClassifierRule d k).predict n u x =
      knnDecision (k n)
        ((knnIndexSet (k n) (fun j ↦ (u j).1) x).filter (fun i ↦ (u i).2 = 1)).card := by rfl

/-- `(knnClassifierRule d k).predict n u x = 0` iff `(N₁ : ℝ) ≤ (k n : ℝ) / 2`. -/
theorem knnClassifierRule_predict_eq_zero_iff (d : ℕ) (k : ℕ → ℕ) (n : ℕ)
    (u : Fin n → ℝ^d × Fin 2) (x : ℝ^d) : (knnClassifierRule d k).predict n u x = 0 ↔
      (((knnIndexSet (k n) (fun j ↦ (u j).1) x).filter (fun i ↦ (u i).2 = 1)).card : ℝ) ≤
        (k n : ℝ) / 2 := knnDecision_eq_zero_iff _ _

/-- `(knnClassifierRule d k).predict n u x = 1` iff `(k n : ℝ) / 2 < (N₁ : ℝ)`. -/
theorem knnClassifierRule_predict_eq_one_iff (d : ℕ) (k : ℕ → ℕ) (n : ℕ)
    (u : Fin n → ℝ^d × Fin 2) (x : ℝ^d) : (knnClassifierRule d k).predict n u x = 1 ↔
      (k n : ℝ) / 2 < (((knnIndexSet (k n) (fun j ↦ (u j).1) x).filter
        (fun i ↦ (u i).2 = 1)).card : ℝ) := knnDecision_eq_one_iff _ _

variable {d : ℕ} (μ : Measure (ℝ^d)) (h : ℕ → ℝ^d → ℝ)

/-- **Step classification error probability** `ε_n := ℙ(Y_{n+1} ≠ g_n(X_{n+1}))`. -/
@[nolint defsWithUnderscore]
noncomputable def classStepError (g : ClassifierRule d) (n : ℕ) : ℝ :=
  (ℙstream μ h).real {ω | (ω n).2 ≠ g.predict n (streamPrefix n ω) (ω n).1}

/-- Function-level definitional expansion of `classStepError`. -/
theorem classStepError_def (g : ClassifierRule d) :
    classStepError μ h g = fun n : ℕ ↦ (ℙstream μ h).real
      {ω | (ω n).2 ≠ g.predict n (streamPrefix n ω) (ω n).1} := by rfl

/-- Pointwise evaluation of `classStepError μ h g n`. -/
@[simp, grind =]
theorem classStepError_apply (g : ClassifierRule d) (n : ℕ) :
    classStepError μ h g n = (ℙstream μ h).real
      {ω | (ω n).2 ≠ g.predict n (streamPrefix n ω) (ω n).1} := by rfl

/-- Pointwise prediction probability `ℙ(g_n(x) = k)` at query point `x ∈ ℝ^d`. -/
@[nolint defsWithUnderscore]
noncomputable def classPredProb (g : ClassifierRule d) (n : ℕ) (k : Fin 2) (x : ℝ^d) : ℝ :=
  (ℙstream μ h).real {ω | g.predict n (streamPrefix n ω) x = k}

/-- Function-level definitional expansion of `classPredProb`. -/
theorem classPredProb_def (g : ClassifierRule d) (n : ℕ) (k : Fin 2) :
    classPredProb μ h g n k = fun x : ℝ^d ↦
      (ℙstream μ h).real {ω | g.predict n (streamPrefix n ω) x = k} := by rfl

/-- Pointwise evaluation of `classPredProb μ h g n k x`. -/
@[simp, grind =]
theorem classPredProb_apply (g : ClassifierRule d) (n : ℕ) (k : Fin 2) (x : ℝ^d) :
    classPredProb μ h g n k x =
      (ℙstream μ h).real {ω | g.predict n (streamPrefix n ω) x = k} := by rfl

/-- **Pointwise conditional classification error** `θ_n(x)` at query point `x ∈ ℝ^d`. -/
@[nolint defsWithUnderscore]
noncomputable def classPointwiseError (g : ClassifierRule d) (n : ℕ) (x : ℝ^d) : ℝ :=
  h n x * classPredProb μ h g n 0 x + (1 - h n x) * classPredProb μ h g n 1 x

/-- Function-level definitional expansion of `classPointwiseError`. -/
theorem classPointwiseError_def (g : ClassifierRule d) (n : ℕ) :
    classPointwiseError μ h g n = fun x : ℝ^d ↦
      h n x * classPredProb μ h g n 0 x + (1 - h n x) * classPredProb μ h g n 1 x := by rfl

/-- Pointwise evaluation of `classPointwiseError μ h g n x`. -/
theorem classPointwiseError_apply (g : ClassifierRule d) (n : ℕ) (x : ℝ^d) :
    classPointwiseError μ h g n x =
      h n x * classPredProb μ h g n 0 x + (1 - h n x) * classPredProb μ h g n 1 x := by rfl

/-- **Average classification error probability** `T_n := n⁻¹ ∑_{i < n} ε_i`. -/
@[nolint defsWithUnderscore]
noncomputable def classAvgError (g : ClassifierRule d) (n : ℕ) : ℝ :=
  inhomCesaroMean (classStepError μ h g) n

/-- Function-level definitional expansion of `classAvgError`. -/
theorem classAvgError_def (g : ClassifierRule d) :
    classAvgError μ h g = inhomCesaroMean (classStepError μ h g) := by rfl

/-- Pointwise evaluation of `classAvgError μ h g n`. -/
@[simp, grind =]
theorem classAvgError_apply (g : ClassifierRule d) (n : ℕ) :
    classAvgError μ h g n = inhomCesaroMean (classStepError μ h g) n := by rfl

/-- **Optimal asymptotic classification error infimum** `E^* := inf_{g_n} liminf_{n → ∞} T_n`. -/
@[nolint defsWithUnderscore]
noncomputable def optimalClassErrorInf : ℝ :=
  ⨅ g : ClassifierRule d, liminf (classAvgError μ h g) atTop

/-- Definitional expansion of `optimalClassErrorInf`. -/
theorem optimalClassErrorInf_def :
    optimalClassErrorInf μ h = ⨅ g : ClassifierRule d, liminf (classAvgError μ h g) atTop := by rfl

/-- **Universal asymptotic classification error infimum** `U^* := inf_{u_n} limsup_{n → ∞} T_n`.
-/
@[nolint defsWithUnderscore]
noncomputable def universalClassErrorInf : ℝ :=
  ⨅ u : ClassifierRule d, limsup (classAvgError μ h u) atTop

/-- Definitional expansion of `universalClassErrorInf`. -/
theorem universalClassErrorInf_def :
    universalClassErrorInf μ h =
      ⨅ u : ClassifierRule d, limsup (classAvgError μ h u) atTop := by rfl

/-- **Universally consistent classification rule**: a classification rule
`u` is universally consistent if `limsup_{n → ∞} T_n = U^*`. -/
@[nolint defsWithUnderscore]
def IsUniversallyConsistentClassifier (u : ClassifierRule d) : Prop :=
  limsup (classAvgError μ h u) atTop = universalClassErrorInf μ h

/-- Definitional expansion of `IsUniversallyConsistentClassifier`. -/
theorem isUniversallyConsistentClassifier_def (u : ClassifierRule d) :
    IsUniversallyConsistentClassifier μ h u =
      (limsup (classAvgError μ h u) atTop = universalClassErrorInf μ h) := by rfl

/-- Logical equivalence unfolding `IsUniversallyConsistentClassifier`. -/
@[simp, grind =]
theorem isUniversallyConsistentClassifier_iff {u : ClassifierRule d} :
    IsUniversallyConsistentClassifier μ h u ↔
      limsup (classAvgError μ h u) atTop = universalClassErrorInf μ h :=
  Iff.rfl

/-- **Bayes classification error** `L^* := ∫ x, min(h(x), 1 - h(x)) ∂μ`. -/
@[nolint defsWithUnderscore]
noncomputable def bayesClassError (hLim : ℝ^d → ℝ) : ℝ :=
  ∫ x, min (hLim x) (1 - hLim x) ∂μ

/-- Definitional expansion of `bayesClassError`. -/
theorem bayesClassError_def (hLim : ℝ^d → ℝ) :
    bayesClassError μ hLim = ∫ x, min (hLim x) (1 - hLim x) ∂μ := by rfl

/-- Algebraic identity `min a (1 - a) = 1 / 2 - |a - 1 / 2|`. -/
theorem min_self_one_sub_eq_half_sub_abs (a : ℝ) :
    min a (1 - a) = 1 / 2 - |a - 1 / 2| := by
  rcases le_total a (1 / 2) with hle | hge
  · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

/-- Centered-margin representation `L^* = 1 / 2 - ∫ x, |hLim x - 1 / 2| ∂μ`. -/
theorem bayesClassError_eq_half_sub_integral_abs [IsProbabilityMeasure μ]
    {hLim : ℝ^d → ℝ} (hhLim_meas : Measurable hLim) (hhLim_mem : ∀ x, hLim x ∈ Icc (0 : ℝ) 1) :
    bayesClassError μ hLim = 1 / 2 - ∫ x, |hLim x - 1 / 2| ∂μ := by
  rw [bayesClassError_def]; simp_rw [min_self_one_sub_eq_half_sub_abs]
  have hint : Integrable (fun x ↦ |hLim x - 1 / 2|) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [norm_eq_abs, abs_abs]
      exact abs_le.mpr ⟨by linarith [(hhLim_mem x).1], by linarith [(hhLim_mem x).2]⟩)
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- The Bayes classification error `bayesClassError μ hLim` lies in `[0, 1 / 2]`. -/
theorem bayesClassError_mem_Icc [IsProbabilityMeasure μ]
    {hLim : ℝ^d → ℝ} (hhLim_meas : Measurable hLim) (hhLim_mem : ∀ x, hLim x ∈ Icc (0 : ℝ) 1) :
    bayesClassError μ hLim ∈ Icc (0 : ℝ) (1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [bayesClassError_def]
    exact integral_nonneg fun x ↦ le_min (hhLim_mem x).1 (sub_nonneg.mpr (hhLim_mem x).2)
  · rw [bayesClassError_eq_half_sub_integral_abs μ hhLim_meas hhLim_mem]
    have hnn : 0 ≤ ∫ x, |hLim x - 1 / 2| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
    linarith

/-- **The Bayes classification rule**: outputs `1` if `1 / 2 < h x` and `0` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def bayesClassifierRule {h : ℝ^d → ℝ} (hh : Measurable h) : ClassifierRule d where
  predict _ _ x := if 1 / 2 < h x then 1 else 0
  measurable_predict _ := Measurable.ite
    (measurableSet_lt measurable_const (hh.comp measurable_snd)) measurable_const measurable_const

/-- Pointwise evaluation of `(bayesClassifierRule hh).predict n u x`. -/
@[simp, grind =]
theorem bayesClassifierRule_predict {h : ℝ^d → ℝ} (hh : Measurable h) (n : ℕ)
    (u : Fin n → ℝ^d × Fin 2) (x : ℝ^d) :
    (bayesClassifierRule hh).predict n u x = if 1 / 2 < h x then 1 else 0 := by rfl

/-- For an i.i.d. label stream with conditional probability `h`, the Bayes classifier achieves
step classification error `bayesClassError μ h` at every step `n`. -/
theorem classStepError_bayesClassifierRule_eq_bayesClassError [IsProbabilityMeasure μ]
    {h : ℝ^d → ℝ} (hh_meas : Measurable h) (hh_mem : ∀ x, h x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    classStepError μ (fun _ ↦ h) (bayesClassifierRule hh_meas) n = bayesClassError μ h := by
  let s : Set (ℝ^d × Fin 2) := {z | z.2 ≠ if 1 / 2 < h z.1 then 1 else 0}
  have hs : MeasurableSet s := (measurableSet_eq_fun measurable_snd (Measurable.ite
    (measurableSet_lt measurable_const (hh_meas.comp measurable_fst))
    measurable_const measurable_const)).compl
  have hmp := measurePreserving_eval_inhomDataStreamMeasure μ (fun _ ↦ hh_meas) (fun _ ↦ hh_mem) n
  have := isProbabilityMeasure_inhomLabelJointMeasure μ hh_meas hh_mem
  rw [classStepError_apply]
  change (ℙstream μ (fun _ ↦ h)).real ((fun ω ↦ ω n) ⁻¹' s) = bayesClassError μ h
  rw [hmp.measureReal_preimage hs.nullMeasurableSet, ← integral_indicator_one hs,
    integral_inhomLabelJointMeasure μ hh_meas hh_mem (F := s.indicator (1 : ℝ^d × Fin 2 → ℝ))
      (measurable_const.indicator hs) ⟨1, fun z ↦ by by_cases hz : z ∈ s <;> simp [hz]⟩,
    bayesClassError_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; by_cases hx : 1 / 2 < h x
  · rw [Set.indicator_of_mem (by simp [s]; linarith : (x, (0 : Fin 2)) ∈ s),
      Set.indicator_of_notMem (by simp [s]; linarith : (x, (1 : Fin 2)) ∉ s),
      min_eq_right (by linarith : 1 - h x ≤ h x)]; simp
  · rw [Set.indicator_of_notMem (by simp [s]; linarith : (x, (0 : Fin 2)) ∉ s),
      Set.indicator_of_mem (by simp [s]; linarith : (x, (1 : Fin 2)) ∈ s),
      min_eq_left (by linarith : h x ≤ 1 - h x)]; simp

section WithProbAndBoundedH

variable [IsProbabilityMeasure μ] {h : ℕ → ℝ^d → ℝ}
  (hh_meas : ∀ i, Measurable (h i)) (hh_mem : ∀ i x, h i x ∈ Icc (0 : ℝ) 1)
include hh_meas hh_mem

/-- Measurability of `x ↦ classPredProb μ h g n k x`. -/
@[fun_prop]
theorem measurable_classPredProb (g : ClassifierRule d) (n : ℕ) (k : Fin 2) :
    Measurable (classPredProb μ h g n k) := by
  have := isProbabilityMeasure_inhomDataStreamMeasure μ hh_meas hh_mem
  have : IsProbabilityMeasure ((ℙstream μ h).map (streamPrefix n)) :=
    ⟨by rw [Measure.map_apply (measurable_streamPrefix n) MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hs : MeasurableSet {p : (Fin n → ℝ^d × Fin 2) × ℝ^d | g.predict n p.1 p.2 = k} :=
    (g.measurable_predict n) (measurableSet_singleton k)
  have h_eq : classPredProb μ h g n k = fun x ↦ ((ℙstream μ h).map (streamPrefix n)).real
      ((fun u ↦ (u, x)) ⁻¹' {p | g.predict n p.1 p.2 = k}) := by
    ext x; rw [classPredProb_apply,
      map_measureReal_apply (measurable_streamPrefix n) (measurable_prodMk_right hs)]; rfl
  rw [h_eq]; exact (measurable_measure_prodMk_right hs).ennreal_toReal

/-- `classPredProb μ h g n k x` lies in `[0, 1]`. -/
theorem classPredProb_mem_Icc (g : ClassifierRule d) (n : ℕ) (k : Fin 2) (x : ℝ^d) :
    classPredProb μ h g n k x ∈ Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_inhomDataStreamMeasure μ hh_meas hh_mem
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Binary prediction probabilities sum to `1`: `ℙ(g_n(x) = 0) + ℙ(g_n(x) = 1) = 1`. -/
theorem classPredProb_zero_add_one (g : ClassifierRule d) (n : ℕ) (x : ℝ^d) :
    classPredProb μ h g n 0 x + classPredProb μ h g n 1 x = 1 := by
  have := isProbabilityMeasure_inhomDataStreamMeasure μ hh_meas hh_mem
  have hs1 : MeasurableSet {ω | g.predict n (streamPrefix n ω) x = (1 : Fin 2)} :=
    ((g.measurable_predict_left n x).comp (measurable_streamPrefix n)) (measurableSet_singleton 1)
  have hdisj : Disjoint {ω | g.predict n (streamPrefix n ω) x = (0 : Fin 2)}
      {ω | g.predict n (streamPrefix n ω) x = (1 : Fin 2)} :=
    Set.disjoint_left.mpr fun _ h0 h1 ↦ Fin.zero_ne_one (h0.symm.trans h1)
  have hunion : {ω | g.predict n (streamPrefix n ω) x = (0 : Fin 2)} ∪
      {ω | g.predict n (streamPrefix n ω) x = (1 : Fin 2)} = Set.univ := by
    ext ω; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
    exact Fin.exists_fin_two.mp ⟨g.predict n (streamPrefix n ω) x, rfl⟩
  rw [classPredProb_apply, classPredProb_apply, ← measureReal_union hdisj hs1, hunion,
    probReal_univ]

/-- Measurability of the pointwise conditional error `x ↦ classPointwiseError μ h g n x`. -/
@[fun_prop]
theorem measurable_classPointwiseError (g : ClassifierRule d) (n : ℕ) :
    Measurable (classPointwiseError μ h g n) :=
  ((hh_meas n).mul (measurable_classPredProb μ hh_meas hh_mem g n 0)).add
    ((measurable_const.sub (hh_meas n)).mul (measurable_classPredProb μ hh_meas hh_mem g n 1))

/-- Pointwise Bayes optimality lower bound `min(h_n(x), 1 - h_n(x)) ≤ θ_n(x)`. -/
theorem min_le_classPointwiseError (g : ClassifierRule d) (n : ℕ) (x : ℝ^d) :
    min (h n x) (1 - h n x) ≤ classPointwiseError μ h g n x := by
  have hp0 := (classPredProb_mem_Icc μ hh_meas hh_mem g n 0 x).1
  have hp1 := (classPredProb_mem_Icc μ hh_meas hh_mem g n 1 x).1
  have hsum := classPredProb_zero_add_one μ hh_meas hh_mem g n x; rw [classPointwiseError_apply]
  nlinarith [min_le_left (h n x) (1 - h n x), min_le_right (h n x) (1 - h n x)]

/-- `classPointwiseError μ h g n x` lies in `[0, 1]`. -/
theorem classPointwiseError_mem_Icc (g : ClassifierRule d) (n : ℕ) (x : ℝ^d) :
    classPointwiseError μ h g n x ∈ Icc (0 : ℝ) 1 := by
  have hp0 := classPredProb_mem_Icc μ hh_meas hh_mem g n 0 x
  have hp1 := classPredProb_mem_Icc μ hh_meas hh_mem g n 1 x
  have hsum := classPredProb_zero_add_one μ hh_meas hh_mem g n x; have hhx := hh_mem n x
  rw [classPointwiseError_apply]
  exact ⟨by nlinarith [hp0.1, hp1.1, hhx.1, hhx.2], by nlinarith [hp0.1, hp1.1, hhx.1, hhx.2]⟩

/-- `classPointwiseError μ h g n` is `μ`-integrable. -/
theorem integrable_classPointwiseError (g : ClassifierRule d) (n : ℕ) :
    Integrable (classPointwiseError μ h g n) μ :=
  Integrable.of_mem_Icc 0 1
    (measurable_classPointwiseError μ hh_meas hh_mem g n).aemeasurable
    (ae_of_all _ (classPointwiseError_mem_Icc μ hh_meas hh_mem g n))

/-- **Misclassification decomposition of `classStepError`**: decomposition of `ε_n` into
false-negative and false-positive probabilities. -/
theorem classStepError_eq_add_misclass_probs (g : ClassifierRule d) (n : ℕ) :
    classStepError μ h g n = (ℙstream μ h).real
        {ω | (ω n).2 = 1 ∧ g.predict n (streamPrefix n ω) (ω n).1 = 0} + (ℙstream μ h).real
        {ω | (ω n).2 = 0 ∧ g.predict n (streamPrefix n ω) (ω n).1 = 1} := by
  have := isProbabilityMeasure_inhomDataStreamMeasure μ hh_meas hh_mem
  have hm_g : Measurable (fun ω : ℕ → ℝ^d × Fin 2 ↦ g.predict n (streamPrefix n ω) (ω n).1) :=
    (g.measurable_predict n).comp
      ((measurable_streamPrefix n).prodMk (measurable_fst.comp (measurable_pi_apply n)))
  have hs01 : MeasurableSet {ω : ℕ → ℝ^d × Fin 2 |
        (ω n).2 = 0 ∧ g.predict n (streamPrefix n ω) (ω n).1 = 1} :=
    ((by fun_prop : Measurable fun ω : ℕ → ℝ^d × Fin 2 ↦ (ω n).2) (measurableSet_singleton 0)).inter
      (hm_g (measurableSet_singleton 1))
  have hdisj : Disjoint {ω : ℕ → ℝ^d × Fin 2 |
        (ω n).2 = 1 ∧ g.predict n (streamPrefix n ω) (ω n).1 = 0} {ω : ℕ → ℝ^d × Fin 2 |
        (ω n).2 = 0 ∧ g.predict n (streamPrefix n ω) (ω n).1 = 1} :=
    Set.disjoint_left.mpr fun _ h1 h0 ↦ Fin.zero_ne_one (h0.1.symm.trans h1.1)
  have hunion : {ω : ℕ → ℝ^d × Fin 2 | (ω n).2 ≠ g.predict n (streamPrefix n ω) (ω n).1} =
      {ω | (ω n).2 = 1 ∧ g.predict n (streamPrefix n ω) (ω n).1 = 0} ∪
        {ω | (ω n).2 = 0 ∧ g.predict n (streamPrefix n ω) (ω n).1 = 1} := by
    ext ω; simp only [mem_ofPred_eq, mem_union]
    rcases Fin.exists_fin_two.mp ⟨(ω n).2, rfl⟩ with hy | hy <;>
      rcases Fin.exists_fin_two.mp ⟨g.predict n (streamPrefix n ω) (ω n).1, rfl⟩ with hg | hg <;>
      simp_all
  rw [classStepError_apply, hunion, measureReal_union hdisj hs01]

/-- **Integral representation of `classStepError`**: `ε_n = ∫ x, θ_n(x) ∂μ`. -/
theorem classStepError_eq_integral_classPointwiseError (g : ClassifierRule d) (n : ℕ) :
    classStepError μ h g n = ∫ x, classPointwiseError μ h g n x ∂μ := by
  let s : Set ((Fin n → ℝ^d × Fin 2) × (ℝ^d × Fin 2)) := {p | p.2.2 ≠ g.predict n p.1 p.2.1}
  have hs : MeasurableSet s := (measurableSet_eq_fun (measurable_snd.comp measurable_snd)
    ((g.measurable_predict n).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).compl
  rw [classStepError_apply]
  change (ℙstream μ h).real {ω | (streamPrefix n ω, ω n) ∈ s} =
    ∫ x, classPointwiseError μ h g n x ∂μ
  rw [inhomDataStreamMeasure_real_prefix_eval_eq_integral μ hh_meas hh_mem n hs]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have h0 : {ω : ℕ → ℝ^d × Fin 2 | (streamPrefix n ω, (x, (0 : Fin 2))) ∈ s} =
      {ω | g.predict n (streamPrefix n ω) x = 1} := by
    ext ω; dsimp only [s, mem_ofPred_eq]
    rcases Fin.exists_fin_two.mp ⟨g.predict n (streamPrefix n ω) x, rfl⟩ with hg | hg <;> simp [hg]
  have h1 : {ω : ℕ → ℝ^d × Fin 2 | (streamPrefix n ω, (x, (1 : Fin 2))) ∈ s} =
      {ω | g.predict n (streamPrefix n ω) x = 0} := by
    ext ω; dsimp only [s, mem_ofPred_eq]
    rcases Fin.exists_fin_two.mp ⟨g.predict n (streamPrefix n ω) x, rfl⟩ with hg | hg <;> simp [hg]
  dsimp only; rw [h0, h1, classPointwiseError_apply, classPredProb_apply, classPredProb_apply,
    add_comm]

/-- **Integral Cesàro representation of `classAvgError`**: `T_n = ∫ x, (n⁻¹ ∑_{i < n} θ_i(x))
∂μ`. -/
theorem classAvgError_eq_integral_inhomCesaroMean (g : ClassifierRule d) (n : ℕ) :
    classAvgError μ h g n =
      ∫ x, inhomCesaroMean (fun i ↦ classPointwiseError μ h g i x) n ∂μ := by
  rw [classAvgError_apply, inhomCesaroMean_apply]
  simp_rw [classStepError_eq_integral_classPointwiseError μ hh_meas hh_mem g, inhomCesaroMean_apply]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_classPointwiseError μ hh_meas hh_mem g i,
    ← integral_const_mul]

/-- `classStepError μ h g n` lies in `[0, 1]`. -/
theorem classStepError_mem_Icc (g : ClassifierRule d) (n : ℕ) :
    classStepError μ h g n ∈ Icc (0 : ℝ) 1 := by
  have := isProbabilityMeasure_inhomDataStreamMeasure μ hh_meas hh_mem
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- `classAvgError μ h g n` lies in `[0, 1]`. -/
theorem classAvgError_mem_Icc (g : ClassifierRule d) (n : ℕ) :
    classAvgError μ h g n ∈ Icc (0 : ℝ) 1 := by
  rw [classAvgError_apply]
  refine ⟨inhomCesaroMean_nonneg fun i _ ↦ (classStepError_mem_Icc μ hh_meas hh_mem g i).1, ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (inhomCesaroMean_le_of_forall_le fun i _ ↦
      (classStepError_mem_Icc μ hh_meas hh_mem g i).2).trans (inhomCesaroMean_const hn).le

/-- For every classifier `g`, `liminf_{n → ∞} T_n ≤ limsup_{n → ∞} T_n`. -/
theorem liminf_le_limsup_classAvgError (g : ClassifierRule d) :
    liminf (classAvgError μ h g) atTop ≤ limsup (classAvgError μ h g) atTop :=
  liminf_le_limsup
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦
      (classAvgError_mem_Icc μ hh_meas hh_mem g n).2)⟩
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦
      (classAvgError_mem_Icc μ hh_meas hh_mem g n).1)⟩

/-- Optimal error infimum is bounded above by universal error infimum: `E^* ≤ U^*`. -/
theorem optimalClassErrorInf_le_universalClassErrorInf :
    optimalClassErrorInf μ h ≤ universalClassErrorInf μ h := by
  rw [optimalClassErrorInf_def, universalClassErrorInf_def]
  have hbdd :
      BddBelow (Set.range fun g : ClassifierRule d ↦ liminf (classAvgError μ h g) atTop) :=
    ⟨0, by
      rintro _ ⟨g, rfl⟩
      exact le_liminf_of_le
        (IsBoundedUnder.isCoboundedUnder_ge ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦
          (classAvgError_mem_Icc μ hh_meas hh_mem g n).2)⟩)
        (Eventually.of_forall fun n ↦ (classAvgError_mem_Icc μ hh_meas hh_mem g n).1)⟩
  exact ciInf_mono hbdd fun g ↦ liminf_le_limsup_classAvgError μ hh_meas hh_mem g

end WithProbAndBoundedH

end ClassificationRulesAndErrorBounds

end Papers.arxiv_2404_02262
