module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Agliari, Domenico Luongo, Alberto
   Fachechi, "A spectral approach to Hebbian-like neural networks", arXiv:2401.16114,
   https://arxiv.org/abs/2401.16114, DOI: https://doi.org/10.1016/j.amc.2024.128689. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16114.LimitingSpectrum
public import Papers.arxiv_2401_16114.RetrievalDynamics

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure

/-!
# Generalization Attractiveness Moments and Joint Ensemble Non-Vacuity

Ground-truth generalization attractiveness on testing examples, finite-`N` testing-noise-averaged
trace moments, infinite-sample (`M → ∞`) strong-law limits, spectral-measure integral identities,
thermodynamic-limit (`N → ∞`) generalization moments across supervised and unsupervised dreaming
Hopfield networks, and a concrete joint probability-space non-vacuity theorem from Elena Agliari,
Alberto Fachechi, and Domenico Luongo, *A spectral approach to Hebbian-like neural networks*
(`arXiv:2401.16114v1`), proved under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2401_16114.testingExample`, `Papers.arxiv_2401_16114.testingAttractiveness`,
  `Papers.arxiv_2401_16114.testingAttractivenessMoment1`,
  `Papers.arxiv_2401_16114.testingAttractivenessMoment2`
* `Papers.arxiv_2401_16114.integral_testingAttractiveness_eq_trace`,
  `Papers.arxiv_2401_16114.integral_sq_testingAttractiveness_eq_trace`
* `Papers.arxiv_2401_16114.testingAttractivenessMoment1_supervisedLimit_eq_integral`,
  `Papers.arxiv_2401_16114.testingAttractivenessMoment2_supervisedLimit_eq_integral`,
  `Papers.arxiv_2401_16114.smul_sq_basicHebbianMatrix_eq_unsupervisedLimitHebbianMatrix_sub`,
  `Papers.arxiv_2401_16114.testingAttractivenessMoment1_unsupervisedLimit_eq_integral`,
  `Papers.arxiv_2401_16114.testingAttractivenessMoment2_unsupervisedLimit_eq_integral`
* `Papers.arxiv_2401_16114.ae_tendsto_supervisedGeneralizationMoment1`,
  `Papers.arxiv_2401_16114.ae_tendsto_supervisedGeneralizationMoment2`,
  `Papers.arxiv_2401_16114.ae_tendsto_unsupervisedGeneralizationMoment1`,
  `Papers.arxiv_2401_16114.ae_tendsto_unsupervisedGeneralizationMoment2`
* `Papers.arxiv_2401_16114.isThermodynamicLimit_half`,
  `Papers.arxiv_2401_16114.exists_joint_dreamingHopfield_probabilitySpace`

## Source correspondence
* `AFL_RMT_2023_AMC.tex` (`arXiv:2401.16114v1`):
  `\label{eq:examples_attract}` (lines 515–519), Proposition 3 (`\label{prop:un_sup}`, lines
  521–535), and Appendix E (`\label{app:E}`, lines 816–864).
-/

public section

namespace Papers.arxiv_2401_16114

open Filter MeasureTheory ProbabilityTheory Set Topology Unitary
open scoped ENNReal NNReal Matrix

/-! ### Testing-example ground-truth attractiveness -/

/-- Multiplicatively corrupted testing configuration `σ̄_j = χ_test j * ζ_μ j`. -/
def testingExample {N : ℕ} (ζ_μ χ_test : Fin N → ℝ) : Fin N → ℝ := fun j ↦ χ_test j * ζ_μ j
theorem testingExample_def {N : ℕ} (ζ_μ χ_test : Fin N → ℝ) :
    testingExample ζ_μ χ_test = fun j ↦ χ_test j * ζ_μ j := by rfl
@[simp] theorem testingExample_apply {N : ℕ} (ζ_μ χ_test : Fin N → ℝ) (j : Fin N) :
    testingExample ζ_μ χ_test j = χ_test j * ζ_μ j := by rfl

/-- Attractiveness `Δ_i(ζ^μ, σ̄)` of ground-truth archetype `ζ_μ` with respect to testing example
`testingExample ζ_μ χ_test` at neuron `i` under coupling matrix `J`. -/
noncomputable def testingAttractiveness {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (ζ_μ χ_test : Fin N → ℝ) (i : Fin N) : ℝ :=
  pairAttractiveness J ζ_μ (testingExample ζ_μ χ_test) i
theorem testingAttractiveness_def {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (ζ_μ χ_test : Fin N → ℝ) (i : Fin N) :
    testingAttractiveness J ζ_μ χ_test i =
      pairAttractiveness J ζ_μ (testingExample ζ_μ χ_test) i := by rfl

/-- Coordinate sum `testingAttractiveness J ζ_μ χ_test i = ∑ j, J i j * χ_test j * ζ_μ j *
ζ_μ i`. -/
theorem testingAttractiveness_eq_sum {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (ζ_μ χ_test : Fin N → ℝ) (i : Fin N) :
    testingAttractiveness J ζ_μ χ_test i = ∑ j : Fin N, J i j * χ_test j * ζ_μ j * ζ_μ i := by
  rw [testingAttractiveness_def, pairAttractiveness_def]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [testingExample_apply]; ring

/-- Coincidence of `testingAttractiveness` with `noisyAttractiveness` at noise vector `χ_test`. -/
theorem testingAttractiveness_eq_noisyAttractiveness {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (ζ_μ χ_test : Fin N → ℝ) (i : Fin N) :
    testingAttractiveness J ζ_μ χ_test i = noisyAttractiveness J ζ_μ χ_test i := by
  rw [testingAttractiveness_def, noisyAttractiveness_eq_pairAttractiveness, testingExample_def]

/-! ### Finite-`N` testing-noise-averaged moments and trace identities -/

private lemma integrable_sum_finset {Ω α : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) ν) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
private lemma integral_sum_finset {Ω α : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (s : Finset α) {f : α → Ω → ℝ} (hf : ∀ a ∈ s, Integrable (f a) ν) :
    ∫ ω, (∑ a ∈ s, f a ω) ∂ν = ∑ a ∈ s, ∫ ω, f a ω ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfs : ∀ b ∈ s, Integrable (f b) ν := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_sum_finset s hfs), ih hfs]
private lemma continuous_sum_finset {X α : Type*} [TopologicalSpace X] (s : Finset α)
    {f : α → X → ℝ} (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Finite-`N` testing-noise-averaged first moment `(r / P) * Tr(J * J^{0, ζ})`. -/
noncomputable def testingAttractivenessMoment1 {P N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) (r : ℝ) : ℝ :=
  (r / (P : ℝ)) * (J * basicHebbianMatrix ζ).trace
theorem testingAttractivenessMoment1_def {P N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) (r : ℝ) :
    testingAttractivenessMoment1 J ζ r = (r / (P : ℝ)) * (J * basicHebbianMatrix ζ).trace := by rfl

/-- Finite-`N` load-ratio form `(r / ((P / N) * N)) * Tr(J * J^{0, ζ})` when `0 < N`. -/
theorem testingAttractivenessMoment1_eq_div_ratio {P N : ℕ} (hN : 0 < N)
    (J : Matrix (Fin N) (Fin N) ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ) (r : ℝ) :
    testingAttractivenessMoment1 J ζ r =
      (r / (((P : ℝ) / (N : ℝ)) * (N : ℝ))) * (J * basicHebbianMatrix ζ).trace := by
  rw [testingAttractivenessMoment1_def, div_mul_cancel₀ _ (Nat.cast_pos.mpr hN).ne']

/-- Finite-`N` testing-noise-averaged second moment
`((1 - r^2) / N) * Tr(J^2) + (r^2 / P) * Tr(J^2 * J^{0, ζ})`. -/
noncomputable def testingAttractivenessMoment2 {P N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) (r : ℝ) : ℝ :=
  ((1 - r ^ 2) / (N : ℝ)) * (J ^ 2).trace + (r ^ 2 / (P : ℝ)) * (J ^ 2 * basicHebbianMatrix ζ).trace
theorem testingAttractivenessMoment2_def {P N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) (r : ℝ) :
    testingAttractivenessMoment2 J ζ r = ((1 - r ^ 2) / (N : ℝ)) * (J ^ 2).trace +
      (r ^ 2 / (P : ℝ)) * (J ^ 2 * basicHebbianMatrix ζ).trace := by rfl

/-- Expectation over i.i.d. biased Rademacher testing noise `χ_test ∼ Rad(r)^N` of the empirical
first moment `(1 / (N * P)) * ∑ μ, ∑ i, Δ_i(ζ^μ, σ̄)` equals `(r / P) * Tr(J * J^{0, ζ})`. -/
theorem integral_testingAttractiveness_eq_trace
    {Ω_test : Type*} [MeasurableSpace Ω_test] {ν_test : Measure Ω_test} {P N : ℕ}
    (J : Matrix (Fin N) (Fin N) ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ) {χ_test : Fin N → Ω_test → ℝ}
    {r : ℝ} (hχ_test : IsIIDBiasedRademacher χ_test r ν_test) :
    ∫ ω_t, ((1 / ((N : ℝ) * (P : ℝ))) * ∑ μ : Fin P, ∑ i : Fin N,
        testingAttractiveness J (ζ μ) (fun j ↦ χ_test j ω_t) i) ∂ν_test =
      (r / (P : ℝ)) * (J * basicHebbianMatrix ζ).trace := by
  obtain ⟨hr, _, hχ_law⟩ := isIIDBiasedRademacher_iff.mp hχ_test
  have hint_term : ∀ (μ : Fin P) (i j : Fin N),
      Integrable (fun ω_t ↦ J i j * χ_test j ω_t * ζ μ j * ζ μ i) ν_test := fun μ i j ↦ by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (integrable_of_hasLaw_biasedRademacherMeasure (hχ_law j)).const_mul (J i j * ζ μ j * ζ μ i)
  have hint_i : ∀ (μ : Fin P) (i : Fin N),
      Integrable (fun ω_t ↦ testingAttractiveness J (ζ μ) (fun j ↦ χ_test j ω_t) i) ν_test :=
    fun μ i ↦ by
      simp_rw [testingAttractiveness_eq_sum]
      exact integrable_sum_finset _ fun j _ ↦ hint_term μ i j
  rw [integral_const_mul,
    integral_sum_finset _ fun μ _ ↦ integrable_sum_finset _ fun i _ ↦ hint_i μ i,
    show (∑ μ : Fin P, ∫ ω_t, ∑ i : Fin N,
        testingAttractiveness J (ζ μ) (fun j ↦ χ_test j ω_t) i ∂ν_test) =
      ∑ μ : Fin P, ∑ i : Fin N, ∑ j : Fin N, J i j * r * ζ μ j * ζ μ i from
      Finset.sum_congr rfl fun μ _ ↦ by
        rw [integral_sum_finset _ fun i _ ↦ hint_i μ i]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [testingAttractiveness_eq_sum]; rw [integral_sum_finset _ fun j _ ↦ hint_term μ i j]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (fun ω_t ↦ J i j * χ_test j ω_t * ζ μ j * ζ μ i) =
            fun ω_t ↦ (J i j * ζ μ j * ζ μ i) * χ_test j ω_t from funext fun _ ↦ by ring,
          integral_const_mul, integral_of_hasLaw_biasedRademacherMeasure hr (hχ_law j)]; ring,
    Matrix.trace, Finset.mul_sum]
  simp only [Matrix.diag_apply, Matrix.mul_apply, basicHebbianMatrix_apply]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Identification of the expected empirical first moment with `testingAttractivenessMoment1`. -/
theorem integral_testingAttractiveness_eq_moment1
    {Ω_test : Type*} [MeasurableSpace Ω_test] {ν_test : Measure Ω_test} {P N : ℕ}
    (J : Matrix (Fin N) (Fin N) ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ) {χ_test : Fin N → Ω_test → ℝ}
    {r : ℝ} (hχ_test : IsIIDBiasedRademacher χ_test r ν_test) :
    ∫ ω_t, ((1 / ((N : ℝ) * (P : ℝ))) * ∑ μ : Fin P, ∑ i : Fin N,
        testingAttractiveness J (ζ μ) (fun j ↦ χ_test j ω_t) i) ∂ν_test =
      testingAttractivenessMoment1 J ζ r :=
  integral_testingAttractiveness_eq_trace J ζ hχ_test

private lemma integrable_and_integral_mul_testing_noise
    {Ω_test : Type*} [MeasurableSpace Ω_test] {ν_test : Measure Ω_test}
    [IsProbabilityMeasure ν_test] {N : ℕ} {χ_test : Fin N → Ω_test → ℝ} {r : ℝ}
    (hχ_test : IsIIDBiasedRademacher χ_test r ν_test) (j k : Fin N) :
    Integrable (fun ω_t ↦ χ_test j ω_t * χ_test k ω_t) ν_test ∧
      ∫ ω_t, χ_test j ω_t * χ_test k ω_t ∂ν_test = (if j = k then 1 - r ^ 2 else 0) + r ^ 2 := by
  obtain ⟨hr, hχ_ind, hχ_law⟩ := isIIDBiasedRademacher_iff.mp hχ_test
  refine ⟨Integrable.of_bound ((hχ_law j).aemeasurable.aestronglyMeasurable.mul
      (hχ_law k).aemeasurable.aestronglyMeasurable) 1 ?_, ?_⟩
  · filter_upwards [ae_abs_eq_one_of_hasLaw_biasedRademacherMeasure (hχ_law j),
      ae_abs_eq_one_of_hasLaw_biasedRademacherMeasure (hχ_law k)] with _ hj hk
    rw [Real.norm_eq_abs, abs_mul, hj, hk, mul_one]
  · by_cases hjk : j = k
    · subst hjk
      have hae : (fun ω_t ↦ χ_test j ω_t * χ_test j ω_t) =ᵐ[ν_test] fun _ ↦ (1 : ℝ) := by
        filter_upwards [ae_sq_eq_one_of_hasLaw_biasedRademacherMeasure (hχ_law j)] with _ hω
        simpa [sq] using hω
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, ite_eq_left rfl]; ring
    · rw [ite_eq_right hjk, zero_add, (hχ_ind.indepFun hjk).integral_fun_mul_eq_mul_integral
        (hχ_law j).aemeasurable.aestronglyMeasurable (hχ_law k).aemeasurable.aestronglyMeasurable,
        integral_of_hasLaw_biasedRademacherMeasure hr (hχ_law j),
        integral_of_hasLaw_biasedRademacherMeasure hr (hχ_law k), sq]

/-- Expectation over i.i.d. biased Rademacher testing noise `χ_test ∼ Rad(r)^N` of the empirical
second moment `(1 / (N * P)) * ∑ μ, ∑ i, Δ_i(ζ^μ, σ̄)^2` for symmetric coupling matrix `J`, binary
spin archetypes `ζ`, and `0 < P` equals
`((1 - r^2) / N) * Tr(J^2) + (r^2 / P) * Tr(J^2 * J^{0, ζ})`. -/
theorem integral_sq_testingAttractiveness_eq_trace
    {Ω_test : Type*} [MeasurableSpace Ω_test] {ν_test : Measure Ω_test}
    [IsProbabilityMeasure ν_test] {P N : ℕ} (hP : 0 < P) {J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : J.IsSymm) {ζ : Matrix (Fin P) (Fin N) ℝ} (hζ : ∀ μ, IsBinarySpin (ζ μ))
    {χ_test : Fin N → Ω_test → ℝ} {r : ℝ} (hχ_test : IsIIDBiasedRademacher χ_test r ν_test) :
    ∫ ω_t, ((1 / ((N : ℝ) * (P : ℝ))) * ∑ μ : Fin P, ∑ i : Fin N,
        (testingAttractiveness J (ζ μ) (fun j ↦ χ_test j ω_t) i) ^ 2) ∂ν_test =
      ((1 - r ^ 2) / (N : ℝ)) * (J ^ 2).trace +
        (r ^ 2 / (P : ℝ)) * (J ^ 2 * basicHebbianMatrix ζ).trace := by
  have hP0 : (P : ℝ) ≠ 0 := (Nat.cast_pos.mpr hP).ne'
  have hsym : ∀ i j : Fin N, J j i = J i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hJ i) j
  have hsq_expand : ∀ (μ : Fin P) (i : Fin N) (ω_t : Ω_test),
      (testingAttractiveness J (ζ μ) (fun j ↦ χ_test j ω_t) i) ^ 2 = ∑ j : Fin N, ∑ k : Fin N,
        (J i j * J i k * ζ μ j * ζ μ k) * (χ_test j ω_t * χ_test k ω_t) := fun μ i _ ↦ by
    rw [testingAttractiveness_eq_sum, ← Finset.sum_mul, mul_pow, (hζ μ).sq_eq_one i, mul_one,
      sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_jk : ∀ (μ : Fin P) (i j k : Fin N), Integrable
      (fun ω_t ↦ (J i j * J i k * ζ μ j * ζ μ k) * (χ_test j ω_t * χ_test k ω_t)) ν_test :=
    fun _ _ j k ↦ (integrable_and_integral_mul_testing_noise hχ_test j k).1.const_mul _
  have hint_i : ∀ (μ : Fin P) (i : Fin N), Integrable
      (fun ω_t ↦ (testingAttractiveness J (ζ μ) (fun j ↦ χ_test j ω_t) i) ^ 2) ν_test :=
    fun μ i ↦ by
      simp_rw [hsq_expand μ i]
      exact integrable_sum_finset _ fun j _ ↦ integrable_sum_finset _ fun k _ ↦ hint_jk μ i j k
  rw [integral_const_mul,
    integral_sum_finset _ fun μ _ ↦ integrable_sum_finset _ fun i _ ↦ hint_i μ i,
    show (∑ μ : Fin P, ∫ ω_t, ∑ i : Fin N,
        (testingAttractiveness J (ζ μ) (fun j ↦ χ_test j ω_t) i) ^ 2 ∂ν_test) =
      (∑ μ : Fin P, ∑ i : Fin N, ∑ j : Fin N, J i j * J i j * (1 - r ^ 2)) +
        ∑ μ : Fin P, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          J i j * J i k * ζ μ j * ζ μ k * r ^ 2 from by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [integral_sum_finset _ fun i _ ↦ hint_i μ i, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [hsq_expand μ i]
      rw [integral_sum_finset _ fun j _ ↦ integrable_sum_finset _ fun k _ ↦ hint_jk μ i j k,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [integral_sum_finset _ fun k _ ↦ hint_jk μ i j k]
      trans ((∑ k : Fin N, if j = k then J i j * J i k * ζ μ j * ζ μ k * (1 - r ^ 2) else 0) +
        ∑ k : Fin N, J i j * J i k * ζ μ j * ζ μ k * r ^ 2)
      · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, (integrable_and_integral_mul_testing_noise hχ_test j k).2]
        split_ifs <;> ring
      · congr 1; rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j)]
        linear_combination J i j * J i j * (1 - r ^ 2) * (hζ μ).mul_self_eq_one j,
    mul_add]; congr 1
  · have htr1 : (J ^ 2).trace = ∑ i : Fin N, ∑ j : Fin N, J i j * J i j := by
      rw [sq, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hsym i j]
    rw [htr1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [← Finset.sum_mul, one_div, div_eq_mul_inv, mul_inv]
    linear_combination
      ((N : ℝ)⁻¹ * (1 - r ^ 2) * ∑ i : Fin N, ∑ j : Fin N, J i j * J i j) * inv_mul_cancel₀ hP0
  · have htr2 : (J ^ 2 * basicHebbianMatrix ζ).trace = (1 / (N : ℝ)) *
        ∑ μ : Fin P, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, J i j * J i k * ζ μ j * ζ μ k := by
      rw [sq, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, basicHebbianMatrix_apply]
      trans (∑ j : Fin N, ∑ k : Fin N, ∑ i : Fin N, ∑ μ : Fin P,
        (1 / (N : ℝ)) * (J i j * J i k * ζ μ j * ζ μ k))
      · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hsym i j, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · trans (∑ μ : Fin P, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          (1 / (N : ℝ)) * (J i j * J i k * ζ μ j * ζ μ k))
        · refine (Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
          exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
            (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦
              (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm))
        · simp_rw [← Finset.mul_sum]
    have hpull : (∑ μ : Fin P, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        J i j * J i k * ζ μ j * ζ μ k * r ^ 2) = r ^ 2 *
        ∑ μ : Fin P, ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, J i j * J i k * ζ μ j * ζ μ k := by
      simp_rw [← Finset.sum_mul, mul_comm _ (r ^ 2)]
    rw [htr2, hpull]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Identification of the expected empirical second moment with `testingAttractivenessMoment2`. -/
theorem integral_sq_testingAttractiveness_eq_moment2
    {Ω_test : Type*} [MeasurableSpace Ω_test] {ν_test : Measure Ω_test}
    [IsProbabilityMeasure ν_test] {P N : ℕ} (hP : 0 < P) {J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : J.IsSymm) {ζ : Matrix (Fin P) (Fin N) ℝ} (hζ : ∀ μ, IsBinarySpin (ζ μ))
    {χ_test : Fin N → Ω_test → ℝ} {r : ℝ} (hχ_test : IsIIDBiasedRademacher χ_test r ν_test) :
    ∫ ω_t, ((1 / ((N : ℝ) * (P : ℝ))) * ∑ μ : Fin P, ∑ i : Fin N,
        (testingAttractiveness J (ζ μ) (fun j ↦ χ_test j ω_t) i) ^ 2) ∂ν_test =
      testingAttractivenessMoment2 J ζ r :=
  integral_sq_testingAttractiveness_eq_trace hP hJ hζ hχ_test

/-! ### Big-data (`M → ∞`) strong-law limits at finite `(N, P)` -/

private lemma continuous_trace_aux (N : ℕ) :
    Continuous (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M.trace) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact continuous_sum_finset _ fun i _ ↦ continuous_apply_apply i i
private lemma continuous_moment1_aux {P N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ) (r : ℝ) :
    Continuous (fun J : Matrix (Fin N) (Fin N) ℝ ↦ testingAttractivenessMoment1 J ζ r) :=
  continuous_const.mul ((continuous_trace_aux N).comp (continuous_id.mul continuous_const))
private lemma continuous_moment2_aux {P N : ℕ} (ζ : Matrix (Fin P) (Fin N) ℝ) (r : ℝ) :
    Continuous (fun J : Matrix (Fin N) (Fin N) ℝ ↦ testingAttractivenessMoment2 J ζ r) :=
  (continuous_const.mul ((continuous_trace_aux N).comp (continuous_pow 2))).add
    (continuous_const.mul ((continuous_trace_aux N).comp ((continuous_pow 2).mul continuous_const)))

/-- Almost-sure convergence of `testingAttractivenessMoment1` along `supervisedCouplingMatrix` as
`M → ∞` to its `supervisedLimitCouplingMatrix` value (`0 < N`, `0 ≤ t`). -/
theorem ae_tendsto_testingAttractivenessMoment1_supervised_atTop_sample
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {P N : ℕ} (hN : 0 < N)
    (ζ : Matrix (Fin P) (Fin N) ℝ) {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r t : ℝ}
    (hχ : IsIIDBiasedRademacher χ r ν) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun M : ℕ ↦ testingAttractivenessMoment1
        (supervisedCouplingMatrix ζ (noiseSlice (χ · ω) P M N) t) ζ r)
      atTop (𝓝 (testingAttractivenessMoment1 (supervisedLimitCouplingMatrix r ζ t) ζ r)) :=
  (ae_tendsto_supervisedCouplingMatrix hN ζ hχ ht).mono fun _ hω ↦
    ((continuous_moment1_aux ζ r).tendsto _).comp hω

/-- Almost-sure convergence of `testingAttractivenessMoment2` along `supervisedCouplingMatrix` as
`M → ∞` to its `supervisedLimitCouplingMatrix` value (`0 < N`, `0 ≤ t`). -/
theorem ae_tendsto_testingAttractivenessMoment2_supervised_atTop_sample
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {P N : ℕ} (hN : 0 < N)
    (ζ : Matrix (Fin P) (Fin N) ℝ) {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r t : ℝ}
    (hχ : IsIIDBiasedRademacher χ r ν) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun M : ℕ ↦ testingAttractivenessMoment2
        (supervisedCouplingMatrix ζ (noiseSlice (χ · ω) P M N) t) ζ r)
      atTop (𝓝 (testingAttractivenessMoment2 (supervisedLimitCouplingMatrix r ζ t) ζ r)) :=
  (ae_tendsto_supervisedCouplingMatrix hN ζ hχ ht).mono fun _ hω ↦
    ((continuous_moment2_aux ζ r).tendsto _).comp hω

/-- Almost-sure convergence of `testingAttractivenessMoment1` along `unsupervisedCouplingMatrix` as
`M → ∞` to its `unsupervisedLimitCouplingMatrix` value (`0 < N`, `0 ≤ t`). -/
theorem ae_tendsto_testingAttractivenessMoment1_unsupervised_atTop_sample
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {P N : ℕ}
    (hN : 0 < N) {ζ : Matrix (Fin P) (Fin N) ℝ} (hζ : ∀ μ, IsBinarySpin (ζ μ))
    {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r t : ℝ} (hχ : IsIIDBiasedRademacher χ r ν) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun M : ℕ ↦ testingAttractivenessMoment1
        (unsupervisedCouplingMatrix ζ (noiseSlice (χ · ω) P M N) t) ζ r)
      atTop (𝓝 (testingAttractivenessMoment1 (unsupervisedLimitCouplingMatrix r ζ t) ζ r)) :=
  (ae_tendsto_unsupervisedCouplingMatrix hN hζ hχ ht).mono fun _ hω ↦
    ((continuous_moment1_aux ζ r).tendsto _).comp hω

/-- Almost-sure convergence of `testingAttractivenessMoment2` along `unsupervisedCouplingMatrix` as
`M → ∞` to its `unsupervisedLimitCouplingMatrix` value (`0 < N`, `0 ≤ t`). -/
theorem ae_tendsto_testingAttractivenessMoment2_unsupervised_atTop_sample
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {P N : ℕ}
    (hN : 0 < N) {ζ : Matrix (Fin P) (Fin N) ℝ} (hζ : ∀ μ, IsBinarySpin (ζ μ))
    {χ : ℕ × ℕ × ℕ → Ω → ℝ} {r t : ℝ} (hχ : IsIIDBiasedRademacher χ r ν) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun M : ℕ ↦ testingAttractivenessMoment2
        (unsupervisedCouplingMatrix ζ (noiseSlice (χ · ω) P M N) t) ζ r)
      atTop (𝓝 (testingAttractivenessMoment2 (unsupervisedLimitCouplingMatrix r ζ t) ζ r)) :=
  (ae_tendsto_unsupervisedCouplingMatrix hN hζ hχ ht).mono fun _ hω ↦
    ((continuous_moment2_aux ζ r).tendsto _).comp hω

/-! ### Finite-`N` spectral-measure representations of infinite-sample moments -/

private lemma spectralMeasure_congr_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℝ} (hEq : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A.spectralMeasure hA = B.spectralMeasure hB := by subst hEq; rfl
private lemma trace_pow_eq_mul_integral_spectralMeasure {N : ℕ} [NeZero N]
    (B : Matrix (Fin N) (Fin N) ℝ) (hB : B.IsHermitian) (k : ℕ) :
    (B ^ k).trace = (N : ℝ) * ∫ lam, lam ^ k ∂(B.spectralMeasure hB : Measure ℝ) := by
  rw [Matrix.integral_pow_spectralMeasure B hB k, Fintype.card_fin, RCLike.re_to_real,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_pos.mpr (NeZero.pos N)).ne', one_mul]
private lemma trace_pow_mul_eq_mul_integral_spectralMeasure {N : ℕ} [NeZero N]
    {A B : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (hEq : B = (1 + t) • A * (1 + t • A)⁻¹) (hB : B.IsHermitian)
    (hSpec : (B.spectralMeasure hB : Measure ℝ) =
      (A.spectralMeasure hA.isHermitian : Measure ℝ).map (eigenvalueStream t)) (m : ℕ) :
    (B ^ m * A).trace =
      (N : ℝ) * ∫ lam, lam ^ (m + 1) / (1 + t * (1 - lam)) ∂(B.spectralMeasure hB : Measure ℝ) := by
  set hH := hA.isHermitian; set U := hH.eigenvectorUnitary; set d := hH.eigenvalues
  have hden : ∀ i : Fin N, 1 + t * d i ≠ 0 := fun i ↦ by
    have := hA.eigenvalues_nonneg i; positivity
  have h1 : (1 : Matrix (Fin N) (Fin N) ℝ) + t • A =
      conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ 1 + t * d i) := by
    rw [show (1 : Matrix (Fin N) (Fin N) ℝ) + t • A = 1 - (-t) • A by simp [sub_eq_add_neg]]
    simpa [d, neg_mul, sub_eq_add_neg] using hH.one_sub_smul_eq_conjStarAlgAut_diagonal (-t)
  have hA_diag : A = conjStarAlgAut ℝ _ U (Matrix.diagonal d) := by
    simpa [d] using hH.spectral_theorem
  have hB_diag : B = conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ eigenvalueStream t (d i)) := by
    rw [hEq, h1, show (conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ 1 + t * d i))⁻¹ =
        conjStarAlgAut ℝ _ U (Matrix.diagonal fun i ↦ (1 + t * d i)⁻¹) from
      Matrix.inv_eq_right_inv (by
        rw [← map_mul]; convert map_one (conjStarAlgAut ℝ _ U)
        ext i j; by_cases hij : i = j
        · subst hij; simp [mul_inv_cancel₀ (hden i)]
        · simp [hij])]
    conv_lhs => enter [1, 2]; rw [hA_diag]
    rw [← map_smul, ← map_mul]; congr 1; ext i j
    by_cases hij : i = j <;> simp [hij, eigenvalueStream_def, div_eq_mul_inv, mul_assoc]
  have hBA_diag : B ^ m * A = conjStarAlgAut ℝ _ U
      (Matrix.diagonal fun i ↦ eigenvalueStream t (d i) ^ m * d i) := by
    rw [hB_diag]; conv_lhs => enter [2]; rw [hA_diag]
    rw [← map_pow, ← map_mul]; congr 1
    ext i j; by_cases hij : i = j <;> simp [hij, Matrix.diagonal_pow]
  have hf_meas : Measurable (fun lam : ℝ ↦ lam ^ (m + 1) / (1 + t * (1 - lam))) := by fun_prop
  rw [hSpec, integral_map (measurable_eigenvalueStream t).aemeasurable hf_meas.aestronglyMeasurable,
    Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_pos.mpr (NeZero.pos N)).ne', one_mul, hBA_diag, conjStarAlgAut_apply,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem U.2, Matrix.one_mul,
    Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinv := eigenvalueStreamInv_eigenvalueStream (by positivity : (1 + t : ℝ) ≠ 0) (hden i)
  rw [eigenvalueStreamInv_def] at hinv; rw [pow_succ, mul_div_assoc, hinv]
private lemma posSemidef_supervisedLimitHebbian {P N : ℕ} (r : ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) : (supervisedLimitHebbianMatrix r ζ).PosSemidef := by
  rw [supervisedLimitHebbianMatrix_def, basicHebbianMatrix_def]
  exact (posSemidef_hebbianCouplingMatrix (Nat.cast_nonneg N) ζ).smul (sq_nonneg r)
private lemma spectralMeasure_supervisedLimitCoupling_eq_map {P N : ℕ} [NeZero N] (r : ℝ)
    (ζ : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((supervisedLimitCouplingMatrix r ζ t).spectralMeasure
      (isHermitian_supervisedLimitCouplingMatrix r ζ t) : Measure ℝ) =
      ((supervisedLimitHebbianMatrix r ζ).spectralMeasure
        (posSemidef_supervisedLimitHebbian r ζ).isHermitian : Measure ℝ).map
        (eigenvalueStream t) := by
  have h0_eq : hebbianCouplingMatrix (N : ℝ) (r • ζ) = supervisedLimitHebbianMatrix r ζ := by
    rw [← dreamingCouplingMatrix_zero, ← supervisedLimitCouplingMatrix_def,
      supervisedLimitCouplingMatrix_zero]
  rw [spectralMeasure_congr_eq (supervisedLimitCouplingMatrix_def r ζ t) _
      (isHermitian_dreamingCouplingMatrix (N : ℝ) (r • ζ) t),
    spectralMeasure_dreamingCouplingMatrix (Nat.cast_pos.mpr (NeZero.pos N)) ht (r • ζ),
    spectralMeasure_congr_eq h0_eq _ (posSemidef_supervisedLimitHebbian r ζ).isHermitian]
private lemma spectralMeasure_unsupervisedLimitCoupling_eq_map {P N : ℕ} [NeZero N] {r : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (ζ : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((unsupervisedLimitCouplingMatrix r ζ t).spectralMeasure
      (isHermitian_unsupervisedLimitCouplingMatrix hr ζ ht) : Measure ℝ) =
      ((unsupervisedLimitHebbianMatrix r ζ).spectralMeasure
        (posSemidef_unsupervisedLimitHebbianMatrix hr ζ).isHermitian : Measure ℝ).map
        (eigenvalueStream t) := by
  rw [spectralMeasure_unsupervisedLimitCouplingMatrix hr ζ ht,
    spectralMeasure_congr_eq rfl (isHermitian_unsupervisedLimitHebbianMatrix r ζ)
      (posSemidef_unsupervisedLimitHebbianMatrix hr ζ).isHermitian]

/-- Finite-`N` spectral-measure representation of `testingAttractivenessMoment1` for
`supervisedLimitCouplingMatrix r ζ t` (`[NeZero N]`, `0 < P`, `r ≠ 0`, `0 ≤ t`). -/
theorem testingAttractivenessMoment1_supervisedLimit_eq_integral
    {P N : ℕ} [NeZero N] (hP : 0 < P) {r : ℝ} (hr0 : r ≠ 0)
    (ζ : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    testingAttractivenessMoment1 (supervisedLimitCouplingMatrix r ζ t) ζ r =
      (1 / (((P : ℝ) / (N : ℝ)) * r)) * ∫ lam, lam ^ 2 / (1 + t * (1 - lam))
        ∂((supervisedLimitCouplingMatrix r ζ t).spectralMeasure
          (isHermitian_supervisedLimitCouplingMatrix r ζ t) : Measure ℝ) := by
  have htr := trace_pow_mul_eq_mul_integral_spectralMeasure (posSemidef_supervisedLimitHebbian r ζ)
    ht (supervisedLimitCouplingMatrix_eq (NeZero.pos N) r ζ ht)
    (isHermitian_supervisedLimitCouplingMatrix r ζ t)
    (spectralMeasure_supervisedLimitCoupling_eq_map r ζ ht) 1
  rw [pow_one] at htr
  have hscale : (supervisedLimitCouplingMatrix r ζ t * supervisedLimitHebbianMatrix r ζ).trace =
      r ^ 2 * (supervisedLimitCouplingMatrix r ζ t * basicHebbianMatrix ζ).trace := by
    rw [supervisedLimitHebbianMatrix_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [testingAttractivenessMoment1_def, show
      (supervisedLimitCouplingMatrix r ζ t * basicHebbianMatrix ζ).trace = (1 / r ^ 2) *
        (supervisedLimitCouplingMatrix r ζ t * supervisedLimitHebbianMatrix r ζ).trace by
    rw [hscale]; field_simp [hr0], htr]
  field_simp [(Nat.cast_pos.mpr (NeZero.pos N)).ne', (Nat.cast_pos.mpr hP).ne', hr0]

/-- Finite-`N` spectral-measure representation of `testingAttractivenessMoment2` for
`supervisedLimitCouplingMatrix r ζ t` (`[NeZero N]`, `0 < P`, `0 ≤ t`). -/
theorem testingAttractivenessMoment2_supervisedLimit_eq_integral
    {P N : ℕ} [NeZero N] (hP : 0 < P) (r : ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    testingAttractivenessMoment2 (supervisedLimitCouplingMatrix r ζ t) ζ r =
      (1 - r ^ 2) * ∫ lam, lam ^ 2 ∂((supervisedLimitCouplingMatrix r ζ t).spectralMeasure
          (isHermitian_supervisedLimitCouplingMatrix r ζ t) : Measure ℝ) +
        (1 / ((P : ℝ) / (N : ℝ))) * ∫ lam, lam ^ 3 / (1 + t * (1 - lam))
          ∂((supervisedLimitCouplingMatrix r ζ t).spectralMeasure
            (isHermitian_supervisedLimitCouplingMatrix r ζ t) : Measure ℝ) := by
  have htr2 := trace_pow_eq_mul_integral_spectralMeasure (supervisedLimitCouplingMatrix r ζ t)
    (isHermitian_supervisedLimitCouplingMatrix r ζ t) 2
  have htr3 := trace_pow_mul_eq_mul_integral_spectralMeasure (posSemidef_supervisedLimitHebbian r ζ)
    ht (supervisedLimitCouplingMatrix_eq (NeZero.pos N) r ζ ht)
    (isHermitian_supervisedLimitCouplingMatrix r ζ t)
    (spectralMeasure_supervisedLimitCoupling_eq_map r ζ ht) 2
  have hscale : r ^ 2 * (supervisedLimitCouplingMatrix r ζ t ^ 2 * basicHebbianMatrix ζ).trace =
      (supervisedLimitCouplingMatrix r ζ t ^ 2 * supervisedLimitHebbianMatrix r ζ).trace := by
    rw [supervisedLimitHebbianMatrix_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [testingAttractivenessMoment2_def, htr2, show (r ^ 2 / (P : ℝ)) *
      (supervisedLimitCouplingMatrix r ζ t ^ 2 * basicHebbianMatrix ζ).trace = (1 / (P : ℝ)) *
      (r ^ 2 * (supervisedLimitCouplingMatrix r ζ t ^ 2 * basicHebbianMatrix ζ).trace) by ring,
    hscale, htr3]
  field_simp [(Nat.cast_pos.mpr (NeZero.pos N)).ne', (Nat.cast_pos.mpr hP).ne']

/-- Algebraic relation `r^2 • J^{0, ζ} = J^{u, 0}_∞ - ((P / N) * (1 - r^2)) • 1`. -/
theorem smul_sq_basicHebbianMatrix_eq_unsupervisedLimitHebbianMatrix_sub
    {P N : ℕ} (r : ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ) :
    r ^ 2 • basicHebbianMatrix ζ = unsupervisedLimitHebbianMatrix r ζ -
      ((P : ℝ) / (N : ℝ) * (1 - r ^ 2)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  rw [unsupervisedLimitHebbianMatrix_def, add_sub_cancel_left]

private lemma mul_sq_trace_basicHebbian_unsupervised {P N : ℕ} (r : ℝ)
    (M : Matrix (Fin N) (Fin N) ℝ) (ζ : Matrix (Fin P) (Fin N) ℝ) :
    r ^ 2 * (M * basicHebbianMatrix ζ).trace =
      (M * unsupervisedLimitHebbianMatrix r ζ).trace -
        ((P : ℝ) / (N : ℝ) * (1 - r ^ 2)) * M.trace := by
  have h := congrArg (fun X ↦ (M * X).trace)
    (smul_sq_basicHebbianMatrix_eq_unsupervisedLimitHebbianMatrix_sub r ζ)
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at h
  exact h

/-- Finite-`N` spectral-measure representation of `testingAttractivenessMoment1` for
`unsupervisedLimitCouplingMatrix r ζ t` (`[NeZero N]`, `0 < P`, `r ∈ [-1, 1]`, `r ≠ 0`, `0 ≤ t`). -/
theorem testingAttractivenessMoment1_unsupervisedLimit_eq_integral
    {P N : ℕ} [NeZero N] (hP : 0 < P) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hr0 : r ≠ 0)
    (ζ : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    testingAttractivenessMoment1 (unsupervisedLimitCouplingMatrix r ζ t) ζ r =
      (1 / (((P : ℝ) / (N : ℝ)) * r)) * ∫ lam, lam ^ 2 / (1 + t * (1 - lam))
          ∂((unsupervisedLimitCouplingMatrix r ζ t).spectralMeasure
            (isHermitian_unsupervisedLimitCouplingMatrix hr ζ ht) : Measure ℝ) -
        ((1 - r ^ 2) / r) * ∫ lam, lam ∂((unsupervisedLimitCouplingMatrix r ζ t).spectralMeasure
          (isHermitian_unsupervisedLimitCouplingMatrix hr ζ ht) : Measure ℝ) := by
  have htr1 := trace_pow_eq_mul_integral_spectralMeasure (unsupervisedLimitCouplingMatrix r ζ t)
    (isHermitian_unsupervisedLimitCouplingMatrix hr ζ ht) 1
  simp only [pow_one] at htr1
  have htr2 := trace_pow_mul_eq_mul_integral_spectralMeasure
    (posSemidef_unsupervisedLimitHebbianMatrix hr ζ) ht (unsupervisedLimitCouplingMatrix_def r ζ t)
    (isHermitian_unsupervisedLimitCouplingMatrix hr ζ ht)
    (spectralMeasure_unsupervisedLimitCoupling_eq_map hr ζ ht) 1
  rw [pow_one] at htr2
  have hbase : (unsupervisedLimitCouplingMatrix r ζ t * basicHebbianMatrix ζ).trace = (1 / r ^ 2) *
      ((unsupervisedLimitCouplingMatrix r ζ t * unsupervisedLimitHebbianMatrix r ζ).trace -
        ((P : ℝ) / (N : ℝ) * (1 - r ^ 2)) * (unsupervisedLimitCouplingMatrix r ζ t).trace) := by
    rw [← mul_sq_trace_basicHebbian_unsupervised r (unsupervisedLimitCouplingMatrix r ζ t) ζ]
    field_simp [hr0]
  rw [testingAttractivenessMoment1_def, hbase, htr1, htr2]
  field_simp [(Nat.cast_pos.mpr (NeZero.pos N)).ne', (Nat.cast_pos.mpr hP).ne', hr0]

/-- Finite-`N` spectral-measure representation of `testingAttractivenessMoment2` for
`unsupervisedLimitCouplingMatrix r ζ t` (`[NeZero N]`, `0 < P`, `r ∈ [-1, 1]`, `0 ≤ t`), featuring
exact cancellation of `(1 - r^2) * Tr(J(t)^2)`. -/
theorem testingAttractivenessMoment2_unsupervisedLimit_eq_integral
    {P N : ℕ} [NeZero N] (hP : 0 < P) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1)
    (ζ : Matrix (Fin P) (Fin N) ℝ) {t : ℝ} (ht : 0 ≤ t) :
    testingAttractivenessMoment2 (unsupervisedLimitCouplingMatrix r ζ t) ζ r =
      (1 / ((P : ℝ) / (N : ℝ))) * ∫ lam, lam ^ 3 / (1 + t * (1 - lam))
        ∂((unsupervisedLimitCouplingMatrix r ζ t).spectralMeasure
          (isHermitian_unsupervisedLimitCouplingMatrix hr ζ ht) : Measure ℝ) := by
  have htr3 := trace_pow_mul_eq_mul_integral_spectralMeasure
    (posSemidef_unsupervisedLimitHebbianMatrix hr ζ) ht (unsupervisedLimitCouplingMatrix_def r ζ t)
    (isHermitian_unsupervisedLimitCouplingMatrix hr ζ ht)
    (spectralMeasure_unsupervisedLimitCoupling_eq_map hr ζ ht) 2
  rw [testingAttractivenessMoment2_def, show (r ^ 2 / (P : ℝ)) *
      (unsupervisedLimitCouplingMatrix r ζ t ^ 2 * basicHebbianMatrix ζ).trace = (1 / (P : ℝ)) *
      (r ^ 2 * (unsupervisedLimitCouplingMatrix r ζ t ^ 2 * basicHebbianMatrix ζ).trace) by ring,
    mul_sq_trace_basicHebbian_unsupervised r (unsupervisedLimitCouplingMatrix r ζ t ^ 2) ζ, htr3]
  field_simp [(Nat.cast_pos.mpr (NeZero.pos N)).ne', (Nat.cast_pos.mpr hP).ne']; ring

/-! ### Thermodynamic-limit generalization moments -/

private lemma tendsto_pnat_val_atTop_aux : Tendsto (fun N : ℕ+ ↦ (N : ℕ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 1, by positivity⟩, fun _ hN ↦ (le_max_left b 1).trans hN⟩
private lemma continuousOn_streamed_pow (t : ℝ) (k : ℕ) :
    ContinuousOn (fun lam : ℝ ↦ lam ^ k / (1 + t * (1 - lam)))
      {lam : ℝ | 0 ≤ lam ∧ 0 < 1 + t * (1 - lam)} :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun _ hlam ↦ hlam.2.ne'
private lemma tendsto_inv_ratio_mul {P : ℕ → ℕ} {α r : ℝ} (hTDL : IsThermodynamicLimit P α)
    (hr0 : r ≠ 0) :
    Tendsto (fun N : ℕ+ ↦ 1 / (((P N : ℝ) / (N : ℝ)) * r)) atTop (𝓝 (1 / (α * r))) :=
  tendsto_const_nhds.div ((hTDL.tendsto_ratio.comp tendsto_pnat_val_atTop_aux).mul_const r)
    (mul_ne_zero hTDL.alpha_pos.ne' hr0)
private lemma tendsto_inv_ratio {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α) :
    Tendsto (fun N : ℕ+ ↦ 1 / ((P N : ℝ) / (N : ℝ))) atTop (𝓝 (1 / α)) :=
  tendsto_const_nhds.div (hTDL.tendsto_ratio.comp tendsto_pnat_val_atTop_aux) hTDL.alpha_pos.ne'

/-- Thermodynamic-limit almost-sure convergence of the infinite-sample supervised generalization
first moment (`r ≠ 0`, `0 ≤ t`). -/
theorem ae_tendsto_supervisedGeneralizationMoment1
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α) {ζ : ℕ × ℕ → Ω → ℝ}
    (hζ : IsIIDStandardRademacher ζ ν) {r : ℝ} (hr0 : r ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ+ ↦ testingAttractivenessMoment1
        (supervisedLimitCouplingMatrix r (patternSlice (ζ · ω) (P N) N) t)
        (patternSlice (ζ · ω) (P N) N) r) atTop
      (𝓝 ((1 / (α * r)) *
        ∫ lam, lam ^ 2 / (1 + t * (1 - lam)) ∂supervisedLimitingMeasure α r t)) := by
  filter_upwards [ae_tendsto_integral_spectralMeasure_supervisedLimitCouplingMatrix hTDL hζ r ht
    (continuousOn_streamed_pow t 2)] with ω hω
  refine ((tendsto_inv_ratio_mul hTDL hr0).mul hω).congr' ?_
  filter_upwards [tendsto_pnat_val_atTop_aux.eventually hTDL.eventually_pos] with N hPN
  exact (testingAttractivenessMoment1_supervisedLimit_eq_integral hPN hr0 _ ht).symm

/-- Thermodynamic-limit almost-sure convergence of the infinite-sample supervised generalization
second moment (`0 ≤ t`). -/
theorem ae_tendsto_supervisedGeneralizationMoment2
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α) {ζ : ℕ × ℕ → Ω → ℝ}
    (hζ : IsIIDStandardRademacher ζ ν) (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ+ ↦ testingAttractivenessMoment2
        (supervisedLimitCouplingMatrix r (patternSlice (ζ · ω) (P N) N) t)
        (patternSlice (ζ · ω) (P N) N) r) atTop
      (𝓝 ((1 - r ^ 2) * ∫ lam, lam ^ 2 ∂supervisedLimitingMeasure α r t +
        (1 / α) * ∫ lam, lam ^ 3 / (1 + t * (1 - lam)) ∂supervisedLimitingMeasure α r t)) := by
  filter_upwards [ae_tendsto_integral_spectralMeasure_supervisedLimitCouplingMatrix hTDL hζ r ht
      (continuous_pow 2).continuousOn,
    ae_tendsto_integral_spectralMeasure_supervisedLimitCouplingMatrix hTDL hζ r ht
      (continuousOn_streamed_pow t 3)] with ω hω2 hω3
  refine ((hω2.const_mul (1 - r ^ 2)).add ((tendsto_inv_ratio hTDL).mul hω3)).congr' ?_
  filter_upwards [tendsto_pnat_val_atTop_aux.eventually hTDL.eventually_pos] with N hPN
  exact (testingAttractivenessMoment2_supervisedLimit_eq_integral hPN r _ ht).symm

/-- Thermodynamic-limit almost-sure convergence of the infinite-sample unsupervised generalization
first moment (`r ∈ [-1, 1]`, `r ≠ 0`, `0 ≤ t`). -/
theorem ae_tendsto_unsupervisedGeneralizationMoment1
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α) {ζ : ℕ × ℕ → Ω → ℝ}
    (hζ : IsIIDStandardRademacher ζ ν) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hr0 : r ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ+ ↦ testingAttractivenessMoment1
        (unsupervisedLimitCouplingMatrix r (patternSlice (ζ · ω) (P N) N) t)
        (patternSlice (ζ · ω) (P N) N) r) atTop
      (𝓝 ((1 / (α * r)) *
          ∫ lam, lam ^ 2 / (1 + t * (1 - lam)) ∂unsupervisedLimitingMeasure α r t -
        ((1 - r ^ 2) / r) * ∫ lam, lam ∂unsupervisedLimitingMeasure α r t)) := by
  filter_upwards [ae_tendsto_integral_spectralMeasure_unsupervisedLimitCouplingMatrix hTDL hζ hr ht
      (continuousOn_streamed_pow t 2),
    ae_tendsto_integral_spectralMeasure_unsupervisedLimitCouplingMatrix hTDL hζ hr ht
      continuous_id.continuousOn] with ω hω2 hω1
  refine (((tendsto_inv_ratio_mul hTDL hr0).mul hω2).sub
    (hω1.const_mul ((1 - r ^ 2) / r))).congr' ?_
  filter_upwards [tendsto_pnat_val_atTop_aux.eventually hTDL.eventually_pos] with N hPN
  exact (testingAttractivenessMoment1_unsupervisedLimit_eq_integral hPN hr hr0 _ ht).symm

/-- Thermodynamic-limit almost-sure convergence of the infinite-sample unsupervised generalization
second moment (`r ∈ [-1, 1]`, `0 ≤ t`). -/
theorem ae_tendsto_unsupervisedGeneralizationMoment2
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {P : ℕ → ℕ} {α : ℝ} (hTDL : IsThermodynamicLimit P α) {ζ : ℕ × ℕ → Ω → ℝ}
    (hζ : IsIIDStandardRademacher ζ ν) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂ν, Tendsto (fun N : ℕ+ ↦ testingAttractivenessMoment2
        (unsupervisedLimitCouplingMatrix r (patternSlice (ζ · ω) (P N) N) t)
        (patternSlice (ζ · ω) (P N) N) r) atTop
      (𝓝 ((1 / α) * ∫ lam, lam ^ 3 / (1 + t * (1 - lam)) ∂unsupervisedLimitingMeasure α r t)) := by
  filter_upwards [ae_tendsto_integral_spectralMeasure_unsupervisedLimitCouplingMatrix hTDL hζ hr ht
    (continuousOn_streamed_pow t 3)] with ω hω3
  refine ((tendsto_inv_ratio hTDL).mul hω3).congr' ?_
  filter_upwards [tendsto_pnat_val_atTop_aux.eventually hTDL.eventually_pos] with N hPN
  exact (testingAttractivenessMoment2_unsupervisedLimit_eq_integral hPN hr _ ht).symm

/-! ### Concrete intended-domain joint non-vacuity -/

/-- Non-degenerate thermodynamic-limit schedule `P(N) = (N + 1) / 2` achieving `α = 1 / 2`. -/
theorem isThermodynamicLimit_half : IsThermodynamicLimit (fun N : ℕ ↦ (N + 1) / 2) (1 / 2) := by
  rw [isThermodynamicLimit_iff]; refine ⟨by norm_num, by norm_num, ?_⟩
  have hup : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * (N : ℝ)⁻¹) atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hdivR : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ _)
    rw [le_div_iff₀ hN_pos]; linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hdivR : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * ((N + 1) / 2) ≤ N + 1)
    rw [div_le_iff₀ hN_pos]
    calc (((N + 1) / 2 : ℕ) : ℝ) ≤ ((N : ℝ) + 1) / 2 := by linarith
      _ = ((1 / 2 : ℝ) + (1 / 2 : ℝ) * (N : ℝ)⁻¹) * (N : ℝ) := by field_simp [hN_pos.ne']

private lemma iIndepFun_and_hasLaw_of_map_eq_infinitePi
    {ι Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {m : Measure ℝ} [IsProbabilityMeasure m] {π : Ω → ι → ℝ} (hπ : Measurable π)
    (hmap : ν.map π = Measure.infinitePi fun _ : ι ↦ m) :
    iIndepFun (fun idx ω ↦ π ω idx) ν ∧ ∀ idx, HasLaw (fun ω ↦ π ω idx) m ν := by
  have hf : ∀ idx : ι, Measurable (fun ω ↦ π ω idx) := fun idx ↦ (measurable_pi_apply idx).comp hπ
  have hlaw : ∀ idx : ι, HasLaw (fun ω ↦ π ω idx) m ν := fun idx ↦ ⟨(hf idx).aemeasurable, by
    rw [show (fun ω ↦ π ω idx) = (fun x : ι → ℝ ↦ x idx) ∘ π from rfl,
      ← Measure.map_map (measurable_pi_apply idx) hπ, hmap, Measure.infinitePi_map_eval]⟩
  exact ⟨(iIndepFun_iff_map_fun_eq_infinitePi_map hf).mpr (by simpa [(hlaw _).map_eq] using hmap),
    hlaw⟩

/-- Joint non-vacuity of the dreaming Hopfield ensemble hypotheses on a concrete triple-product
infinite-coordinate probability space at `r = 1 / 2` and `p = 1 / 2`. -/
theorem exists_joint_dreamingHopfield_probabilitySpace :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ν : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ ν)
      (ζ : ℕ × ℕ → Ω → ℝ) (χ : ℕ × ℕ × ℕ → Ω → ℝ) (η : ℕ → Ω → ℝ),
      IsIIDStandardRademacher ζ ν ∧ IsIIDBiasedRademacher χ (1 / 2) ν ∧
      IsIIDBiasedRademacher η (1 / 2) ν ∧ IndepFun (fun ω i ↦ ζ i ω) (fun ω j ↦ χ j ω) ν := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  let _ : IsProbabilityMeasure (biasedRademacherMeasure (1 / 2)) :=
    isProbabilityMeasure_biasedRademacherMeasure hhalf
  let μ₁ : Measure (ℕ × ℕ → ℝ) := Measure.infinitePi fun _ ↦ TauCeti.Probability.rademacherMeasure
  let μ₂ : Measure (ℕ × ℕ × ℕ → ℝ) := Measure.infinitePi fun _ ↦ biasedRademacherMeasure (1 / 2)
  let μ₃ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ biasedRademacherMeasure (1 / 2)
  let ν : Measure ((ℕ × ℕ → ℝ) × (ℕ × ℕ × ℕ → ℝ) × (ℕ → ℝ)) := μ₁.prod (μ₂.prod μ₃)
  obtain ⟨hζ_ind, hζ_law⟩ := iIndepFun_and_hasLaw_of_map_eq_infinitePi measurable_fst
    (by simp [ν] : ν.map Prod.fst = μ₁)
  obtain ⟨hχ_ind, hχ_law⟩ := iIndepFun_and_hasLaw_of_map_eq_infinitePi
    (measurable_fst.comp measurable_snd)
    (by rw [← Measure.map_map measurable_fst measurable_snd]; simp [ν] :
      ν.map (Prod.fst ∘ Prod.snd) = μ₂)
  obtain ⟨hη_ind, hη_law⟩ := iIndepFun_and_hasLaw_of_map_eq_infinitePi
    (measurable_snd.comp measurable_snd)
    (by rw [← Measure.map_map measurable_snd measurable_snd]; simp [ν] :
      ν.map (Prod.snd ∘ Prod.snd) = μ₃)
  exact ⟨_, inferInstance, ν, inferInstance, fun i ω ↦ ω.1 i, fun j ω ↦ ω.2.1 j, fun k ω ↦ ω.2.2 k,
    isIIDStandardRademacher_iff.mpr ⟨hζ_ind, hζ_law⟩,
    isIIDBiasedRademacher_iff.mpr ⟨hhalf, hχ_ind, hχ_law⟩,
    isIIDBiasedRademacher_iff.mpr ⟨hhalf, hη_ind, hη_law⟩,
    indepFun_prod (X := id) (Y := Prod.fst) measurable_id measurable_fst⟩

end Papers.arxiv_2401_16114
