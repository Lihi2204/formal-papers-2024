module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Duchi, Saminul Haque, "An
   information-theoretic lower bound in time-uniform estimation", arXiv:2402.08794 (v1),
   https://arxiv.org/abs/2402.08794. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Core Definitions for Time-Uniform Estimation and Sequential Testing

This module defines the i.i.d. sequence law, the uniform distribution on infinite binary sequences
and its prefix-conditioned submeasures, time-uniform estimators, randomized and deterministic
sequential test sequences, parameter separation, and distribution closeness.

## Main declarations

- `Papers.arxiv_2402_08794.iidLaw`: countable i.i.d. product measure `Measure.infinitePi`.
- `Papers.arxiv_2402_08794.uniformSeqLaw`, `prefixSet`, `condUniformSeq`: uniform measure on
  `ℕ → Bool`, cylinder sets, prefix conditioning, and binary splitting identity.
- `Papers.arxiv_2402_08794.IsTimeUniformEstimator`: $(\alpha, t(\cdot))$-estimator sequence.
- `Papers.arxiv_2402_08794.IsDetTimeUniformTest`, `IsTimeUniformTest`: deterministic and
  randomized $(\alpha, \{n_k\})$-test sequences.
- `Papers.arxiv_2402_08794.HasParameterSeparation`, `HasDistributionCloseness`,
  `HasWeakDistributionCloseness`: separation and KL-closeness conditions on binary families.

## Source correspondence

- `arXiv:2402.08794v1`:
  - Section 1 (time-uniform estimation): `IsTimeUniformEstimator`.
  - Section 1 (Notation): `uniformSeqLaw`, `prefixSet`,
    `condUniformSeq`, `condUniformSeq_eq_half_add_half`, `integral_condUniformSeq_split`.
  - Section 2 (Definition 1): `IsDetTimeUniformTest`, `IsTimeUniformTest`.
  - Section 2.1: `HasParameterSeparation`.
  - Section 2.2: `HasDistributionCloseness`, `HasWeakDistributionCloseness`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_08794

section SequenceLaws

/-- Countable i.i.d. product law on `ℕ → 𝒳` induced by a probability measure `P` on `𝒳`. -/
noncomputable def iidLaw {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) : Measure (ℕ → 𝒳) :=
  Measure.infinitePi (fun _ : ℕ ↦ P)

lemma iidLaw_def {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳) :
    iidLaw P = Measure.infinitePi (fun _ : ℕ ↦ P) := by rfl

instance instIsProbabilityMeasure_iidLaw {𝒳 : Type*} [MeasurableSpace 𝒳] (P : Measure 𝒳)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (iidLaw P) := by
  rw [iidLaw_def]; infer_instance

/-- The uniform measure `Uni^𝒱` on the space `ℕ → Bool` of infinite binary sequences. -/
noncomputable def uniformSeqLaw : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)

lemma uniformSeqLaw_def :
    uniformSeqLaw =
      Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) := by
  rfl

instance instIsProbabilityMeasure_uniformSeqLaw : IsProbabilityMeasure uniformSeqLaw := by
  rw [uniformSeqLaw_def]; infer_instance

/-- The cylinder event of sequences `v : ℕ → Bool` matching finite prefix `b : Fin k → Bool`. -/
def prefixSet {k : ℕ} (b : Fin k → Bool) : Set (ℕ → Bool) :=
  {v | ∀ i : Fin k, v i = b i}

lemma prefixSet_def {k : ℕ} (b : Fin k → Bool) :
    prefixSet b = {v | ∀ i : Fin k, v i = b i} := by rfl

@[simp]
theorem mem_prefixSet_iff {k : ℕ} {b : Fin k → Bool} {v : ℕ → Bool} :
    v ∈ prefixSet b ↔ ∀ i : Fin k, v i = b i := by rfl

@[simp]
theorem prefixSet_zero (b : Fin 0 → Bool) : prefixSet b = Set.univ := by
  ext v; simp [prefixSet]

theorem measurableSet_prefixSet {k : ℕ} (b : Fin k → Bool) : MeasurableSet (prefixSet b) := by
  have h : prefixSet b = ⋂ i : Fin k, (fun v : ℕ → Bool ↦ v i) ⁻¹' {b i} := by
    ext v; simp [prefixSet]
  rw [h]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply (i : ℕ)) (measurableSet_singleton _)

theorem prefixSet_snoc_disjoint {k : ℕ} (b : Fin k → Bool) :
    Disjoint (prefixSet (Fin.snoc b false)) (prefixSet (Fin.snoc b true)) := by
  rw [Set.disjoint_left]
  intro v h0 h1
  have hf := mem_prefixSet_iff.mp h0 (Fin.last k)
  have ht := mem_prefixSet_iff.mp h1 (Fin.last k)
  simp only [Fin.snoc_last] at hf ht
  exact Bool.false_ne_true (hf.symm.trans ht)

theorem prefixSet_snoc_union {k : ℕ} (b : Fin k → Bool) :
    prefixSet (Fin.snoc b false) ∪ prefixSet (Fin.snoc b true) = prefixSet b := by
  ext v
  simp only [Set.mem_union, mem_prefixSet_iff]
  constructor
  · rintro (h | h) i
    · simpa [Fin.snoc_castSucc] using h i.castSucc
    · simpa [Fin.snoc_castSucc] using h i.castSucc
  · intro hb
    cases hvk : v k with
    | false =>
      left
      refine Fin.lastCases ?_ (fun i ↦ ?_)
      · simpa [Fin.snoc_last] using hvk
      · simpa [Fin.snoc_castSucc] using hb i
    | true =>
      right
      refine Fin.lastCases ?_ (fun i ↦ ?_)
      · simpa [Fin.snoc_last] using hvk
      · simpa [Fin.snoc_castSucc] using hb i

theorem uniformSeqLaw_prefixSet {k : ℕ} (b : Fin k → Bool) :
    uniformSeqLaw (prefixSet b) = (2⁻¹ : ℝ≥0∞) ^ k := by
  let s : Finset ℕ := Finset.range k
  let t : ℕ → Set Bool := fun i ↦ if hi : i < k then {b ⟨i, hi⟩} else Set.univ
  have hpi : prefixSet b = Set.pi (s : Set ℕ) t := by
    ext v
    simp only [mem_prefixSet_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range, s, t]
    constructor
    · intro hv i hi
      simp only [hi, ↓reduceDIte, Set.mem_singleton_iff]
      exact hv ⟨i, hi⟩
    · intro hv i
      have h := hv i.1 i.2
      simp only [i.2, ↓reduceDIte, Set.mem_singleton_iff] at h
      exact h
  rw [hpi, uniformSeqLaw_def, Measure.infinitePi_pi]
  · calc ∏ i ∈ s, bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ (t i)
        = ∏ i ∈ s, (2⁻¹ : ℝ≥0∞) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hik : i < k := Finset.mem_range.mp hi
          simp only [t, hik, ↓reduceDIte]
          cases b ⟨i, hik⟩ with
          | false =>
            rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton _)
              (by simp) (by simp)]
            rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp]
            congr 1; ext; simp [unitInterval.symm]; norm_num
          | true =>
            rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton _)
              (by simp) (by simp)]
            rw [show (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) by simp]
            congr 1; ext; norm_num
      _ = (2⁻¹ : ℝ≥0∞) ^ k := by simp [s]
  · intro i _
    by_cases hi : i < k <;> simp [t, hi]

theorem uniformSeqLaw_prefixSet_ne_zero {k : ℕ} (b : Fin k → Bool) :
    uniformSeqLaw (prefixSet b) ≠ 0 := by
  rw [uniformSeqLaw_prefixSet]
  exact pow_ne_zero k (by simp)

/-- Uniform distribution on `ℕ → Bool` conditioned on prefix `b : Fin k → Bool`. -/
noncomputable def condUniformSeq {k : ℕ} (b : Fin k → Bool) : Measure (ℕ → Bool) :=
  ProbabilityTheory.cond uniformSeqLaw (prefixSet b)

lemma condUniformSeq_def {k : ℕ} (b : Fin k → Bool) :
    condUniformSeq b = ProbabilityTheory.cond uniformSeqLaw (prefixSet b) := by rfl

instance instIsProbabilityMeasure_condUniformSeq {k : ℕ} (b : Fin k → Bool) :
    IsProbabilityMeasure (condUniformSeq b) := by
  rw [condUniformSeq_def]
  exact cond_isProbabilityMeasure (uniformSeqLaw_prefixSet_ne_zero b)

/-- Prefix conditioning splitting identity:
`Uni^𝒱_b = (1/2) Uni^𝒱_{b ⊕ (0)} + (1/2) Uni^𝒱_{b ⊕ (1)}`. -/
theorem condUniformSeq_eq_half_add_half {k : ℕ} (b : Fin k → Bool) :
    condUniformSeq b =
      (2⁻¹ : ℝ≥0∞) • condUniformSeq (Fin.snoc b false) +
        (2⁻¹ : ℝ≥0∞) • condUniformSeq (Fin.snoc b true) := by
  ext s hs
  simp only [condUniformSeq_def, add_apply, smul_apply, smul_eq_mul,
    cond_apply (measurableSet_prefixSet _), uniformSeqLaw_prefixSet]
  have hdisj : Disjoint (prefixSet (Fin.snoc b false) ∩ s) (prefixSet (Fin.snoc b true) ∩ s) :=
    (prefixSet_snoc_disjoint b).mono Set.inter_subset_left Set.inter_subset_left
  have hunion : (prefixSet (Fin.snoc b false) ∩ s) ∪ (prefixSet (Fin.snoc b true) ∩ s) =
      prefixSet b ∩ s := by
    rw [← Set.union_inter_distrib_right, prefixSet_snoc_union]
  have hmeas1 : MeasurableSet (prefixSet (Fin.snoc b true) ∩ s) :=
    (measurableSet_prefixSet _).inter hs
  have hpow : (2⁻¹ : ℝ≥0∞) ^ (k + 1) = (2⁻¹ : ℝ≥0∞) ^ k * 2⁻¹ := by rw [pow_succ]
  have htwo_inv : (2⁻¹ : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ (k + 1))⁻¹ = ((2⁻¹ : ℝ≥0∞) ^ k)⁻¹ := by
    rw [hpow, ENNReal.mul_inv (Or.inl (pow_ne_zero k (by simp))) (Or.inr (by simp)),
      inv_inv, mul_comm (((2⁻¹ : ℝ≥0∞) ^ k)⁻¹) 2, ← mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  calc ((2⁻¹ : ℝ≥0∞) ^ k)⁻¹ * uniformSeqLaw (prefixSet b ∩ s)
      = ((2⁻¹ : ℝ≥0∞) ^ k)⁻¹ *
          (uniformSeqLaw (prefixSet (Fin.snoc b false) ∩ s) +
            uniformSeqLaw (prefixSet (Fin.snoc b true) ∩ s)) := by
          rw [← measure_union hdisj hmeas1, hunion]
    _ = ((2⁻¹ : ℝ≥0∞) ^ k)⁻¹ * uniformSeqLaw (prefixSet (Fin.snoc b false) ∩ s) +
          ((2⁻¹ : ℝ≥0∞) ^ k)⁻¹ * uniformSeqLaw (prefixSet (Fin.snoc b true) ∩ s) := mul_add _ _ _
    _ = 2⁻¹ * (((2⁻¹ : ℝ≥0∞) ^ (k + 1))⁻¹ * uniformSeqLaw (prefixSet (Fin.snoc b false) ∩ s)) +
          2⁻¹ * (((2⁻¹ : ℝ≥0∞) ^ (k + 1))⁻¹ * uniformSeqLaw (prefixSet (Fin.snoc b true) ∩ s)) := by
          simp only [← mul_assoc, htwo_inv]

/-- Integration splitting identity over `condUniformSeq b`. -/
theorem integral_condUniformSeq_split {k : ℕ} (b : Fin k → Bool) {f : (ℕ → Bool) → ℝ}
    (hf0 : Integrable f (condUniformSeq (Fin.snoc b false)))
    (hf1 : Integrable f (condUniformSeq (Fin.snoc b true))) :
    ∫ v, f v ∂condUniformSeq b =
      (1 / 2 : ℝ) * ∫ v, f v ∂condUniformSeq (Fin.snoc b false) +
        (1 / 2 : ℝ) * ∫ v, f v ∂condUniformSeq (Fin.snoc b true) := by
  have hne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by simp
  rw [condUniformSeq_eq_half_add_half,
    integral_add_measure (hf0.smul_measure hne) (hf1.smul_measure hne),
    integral_smul_measure, integral_smul_measure]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, one_div]

/-- Auxiliary i.i.d. uniform sequence on `ℕ → ℝ` used for randomized sequential tests. -/
noncomputable def auxUniformLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1))

lemma auxUniformLaw_def :
    auxUniformLaw =
      Measure.infinitePi
        (fun _ : ℕ ↦ ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1)) := by rfl

private lemma volume_Icc_zero_one : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by
  simp [Real.volume_Icc]

instance instIsProbabilityMeasure_auxUniformLaw : IsProbabilityMeasure auxUniformLaw := by
  have : ∀ _ : ℕ, IsProbabilityMeasure
      (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1)) :=
    fun _ ↦ ⟨by
      rw [cond_apply measurableSet_Icc, Set.inter_univ, volume_Icc_zero_one]
      simp⟩
  rw [auxUniformLaw_def]
  infer_instance

end SequenceLaws

section ProblemDefs

/-- An `(α, t)` time-uniform estimator sequence for a parameter `θ : Measure 𝒳 → ℝ` over a model
family `model`: for every `P ∈ model`, the i.i.d. sample sequence satisfies
`∀ n ≥ 1, |θHat n (X_{1:n}) - θ P| ≤ t n` simultaneously with probability at least `1 - α`. -/
def IsTimeUniformEstimator {𝒳 : Type*} [MeasurableSpace 𝒳] (model : Set (Measure 𝒳))
    (θ : Measure 𝒳 → ℝ) (α : ℝ) (t : ℕ → ℝ)
    (θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ) : Prop :=
  (∀ n : ℕ, Measurable (θHat n)) ∧
    ∀ P ∈ model, 1 - α ≤ (iidLaw P).real
      {ω : ℕ → 𝒳 | ∀ n : ℕ, 1 ≤ n → |θHat n (fun i : Fin n ↦ ω i) - θ P| ≤ t n}

lemma isTimeUniformEstimator_def {𝒳 : Type*} [MeasurableSpace 𝒳] (model : Set (Measure 𝒳))
    (θ : Measure 𝒳 → ℝ) (α : ℝ) (t : ℕ → ℝ)
    (θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ) :
    IsTimeUniformEstimator model θ α t θHat =
      ((∀ n : ℕ, Measurable (θHat n)) ∧
        ∀ P ∈ model, 1 - α ≤ (iidLaw P).real
          {ω : ℕ → 𝒳 | ∀ n : ℕ, 1 ≤ n → |θHat n (fun i : Fin n ↦ ω i) - θ P| ≤ t n}) := by rfl

@[simp]
theorem isTimeUniformEstimator_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {model : Set (Measure 𝒳)}
    {θ : Measure 𝒳 → ℝ} {α : ℝ} {t : ℕ → ℝ}
    {θHat : (n : ℕ) → (Fin n → 𝒳) → ℝ} :
    IsTimeUniformEstimator model θ α t θHat ↔
      (∀ n : ℕ, Measurable (θHat n)) ∧
        ∀ P ∈ model, 1 - α ≤ (iidLaw P).real
          {ω : ℕ → 𝒳 | ∀ n : ℕ, 1 ≤ n → |θHat n (fun i : Fin n ↦ ω i) - θ P| ≤ t n} := by rfl

/-- A deterministic `(α, n)` time-uniform sequential test sequence on `Bool`-valued decisions
for a binary-indexed family `P : (ℕ → Bool) → Measure 𝒳`. -/
def IsDetTimeUniformTest {𝒳 : Type*} [MeasurableSpace 𝒳] (P : (ℕ → Bool) → Measure 𝒳)
    (α : ℝ) (n : ℕ → ℕ) (V : (k : ℕ) → (Fin (n k) → 𝒳) → Bool) : Prop :=
  (∀ k : ℕ, Measurable (V k)) ∧
    ∀ v : ℕ → Bool, 1 - α ≤ (iidLaw (P v)).real
      {ω : ℕ → 𝒳 | ∀ k : ℕ, V k (fun i : Fin (n k) ↦ ω i) = v k}

lemma isDetTimeUniformTest_def {𝒳 : Type*} [MeasurableSpace 𝒳] (P : (ℕ → Bool) → Measure 𝒳)
    (α : ℝ) (n : ℕ → ℕ) (V : (k : ℕ) → (Fin (n k) → 𝒳) → Bool) :
    IsDetTimeUniformTest P α n V =
      ((∀ k : ℕ, Measurable (V k)) ∧
        ∀ v : ℕ → Bool, 1 - α ≤ (iidLaw (P v)).real
          {ω : ℕ → 𝒳 | ∀ k : ℕ, V k (fun i : Fin (n k) ↦ ω i) = v k}) := by rfl

@[simp]
theorem isDetTimeUniformTest_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {P : (ℕ → Bool) → Measure 𝒳}
    {α : ℝ} {n : ℕ → ℕ} {V : (k : ℕ) → (Fin (n k) → 𝒳) → Bool} :
    IsDetTimeUniformTest P α n V ↔
      (∀ k : ℕ, Measurable (V k)) ∧
        ∀ v : ℕ → Bool, 1 - α ≤ (iidLaw (P v)).real
          {ω : ℕ → 𝒳 | ∀ k : ℕ, V k (fun i : Fin (n k) ↦ ω i) = v k} := by rfl

/-- A randomized `(α, n)` time-uniform sequential test sequence using independent auxiliary uniform
randomness `auxUniformLaw`. -/
def IsTimeUniformTest {𝒳 : Type*} [MeasurableSpace 𝒳] (P : (ℕ → Bool) → Measure 𝒳)
    (α : ℝ) (n : ℕ → ℕ) (V : (k : ℕ) → (Fin (n k) → 𝒳) → (ℕ → ℝ) → Bool) : Prop :=
  (∀ k : ℕ, Measurable (Function.uncurry (V k))) ∧
    ∀ v : ℕ → Bool, 1 - α ≤ ((iidLaw (P v)).prod auxUniformLaw).real
      {p : (ℕ → 𝒳) × (ℕ → ℝ) | ∀ k : ℕ, V k (fun i : Fin (n k) ↦ p.1 i) p.2 = v k}

lemma isTimeUniformTest_def {𝒳 : Type*} [MeasurableSpace 𝒳] (P : (ℕ → Bool) → Measure 𝒳)
    (α : ℝ) (n : ℕ → ℕ) (V : (k : ℕ) → (Fin (n k) → 𝒳) → (ℕ → ℝ) → Bool) :
    IsTimeUniformTest P α n V =
      ((∀ k : ℕ, Measurable (Function.uncurry (V k))) ∧
        ∀ v : ℕ → Bool, 1 - α ≤ ((iidLaw (P v)).prod auxUniformLaw).real
          {p : (ℕ → 𝒳) × (ℕ → ℝ) | ∀ k : ℕ, V k (fun i : Fin (n k) ↦ p.1 i) p.2 = v k}) := by
  rfl

@[simp]
theorem isTimeUniformTest_iff {𝒳 : Type*} [MeasurableSpace 𝒳] {P : (ℕ → Bool) → Measure 𝒳}
    {α : ℝ} {n : ℕ → ℕ} {V : (k : ℕ) → (Fin (n k) → 𝒳) → (ℕ → ℝ) → Bool} :
    IsTimeUniformTest P α n V ↔
      (∀ k : ℕ, Measurable (Function.uncurry (V k))) ∧
        ∀ v : ℕ → Bool, 1 - α ≤ ((iidLaw (P v)).prod auxUniformLaw).real
          {p : (ℕ → 𝒳) × (ℕ → ℝ) | ∀ k : ℕ, V k (fun i : Fin (n k) ↦ p.1 i) p.2 = v k} := by
  rfl

/-- Parameter separation `{δ_k}` for a binary-indexed subfamily `P`: whenever `v` and `v'` differ
within the first `k + 1` bits (matching 1-indexed `v_{1:k_paper} ≠ v'_{1:k_paper}`), their parameter
values satisfy `δ k ≤ |θ (P v) - θ (P v')|`. -/
def HasParameterSeparation {𝒳 : Type*} [MeasurableSpace 𝒳] (P : (ℕ → Bool) → Measure 𝒳)
    (θ : Measure 𝒳 → ℝ) (δ : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ v v' : ℕ → Bool, (∃ i : Fin (k + 1), v i ≠ v' i) → δ k ≤ |θ (P v) - θ (P v')|

lemma hasParameterSeparation_def {𝒳 : Type*} [MeasurableSpace 𝒳] (P : (ℕ → Bool) → Measure 𝒳)
    (θ : Measure 𝒳 → ℝ) (δ : ℕ → ℝ) :
    HasParameterSeparation P θ δ =
      ∀ k : ℕ, ∀ v v' : ℕ → Bool,
        (∃ i : Fin (k + 1), v i ≠ v' i) → δ k ≤ |θ (P v) - θ (P v')| := by rfl

@[simp]
theorem hasParameterSeparation_iff {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} {θ : Measure 𝒳 → ℝ} {δ : ℕ → ℝ} :
    HasParameterSeparation P θ δ ↔
      ∀ k : ℕ, ∀ v v' : ℕ → Bool,
        (∃ i : Fin (k + 1), v i ≠ v' i) → δ k ≤ |θ (P v) - θ (P v')| := by rfl

/-- Distribution closeness `{Δ_k}` for a binary-indexed family `P` (1-indexed offset corrected):
whenever `v` and `v'` agree on the first `k` bits (matching `v_{1:k_paper-1} = v'_{1:k_paper-1}`),
`klDiv (P v) (P v') ≤ ENNReal.ofReal (Δ k)`. -/
def HasDistributionCloseness {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : (ℕ → Bool) → Measure 𝒳) (Δ : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ v v' : ℕ → Bool, (∀ i : Fin k, v i = v' i) →
    klDiv (P v) (P v') ≤ ENNReal.ofReal (Δ k)

lemma hasDistributionCloseness_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : (ℕ → Bool) → Measure 𝒳) (Δ : ℕ → ℝ) :
    HasDistributionCloseness P Δ =
      ∀ k : ℕ, ∀ v v' : ℕ → Bool, (∀ i : Fin k, v i = v' i) →
        klDiv (P v) (P v') ≤ ENNReal.ofReal (Δ k) := by rfl

@[simp]
theorem hasDistributionCloseness_iff {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} {Δ : ℕ → ℝ} :
    HasDistributionCloseness P Δ ↔
      ∀ k : ℕ, ∀ v v' : ℕ → Bool, (∀ i : Fin k, v i = v' i) →
        klDiv (P v) (P v') ≤ ENNReal.ofReal (Δ k) := by rfl

/-- Literal distribution closeness from the source definition (`v_{1:k_paper} = v'_{1:k_paper}`),
requiring agreement on the first `k + 1` bits; insufficient for the testing lower bound. -/
def HasWeakDistributionCloseness {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : (ℕ → Bool) → Measure 𝒳) (Δ : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ v v' : ℕ → Bool, (∀ i : Fin (k + 1), v i = v' i) →
    klDiv (P v) (P v') ≤ ENNReal.ofReal (Δ k)

lemma hasWeakDistributionCloseness_def {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : (ℕ → Bool) → Measure 𝒳) (Δ : ℕ → ℝ) :
    HasWeakDistributionCloseness P Δ =
      ∀ k : ℕ, ∀ v v' : ℕ → Bool, (∀ i : Fin (k + 1), v i = v' i) →
        klDiv (P v) (P v') ≤ ENNReal.ofReal (Δ k) := by rfl

@[simp]
theorem hasWeakDistributionCloseness_iff {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : (ℕ → Bool) → Measure 𝒳} {Δ : ℕ → ℝ} :
    HasWeakDistributionCloseness P Δ ↔
      ∀ k : ℕ, ∀ v v' : ℕ → Bool, (∀ i : Fin (k + 1), v i = v' i) →
        klDiv (P v) (P v') ≤ ENNReal.ofReal (Δ k) := by rfl

end ProblemDefs

end Papers.arxiv_2402_08794
