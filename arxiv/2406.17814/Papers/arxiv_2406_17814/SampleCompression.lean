/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shai Ben-David, Alex Bie, Gautam Kamath,
   Tosca Lechner, "Distribution Learnability and Robustness", arXiv:2406.17814 (v1),
   https://arxiv.org/abs/2406.17814. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Robust.YatracosSelection
public import Papers.arxiv_2406_17814.Defs
public import Papers.arxiv_2406_17814.LowerBound

import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2406_17814.SamplingKernels

/-!
# Sample Compression Schemes and Robustness Separations

This module formalizes the sample-compression results from Shai Ben-David, Alex Bie, Gautam
Kamath, and Tosca Lechner, *Distribution Learnability and Robustness* (`arXiv:2406.17814v1`,
Section 5 / `sec:compression` and Appendix E / `sec:compression-app`):

1. **Measurable sample decoders**: `SampleDecoder.IsMeasurable`, automatic measurability on
   countable discrete spaces (`sampleDecoder_isMeasurable_of_discrete`), and measurable
   compression predicates `HasMeasurableRobustCompressionWith` and
   `HasMeasurableRealizableCompressionWith`.
2. **ABHLMP20 compression-to-learning reduction (`Arxiv_version.tex:1909-1925`)**:
   `abhlmp_compression_implies_robust_learning`, `abhlmp_realizable_compression_implies_learning`,
   and the countable discrete specialization `abhlmp_discrete_compression_implies_robust_learning`
   with explicit sample complexity `compressionSampleComplexity`.
3. **Size-1 realizable compression scheme for `Q_g` (`Arxiv_version.tex:1927-1945`)**:
   `qGCompressionDecoder`, `qG_hasSizeOneRealizableCompression` (repaired sample size
   `max 1 ⌈log 3 * g ⌊1 / ε⌋₊⌉₊`), and `qG_hasRealizableCompression`.
4. **Compression separations (`thm:compression2`, `thm:compression`)**:
   `thm_compression2` and `thm_compression`.

All declarations are encapsulated inside `namespace Papers.«arxiv-2406.17814»`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2406_17814

/-! ### 1. Measurable sample decoders and compression predicates -/

section MeasurableDecoders

variable {X : Type*} [MeasurableSpace X]

/-- A sample compression decoder `J` is measurable if for every sample length `k` and bit-string
length `m`, decoding `(Fin k → X) × (Fin m → Bool)` via `List.ofFn` is measurable with respect to
the canonical product and Giry measurable structures. -/
def SampleDecoder.IsMeasurable (J : SampleDecoder X) : Prop :=
  ∀ (k m : ℕ), Measurable (fun p : (Fin k → X) × (Fin m → Bool) ↦
    J.decode (List.ofFn p.1) (List.ofFn p.2))

/-- Unfolding formula for `SampleDecoder.IsMeasurable`. -/
lemma sampleDecoder_isMeasurable_def (J : SampleDecoder X) :
    J.IsMeasurable =
      (∀ (k m : ℕ), Measurable (fun p : (Fin k → X) × (Fin m → Bool) ↦
        J.decode (List.ofFn p.1) (List.ofFn p.2))) := by
  unfold SampleDecoder.IsMeasurable
  rfl

/-- Characterization of `SampleDecoder.IsMeasurable`. -/
@[simp]
lemma sampleDecoder_isMeasurable_iff (J : SampleDecoder X) :
    J.IsMeasurable ↔
      ∀ (k m : ℕ), Measurable (fun p : (Fin k → X) × (Fin m → Bool) ↦
        J.decode (List.ofFn p.1) (List.ofFn p.2)) := by
  unfold SampleDecoder.IsMeasurable
  exact Iff.rfl

/-- On any countable discrete measurable space (in particular `ℕ × ℕ`), every sample decoder is
automatically measurable (`[Countable X]` ensures the finite product `σ`-algebra is discrete). -/
lemma sampleDecoder_isMeasurable_of_discrete [Countable X] [DiscreteMeasurableSpace X]
    (J : SampleDecoder X) : J.IsMeasurable := by
  intro k m
  exact measurable_of_countable _

/-- Measurable `(τ, t, n)` `r`-robust sample compression: adds `J.IsMeasurable` to
`HasRobustCompressionWith`. -/
def HasMeasurableRobustCompressionWith (C : Set (ProbabilityMeasure X))
    (τ t n : ℝ → ℕ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ J : SampleDecoder X, J.IsMeasurable ∧
    ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
      ∀ (p : ProbabilityMeasure X), probTvDist (p : Measure X) (q : Measure X) ≤ r →
        ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
          (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (p : Measure X)).real
            {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
              L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
                probTvDist (J.decode L B : Measure X) (p : Measure X) ≤
                  probTvDist (p : Measure X) (q : Measure X) + ε}

/-- Unfolding formula for `HasMeasurableRobustCompressionWith`. -/
lemma hasMeasurableRobustCompressionWith_def (C : Set (ProbabilityMeasure X))
    (τ t n : ℝ → ℕ) (r : ℝ) :
    HasMeasurableRobustCompressionWith C τ t n r =
      (0 ≤ r ∧ ∃ J : SampleDecoder X, J.IsMeasurable ∧
        ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
          ∀ (p : ProbabilityMeasure X), probTvDist (p : Measure X) (q : Measure X) ≤ r →
            ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
              (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (p : Measure X)).real
                {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
                  L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
                    probTvDist (J.decode L B : Measure X) (p : Measure X) ≤
                      probTvDist (p : Measure X) (q : Measure X) + ε}) := by
  unfold HasMeasurableRobustCompressionWith
  rfl

/-- Characterization of `HasMeasurableRobustCompressionWith`. -/
@[simp]
lemma hasMeasurableRobustCompressionWith_iff (C : Set (ProbabilityMeasure X))
    (τ t n : ℝ → ℕ) (r : ℝ) :
    HasMeasurableRobustCompressionWith C τ t n r ↔
      0 ≤ r ∧ ∃ J : SampleDecoder X, J.IsMeasurable ∧
        ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
          ∀ (p : ProbabilityMeasure X), probTvDist (p : Measure X) (q : Measure X) ≤ r →
            ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
              (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (p : Measure X)).real
                {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
                  L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
                    probTvDist (J.decode L B : Measure X) (p : Measure X) ≤
                      probTvDist (p : Measure X) (q : Measure X) + ε} := by
  unfold HasMeasurableRobustCompressionWith
  exact Iff.rfl

/-- Any measurable `r`-robust compression scheme forgets measurability to give
`HasRobustCompressionWith`. -/
lemma HasMeasurableRobustCompressionWith.to_hasRobustCompressionWith
    {C : Set (ProbabilityMeasure X)} {τ t n : ℝ → ℕ} {r : ℝ}
    (h : HasMeasurableRobustCompressionWith C τ t n r) :
    HasRobustCompressionWith C τ t n r := by
  rcases h with ⟨hr0, J, _, hJ⟩
  rw [hasRobustCompressionWith_iff]
  exact ⟨hr0, J, hJ⟩

/-- Measurable `(τ, t, n)` realizable sample compression: adds `J.IsMeasurable` to
`HasRealizableCompressionWith`. -/
def HasMeasurableRealizableCompressionWith (C : Set (ProbabilityMeasure X))
    (τ t n : ℝ → ℕ) : Prop :=
  ∃ J : SampleDecoder X, J.IsMeasurable ∧
    ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
      ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
        (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (q : Measure X)).real
          {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
            L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
              probTvDist (J.decode L B : Measure X) (q : Measure X) ≤ ε}

/-- Unfolding formula for `HasMeasurableRealizableCompressionWith`. -/
lemma hasMeasurableRealizableCompressionWith_def (C : Set (ProbabilityMeasure X))
    (τ t n : ℝ → ℕ) :
    HasMeasurableRealizableCompressionWith C τ t n =
      (∃ J : SampleDecoder X, J.IsMeasurable ∧
        ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
          ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
            (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (q : Measure X)).real
              {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
                L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
                  probTvDist (J.decode L B : Measure X) (q : Measure X) ≤ ε}) := by
  unfold HasMeasurableRealizableCompressionWith
  rfl

/-- Characterization of `HasMeasurableRealizableCompressionWith`. -/
@[simp]
lemma hasMeasurableRealizableCompressionWith_iff (C : Set (ProbabilityMeasure X))
    (τ t n : ℝ → ℕ) :
    HasMeasurableRealizableCompressionWith C τ t n ↔
      ∃ J : SampleDecoder X, J.IsMeasurable ∧
        ∀ ⦃q : ProbabilityMeasure X⦄, q ∈ C →
          ∀ ⦃ε : ℝ⦄, 0 < ε → ε < 1 →
            (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin (n ε) ↦ (q : Measure X)).real
              {S : Fin (n ε) → X | ∃ (L : List X) (B : List Bool),
                L.length ≤ τ ε ∧ B.length ≤ t ε ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
                  probTvDist (J.decode L B : Measure X) (q : Measure X) ≤ ε} := by
  unfold HasMeasurableRealizableCompressionWith
  exact Iff.rfl

/-- Any measurable realizable compression scheme forgets measurability to give
`HasRealizableCompressionWith`. -/
lemma HasMeasurableRealizableCompressionWith.to_hasRealizableCompressionWith
    {C : Set (ProbabilityMeasure X)} {τ t n : ℝ → ℕ}
    (h : HasMeasurableRealizableCompressionWith C τ t n) :
    HasRealizableCompressionWith C τ t n := by
  rcases h with ⟨J, _, hJ⟩
  rw [hasRealizableCompressionWith_iff]
  exact ⟨J, hJ⟩

/-- On any countable discrete measurable space (in particular `ℕ × ℕ`), robust compression and
measurable robust compression coincide. -/
lemma hasRobustCompressionWith_iff_measurable [Countable X] [DiscreteMeasurableSpace X]
    (C : Set (ProbabilityMeasure X)) (τ t n : ℝ → ℕ) (r : ℝ) :
    HasRobustCompressionWith C τ t n r ↔ HasMeasurableRobustCompressionWith C τ t n r := by
  constructor
  · intro h
    rw [hasRobustCompressionWith_iff] at h
    rcases h with ⟨hr0, J, hJ⟩
    exact ⟨hr0, J, sampleDecoder_isMeasurable_of_discrete J, hJ⟩
  · exact HasMeasurableRobustCompressionWith.to_hasRobustCompressionWith

/-- On any countable discrete measurable space (in particular `ℕ × ℕ`), realizable compression and
measurable realizable compression coincide. -/
lemma hasRealizableCompressionWith_iff_measurable [Countable X] [DiscreteMeasurableSpace X]
    (C : Set (ProbabilityMeasure X)) (τ t n : ℝ → ℕ) :
    HasRealizableCompressionWith C τ t n ↔ HasMeasurableRealizableCompressionWith C τ t n := by
  constructor
  · intro h
    rw [hasRealizableCompressionWith_iff] at h
    rcases h with ⟨J, hJ⟩
    exact ⟨J, sampleDecoder_isMeasurable_of_discrete J, hJ⟩
  · exact HasMeasurableRealizableCompressionWith.to_hasRealizableCompressionWith

end MeasurableDecoders

/-! ### 2. Sample complexity bounds, block splitting, and ABHLMP20 Theorem 4.5 -/

section CompressionToLearning

/-- Number of independent stage-1 compression blocks `max 1 ⌈log (2 / δ) / log 3⌉₊` needed to
boost success probability from `2 / 3` to `1 - δ / 2`. -/
def compressionBlockCount (δ : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.log (2 / δ) / Real.log 3))

/-- Unfolding formula for `compressionBlockCount`. -/
lemma compressionBlockCount_def (δ : ℝ) :
    compressionBlockCount δ = max 1 (Nat.ceil (Real.log (2 / δ) / Real.log 3)) := by
  unfold compressionBlockCount
  rfl

/-- `compressionBlockCount δ` is always positive. -/
lemma compressionBlockCount_pos (δ : ℝ) : 0 < compressionBlockCount δ :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

/-- Repeating `compressionBlockCount δ` independent trials with failure probability `≤ 1 / 3`
yields simultaneous failure probability at most `δ / 2`. -/
lemma one_third_pow_compressionBlockCount_le {δ : ℝ} (hδ0 : 0 < δ) :
    (1 / 3 : ℝ) ^ compressionBlockCount δ ≤ δ / 2 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hk_ge : Real.log (2 / δ) / Real.log 3 ≤ (compressionBlockCount δ : ℝ) := by
    rw [compressionBlockCount_def]
    exact (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr (le_max_right _ _))
  have hmul : Real.log (2 / δ) ≤ (compressionBlockCount δ : ℝ) * Real.log 3 :=
    (div_le_iff₀ hlog3).mp hk_ge
  have hlog_inv : Real.log (δ / 2) = -Real.log (2 / δ) := by
    rw [show δ / 2 = (2 / δ)⁻¹ by field_simp [hδ0.ne'], Real.log_inv]
  have hexp_le : (compressionBlockCount δ : ℝ) * (-Real.log 3) ≤ Real.log (δ / 2) := by
    linarith
  have h13_eq : (1 / 3 : ℝ) = Real.exp (-Real.log 3) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  calc
    (1 / 3 : ℝ) ^ compressionBlockCount δ
        = (Real.exp (-Real.log 3)) ^ compressionBlockCount δ := by rw [h13_eq]
    _ = Real.exp ((compressionBlockCount δ : ℝ) * (-Real.log 3)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log (δ / 2)) := Real.exp_le_exp.mpr hexp_le
    _ = δ / 2 := Real.exp_log (by positivity)

/-- Number of candidate hypotheses produced by decoding all index tuples of length `≤ τ₀` from
`n₁` samples together with bit strings of length `≤ t₀`. -/
def compressionCandCount (n₁ τ₀ t₀ : ℕ) : ℕ :=
  ∑ ℓ : Fin (τ₀ + 1), ∑ b : Fin (t₀ + 1), n₁ ^ ℓ.1 * 2 ^ b.1

/-- Unfolding formula for `compressionCandCount`. -/
lemma compressionCandCount_def (n₁ τ₀ t₀ : ℕ) :
    compressionCandCount n₁ τ₀ t₀ =
      ∑ ℓ : Fin (τ₀ + 1), ∑ b : Fin (t₀ + 1), n₁ ^ ℓ.1 * 2 ^ b.1 := by
  unfold compressionCandCount
  rfl

/-- `compressionCandCount n₁ τ₀ t₀` is always at least `1`. -/
lemma compressionCandCount_pos (n₁ τ₀ t₀ : ℕ) : 0 < compressionCandCount n₁ τ₀ t₀ := by
  rw [compressionCandCount_def]
  have hterm : (1 : ℕ) ≤ n₁ ^ (0 : Fin (τ₀ + 1)).1 * 2 ^ (0 : Fin (t₀ + 1)).1 := by simp
  have hinner :
      n₁ ^ (0 : Fin (τ₀ + 1)).1 * 2 ^ (0 : Fin (t₀ + 1)).1 ≤
        ∑ b : Fin (t₀ + 1), n₁ ^ (0 : Fin (τ₀ + 1)).1 * 2 ^ b.1 :=
    Finset.single_le_sum
      (f := fun b : Fin (t₀ + 1) ↦ n₁ ^ (0 : Fin (τ₀ + 1)).1 * 2 ^ b.1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (t₀ + 1)))
  have houter :
      (∑ b : Fin (t₀ + 1), n₁ ^ (0 : Fin (τ₀ + 1)).1 * 2 ^ b.1) ≤
        ∑ ℓ : Fin (τ₀ + 1), ∑ b : Fin (t₀ + 1), n₁ ^ ℓ.1 * 2 ^ b.1 :=
    Finset.single_le_sum
      (f := fun ℓ : Fin (τ₀ + 1) ↦ ∑ b : Fin (t₀ + 1), n₁ ^ ℓ.1 * 2 ^ b.1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (τ₀ + 1)))
  exact hterm.trans (hinner.trans houter)

private lemma nat_succ_le_two_pow : ∀ m : ℕ, m + 1 ≤ 2 ^ m
  | 0 => by norm_num
  | m + 1 => by
      have ih := nat_succ_le_two_pow m
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ']
      omega

private lemma sum_fin_two_pow_le (t₀ : ℕ) :
    ∑ b : Fin (t₀ + 1), 2 ^ b.1 ≤ 2 * 2 ^ t₀ := by
  induction t₀ with
  | zero => simp
  | succ t₀ ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [pow_succ']
      omega

/-- Explicit exponential upper bound `compressionCandCount n₁ τ₀ t₀ ≤ 2 * (2 * n₁) ^ (τ₀ + t₀)`
for `1 ≤ n₁`. -/
lemma compressionCandCount_le {n₁ : ℕ} (hn₁ : 1 ≤ n₁) (τ₀ t₀ : ℕ) :
    compressionCandCount n₁ τ₀ t₀ ≤ 2 * (2 * n₁) ^ (τ₀ + t₀) := by
  rw [compressionCandCount_def]
  have hfactor :
      ∑ ℓ : Fin (τ₀ + 1), ∑ b : Fin (t₀ + 1), n₁ ^ ℓ.1 * 2 ^ b.1 =
        (∑ ℓ : Fin (τ₀ + 1), n₁ ^ ℓ.1) * (∑ b : Fin (t₀ + 1), 2 ^ b.1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hfactor]
  have hsum_ℓ : ∑ ℓ : Fin (τ₀ + 1), n₁ ^ ℓ.1 ≤ (τ₀ + 1) * n₁ ^ τ₀ := by
    calc
      ∑ ℓ : Fin (τ₀ + 1), n₁ ^ ℓ.1
          ≤ ∑ _ℓ : Fin (τ₀ + 1), n₁ ^ τ₀ :=
            Finset.sum_le_sum fun ℓ _ ↦ Nat.pow_le_pow_right hn₁ (Nat.lt_succ_iff.mp ℓ.isLt)
      _ = (τ₀ + 1) * n₁ ^ τ₀ := by simp
  have hℓ_bound : (τ₀ + 1) * n₁ ^ τ₀ ≤ 2 ^ τ₀ * n₁ ^ τ₀ :=
    Nat.mul_le_mul_right _ (nat_succ_le_two_pow τ₀)
  have h2_le : 2 ≤ 2 * n₁ := by omega
  have hpow_t : 2 ^ t₀ ≤ (2 * n₁) ^ t₀ := Nat.pow_le_pow_left h2_le t₀
  calc
    (∑ ℓ : Fin (τ₀ + 1), n₁ ^ ℓ.1) * (∑ b : Fin (t₀ + 1), 2 ^ b.1)
        ≤ (2 ^ τ₀ * n₁ ^ τ₀) * (2 * 2 ^ t₀) :=
          Nat.mul_le_mul (hsum_ℓ.trans hℓ_bound) (sum_fin_two_pow_le t₀)
    _ = 2 * ((2 * n₁) ^ τ₀ * 2 ^ t₀) := by rw [mul_pow]; ring
    _ ≤ 2 * ((2 * n₁) ^ τ₀ * (2 * n₁) ^ t₀) := by gcongr
    _ = 2 * (2 * n₁) ^ (τ₀ + t₀) := by rw [pow_add]

/-- Total sample complexity of the two-stage ABHLMP20 compression-to-learning reduction:
stage 1 draws `n₁ = compressionBlockCount δ * max 1 (n (ε / 6))` samples to generate
`m = compressionCandCount n₁ (τ (ε / 6)) (t (ε / 6))` candidates, and stage 2 runs Yatracos
selection on `yatracosSampleComplexity m (ε / 3) (δ / 2)` samples. -/
def compressionSampleComplexity (τ t n : ℝ → ℕ) (ε δ : ℝ) : ℕ :=
  let n₁ := compressionBlockCount δ * max 1 (n (ε / 6))
  n₁ + yatracosSampleComplexity (compressionCandCount n₁ (τ (ε / 6)) (t (ε / 6))) (ε / 3) (δ / 2)

/-- Unfolding formula for `compressionSampleComplexity`. -/
lemma compressionSampleComplexity_def (τ t n : ℝ → ℕ) (ε δ : ℝ) :
    compressionSampleComplexity τ t n ε δ =
      let n₁ := compressionBlockCount δ * max 1 (n (ε / 6))
      n₁ + yatracosSampleComplexity
        (compressionCandCount n₁ (τ (ε / 6)) (t (ε / 6))) (ε / 3) (δ / 2) := by
  unfold compressionSampleComplexity
  rfl

/-- Explicit asymptotic upper bound on `compressionSampleComplexity` matching Theorem 4.5 of
Ashtiani--Ben-David--Harvey--Liaw--Mehrabian--Plan (`n(ε/6) * log_3(2/δ)` plus the stage-2
Yatracos complexity with `τ'(ε/6) * log(n₁)` in place of `log m`). -/
lemma compressionSampleComplexity_le (τ t n : ℝ → ℕ) (ε δ : ℝ) :
    let n₁ := compressionBlockCount δ * max 1 (n (ε / 6))
    let τ' := τ (ε / 6) + t (ε / 6)
    compressionSampleComplexity τ t n ε δ ≤
      n₁ + max 1 (Nat.ceil (9 * (2 * (Real.log 2 + (τ' : ℝ) * Real.log (2 * (n₁ : ℝ))) +
        Real.log (4 / δ)) / (2 * (ε / 3) ^ 2))) := by
  intro n₁ τ'
  rw [compressionSampleComplexity_def]
  dsimp only
  refine Nat.add_le_add_left ?_ n₁
  have hm_pos : 0 < compressionCandCount n₁ (τ (ε / 6)) (t (ε / 6)) :=
    compressionCandCount_pos _ _ _
  have hm_ge1 : (1 : ℝ) ≤ (compressionCandCount n₁ (τ (ε / 6)) (t (ε / 6)) : ℝ) := by
    exact_mod_cast hm_pos
  have hn₁_ge1 : 1 ≤ n₁ :=
    Nat.mul_pos (compressionBlockCount_pos δ) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁_ge1
  have hm_le : (compressionCandCount n₁ (τ (ε / 6)) (t (ε / 6)) : ℝ) ≤
      2 * (2 * (n₁ : ℝ)) ^ τ' := by
    exact_mod_cast compressionCandCount_le hn₁_ge1 (τ (ε / 6)) (t (ε / 6))
  have hlog_le : Real.log (max 1 (compressionCandCount n₁ (τ (ε / 6)) (t (ε / 6)) : ℝ)) ≤
      Real.log 2 + (τ' : ℝ) * Real.log (2 * (n₁ : ℝ)) := by
    rw [max_eq_right hm_ge1]
    have hlog := Real.log_le_log (by exact_mod_cast hm_pos) hm_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
    exact hlog
  have hdiv_eq : (2 : ℝ) / (δ / 2) = 4 / δ := by ring
  rw [yatracosSampleComplexity_def, hdiv_eq]
  refine max_le_max_left 1 (Nat.ceil_mono ?_)
  have hnum : 9 * (2 * Real.log (max 1 (compressionCandCount n₁ (τ (ε / 6)) (t (ε / 6)) : ℝ)) +
      Real.log (4 / δ)) ≤
      9 * (2 * (Real.log 2 + (τ' : ℝ) * Real.log (2 * (n₁ : ℝ))) + Real.log (4 / δ)) := by
    linarith
  have hden : 0 ≤ 2 * (ε / 3) ^ 2 := by positivity
  exact div_le_div_of_nonneg_right hnum hden

private def CandIdx (n₁ τ₀ t₀ : ℕ) : Type :=
  Σ (ℓ : Fin (τ₀ + 1)) (b : Fin (t₀ + 1)), (Fin ℓ.1 → Fin n₁) × (Fin b.1 → Bool)

private instance instFintypeCandIdx (n₁ τ₀ t₀ : ℕ) : Fintype (CandIdx n₁ τ₀ t₀) := by
  unfold CandIdx
  infer_instance

private lemma card_candIdx (n₁ τ₀ t₀ : ℕ) :
    Fintype.card (CandIdx n₁ τ₀ t₀) = compressionCandCount n₁ τ₀ t₀ := by
  unfold CandIdx
  rw [compressionCandCount_def, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

private def candEquiv (n₁ τ₀ t₀ : ℕ) :
    CandIdx n₁ τ₀ t₀ ≃ Fin (compressionCandCount n₁ τ₀ t₀) :=
  Fintype.equivFinOfCardEq (card_candIdx n₁ τ₀ t₀)

private def candEval {X : Type*} [MeasurableSpace X] (J : SampleDecoder X)
    (n₁ τ₀ t₀ : ℕ) (S : Fin n₁ → X) (c : CandIdx n₁ τ₀ t₀) : ProbabilityMeasure X :=
  J.decode (List.ofFn fun j : Fin c.1.1 ↦ S (c.2.2.1 j)) (List.ofFn c.2.2.2)

private lemma measurable_candEval {X : Type*} [MeasurableSpace X] (J : SampleDecoder X)
    (hJ : J.IsMeasurable) (n₁ τ₀ t₀ : ℕ) (c : CandIdx n₁ τ₀ t₀) :
    Measurable (fun S : Fin n₁ → X ↦ candEval J n₁ τ₀ t₀ S c) := by
  rcases c with ⟨ℓ, b, idx, bits⟩
  have hpair : Measurable (fun S : Fin n₁ → X ↦
      ((fun j : Fin ℓ.1 ↦ S (idx j)), bits)) :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (idx j)).prodMk measurable_const
  exact (hJ ℓ.1 b.1).comp hpair

private def candMap {X : Type*} [MeasurableSpace X] (J : SampleDecoder X)
    (n₁ τ₀ t₀ : ℕ) (S : Fin n₁ → X) (i : Fin (compressionCandCount n₁ τ₀ t₀)) :
    ProbabilityMeasure X :=
  candEval J n₁ τ₀ t₀ S ((candEquiv n₁ τ₀ t₀).symm i)

private lemma measurable_candMap {X : Type*} [MeasurableSpace X] (J : SampleDecoder X)
    (hJ : J.IsMeasurable) (n₁ τ₀ t₀ : ℕ) :
    Measurable (candMap J n₁ τ₀ t₀) :=
  measurable_pi_iff.mpr fun i ↦
    measurable_candEval J hJ n₁ τ₀ t₀ ((candEquiv n₁ τ₀ t₀).symm i)

/-- Stage-1 deterministic candidate kernel evaluating decoder `J` on every length-`≤ τ₀`
sub-tuple of an `n₁`-sample paired with every bit string of length `≤ t₀`. -/
def compCandidateKernel {X : Type*} [MeasurableSpace X] (J : SampleDecoder X)
    (hJ : J.IsMeasurable) (n₁ τ₀ t₀ : ℕ) :
    Kernel (Fin n₁ → X) (Fin (compressionCandCount n₁ τ₀ t₀) → ProbabilityMeasure X) :=
  Kernel.deterministic (candMap J n₁ τ₀ t₀) (measurable_candMap J hJ n₁ τ₀ t₀)

/-- `compCandidateKernel` is a Markov kernel. -/
instance isMarkovKernel_compCandidateKernel {X : Type*} [MeasurableSpace X]
    (J : SampleDecoder X) (hJ : J.IsMeasurable) (n₁ τ₀ t₀ : ℕ) :
    IsMarkovKernel (compCandidateKernel J hJ n₁ τ₀ t₀) := by
  unfold compCandidateKernel
  infer_instance

private def splitBlocks (k b : ℕ) (X : Type*) [MeasurableSpace X] :
    (Fin (k * b) → X) ≃ᵐ (Fin k → Fin b → X) where
  toEquiv := (Equiv.piCongrLeft (fun _ ↦ X) finProdFinEquiv).symm.trans (Equiv.curry _ _ _)
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    exact measurable_pi_apply (finProdFinEquiv (i, j))
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun p ↦ ?_
    have hm : Measurable (fun g : Fin k → Fin b → X ↦
        g (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) :=
      (measurable_pi_apply _).comp (measurable_pi_apply _)
    simpa [Equiv.piCongrLeft, Equiv.curry] using hm

private lemma splitBlocks_apply {k b : ℕ} {X : Type*} [MeasurableSpace X]
    (S : Fin (k * b) → X) (r : Fin k) (j : Fin b) :
    splitBlocks k b X S r j = S (finProdFinEquiv (r, j)) := rfl

private lemma measurePreserving_splitBlocks {X : Type*} [MeasurableSpace X] (k b : ℕ)
    (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (splitBlocks k b X)
      (Measure.pi fun _ : Fin (k * b) ↦ μ)
      (Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin b ↦ μ) := by
  let e : (Fin k → Fin b → X) ≃ᵐ (Fin (k * b) → X) := (splitBlocks k b X).symm
  refine MeasurePreserving.symm e ?_
  refine ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
  rw [e.map_apply]
  have hpre : e ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun i : Fin k ↦ Set.univ.pi fun j : Fin b ↦ s (finProdFinEquiv (i, j)) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, e, splitBlocks,
      MeasurableEquiv.symm_mk, Equiv.symm_trans_apply, Equiv.curry_symm_apply,
      MeasurableEquiv.coe_mk, Equiv.symm_symm]
    constructor
    · intro h i j
      exact by simpa [Equiv.piCongrLeft] using h (finProdFinEquiv (i, j))
    · intro h p
      have h' := h (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      change _ ∈ s (finProdFinEquiv (finProdFinEquiv.symm p)) at h'
      rw [Equiv.apply_symm_apply] at h'
      simpa [Equiv.piCongrLeft, Function.uncurry] using h'
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ i : Fin k, (Measure.pi fun _ : Fin b ↦ μ)
        (Set.univ.pi fun j : Fin b ↦ s (finProdFinEquiv (i, j))) =
      ∏ i : Fin k, ∏ j : Fin b, μ (s (finProdFinEquiv (i, j))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.pi_pi]
  rw [hprod, ← Fintype.prod_prod_type', finProdFinEquiv.prod_comp (fun p ↦ μ (s p))]

private def prefixKernel {X : Type*} [MeasurableSpace X]
    (N n : ℕ) (K : Kernel (Fin N → X) (ProbabilityMeasure X))
    (fallback : Kernel (Fin n → X) (ProbabilityMeasure X)) :
    Kernel (Fin n → X) (ProbabilityMeasure X) :=
  if h : N ≤ n then
    K.comap (fun (S : Fin n → X) (j : Fin N) ↦ S (Fin.castLE h j))
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE h j))
  else
    fallback

private lemma isMarkovKernel_prefixKernel {X : Type*} [MeasurableSpace X]
    (N n : ℕ) (K : Kernel (Fin N → X) (ProbabilityMeasure X)) [IsMarkovKernel K]
    (fallback : Kernel (Fin n → X) (ProbabilityMeasure X)) [IsMarkovKernel fallback] :
    IsMarkovKernel (prefixKernel N n K fallback) := by
  by_cases h : N ≤ n
  · simp only [prefixKernel, h, ↓reduceDIte]
    infer_instance
  · simp only [prefixKernel, h, ↓reduceDIte]
    infer_instance

private lemma learnsDist_prefixKernel {X : Type*} [MeasurableSpace X]
    {N n : ℕ} (h : N ≤ n) (K : Kernel (Fin N → X) (ProbabilityMeasure X))
    (fallback : Kernel (Fin n → X) (ProbabilityMeasure X))
    (p target : ProbabilityMeasure X) (r δ : ℝ)
    (hlearn : LearnsDist K p target r δ) :
    LearnsDist (prefixKernel N n K fallback) p target r δ := by
  let proj : (Fin n → X) → (Fin N → X) := fun S j ↦ S (Fin.castLE h j)
  have hproj : Measurable proj :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castLE h j)
  let e : Fin N ↪ Fin n := ⟨Fin.castLE h, fun _ _ hab ↦ Fin.ext (by
    simpa using Fin.ext_iff.mp hab)⟩
  have hmp : MeasurePreserving proj
      (Measure.pi fun _ : Fin n ↦ (p : Measure X))
      (Measure.pi fun _ : Fin N ↦ (p : Measure X)) :=
    measurePreserving_precomp_embedding e (fun _ : Fin n ↦ (p : Measure X))
  have hbind : (Measure.pi fun _ : Fin n ↦ (p : Measure X)).bind
        (prefixKernel N n K fallback ·) =
      (Measure.pi fun _ : Fin N ↦ (p : Measure X)).bind (K ·) := by
    simp only [prefixKernel, h, ↓reduceDIte]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.bind_apply hs K.aemeasurable,
      ← hmp.map_eq, lintegral_map (Kernel.measurable_coe K hs) hproj]
    rfl
  rw [learnsDist_iff, hbind]
  exact (learnsDist_iff K p target r δ).mp hlearn

private lemma stage_compression_learnsDist {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    (J : SampleDecoder X) (hJ : J.IsMeasurable) (τ₀ t₀ n_eff : ℕ)
    (p : ProbabilityMeasure X) {err₁ ε₂ δ : ℝ} (hε₂ : 0 < ε₂) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hblock : (2 / 3 : ℝ) ≤ (Measure.pi fun _ : Fin n_eff ↦ (p : Measure X)).real
      {S : Fin n_eff → X | ∃ (L : List X) (B : List Bool),
        L.length ≤ τ₀ ∧ B.length ≤ t₀ ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
          probTvDist (J.decode L B : Measure X) (p : Measure X) ≤ err₁}) :
    let k₁ := compressionBlockCount δ
    let n₀ := max 1 n_eff
    let n₁ := k₁ * n₀
    let m := compressionCandCount n₁ τ₀ t₀
    let n₂ := yatracosSampleComplexity m ε₂ (δ / 2)
    let K₁ := compCandidateKernel J hJ n₁ τ₀ t₀
    have _ : NeZero m := ⟨(compressionCandCount_pos n₁ τ₀ t₀).ne'⟩
    let sel : (Fin m → ProbabilityMeasure X) → (Fin n₂ → X) → ProbabilityMeasure X :=
      fun H S₂ ↦ yatracosSelection (ε₂ / 3) H S₂
    LearnsDist (twoStageSelectKernel K₁ sel (measurable_yatracosSelection (ε₂ / 3)))
      p p (3 * err₁ + ε₂) δ := by
  intro k₁ n₀ n₁ m n₂ K₁ _ sel
  let GoodBlock : Set (Fin n_eff → X) :=
    {S : Fin n_eff → X | ∃ (L : List X) (B : List Bool),
      L.length ≤ τ₀ ∧ B.length ≤ t₀ ∧ (∀ x ∈ L, ∃ i, S i = x) ∧
        probTvDist (J.decode L B : Measure X) (p : Measure X) ≤ err₁}
  have hGoodBlock_eq : GoodBlock =
      ⋃ c : CandIdx n_eff τ₀ t₀,
        {S : Fin n_eff → X |
          probTvDist (candEval J n_eff τ₀ t₀ S c : Measure X) (p : Measure X) ≤ err₁} := by
    ext S
    simp only [GoodBlock, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨L, B, hL, hB, hmem, htv⟩
      let ℓ : Fin (τ₀ + 1) := ⟨L.length, Nat.lt_succ_of_le hL⟩
      let b : Fin (t₀ + 1) := ⟨B.length, Nat.lt_succ_of_le hB⟩
      let idx : Fin ℓ.1 → Fin n_eff := fun j ↦ (hmem L[j.1] (List.getElem_mem j.isLt)).choose
      let bits : Fin b.1 → Bool := fun j ↦ B[j.1]
      have hL_eq : List.ofFn (fun j : Fin ℓ.1 ↦ S (idx j)) = L := by
        refine List.ext_getElem (by simp [ℓ]) fun j hj₁ hj₂ ↦ ?_
        rw [List.getElem_ofFn]
        exact (hmem L[j] (List.getElem_mem hj₂)).choose_spec
      have hB_eq : List.ofFn bits = B := by
        refine List.ext_getElem (by simp [b]) fun j hj₁ hj₂ ↦ ?_
        rw [List.getElem_ofFn]
      refine ⟨⟨ℓ, b, idx, bits⟩, ?_⟩
      change probTvDist (J.decode (List.ofFn fun j ↦ S (idx j)) (List.ofFn bits) : Measure X)
        (p : Measure X) ≤ err₁
      rwa [hL_eq, hB_eq]
    · rintro ⟨⟨ℓ, b, idx, bits⟩, htv⟩
      refine ⟨List.ofFn (fun j : Fin ℓ.1 ↦ S (idx j)), List.ofFn bits, ?_, ?_, ?_, htv⟩
      · simpa using Nat.lt_succ_iff.mp ℓ.isLt
      · simpa using Nat.lt_succ_iff.mp b.isLt
      · intro x hx
        rw [List.mem_ofFn] at hx
        rcases hx with ⟨j, rfl⟩
        exact ⟨idx j, rfl⟩
  have hGoodBlock_meas : MeasurableSet GoodBlock := by
    rw [hGoodBlock_eq]
    refine MeasurableSet.iUnion fun c ↦ ?_
    exact (measurable_candEval J hJ n_eff τ₀ t₀ c) (measurableSet_ball_probTvDist p err₁)
  let G₁ : Set (Fin m → ProbabilityMeasure X) :=
    {H | ∃ i : Fin m, probTvDist (H i : Measure X) (p : Measure X) ≤ err₁}
  have hG₁ : MeasurableSet G₁ := by
    have heq : G₁ = ⋃ i : Fin m, Function.eval i ⁻¹'
        {q : ProbabilityMeasure X | probTvDist (q : Measure X) (p : Measure X) ≤ err₁} := by
      ext H; simp [G₁]
    rw [heq]
    exact MeasurableSet.iUnion fun i ↦
      (measurable_pi_apply i) (measurableSet_ball_probTvDist p err₁)
  have h1 : 1 - δ / 2 ≤
      (K₁ ∘ₘ (Measure.pi fun _ : Fin n₁ ↦ (p : Measure X))).real G₁ := by
    let μ₁ : Measure (Fin n₁ → X) := Measure.pi fun _ : Fin n₁ ↦ (p : Measure X)
    let μ₀ : Measure (Fin n₀ → X) := Measure.pi fun _ : Fin n₀ ↦ (p : Measure X)
    let μ_eff : Measure (Fin n_eff → X) := Measure.pi fun _ : Fin n_eff ↦ (p : Measure X)
    have hn_le : n_eff ≤ n₀ := le_max_right 1 n_eff
    let proj : (Fin n₀ → X) → (Fin n_eff → X) := fun B j ↦ B (Fin.castLE hn_le j)
    let e_le : Fin n_eff ↪ Fin n₀ := ⟨Fin.castLE hn_le, fun _ _ hab ↦ Fin.ext (by
      simpa using Fin.ext_iff.mp hab)⟩
    have hmp_proj : MeasurePreserving proj μ₀ μ_eff :=
      measurePreserving_precomp_embedding e_le (fun _ : Fin n₀ ↦ (p : Measure X))
    let BadBlock : Set (Fin n₀ → X) := proj ⁻¹' GoodBlockᶜ
    have hBadBlock_meas : MeasurableSet BadBlock := hmp_proj.measurable hGoodBlock_meas.compl
    have hBadBlock_le : μ₀.real BadBlock ≤ 1 / 3 := by
      have heq : μ₀.real BadBlock = μ_eff.real GoodBlockᶜ := by
        rw [Measure.real_def, Measure.real_def,
          hmp_proj.measure_preimage hGoodBlock_meas.compl.nullMeasurableSet]
      rw [heq, measureReal_compl hGoodBlock_meas, probReal_univ]
      linarith
    have hmp_blocks : MeasurePreserving (splitBlocks k₁ n₀ X) μ₁ (Measure.pi fun _ : Fin k₁ ↦ μ₀) :=
      measurePreserving_splitBlocks k₁ n₀ (p : Measure X)
    let AllBad : Set (Fin n₁ → X) :=
      splitBlocks k₁ n₀ X ⁻¹' (Set.univ.pi fun _ : Fin k₁ ↦ BadBlock)
    have hAllBad_meas : MeasurableSet AllBad :=
      (splitBlocks k₁ n₀ X).measurable (MeasurableSet.univ_pi fun _ ↦ hBadBlock_meas)
    have hAllBad_le : μ₁.real AllBad ≤ δ / 2 := by
      have hmeas_eq : μ₁ AllBad = (μ₀ BadBlock) ^ k₁ := by
        rw [hmp_blocks.measure_preimage
            (MeasurableSet.univ_pi fun _ ↦ hBadBlock_meas).nullMeasurableSet,
          Measure.pi_pi, Finset.prod_const, Finset.card_fin]
      rw [Measure.real_def, hmeas_eq, ENNReal.toReal_pow]
      exact (pow_le_pow_left₀ measureReal_nonneg hBadBlock_le k₁).trans
        (one_third_pow_compressionBlockCount_le hδ0)
    have hpre_sub : (candMap J n₁ τ₀ t₀ ⁻¹' G₁)ᶜ ⊆ AllBad := by
      intro S₁ hS₁
      simp only [Set.mem_compl_iff, Set.mem_preimage] at hS₁
      simp only [AllBad, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        BadBlock, Set.mem_compl_iff, proj]
      intro r hgood
      rw [hGoodBlock_eq] at hgood
      rcases Set.mem_iUnion.mp hgood with ⟨⟨ℓ, b, idx, bits⟩, htv⟩
      let idx₁ : Fin ℓ.1 → Fin n₁ := fun j ↦ finProdFinEquiv (r, Fin.castLE hn_le (idx j))
      let i₁ : Fin m := candEquiv n₁ τ₀ t₀ ⟨ℓ, b, idx₁, bits⟩
      have hc_eq : (candEquiv n₁ τ₀ t₀).symm i₁ = ⟨ℓ, b, idx₁, bits⟩ :=
        Equiv.symm_apply_apply _ _
      have heval_eq : candMap J n₁ τ₀ t₀ S₁ i₁ =
          candEval J n_eff τ₀ t₀
            (fun j : Fin n_eff ↦ splitBlocks k₁ n₀ X S₁ r (Fin.castLE hn_le j))
            ⟨ℓ, b, idx, bits⟩ := by
        rw [candMap, hc_eq]
        rfl
      have hnot : ¬ probTvDist (candMap J n₁ τ₀ t₀ S₁ i₁ : Measure X) (p : Measure X) ≤ err₁ :=
        fun h ↦ hS₁ ⟨i₁, h⟩
      rw [heval_eq] at hnot
      exact absurd htv hnot
    have hpre_meas : MeasurableSet (candMap J n₁ τ₀ t₀ ⁻¹' G₁) :=
      (measurable_candMap J hJ n₁ τ₀ t₀) hG₁
    have hcomp_eq : (K₁ ∘ₘ μ₁).real G₁ = μ₁.real (candMap J n₁ τ₀ t₀ ⁻¹' G₁) := by
      change ((Kernel.deterministic (candMap J n₁ τ₀ t₀) _) ∘ₘ μ₁).real G₁ = _
      rw [Measure.deterministic_comp_eq_map,
        map_measureReal_apply (measurable_candMap J hJ n₁ τ₀ t₀) hG₁]
    have hcompl_le : μ₁.real (candMap J n₁ τ₀ t₀ ⁻¹' G₁)ᶜ ≤ δ / 2 :=
      (measureReal_mono hpre_sub).trans hAllBad_le
    rw [hcomp_eq]
    have hsum : μ₁.real (candMap J n₁ τ₀ t₀ ⁻¹' G₁) +
        μ₁.real (candMap J n₁ τ₀ t₀ ⁻¹' G₁)ᶜ = 1 :=
      (measureReal_add_measureReal_compl hpre_meas).trans probReal_univ
    linarith
  have h2 : ∀ H ∈ G₁, 1 - δ / 2 ≤
      (Measure.pi fun _ : Fin n₂ ↦ (p : Measure X)).real
        {S₂ : Fin n₂ → X |
          probTvDist (sel H S₂ : Measure X) (p : Measure X) ≤ 3 * err₁ + ε₂} := by
    intro H ⟨iStar, hiStar⟩
    have hconf := yatracosSelection_tvDist_confidence H p hε₂
      (by linarith : 0 < δ / 2) (by linarith : δ / 2 ≤ 1) le_rfl
    refine hconf.trans (measureReal_mono fun S₂ hS₂ ↦ ?_)
    have hsel_le := hS₂ iStar
    change probTvDist (yatracosSelection (ε₂ / 3) H S₂ : Measure X) (p : Measure X) ≤
      3 * err₁ + ε₂
    rw [probTvDist_def] at hiStar ⊢
    linarith
  have hstage := learnsDist_twoStageSelectKernel K₁ sel (measurable_yatracosSelection (ε₂ / 3))
    p p (by linarith) (by linarith) G₁ hG₁ h1 h2
  simpa only [show δ / 2 + δ / 2 = δ by ring] using hstage

private def abhlmpStageKernel {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    (J : SampleDecoder X) (hJ : J.IsMeasurable) (τ t n : ℝ → ℕ) (ε δ : ℝ) :
    Kernel (Fin (compressionSampleComplexity τ t n ε δ) → X) (ProbabilityMeasure X) :=
  let n₁ := compressionBlockCount δ * max 1 (n (ε / 6))
  let m := compressionCandCount n₁ (τ (ε / 6)) (t (ε / 6))
  have _ : NeZero m := ⟨(compressionCandCount_pos n₁ (τ (ε / 6)) (t (ε / 6))).ne'⟩
  twoStageSelectKernel (compCandidateKernel J hJ n₁ (τ (ε / 6)) (t (ε / 6)))
    (fun H S₂ ↦ yatracosSelection ((ε / 3) / 3) H S₂)
    (measurable_yatracosSelection ((ε / 3) / 3))

private def abhlmpLearner {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    (J : SampleDecoder X) (hJ : J.IsMeasurable) (τ t n : ℝ → ℕ)
    (q₀ : ProbabilityMeasure X) (ε δ : ℝ) (k : ℕ) :
    Kernel (Fin k → X) (ProbabilityMeasure X) :=
  prefixKernel (compressionSampleComplexity τ t n ε δ) k
    (abhlmpStageKernel J hJ τ t n ε δ)
    (Kernel.deterministic (fun _ ↦ q₀) measurable_const)

private lemma isMarkovKernel_abhlmpStageKernel {X : Type*} [MeasurableSpace X]
    [CountablyGenerated X] (J : SampleDecoder X) (hJ : J.IsMeasurable) (τ t n : ℝ → ℕ)
    (ε δ : ℝ) : IsMarkovKernel (abhlmpStageKernel J hJ τ t n ε δ) := by
  unfold abhlmpStageKernel
  have _ : NeZero (compressionCandCount (compressionBlockCount δ * max 1 (n (ε / 6)))
      (τ (ε / 6)) (t (ε / 6))) := ⟨(compressionCandCount_pos _ _ _).ne'⟩
  exact isMarkovKernel_twoStageSelectKernel _ _ _

private lemma isMarkovKernel_abhlmpLearner {X : Type*} [MeasurableSpace X] [CountablyGenerated X]
    (J : SampleDecoder X) (hJ : J.IsMeasurable) (τ t n : ℝ → ℕ)
    (q₀ : ProbabilityMeasure X) (ε δ : ℝ) (k : ℕ) :
    IsMarkovKernel (abhlmpLearner J hJ τ t n q₀ ε δ k) := by
  unfold abhlmpLearner
  have _ := isMarkovKernel_abhlmpStageKernel J hJ τ t n ε δ
  let fallback : Kernel (Fin k → X) (ProbabilityMeasure X) :=
    Kernel.deterministic (fun _ ↦ q₀) measurable_const
  have _ : IsMarkovKernel fallback := Kernel.isMarkovKernel_deterministic measurable_const
  exact isMarkovKernel_prefixKernel _ _ _ _

/-- **ABHLMP20 Theorem 4.5 (`compression implies robust learning`)**: if a nonempty class `C` on
a countably generated space admits a measurable `(τ, t, n)` `r`-robust compression scheme with
`0 < r`, then `C` is `max 3 (2 / r)`-robustly learnable with explicit sample complexity
`compressionSampleComplexity τ t n`. -/
theorem abhlmp_compression_implies_robust_learning {X : Type*} [MeasurableSpace X]
    [CountablyGenerated X] {C : Set (ProbabilityMeasure X)} (hC : C.Nonempty)
    {τ t n : ℝ → ℕ} {r : ℝ} (hr : 0 < r)
    (hcomp : HasMeasurableRobustCompressionWith C τ t n r) :
    IsAlphaRobustlyLearnable C (max 3 (2 / r)) ∧
      ∃ (A : ℝ → ℝ → (k : ℕ) → Kernel (Fin k → X) (ProbabilityMeasure X))
        (_ : ∀ ε δ k, IsMarkovKernel (A ε δ k)),
        ∀ (p : ProbabilityMeasure X) ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
          ∀ ⦃k : ℕ⦄, compressionSampleComplexity τ t n ε δ ≤ k →
            LearnsDist (A ε δ k) p p (max 3 (2 / r) * distToClass p C + ε) δ := by
  rcases hcomp with ⟨_, J, hJ_meas, hJ_comp⟩
  let A := abhlmpLearner J hJ_meas τ t n hC.some
  have hK_A : ∀ ε δ k, IsMarkovKernel (A ε δ k) :=
    fun ε δ k ↦ isMarkovKernel_abhlmpLearner J hJ_meas τ t n hC.some ε δ k
  have hlearn : ∀ (p : ProbabilityMeasure X) ⦃ε δ : ℝ⦄, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
      ∀ ⦃k : ℕ⦄, compressionSampleComplexity τ t n ε δ ≤ k →
        LearnsDist (A ε δ k) p p (max 3 (2 / r) * distToClass p C + ε) δ := by
    intro p ε δ hε0 hε1 hδ0 hδ1 k hk
    have _ := hK_A ε δ k
    have hdist_nonneg : 0 ≤ distToClass p C := distToClass_nonneg hC p
    by_cases hdist_half : r / 2 ≤ distToClass p C
    · have h2r : 1 ≤ (2 / r) * distToClass p C := by
        have h1 : (2 / r) * (r / 2) ≤ (2 / r) * distToClass p C :=
          mul_le_mul_of_nonneg_left hdist_half (by positivity)
        have h2 : (2 / r) * (r / 2) = 1 := by field_simp [hr.ne']
        linarith
      have hmax : (2 / r) * distToClass p C ≤ max 3 (2 / r) * distToClass p C :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hdist_nonneg
      exact learnsDist_of_one_le (A ε δ k) p p (by linarith) hδ0.le
    · have hdist_lt : distToClass p C < r / 2 := not_le.mp hdist_half
      let slack : ℝ := min ((r - distToClass p C) / 2) (ε / 18)
      have hslack_pos : 0 < slack := lt_min (by linarith) (by positivity)
      obtain ⟨q, hqC, hq_lt⟩ := exists_probTvDist_lt_distToClass_add hC hslack_pos
      have hq_le_r : probTvDist (p : Measure X) (q : Measure X) ≤ r := by
        have h1 : probTvDist (p : Measure X) (q : Measure X) <
            distToClass p C + (r - distToClass p C) / 2 :=
          hq_lt.trans_le (add_le_add le_rfl (min_le_left _ _))
        linarith
      have hq_lt_eps : probTvDist (p : Measure X) (q : Measure X) < distToClass p C + ε / 18 :=
        hq_lt.trans_le (add_le_add le_rfl (min_le_right _ _))
      have hblock := hJ_comp hqC p hq_le_r (by linarith : 0 < ε / 6) (by linarith : ε / 6 < 1)
      have hstage := stage_compression_learnsDist J hJ_meas (τ (ε / 6)) (t (ε / 6)) (n (ε / 6))
        p (err₁ := probTvDist (p : Measure X) (q : Measure X) + ε / 6) (ε₂ := ε / 3)
        (by positivity) hδ0 hδ1 hblock
      have hstage_pref : LearnsDist (A ε δ k) p p
          (3 * (probTvDist (p : Measure X) (q : Measure X) + ε / 6) + ε / 3) δ :=
        learnsDist_prefixKernel hk (abhlmpStageKernel J hJ_meas τ t n ε δ)
          (Kernel.deterministic (fun _ ↦ hC.some) measurable_const) p p
          (3 * (probTvDist (p : Measure X) (q : Measure X) + ε / 6) + ε / 3) δ hstage
      have h3 : 3 * distToClass p C ≤ max 3 (2 / r) * distToClass p C :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hdist_nonneg
      exact hstage_pref.mono (by linarith) le_rfl
  exact ⟨(isAlphaRobustlyLearnable_iff C (max 3 (2 / r))).mpr
    ⟨hC, A, hK_A, compressionSampleComplexity τ t n, hlearn⟩, A, hK_A, hlearn⟩

/-- **ABHLMP20 Theorem 4.5 (realizable companion)**: if a class `C` on a countably generated space
admits a measurable `(τ, t, n)` realizable compression scheme, then `C` is realizably learnable
with sample complexity `compressionSampleComplexity τ t n`. -/
theorem abhlmp_realizable_compression_implies_learning {X : Type*} [MeasurableSpace X]
    [CountablyGenerated X] {C : Set (ProbabilityMeasure X)} {τ t n : ℝ → ℕ}
    (hcomp : HasMeasurableRealizableCompressionWith C τ t n) :
    IsRealizablyLearnableWith C (compressionSampleComplexity τ t n) := by
  rcases hcomp with ⟨J, hJ_meas, hJ_comp⟩
  let q₀ : ProbabilityMeasure X := J.decode [] []
  let A := abhlmpLearner J hJ_meas τ t n q₀
  have hK_A : ∀ ε δ k, IsMarkovKernel (A ε δ k) :=
    fun ε δ k ↦ isMarkovKernel_abhlmpLearner J hJ_meas τ t n q₀ ε δ k
  refine (isRealizablyLearnableWith_iff C (compressionSampleComplexity τ t n)).mpr ⟨A, hK_A, ?_⟩
  intro p hp ε δ hε0 hε1 hδ0 hδ1 k hk
  have _ := hK_A ε δ k
  have hblock := hJ_comp hp (by linarith : 0 < ε / 6) (by linarith : ε / 6 < 1)
  have hstage := stage_compression_learnsDist J hJ_meas (τ (ε / 6)) (t (ε / 6)) (n (ε / 6))
    p (err₁ := ε / 6) (ε₂ := ε / 3) (by positivity) hδ0 hδ1 hblock
  have hstage_pref : LearnsDist (A ε δ k) p p (3 * (ε / 6) + ε / 3) δ :=
    learnsDist_prefixKernel hk (abhlmpStageKernel J hJ_meas τ t n ε δ)
      (Kernel.deterministic (fun _ ↦ q₀) measurable_const) p p
      (3 * (ε / 6) + ε / 3) δ hstage
  exact hstage_pref.mono (by linarith) le_rfl

/-- Countable discrete specialization of `abhlmp_compression_implies_robust_learning`: on any
`[Countable X] [DiscreteMeasurableSpace X]` (in particular `ℕ × ℕ`), `HasAlphaRobustCompression C α`
alone implies `IsAlphaRobustlyLearnable C α` without an explicit `IsMeasurable` hypothesis. -/
theorem abhlmp_discrete_compression_implies_robust_learning {X : Type*} [MeasurableSpace X]
    [Countable X] [DiscreteMeasurableSpace X] {C : Set (ProbabilityMeasure X)} (hC : C.Nonempty)
    {α : ℝ} (hcomp : HasAlphaRobustCompression C α) :
    IsAlphaRobustlyLearnable C α := by
  rw [hasAlphaRobustCompression_def] at hcomp
  rcases hcomp with ⟨τ, t, n, r, hr, hmax, hr_comp⟩
  have hmeas : HasMeasurableRobustCompressionWith C τ t n r :=
    (hasRobustCompressionWith_iff_measurable C τ t n r).mp hr_comp
  exact (abhlmp_compression_implies_robust_learning hC hr hmeas).1.mono hmax

end CompressionToLearning

/-! ### 3. Size-1 realizable sample compression scheme for `Q_g` (`Arxiv_version.tex:1927-1945`) -/

section QgSizeOneCompression

private lemma decide_indicator_true {g : ℕ → ℕ} {i j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ g j) :
    decide (4 ≤ (i, 2 * j + 2).2 ∧ (i, 2 * j + 2).2 % 2 = 0 ∧
      ((i, 2 * j + 2).2 - 2) / 2 ≤ g (((i, 2 * j + 2).2 - 2) / 2)) = true := by
  simp only [decide_eq_true_eq]
  refine ⟨by omega, by omega, ?_⟩
  have hj_eq : (2 * j + 2 - 2) / 2 = j := by omega
  rwa [hj_eq]

/-- Size-1 decoder for `Q_g g`: scans `L` for the first indicator pair `(i, 2 * j + 2)` with
`1 ≤ j ≤ g j` and outputs `qDist i j (g j)`, falling back to `diracNatPair (0, 0)`. -/
def qGCompressionDecoder (g : ℕ → ℕ) : SampleDecoder (ℕ × ℕ) where
  decode L _ :=
    match L.find? (fun z : ℕ × ℕ ↦
      decide (4 ≤ z.2 ∧ z.2 % 2 = 0 ∧ (z.2 - 2) / 2 ≤ g ((z.2 - 2) / 2))) with
    | some z =>
      if hz : 4 ≤ z.2 ∧ z.2 % 2 = 0 ∧ (z.2 - 2) / 2 ≤ g ((z.2 - 2) / 2) then
        qDist z.1 ((z.2 - 2) / 2) (g ((z.2 - 2) / 2)) (by omega) hz.2.2
      else
        diracNatPair (0, 0)
    | none => diracNatPair (0, 0)

/-- Unfolding formula for `(qGCompressionDecoder g).decode`. -/
lemma qGCompressionDecoder_decode_def (g : ℕ → ℕ) (L : List (ℕ × ℕ)) (B : List Bool) :
    (qGCompressionDecoder g).decode L B =
      match L.find? (fun z : ℕ × ℕ ↦
        decide (4 ≤ z.2 ∧ z.2 % 2 = 0 ∧ (z.2 - 2) / 2 ≤ g ((z.2 - 2) / 2))) with
      | some z =>
        if hz : 4 ≤ z.2 ∧ z.2 % 2 = 0 ∧ (z.2 - 2) / 2 ≤ g ((z.2 - 2) / 2) then
          qDist z.1 ((z.2 - 2) / 2) (g ((z.2 - 2) / 2)) (by omega) hz.2.2
        else
          diracNatPair (0, 0)
      | none => diracNatPair (0, 0) := by
  unfold qGCompressionDecoder
  rfl

private lemma qGCompressionDecoder_decode_nil (g : ℕ → ℕ) :
    (qGCompressionDecoder g).decode [] [] = diracNatPair (0, 0) := by
  rw [qGCompressionDecoder_decode_def]
  rfl

private lemma qGCompressionDecoder_decode_indicator {g : ℕ → ℕ} {i j : ℕ}
    (hj : 1 ≤ j) (hjk : j ≤ g j) :
    (qGCompressionDecoder g).decode [(i, 2 * j + 2)] [] = qDist i j (g j) hj hjk := by
  have hfind : List.find? (fun z : ℕ × ℕ ↦
      decide (4 ≤ z.2 ∧ z.2 % 2 = 0 ∧ (z.2 - 2) / 2 ≤ g ((z.2 - 2) / 2)))
      [(i, 2 * j + 2)] = some (i, 2 * j + 2) :=
    List.find?_cons_of_pos (decide_indicator_true hj hjk)
  rw [qGCompressionDecoder_decode_def, hfind]
  dsimp only
  have hz : 4 ≤ (i, 2 * j + 2).2 ∧ (i, 2 * j + 2).2 % 2 = 0 ∧
      ((i, 2 * j + 2).2 - 2) / 2 ≤ g (((i, 2 * j + 2).2 - 2) / 2) := by
    refine ⟨by omega, by omega, ?_⟩
    have hj_eq : (2 * j + 2 - 2) / 2 = j := by omega
    rwa [hj_eq]
  rw [dite_eq_left_of_eq_true (eq_true hz)]
  have h_eq : ∀ j' hj' hjk', j' = j → qDist i j' (g j') hj' hjk' = qDist i j (g j) hj hjk := by
    rintro _ _ _ rfl; rfl
  exact h_eq _ _ _ (by omega)

/-- Repaired size-1 realizable compression scheme for `Q_g g`: for monotone `g : ℕ → ℕ`,
`Q_g g` admits `(1, 0, max 1 ⌈log 3 * g ⌊1 / ε⌋₊⌉₊)` realizable sample compression. -/
theorem qG_hasSizeOneRealizableCompression {g : ℕ → ℕ} (hg_mono : Monotone g) :
    HasRealizableCompressionWith (Q_g g) (fun _ ↦ 1) (fun _ ↦ 0)
      (fun ε ↦ max 1 (Nat.ceil (Real.log 3 * (g (Nat.floor (1 / ε)) : ℝ)))) := by
  rw [hasRealizableCompressionWith_iff]
  refine ⟨qGCompressionDecoder g, fun q hq ε hε0 _ ↦ ?_⟩
  rcases (mem_Q_g_iff.mp hq) with ⟨i, j, hj, hjk, rfl⟩
  let n : ℕ := max 1 (Nat.ceil (Real.log 3 * (g (Nat.floor (1 / ε)) : ℝ)))
  let μ : Measure (ℕ × ℕ) := (qDist i j (g j) hj hjk : Measure (ℕ × ℕ))
  by_cases hjeps : 1 / (j : ℝ) ≤ ε
  · have huniv : {S : Fin n → ℕ × ℕ | ∃ (L : List (ℕ × ℕ)) (B : List Bool),
        L.length ≤ 1 ∧ B.length ≤ 0 ∧ (∀ x ∈ L, ∃ t, S t = x) ∧
          probTvDist ((qGCompressionDecoder g).decode L B : Measure (ℕ × ℕ)) μ ≤ ε} =
        Set.univ := by
      ext S
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨[], [], by simp, by simp, by simp, ?_⟩
      rw [qGCompressionDecoder_decode_nil, probTvDist_diracNatPair_qDist]
      exact hjeps
    rw [huniv, probReal_univ]
    norm_num
  · push Not at hjeps
    have hj_lt : (j : ℝ) < 1 / ε := by
      rwa [lt_div_iff₀ hε0, mul_comm, ← lt_div_iff₀ (Nat.cast_pos.mpr hj : (0 : ℝ) < j)]
    have hj_floor : j ≤ Nat.floor (1 / ε) := Nat.le_floor hj_lt.le
    have hg_le : g j ≤ g (Nat.floor (1 / ε)) := hg_mono hj_floor
    have hg_floor_pos : 1 ≤ g (Nat.floor (1 / ε)) := hj.trans (hjk.trans hg_le)
    have hg_j_pos : 1 ≤ g j := hj.trans hjk
    let B₁ : Set (ℕ × ℕ) := ({(i, 2 * j + 2)} : Set (ℕ × ℕ))ᶜ
    let S₁ : Set (Fin n → ℕ × ℕ) := Set.univ.pi fun _ ↦ B₁
    have hB₁_val : μ B₁ = ENNReal.ofReal (1 - 1 / (g j : ℝ)) := by
      have hsing : μ {(i, 2 * j + 2)} = ENNReal.ofReal (1 / (g j : ℝ)) := by
        rw [← ofReal_measureReal (μ := μ) (s := {(i, 2 * j + 2)})]
        congr 1
        exact qDist_real_singleton_indicator i j (g j) hj hjk
      rw [measure_compl (measurableSet_singleton _) (measure_ne_top μ _), measure_univ, hsing,
        ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
    have hS₁_real : (Measure.pi fun _ : Fin n ↦ μ).real S₁ = (1 - 1 / (g j : ℝ)) ^ n := by
      rw [Measure.real_def, Measure.pi_pi, Finset.prod_const, Finset.card_fin, hB₁_val,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal]
      exact sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hg_j_pos) (by positivity))
    have hS₁c_sub : S₁ᶜ ⊆ {S : Fin n → ℕ × ℕ | ∃ (L : List (ℕ × ℕ)) (B : List Bool),
        L.length ≤ 1 ∧ B.length ≤ 0 ∧ (∀ x ∈ L, ∃ t, S t = x) ∧
          probTvDist ((qGCompressionDecoder g).decode L B : Measure (ℕ × ℕ)) μ ≤ ε} := by
      intro S hS
      have hhit : ∃ t : Fin n, S t = (i, 2 * j + 2) := by
        by_contra hno
        push Not at hno
        exact hS fun t _ ↦ hno t
      rcases hhit with ⟨t, ht⟩
      refine ⟨[(i, 2 * j + 2)], [], by simp, by simp, ?_, ?_⟩
      · intro x hx
        rw [List.mem_singleton] at hx
        exact ⟨t, ht.trans hx.symm⟩
      · rw [qGCompressionDecoder_decode_indicator hj hjk, probTvDist_self]
        exact hε0.le
    have h_pow_le : (1 - 1 / (g j : ℝ)) ^ n ≤ 1 / 3 := by
      have hbase_nonneg : 0 ≤ 1 - 1 / (g j : ℝ) :=
        sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hg_j_pos) (by positivity))
      have hexp1 : 1 - 1 / (g j : ℝ) ≤ Real.exp (-(1 / (g j : ℝ))) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (g j : ℝ)))
      have hexp_n : (1 - 1 / (g j : ℝ)) ^ n ≤ Real.exp (-(n : ℝ) / (g j : ℝ)) := by
        calc
          (1 - 1 / (g j : ℝ)) ^ n
              ≤ (Real.exp (-(1 / (g j : ℝ)))) ^ n := pow_le_pow_left₀ hbase_nonneg hexp1 n
          _ = Real.exp ((n : ℝ) * (-(1 / (g j : ℝ)))) := (Real.exp_nat_mul _ n).symm
          _ = Real.exp (-(n : ℝ) / (g j : ℝ)) := by ring_nf
      have hg_pos_real : (0 : ℝ) < (g (Nat.floor (1 / ε)) : ℝ) := by positivity
      have hn_ceil : Nat.ceil (Real.log 3 * (g (Nat.floor (1 / ε)) : ℝ)) ≤ n := le_max_right _ _
      have hlog_le : Real.log 3 ≤ (n : ℝ) / (g (Nat.floor (1 / ε)) : ℝ) :=
        (le_div_iff₀ hg_pos_real).mpr ((Nat.ceil_le).mp hn_ceil)
      have hdiv_le : (n : ℝ) / (g (Nat.floor (1 / ε)) : ℝ) ≤ (n : ℝ) / (g j : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by exact_mod_cast hg_le)
      have hneg_le : -(n : ℝ) / (g j : ℝ) ≤ Real.log (1 / 3 : ℝ) := by
        have hlog13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
        rw [neg_div]
        linarith
      calc
        (1 - 1 / (g j : ℝ)) ^ n ≤ Real.exp (-(n : ℝ) / (g j : ℝ)) := hexp_n
        _ ≤ Real.exp (Real.log (1 / 3 : ℝ)) := Real.exp_le_exp.mpr hneg_le
        _ = 1 / 3 := Real.exp_log (by norm_num)
    have hS₁c_real :
        (Measure.pi fun _ : Fin n ↦ μ).real S₁ᶜ =
          1 - (Measure.pi fun _ : Fin n ↦ μ).real S₁ := by
      rw [measureReal_compl .of_discrete, probReal_univ]
    have hmono := measureReal_mono (μ := Measure.pi fun _ : Fin n ↦ μ) hS₁c_sub
    linarith

/-- Any monotone `g : ℕ → ℕ` gives `HasRealizableCompression (Q_g g)`. -/
theorem qG_hasRealizableCompression {g : ℕ → ℕ} (hg_mono : Monotone g) :
    HasRealizableCompression (Q_g g) := by
  rw [hasRealizableCompression_def]
  exact ⟨_, _, _, qG_hasSizeOneRealizableCompression hg_mono⟩

end QgSizeOneCompression

/-! ### 4. Compression separation theorems (`thm:compression2`, `thm:compression`) -/

section CompressionSeparations

/-- Parametric compression separation for `Q_g g`: for every monotone superlinear `g : ℕ → ℕ`,
`Q_g g` admits a realizable sample compression scheme yet fails to admit an `α`-robust sample
compression scheme for every `α : ℝ`. -/
theorem qG_compression_separation {g : ℕ → ℕ} (hg_mono : Monotone g)
    (hg_super : ∀ c : ℝ, ∃ N : ℕ, ∀ t, N ≤ t → c * (t : ℝ) ≤ (g t : ℝ)) :
    HasRealizableCompression (Q_g g) ∧ ∀ α : ℝ, ¬ HasAlphaRobustCompression (Q_g g) α := by
  refine ⟨qG_hasRealizableCompression hg_mono, fun α hα ↦ ?_⟩
  have hC : (Q_g g).Nonempty := q_g_nonempty_of_superlinear hg_super
  have hrobust : IsAlphaRobustlyLearnable (Q_g g) α :=
    abhlmp_discrete_compression_implies_robust_learning hC hα
  exact (thm_realizable_not_agnostic hg_mono hg_super).2 α hrobust

private lemma sq_superlinear_sc :
    ∀ c : ℝ, ∃ N : ℕ, ∀ t, N ≤ t → c * (t : ℝ) ≤ (((fun n : ℕ ↦ n ^ 2) t : ℕ) : ℝ) := by
  intro c
  refine ⟨Nat.ceil c, fun t ht ↦ ?_⟩
  have hct : c ≤ (t : ℝ) := (Nat.ceil_le).mp ht
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  calc
    c * (t : ℝ) ≤ (t : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_right hct ht0
    _ = (((t ^ 2 : ℕ) : ℝ)) := by push_cast; ring

/-- Formal Theorem `thm:compression2` (`Arxiv_version.tex:1120-1123`): for every `α : ℝ`,
the existence of a realizable compression scheme does not imply the existence of an `α`-robust
compression scheme; specifically, there exists a distribution class over `ℕ × ℕ` that admits a
realizable compression scheme yet fails to admit an `α`-robust compression scheme for every
`α : ℝ`. -/
theorem thm_compression2 :
    (∀ α : ℝ, ¬ ∀ C : Set (ProbabilityMeasure (ℕ × ℕ)),
      HasRealizableCompression C → HasAlphaRobustCompression C α) ∧
    (∃ C : Set (ProbabilityMeasure (ℕ × ℕ)),
      HasRealizableCompression C ∧ ∀ α : ℝ, ¬ HasAlphaRobustCompression C α) := by
  let g : ℕ → ℕ := fun t ↦ t ^ 2
  have hg_mono : Monotone g := fun _ _ hab ↦ Nat.pow_le_pow_left hab 2
  obtain ⟨hreal, hnot_rob⟩ := qG_compression_separation hg_mono sq_superlinear_sc
  exact ⟨fun α hall ↦ hnot_rob α (hall (Q_g g) hreal), Q_g g, hreal, hnot_rob⟩

/-- Informal Theorem `thm:compression` (`Arxiv_version.tex:282-285`): there exists a distribution
class over `ℕ × ℕ` that admits a realizable sample compression scheme, yet admits no `α`-robust
sample compression scheme for any `α : ℝ`. -/
theorem thm_compression :
    ∃ C : Set (ProbabilityMeasure (ℕ × ℕ)),
      HasRealizableCompression C ∧ ∀ α : ℝ, ¬ HasAlphaRobustCompression C α :=
  (thm_compression2).2

end CompressionSeparations

end Papers.arxiv_2406_17814

end
