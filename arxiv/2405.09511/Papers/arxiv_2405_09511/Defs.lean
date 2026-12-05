module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Stability via resampling: statistical problems beyond the real line",
   arXiv:2405.09511v2, https://arxiv.org/abs/2405.09511v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Algorithmic Stability Framework and Resampling Bagging Definitions

This module formalizes the metric-space algorithmic stability framework and general resampling
bagging definitions from Sections 2 and 3 of Soloff, Barber, and Willett (`arXiv:2405.09511`):

1. **Randomized algorithms & leave-one-out datasets** (`sec:framework`): uniform random seed
   measure `seedMeasure` on `[0, 1]`, `RandomizedAlgorithm`, deterministic embedding
   `DeterministicAlgorithm.toRandomized`, and leave-one-out deletion `leaveOneOut`.
2. **Mean-square and tail stability** (`def:bstability`, `def:stability`, `prop:stability_defs`):
   `HasMeanSquareStability`, `HasTailStability`, Markov's tail bound from mean-square stability,
   and bounded-diameter mean-square bound from tail stability.
3. **Resampling bags, bagging, and derandomized bagging** (`sec:bagging`, `def:bag`,
   `def:derand-bag`, `asm:cq_n`): finite index sequences `Bag`, resampled datasets
   `subsampleDataset`, conditional seed expectation `bagConditionalMean`,
   `derandomizedBaggedEstimate`, `baggedEstimate`, inclusion fraction `inclusionProb`, valid
   two-level resampling pairs `IsValidResamplingPair`, and leave-one-out centered expectation
   identities.

## Main declarations

- `Papers.«arxiv-2405.09511».seedMeasure`
- `Papers.«arxiv-2405.09511».RandomizedAlgorithm`, `Papers.«arxiv-2405.09511».leaveOneOut`
- `Papers.«arxiv-2405.09511».HasMeanSquareStability`, `Papers.«arxiv-2405.09511».HasTailStability`
- `Papers.«arxiv-2405.09511».HasMeanSquareStability.hasTailStability`,
  `Papers.«arxiv-2405.09511».HasTailStability.hasMeanSquareStability`
- `Papers.«arxiv-2405.09511».Bag`, `Papers.«arxiv-2405.09511».subsampleDataset`,
  `Papers.«arxiv-2405.09511».bagConditionalMean`,
  `Papers.«arxiv-2405.09511».derandomizedBaggedEstimate`,
  `Papers.«arxiv-2405.09511».baggedEstimate`
- `Papers.«arxiv-2405.09511».inclusionProb`, `Papers.«arxiv-2405.09511».IsValidResamplingPair`

## Source correspondence

- `src/body.tex`:
  - `\label{sec:framework}`: `seedMeasure`, `RandomizedAlgorithm`, `leaveOneOut`.
  - `\label{def:bstability}`: `HasMeanSquareStability`.
  - `\label{def:stability}`: `HasTailStability`.
  - `\label{prop:stability_defs}`: `HasMeanSquareStability.hasTailStability`,
    `HasTailStability.hasMeanSquareStability`.
  - `\label{sec:bagging}`, `\label{def:bag}`, `\label{def:derand-bag}`: `Bag`, `subsampleDataset`,
    `bagConditionalMean`, `derandomizedBaggedEstimate`, `baggedEstimate`.
  - `\label{asm:cq_n}`: `inclusionProb`, `IsValidResamplingPair`.
- `src/appendix.tex`:
  - `\eqref{eqn:w_hat_i_identity}`:
    `IsValidResamplingPair.derandomizedBaggedEstimate_sub_leaveOneOut`.
-/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_09511

/-! ### 1. Randomized Algorithms and Leave-One-Out Datasets -/

section Framework

/-- Uniform random seed distribution on `[0, 1]` modeled by restricted Lebesgue measure. -/
noncomputable def seedMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)

/-- Defining formula for `seedMeasure`. -/
lemma seedMeasure_def : seedMeasure = MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) :=
  rfl

/-- `seedMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureSeedMeasure : IsProbabilityMeasure seedMeasure where
  measure_univ := by
    rw [seedMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

/-- A randomized statistical algorithm `𝒜` taking finite datasets of any size `n` in `𝒵` and a
random seed `ξ ∈ [0, 1]` to outputs in `𝒲`, measurable with respect to the seed `ξ`. -/
structure RandomizedAlgorithm (𝒵 : Type*) (𝒲 : Type*) [MeasurableSpace 𝒲] where
  /-- Evaluate the algorithm on a dataset of size `n` with random seed `ξ`. -/
  run : ∀ n : ℕ, (Fin n → 𝒵) → ℝ → 𝒲
  /-- Measurability in the random seed `ξ` for every fixed dataset. -/
  measurable_run : ∀ (n : ℕ) (D : Fin n → 𝒵), Measurable (run n D)

/-- View a deterministic algorithm `𝒜 : ∀ n, (Fin n → 𝒵) → 𝒲` as a seed-independent
`RandomizedAlgorithm`. -/
def DeterministicAlgorithm.toRandomized {𝒵 𝒲 : Type*} [MeasurableSpace 𝒲]
    (A : ∀ n : ℕ, (Fin n → 𝒵) → 𝒲) : RandomizedAlgorithm 𝒵 𝒲 where
  run n D _ := A n D
  measurable_run _ _ := measurable_const

@[simp]
lemma DeterministicAlgorithm.toRandomized_run {𝒵 𝒲 : Type*} [MeasurableSpace 𝒲]
    (A : ∀ n : ℕ, (Fin n → 𝒵) → 𝒲) (n : ℕ) (D : Fin n → 𝒵) (ξ : ℝ) :
    (DeterministicAlgorithm.toRandomized A).run n D ξ = A n D :=
  rfl

/-- The leave-one-out dataset `𝒟^{\setminus i}` obtained by deleting index `i : Fin (n + 1)`. -/
def leaveOneOut {𝒵 : Type*} {n : ℕ} (D : Fin (n + 1) → 𝒵) (i : Fin (n + 1)) : Fin n → 𝒵 :=
  fun j ↦ D (i.succAbove j)

/-- Definitional unfolding of `leaveOneOut`. -/
lemma leaveOneOut_def {𝒵 : Type*} {n : ℕ} (D : Fin (n + 1) → 𝒵) (i : Fin (n + 1)) (j : Fin n) :
    leaveOneOut D i j = D (i.succAbove j) :=
  rfl

/-! ### 2. Mean-Square Stability and Tail Stability (`def:bstability`, `def:stability`) -/

/-- Mean-square stability `β²` at sample size `n + 1` (`def:bstability`): for every dataset
`𝒟 ∈ 𝒵^{n+1}`, the average over `i ∈ [n + 1]` of `𝔼_ξ[dist(𝒜(𝒟; ξ), 𝒜(𝒟^{\setminus i}; ξ))²]`
is at most `βSq`. -/
def HasMeanSquareStability {𝒵 𝒲 : Type*} [PseudoMetricSpace 𝒲] [MeasurableSpace 𝒲]
    (A : RandomizedAlgorithm 𝒵 𝒲) (n : ℕ) (βSq : ℝ) : Prop :=
  ∀ D : Fin (n + 1) → 𝒵,
    ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n + 1),
        ∫ ξ, dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ) ^ 2 ∂seedMeasure ≤ βSq

/-- Tail stability `(ε, δ)` at sample size `n + 1` (`def:stability`): for every dataset
`𝒟 ∈ 𝒵^{n+1}`, the average over `i ∈ [n + 1]` of `ℙ_ξ{dist(𝒜(𝒟; ξ), 𝒜(𝒟^{\setminus i}; ξ)) ≥ ε}`
is at most `δ`. -/
def HasTailStability {𝒵 𝒲 : Type*} [PseudoMetricSpace 𝒲] [MeasurableSpace 𝒲]
    (A : RandomizedAlgorithm 𝒵 𝒲) (n : ℕ) (ε δ : ℝ) : Prop :=
  ∀ D : Fin (n + 1) → 𝒵,
    ((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n + 1),
        seedMeasure.real {ξ | ε ≤ dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ)} ≤ δ

/-- First direction of Proposition `prop:stability_defs`: mean-square stability `β²` implies tail
stability `(ε, δ)` whenever `0 < ε` and `β² ≤ δ * ε²`. -/
theorem HasMeanSquareStability.hasTailStability {𝒵 𝒲 : Type*} [PseudoMetricSpace 𝒲]
    [MeasurableSpace 𝒲] {A : RandomizedAlgorithm 𝒵 𝒲} {n : ℕ} {βSq ε δ : ℝ}
    (hms : HasMeanSquareStability A n βSq) (hε : 0 < ε) (hδε : βSq ≤ δ * ε ^ 2)
    (hint : ∀ (D : Fin (n + 1) → 𝒵) (i : Fin (n + 1)),
      Integrable (fun ξ ↦ dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ) ^ 2)
        seedMeasure) :
    HasTailStability A n ε δ := by
  intro D
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hterm : ∀ i : Fin (n + 1),
      seedMeasure.real {ξ | ε ≤ dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ)} ≤
        (ε ^ 2)⁻¹ *
          ∫ ξ, dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ) ^ 2 ∂seedMeasure := by
    intro i
    let f : ℝ → ℝ := fun ξ ↦ dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ) ^ 2
    have hsub : {ξ | ε ≤ dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ)} ⊆
        {ξ | ε ^ 2 ≤ f ξ} := fun ξ hξ ↦ by
      simp only [Set.mem_ofPred_eq, f] at hξ ⊢
      exact pow_le_pow_left₀ hε.le hξ 2
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ sq_nonneg _) (hint D i) (ε ^ 2)
    have hmono := measureReal_mono hsub (measure_ne_top seedMeasure _)
    rw [le_inv_mul_iff₀ hε2]
    exact (mul_le_mul_of_nonneg_left hmono hε2.le).trans hmarkov
  have hsum :
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1),
          seedMeasure.real {ξ | ε ≤ dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ)} ≤
        (ε ^ 2)⁻¹ * (((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1),
            ∫ ξ, dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ) ^ 2 ∂seedMeasure) := by
    calc ((n + 1 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 1),
              seedMeasure.real {ξ | ε ≤ dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ)}
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 1),
              (ε ^ 2)⁻¹ *
                ∫ ξ, dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ) ^ 2 ∂seedMeasure := by
          gcongr with i _
          exact hterm i
      _ = (ε ^ 2)⁻¹ * (((n + 1 : ℕ) : ℝ)⁻¹ *
            ∑ i : Fin (n + 1),
              ∫ ξ, dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ) ^ 2 ∂seedMeasure) := by
          rw [← Finset.mul_sum]
          ring
  refine hsum.trans ?_
  rw [inv_mul_le_iff₀ hε2]
  exact (hms D).trans (by linarith)

/-- Second direction of Proposition `prop:stability_defs`: tail stability `(ε, δ)` on an output
subset `W` of squared diameter at most `D2` implies mean-square stability `ε² + δ * D2`. -/
theorem HasTailStability.hasMeanSquareStability {𝒵 𝒲 : Type*} [PseudoMetricSpace 𝒲]
    [MeasurableSpace 𝒲] [BorelSpace 𝒲] [SecondCountableTopology 𝒲] {A : RandomizedAlgorithm 𝒵 𝒲}
    {W : Set 𝒲} (hAW : ∀ (m : ℕ) (D : Fin m → 𝒵) (ξ : ℝ), A.run m D ξ ∈ W) {D2 : ℝ} (hD2 : 0 ≤ D2)
    (hdiam : ∀ w ∈ W, ∀ w' ∈ W, dist w w' ^ 2 ≤ D2) {n : ℕ} {ε δ : ℝ}
    (hts : HasTailStability A n ε δ) :
    HasMeanSquareStability A n (ε ^ 2 + δ * D2) := by
  intro D
  have hterm : ∀ i : Fin (n + 1),
      ∫ ξ, dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ) ^ 2 ∂seedMeasure ≤
        ε ^ 2 +
          seedMeasure.real
              {ξ | ε ≤ dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ)} * D2 := by
    intro i
    let d : ℝ → ℝ := fun ξ ↦ dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ)
    let S : Set ℝ := {ξ | ε ≤ d ξ}
    have hd_meas : Measurable d :=
      (A.measurable_run (n + 1) D).dist (A.measurable_run n (leaveOneOut D i))
    have hS_meas : MeasurableSet S := hd_meas measurableSet_Ici
    have hd2_int : Integrable (fun ξ ↦ d ξ ^ 2) seedMeasure :=
      Integrable.of_bound (hd_meas.pow_const 2).aestronglyMeasurable D2
        (ae_of_all _ fun ξ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hdiam _ (hAW (n + 1) D ξ) _ (hAW n (leaveOneOut D i) ξ))
    have h_ind_int : Integrable (fun ξ ↦ ε ^ 2 + S.indicator (fun _ ↦ D2) ξ) seedMeasure :=
      (integrable_const (ε ^ 2)).add ((integrable_const D2).indicator hS_meas)
    have h_pt : ∀ ξ, d ξ ^ 2 ≤ ε ^ 2 + S.indicator (fun _ ↦ D2) ξ := by
      intro ξ
      by_cases hξ : ξ ∈ S
      · have hle : d ξ ^ 2 ≤ D2 := hdiam _ (hAW (n + 1) D ξ) _ (hAW n (leaveOneOut D i) ξ)
        simp only [S, hξ, Set.indicator_of_mem]
        linarith [sq_nonneg ε]
      · simp only [S, Set.mem_ofPred_eq, not_le] at hξ
        simp only [S, Set.mem_ofPred_eq, not_le, hξ, Set.indicator_of_notMem, add_zero]
        exact pow_le_pow_left₀ dist_nonneg hξ.le 2
    calc ∫ ξ, d ξ ^ 2 ∂seedMeasure
        ≤ ∫ ξ, (ε ^ 2 + S.indicator (fun _ ↦ D2) ξ) ∂seedMeasure :=
          integral_mono hd2_int h_ind_int h_pt
      _ = ε ^ 2 + seedMeasure.real S * D2 := by
          rw [integral_add (integrable_const _) ((integrable_const D2).indicator hS_meas),
            integral_const, smul_eq_mul, probReal_univ, one_mul, integral_indicator hS_meas,
            setIntegral_const, smul_eq_mul]
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hn_pos.ne'
  calc ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1),
            ∫ ξ, dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ) ^ 2 ∂seedMeasure
      ≤ ((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1),
            (ε ^ 2 +
              seedMeasure.real {ξ | ε ≤ dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ)} *
                D2) := by
        gcongr with i _
        exact hterm i
    _ = ε ^ 2 + (((n + 1 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 1),
            seedMeasure.real {ξ | ε ≤ dist (A.run (n + 1) D ξ) (A.run n (leaveOneOut D i) ξ)}) *
          D2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_mul, mul_add]
        congr 1
        · field_simp [hn_ne]
        · ring
    _ ≤ ε ^ 2 + δ * D2 := by gcongr; exact hts D

end Framework

/-! ### 3. Bags, Bagging, Derandomized Bagging, and Resampling Families -/

section Bagging

/-- A resampling bag `r = (i_1, …, i_k) ∈ seq_{[n]}` of finite length in `Fin n`. -/
@[ext]
structure Bag (n : ℕ) where
  /-- Ordered list of resampled indices in `Fin n`. -/
  entries : List (Fin n)

instance instCountableBag (n : ℕ) : Countable (Bag n) :=
  Function.Injective.countable (f := Bag.entries) fun _ _ h ↦ Bag.ext h

instance instMeasurableSpaceBag (n : ℕ) : MeasurableSpace (Bag n) := ⊤

instance instMeasurableSingletonClassBag (n : ℕ) : MeasurableSingletonClass (Bag n) :=
  ⟨fun _ ↦ trivial⟩

instance instMembershipBag (n : ℕ) : Membership (Fin n) (Bag n) where
  mem r i := i ∈ r.entries

instance instDecidableMemBag {n : ℕ} (i : Fin n) (r : Bag n) : Decidable (i ∈ r) :=
  inferInstanceAs (Decidable (i ∈ r.entries))

/-- Length of a resampling bag `r`. -/
def Bag.length {n : ℕ} (r : Bag n) : ℕ :=
  r.entries.length

/-- Defining formula for `Bag.length`. -/
lemma Bag.length_def {n : ℕ} (r : Bag n) : r.length = r.entries.length :=
  rfl

/-- Relabel the indices of a bag along `f : Fin m → Fin n`. -/
def Bag.map {m n : ℕ} (f : Fin m → Fin n) (r : Bag m) : Bag n :=
  ⟨r.entries.map f⟩

/-- Defining formula for `Bag.map`. -/
lemma Bag.map_def {m n : ℕ} (f : Fin m → Fin n) (r : Bag m) :
    r.map f = ⟨r.entries.map f⟩ :=
  rfl

@[simp]
lemma Bag.mem_mk {n : ℕ} (i : Fin n) (l : List (Fin n)) : i ∈ (⟨l⟩ : Bag n) ↔ i ∈ l :=
  Iff.rfl

@[simp]
lemma Bag.mem_map {m n : ℕ} (f : Fin m → Fin n) (r : Bag m) (j : Fin n) :
    j ∈ r.map f ↔ ∃ i ∈ r, f i = j :=
  List.mem_map

@[simp]
lemma Bag.length_map {m n : ℕ} (f : Fin m → Fin n) (r : Bag m) :
    (r.map f).length = r.length :=
  List.length_map _

lemma Bag.map_comp {m k l : ℕ} (g : Fin k → Fin l) (f : Fin m → Fin k) (r : Bag m) :
    (r.map f).map g = r.map (g ∘ f) := by
  ext : 1
  simp [Bag.map]

/-- The resampled dataset `𝒟^r = (Z_i)_{i ∈ r}` indexed by `Fin r.length`. -/
def subsampleDataset {𝒵 : Type*} {n : ℕ} (D : Fin n → 𝒵) (r : Bag n) : Fin r.length → 𝒵 :=
  fun j ↦ D (r.entries[j.val])

/-- Defining formula for `subsampleDataset`. -/
lemma subsampleDataset_def {𝒵 : Type*} {n : ℕ} (D : Fin n → 𝒵) (r : Bag n) (j : Fin r.length) :
    subsampleDataset D r j = D (r.entries[j.val]) :=
  rfl

/-- Seed-averaged output `ŵ^r = 𝔼_ξ[𝒜(𝒟^r; ξ)]` on a fixed bag `r`. -/
noncomputable def bagConditionalMean {𝒵 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (A : RandomizedAlgorithm 𝒵 E) {n : ℕ} (D : Fin n → 𝒵) (r : Bag n) : E :=
  ∫ ξ, A.run r.length (subsampleDataset D r) ξ ∂seedMeasure

/-- Defining formula for `bagConditionalMean`. -/
lemma bagConditionalMean_def {𝒵 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (A : RandomizedAlgorithm 𝒵 E) {n : ℕ} (D : Fin n → 𝒵) (r : Bag n) :
    bagConditionalMean A D r = ∫ ξ, A.run r.length (subsampleDataset D r) ξ ∂seedMeasure :=
  rfl

/-- Relabeling a bag commutes with `bagConditionalMean` on leave-one-out datasets. -/
lemma bagConditionalMean_leaveOneOut {𝒵 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (A : RandomizedAlgorithm 𝒵 E) {n : ℕ} (D : Fin (n + 1) → 𝒵)
    (i : Fin (n + 1)) (r₀ : Bag n) :
    bagConditionalMean A (leaveOneOut D i) r₀ =
      bagConditionalMean A D (r₀.map (Fin.succAbove i)) := by
  rcases r₀ with ⟨l⟩
  simp only [bagConditionalMean]
  congr 1
  funext ξ
  have hlen : (Bag.map (Fin.succAbove i) ⟨l⟩).length = (⟨l⟩ : Bag n).length := by
    simp [Bag.length, Bag.map]
  have hrun : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (D₁ : Fin m₁ → 𝒵) (D₂ : Fin m₂ → 𝒵),
      (∀ j : Fin m₁, D₁ j = D₂ (j.cast hm)) → A.run m₁ D₁ ξ = A.run m₂ D₂ ξ := by
    rintro m _ rfl D₁ D₂ hD
    congr 1
    funext j
    exact hD j
  refine hrun _ _ hlen.symm _ _ fun j ↦ ?_
  dsimp [subsampleDataset, leaveOneOut, Bag.map]
  rw [List.getElem_map]
  rfl

/-- Derandomized bagged estimator `ŵ = 𝔼_{r, ξ}[𝒜(𝒟^r; ξ)]` (`def:derand-bag`). -/
noncomputable def derandomizedBaggedEstimate {𝒵 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (A : RandomizedAlgorithm 𝒵 E) {n : ℕ} (Q : Measure (Bag n))
    (D : Fin n → 𝒵) : E :=
  ∫ r, bagConditionalMean A D r ∂Q

/-- Defining formula for `derandomizedBaggedEstimate`. -/
lemma derandomizedBaggedEstimate_def {𝒵 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (A : RandomizedAlgorithm 𝒵 E) {n : ℕ} (Q : Measure (Bag n))
    (D : Fin n → 𝒵) :
    derandomizedBaggedEstimate A Q D = ∫ r, bagConditionalMean A D r ∂Q :=
  rfl

/-- Finite-`B` bagged estimator `ŵ = B⁻¹ ∑_{b=1}^B 𝒜(𝒟^{r_b}; ξ_b)` (`def:bag`). -/
noncomputable def baggedEstimate {𝒵 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (A : RandomizedAlgorithm 𝒵 E) {n : ℕ} (D : Fin n → 𝒵) (B : ℕ)
    (ω : Fin B → Bag n × ℝ) : E :=
  (B : ℝ)⁻¹ • ∑ b : Fin B, A.run (ω b).1.length (subsampleDataset D (ω b).1) (ω b).2

/-- Defining formula for `baggedEstimate`. -/
lemma baggedEstimate_def {𝒵 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (A : RandomizedAlgorithm 𝒵 E) {n : ℕ} (D : Fin n → 𝒵) (B : ℕ)
    (ω : Fin B → Bag n × ℝ) :
    baggedEstimate A D B ω =
      (B : ℝ)⁻¹ • ∑ b : Fin B, A.run (ω b).1.length (subsampleDataset D (ω b).1) (ω b).2 :=
  rfl

/-- Expected fraction `p_{𝒬_n} = 𝔼_{r ∼ 𝒬_n}[n⁻¹ ∑_{i=1}^n 𝟏{i ∈ r}]` of data points included in a
bag drawn from `Q`. -/
noncomputable def inclusionProb {n : ℕ} (Q : Measure (Bag n)) : ℝ :=
  ((n : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, Q.real {r : Bag n | i ∈ r}

/-- Defining formula for `inclusionProb`. -/
lemma inclusionProb_def {n : ℕ} (Q : Measure (Bag n)) :
    inclusionProb Q = ((n : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, Q.real {r : Bag n | i ∈ r} :=
  rfl

/-- Valid two-level resampling pair `(𝒬_{n+2}, 𝒬_{n+1})` satisfying the four structural
conditions of Assumption `asm:cq_n` at sample size `n + 2 ≥ 2`. -/
structure IsValidResamplingPair {n : ℕ}
    (Q_full : Measure (Bag (n + 2))) (Q_loo : Measure (Bag (n + 1))) : Prop where
  /-- `𝒬_{n+2}` is a probability measure on `Bag (n + 2)`. -/
  isProb_full : IsProbabilityMeasure Q_full
  /-- `𝒬_{n+1}` is a probability measure on `Bag (n + 1)`. -/
  isProb_loo : IsProbabilityMeasure Q_loo
  /-- Permutation invariance of `𝒬_{n+2}` under `𝒮_{n+2}`. -/
  symm : ∀ σ : Equiv.Perm (Fin (n + 2)), Q_full.map (Bag.map σ) = Q_full
  /-- Nontrivial subsampling: `p_{𝒬_{n+2}} < 1`. -/
  inclusionProb_lt_one : inclusionProb Q_full < 1
  /-- Nonpositive pairwise inclusion covariance: `Cov(𝟏_{i ∈ r}, 𝟏_{j ∈ r}) ≤ 0` for `i ≠ j`. -/
  nonpos_cov : ∀ i j : Fin (n + 2), i ≠ j →
    Q_full.real ({r : Bag (n + 2) | i ∈ r} ∩ {r : Bag (n + 2) | j ∈ r}) ≤
      inclusionProb Q_full ^ 2
  /-- Leave-one-out compatibility: conditioning `𝒬_{n+2}` on `last ∉ r` yields
  `(𝒬_{n+1}) ∘ castSucc⁻¹`. -/
  loo_compat : ∀ S : Set (Bag (n + 1)),
    Q_full.real ((Bag.map Fin.castSucc '' S) ∩ {r : Bag (n + 2) | Fin.last (n + 1) ∉ r}) =
      (1 - inclusionProb Q_full) * Q_loo.real S

namespace IsValidResamplingPair

variable {n : ℕ} {Q_full : Measure (Bag (n + 2))} {Q_loo : Measure (Bag (n + 1))}
  (hQ : IsValidResamplingPair Q_full Q_loo)

include hQ

/-- Symmetry implies every coordinate `i : Fin (n + 2)` has identical inclusion probability. -/
lemma measureReal_mem_eq_of_symm (i j : Fin (n + 2)) :
    Q_full.real {r : Bag (n + 2) | i ∈ r} = Q_full.real {r : Bag (n + 2) | j ∈ r} := by
  let _ := hQ.isProb_full
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap i j
  have hpre : (Bag.map σ) ⁻¹' {r : Bag (n + 2) | j ∈ r} = {r : Bag (n + 2) | i ∈ r} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Bag.mem_map]
    constructor
    · rintro ⟨k, hk, hσ⟩
      have hk_eq : k = i := σ.injective (by simpa [σ] using hσ)
      rwa [← hk_eq]
    · intro hi
      exact ⟨i, hi, by simp [σ]⟩
  calc Q_full.real {r : Bag (n + 2) | i ∈ r}
      = Q_full.real ((Bag.map σ) ⁻¹' {r : Bag (n + 2) | j ∈ r}) := by rw [hpre]
    _ = (Q_full.map (Bag.map σ)).real {r : Bag (n + 2) | j ∈ r} := by
        rw [map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete]
    _ = Q_full.real {r : Bag (n + 2) | j ∈ r} := by rw [hQ.symm σ]

/-- Every coordinate `i : Fin (n + 2)` has inclusion probability equal to `inclusionProb Q_full`. -/
lemma measureReal_mem_eq_inclusionProb (i : Fin (n + 2)) :
    Q_full.real {r : Bag (n + 2) | i ∈ r} = inclusionProb Q_full := by
  have hn_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [inclusionProb]
  have hconst : ∀ j : Fin (n + 2),
      Q_full.real {r : Bag (n + 2) | j ∈ r} = Q_full.real {r : Bag (n + 2) | i ∈ r} :=
    fun j ↦ hQ.measureReal_mem_eq_of_symm j i
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

/-- Inclusion probability satisfies `0 ≤ p_{𝒬_{n+2}}`. -/
lemma inclusionProb_nonneg : 0 ≤ inclusionProb Q_full := by
  rw [← hQ.measureReal_mem_eq_inclusionProb 0]
  exact measureReal_nonneg

/-- Exclusion probability satisfies `0 < 1 - p_{𝒬_{n+2}}`. -/
lemma one_sub_inclusionProb_pos : 0 < 1 - inclusionProb Q_full :=
  sub_pos.mpr hQ.inclusionProb_lt_one

/-- Every coordinate `i : Fin (n + 2)` is excluded with probability `1 - p_{𝒬_{n+2}}`. -/
lemma measureReal_notMem_eq_one_sub_inclusionProb (i : Fin (n + 2)) :
    Q_full.real {r : Bag (n + 2) | i ∉ r} = 1 - inclusionProb Q_full := by
  let _ := hQ.isProb_full
  have hcompl : {r : Bag (n + 2) | i ∉ r} = {r : Bag (n + 2) | i ∈ r}ᶜ := by
    ext r; simp
  rw [hcompl, probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    hQ.measureReal_mem_eq_inclusionProb i]

omit hQ in
/-- Permutation on `Fin (n + 2)` sending `last` to `i` and `castSucc j` to `i.succAbove j`. -/
noncomputable def succAbovePerm {n : ℕ} (i : Fin (n + 2)) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.ofBijective (Fin.lastCases i (Fin.succAbove i))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro a b
      revert a b
      refine Fin.lastCases ?_ (fun ja ↦ ?_) <;> refine Fin.lastCases ?_ (fun jb ↦ ?_)
      · intro _; rfl
      · intro hab
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact absurd hab.symm (Fin.succAbove_ne i jb)
      · intro hab
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact absurd hab (Fin.succAbove_ne i ja)
      · intro hab
        simp only [Fin.lastCases_castSucc] at hab
        exact congrArg Fin.castSucc (Fin.succAbove_right_injective hab), rfl⟩)

omit hQ in
@[simp]
lemma succAbovePerm_last {n : ℕ} (i : Fin (n + 2)) :
    succAbovePerm i (Fin.last (n + 1)) = i := by
  simp [succAbovePerm]

omit hQ in
@[simp]
lemma succAbovePerm_castSucc {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    succAbovePerm i (Fin.castSucc j) = Fin.succAbove i j := by
  simp [succAbovePerm]

/-- General leave-one-out compatibility for any index `i : Fin (n + 2)` via `Fin.succAbove i`. -/
lemma loo_compat_succAbove (i : Fin (n + 2)) (S : Set (Bag (n + 1))) :
    Q_full.real ((Bag.map (Fin.succAbove i) '' S) ∩ {r : Bag (n + 2) | i ∉ r}) =
      (1 - inclusionProb Q_full) * Q_loo.real S := by
  let _ := hQ.isProb_full
  let σ := succAbovePerm i
  have hmap_eq : Bag.map (Fin.succAbove i) = Bag.map σ ∘ Bag.map Fin.castSucc := by
    funext r
    rw [Function.comp_apply, Bag.map_comp]
    congr 1
    funext j
    simp [σ]
  have hpre :
      (Bag.map σ) ⁻¹' ((Bag.map (Fin.succAbove i) '' S) ∩ {r : Bag (n + 2) | i ∉ r}) =
        (Bag.map Fin.castSucc '' S) ∩ {r : Bag (n + 2) | Fin.last (n + 1) ∉ r} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq,
      Bag.mem_map, hmap_eq]
    constructor
    · rintro ⟨⟨r₀, hr₀S, hr₀eq⟩, hnot⟩
      have hinj : Function.Injective (Bag.map σ) := by
        intro a b hab
        ext : 1
        exact List.map_injective_iff.mpr σ.injective (congrArg Bag.entries hab)
      refine ⟨⟨r₀, hr₀S, hinj hr₀eq⟩, fun hlast ↦ hnot ⟨Fin.last (n + 1), hlast, ?_⟩⟩
      exact succAbovePerm_last i
    · rintro ⟨⟨r₀, hr₀S, rfl⟩, hnot⟩
      refine ⟨⟨r₀, hr₀S, rfl⟩, ?_⟩
      rintro ⟨x, hx, hσx⟩
      have hx_last : x = Fin.last (n + 1) := σ.injective (hσx.trans (succAbovePerm_last i).symm)
      exact hnot (hx_last ▸ hx)
  calc Q_full.real ((Bag.map (Fin.succAbove i) '' S) ∩ {r : Bag (n + 2) | i ∉ r})
      = (Q_full.map (Bag.map σ)).real
          ((Bag.map (Fin.succAbove i) '' S) ∩ {r : Bag (n + 2) | i ∉ r}) := by
        rw [hQ.symm σ]
    _ = Q_full.real
          ((Bag.map σ) ⁻¹' ((Bag.map (Fin.succAbove i) '' S) ∩ {r : Bag (n + 2) | i ∉ r})) :=
        map_measureReal_apply (measurable_of_countable _) MeasurableSet.of_discrete
    _ = Q_full.real
          ((Bag.map Fin.castSucc '' S) ∩ {r : Bag (n + 2) | Fin.last (n + 1) ∉ r}) := by
        rw [hpre]
    _ = (1 - inclusionProb Q_full) * Q_loo.real S :=
        hQ.loo_compat S

/-- Measure-level leave-one-out conditioning identity: restricting `𝒬_{n+2}` to `{r | i ∉ r}`
equals `(1 - p_{𝒬_{n+2}}) • (𝒬_{n+1}).map (Bag.map (Fin.succAbove i))`. -/
lemma restrict_notMem_eq_smul_map (i : Fin (n + 2)) :
    Q_full.restrict {r : Bag (n + 2) | i ∉ r} =
      ENNReal.ofReal (1 - inclusionProb Q_full) •
        Q_loo.map (Bag.map (Fin.succAbove i)) := by
  let _ := hQ.isProb_loo
  let _ := hQ.isProb_full
  have h1p_nonneg : 0 ≤ 1 - inclusionProb Q_full :=
    hQ.one_sub_inclusionProb_pos.le
  refine Measure.ext fun T _ ↦ ?_
  let S : Set (Bag (n + 1)) := (Bag.map (Fin.succAbove i)) ⁻¹' T
  have himg : Bag.map (Fin.succAbove i) '' S =
      T ∩ {r : Bag (n + 2) | i ∉ r} := by
    ext r
    simp only [S, Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r₀, hr₀T, rfl⟩
      refine ⟨hr₀T, ?_⟩
      simp only [Bag.mem_map]
      rintro ⟨j, _, hj⟩
      exact Fin.succAbove_ne i j hj
    · rintro ⟨hrT, hnot⟩
      have hex : ∀ x ∈ r.entries, ∃ j : Fin (n + 1), Fin.succAbove i j = x := by
        intro x hx
        have hne : x ≠ i := fun hxi ↦ hnot (hxi ▸ hx)
        exact Fin.exists_succAbove_eq hne
      choose g hg using hex
      let r₀ : Bag (n + 1) := ⟨r.entries.attach.map fun p ↦ g p.1 p.2⟩
      refine ⟨r₀, ?_, ?_⟩
      · have hmap : r₀.map (Fin.succAbove i) = r := by
          ext : 1
          simp [r₀, Bag.map, Function.comp_def, hg]
        rwa [hmap]
      · ext : 1
        simp [r₀, Bag.map, Function.comp_def, hg]
  have hset : T ∩ {r : Bag (n + 2) | i ∉ r} =
      (Bag.map (Fin.succAbove i) '' S) ∩ {r : Bag (n + 2) | i ∉ r} := by
    rw [himg, Set.inter_assoc, Set.inter_self]
  have hreal := hQ.loo_compat_succAbove i S
  rw [← hset] at hreal
  have hLHS_ne_top : Q_full (T ∩ {r : Bag (n + 2) | i ∉ r}) ≠ ⊤ := measure_ne_top _ _
  have hRHS_ne_top : Q_loo S ≠ ⊤ := measure_ne_top _ _
  rw [Measure.restrict_apply MeasurableSet.of_discrete, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete]
  have hreal' : (Q_full (T ∩ {r : Bag (n + 2) | i ∉ r})).toReal =
      (ENNReal.ofReal (1 - inclusionProb Q_full) * Q_loo S).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1p_nonneg]
    exact hreal
  exact (ENNReal.toReal_eq_toReal_iff' hLHS_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hRHS_ne_top)).mp hreal'

/-- Leave-one-out derandomized bagged estimate equals `(1 - p)⁻¹ • ∫ r in {r | i ∉ r}, ŵ^r ∂𝒬`. -/
lemma derandomizedBaggedEstimate_leaveOneOut_eq {𝒵 E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (A : RandomizedAlgorithm 𝒵 E)
    (D : Fin (n + 2) → 𝒵) (i : Fin (n + 2)) :
    derandomizedBaggedEstimate A Q_loo (leaveOneOut D i) =
      (1 - inclusionProb Q_full)⁻¹ •
        ∫ r in {r : Bag (n + 2) | i ∉ r}, bagConditionalMean A D r ∂Q_full := by
  let _ := hQ.isProb_loo
  let _ := hQ.isProb_full
  have h1p_pos : 0 < 1 - inclusionProb Q_full := hQ.one_sub_inclusionProb_pos
  have hcomp : (fun r₀ : Bag (n + 1) ↦ bagConditionalMean A (leaveOneOut D i) r₀) =
      fun r₀ ↦ bagConditionalMean A D (r₀.map (Fin.succAbove i)) :=
    funext fun r₀ ↦ bagConditionalMean_leaveOneOut A D i r₀
  have haes : AEStronglyMeasurable (bagConditionalMean A D)
      (Q_loo.map (Bag.map (Fin.succAbove i))) :=
    (measurable_of_countable (bagConditionalMean A D)).aestronglyMeasurable
  rw [hQ.restrict_notMem_eq_smul_map i, integral_smul_measure,
    ENNReal.toReal_ofReal h1p_pos.le,
    integral_map (measurable_of_countable _).aemeasurable haes,
    derandomizedBaggedEstimate, hcomp, smul_smul, inv_mul_cancel₀ h1p_pos.ne', one_smul]

/-- Key centered leave-one-out identity `\eqref{eqn:w_hat_i_identity}`:
`ŵ - ŵ^{\setminus i} = (1 - p)⁻¹ • ∫ r, (𝟏{i ∈ r} - p) • (ŵ^r - ŵ) ∂𝒬`. -/
theorem derandomizedBaggedEstimate_sub_leaveOneOut {𝒵 E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (A : RandomizedAlgorithm 𝒵 E)
    (D : Fin (n + 2) → 𝒵) (i : Fin (n + 2))
    (hint : Integrable (bagConditionalMean A D) Q_full) :
    derandomizedBaggedEstimate A Q_full D -
        derandomizedBaggedEstimate A Q_loo (leaveOneOut D i) =
      (1 - inclusionProb Q_full)⁻¹ •
        ∫ r : Bag (n + 2),
          ((if i ∈ r then (1 : ℝ) else 0) - inclusionProb Q_full) •
            (bagConditionalMean A D r - derandomizedBaggedEstimate A Q_full D) ∂
              Q_full := by
  let _ := hQ.isProb_full
  set p : ℝ := inclusionProb Q_full
  set wHat : E := derandomizedBaggedEstimate A Q_full D
  let S : Set (Bag (n + 2)) := {r | i ∈ r}
  let Sc : Set (Bag (n + 2)) := {r | i ∉ r}
  have h1p_pos : 0 < 1 - p := hQ.one_sub_inclusionProb_pos
  have h1p_ne : 1 - p ≠ 0 := h1p_pos.ne'
  have hSc_eq : Sc = Sᶜ := by ext r; simp [S, Sc]
  have hSc_meas : MeasurableSet Sc := MeasurableSet.of_discrete
  have hS_meas : MeasurableSet S := MeasurableSet.of_discrete
  have hSc_prob : Q_full.real Sc = 1 - p :=
    hQ.measureReal_notMem_eq_one_sub_inclusionProb i
  have h_decomp :
      ∫ r in S, bagConditionalMean A D r ∂Q_full +
        ∫ r in Sc, bagConditionalMean A D r ∂Q_full = wHat := by
    rw [hSc_eq, integral_add_compl hS_meas hint]
    rfl
  have h_loo : derandomizedBaggedEstimate A Q_loo (leaveOneOut D i) =
      (1 - p)⁻¹ • ∫ r in Sc, bagConditionalMean A D r ∂Q_full :=
    hQ.derandomizedBaggedEstimate_leaveOneOut_eq A D i
  have h_ind_eq :
      (fun r : Bag (n + 2) ↦
          ((if i ∈ r then (1 : ℝ) else 0) - p) • (bagConditionalMean A D r - wHat)) =
        fun r ↦ S.indicator (fun r ↦ bagConditionalMean A D r - wHat) r -
          (p • fun r ↦ bagConditionalMean A D r - wHat) r := by
    funext r
    by_cases hr : i ∈ r
    · have hrS : r ∈ S := hr
      simp [hr, hrS, sub_smul]
    · have hrS : r ∉ S := hr
      simp [hr, hrS]
  have hint_sub : Integrable (fun r ↦ bagConditionalMean A D r - wHat) Q_full :=
    hint.sub (integrable_const wHat)
  have h_mean_zero : ∫ r, (bagConditionalMean A D r - wHat) ∂Q_full = 0 := by
    rw [integral_sub hint (integrable_const wHat), integral_const, probReal_univ, one_smul]
    exact sub_self wHat
  rw [h_ind_eq, integral_sub (hint_sub.indicator hS_meas) (hint_sub.smul p)]
  simp_rw [Pi.smul_apply]
  rw [integral_smul, h_mean_zero, smul_zero, sub_zero, integral_indicator hS_meas,
    integral_sub hint.integrableOn (integrable_const wHat).integrableOn,
    setIntegral_const, hQ.measureReal_mem_eq_inclusionProb i, h_loo]
  have hS_int : ∫ r in S, bagConditionalMean A D r ∂Q_full =
      wHat - ∫ r in Sc, bagConditionalMean A D r ∂Q_full := eq_sub_of_add_eq h_decomp
  rw [hS_int]
  calc wHat - (1 - p)⁻¹ • ∫ r in Sc, bagConditionalMean A D r ∂Q_full
      = (1 - p)⁻¹ • ((1 - p) • wHat - ∫ r in Sc, bagConditionalMean A D r ∂Q_full) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ h1p_ne, one_smul]
    _ = (1 - p)⁻¹ • (wHat - ∫ r in Sc, bagConditionalMean A D r ∂Q_full - p • wHat) := by
        congr 1
        rw [sub_smul, one_smul]
        abel

end IsValidResamplingPair

end Bagging

end Papers.arxiv_2405_09511
