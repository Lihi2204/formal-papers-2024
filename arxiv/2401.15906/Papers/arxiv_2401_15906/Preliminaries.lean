module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   Prajjwal Gupta, Aditya Vikram Singh, Novoneel Chakraborty, Abhay Sharma, "Mean Estimation
   with User-Level Privacy for Spatio-Temporal IoT Datasets", arXiv:2401.15906 (v1),
   https://arxiv.org/abs/2401.15906. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.AdaptiveComposition
public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Statistics.Nonparametric.SampleMedian
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Preliminaries for User-Level Private Mean Estimation

This module formalizes the problem setup, database model, sample average query, user-level
differential privacy, user-level sensitivity, and Laplace mechanism guarantees from Section II
(`prelim.tex`) of *Mean Estimation with User-Level Privacy for Spatio-Temporal IoT Datasets*
(`arXiv:2401.15906v1`).

## Main declarations

- `Papers.arxiv_2401_15906.UserDatabase`: dependent tuple `(ℓ : Fin L) → Fin (m ℓ) → ℝ`
  representing records of `L` users where user `ℓ` contributes `m ℓ` speed values.
- `Papers.arxiv_2401_15906.InBoundedRange`: predicate asserting all records lie in `[0, U]`.
- `Papers.arxiv_2401_15906.UserLevelNeighbors`: symmetric adjacency relation for databases
  differing in a single user `ℓ₀ : Fin L` (strictly differing at `ℓ₀` as in `prelim.tex`).
- `Papers.arxiv_2401_15906.UserLevelDP`: user-level `ε`-differential privacy defined via
  `InformationTheory.IsApproxIndistinguishable ε 0` and bridged to
  `InformationTheory.IsRelationDP`.
- `Papers.arxiv_2401_15906.userLevelSensitivity`: user-level sensitivity `Δ_g` over bounded
  user-level neighbor pairs.
- `Papers.arxiv_2401_15906.sampleAverage`: sample mean `f(D)` of all records (`eq:f`).
- `Papers.arxiv_2401_15906.userLevelSensitivity_sampleAverage`: exact sensitivity `Δ_f = U m^★ /
  ∑ m_ℓ` (`eq:delf`).
- `Papers.arxiv_2401_15906.laplaceMechanism`: `M^{Lap}_g(D) = laplaceMeasure (g D) (Δ_g / ε)`.
- `Papers.arxiv_2401_15906.isUserLevelDP_laplaceMechanism`: Theorem II.1.
- `Papers.arxiv_2401_15906.laplaceMechanism_tail_le`: Proposition II.1 (Laplace tail bound).
- `Papers.arxiv_2401_15906.paperMedian`: `med(x_1, ..., x_n)` matching `prelim.tex` /
  `ProbabilityTheory.centralSampleMedian` and its lower-count invariant.

## Source correspondence

From `prelim.tex`:
- Notation (`prelim.tex:3-10`): `gaussianCCDF` (`ProbabilityTheory.gaussianQ`), `paperMedian`,
  `laplaceMeasure`.
- Eq. `(1)`: `sampleAverage`.
- Definition II.1 (`prelim.tex:31-36`): `UserLevelDP`.
- Definition II.2 (`prelim.tex:38-44`): `userLevelSensitivity`.
- Eq. `(2)`: `userLevelSensitivity_sampleAverage`.
- Theorem II.1: `isUserLevelDP_laplaceMechanism`.
- Proposition II.1 (`prelim.tex:62-68`): `laplaceMechanism_tail_le` (for `δ ∈ (0, 1]`), plus
  `paperMedian_tie_card_gt_ceil_half` (`med` tie counterexample).

## Source notes

- For the exact-equality median condition `|{i ∈ [n] : x_i ≥ x}| = ⌈n/2⌉` (`prelim.tex:3`),
  duplicate values can force `|{i : x_i ≥ x}| > ⌈n/2⌉` for every `x` equal to the tied median
  (e.g., `(2, 2, 2)`), whereas `ProbabilityTheory.centralSampleMedian` always satisfies `|{i : x_i ≥
  med}| ≥ ⌈n/2⌉`, which is all that Lemma III.2 uses.
-/

@[expose] public section

namespace Papers.arxiv_2401_15906

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

section NotationAndSetup

/-- Complementary cumulative distribution function `Q(x) = Pr[X ≥ x]` for `X ~ N(0, 1)`
(`prelim.tex:7-10`), canonically identified with `ProbabilityTheory.gaussianQ`. -/
noncomputable abbrev gaussianCCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.gaussianQ x

/-- Bridge identifying `gaussianCCDF` with `1 - ProbabilityTheory.cdf (gaussianReal 0 1) x`. -/
lemma gaussianCCDF_def (x : ℝ) :
    gaussianCCDF x = 1 - ProbabilityTheory.cdf (gaussianReal 0 1) x :=
  ProbabilityTheory.gaussianQ_eq_one_sub_cdf x

/-- Characterization of `gaussianCCDF` as `(gaussianReal 0 1).real (Ioi x)`. -/
lemma gaussianCCDF_eq_measureReal_Ioi (x : ℝ) :
    gaussianCCDF x = (gaussianReal 0 1).real (Ioi x) :=
  ProbabilityTheory.gaussianQ_eq_measureReal_Ioi x

/-- Characterization of `gaussianCCDF` as `(gaussianReal 0 1).real (Ici x)`. -/
lemma gaussianCCDF_eq_measureReal_Ici (x : ℝ) :
    gaussianCCDF x = (gaussianReal 0 1).real (Ici x) := by
  have hnull : (gaussianReal 0 1) {x} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  have hdiff : Ici x \ {x} = Ioi x := by
    ext y
    simp only [mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
  have hmeas : (gaussianReal 0 1).real (Ici x) = (gaussianReal 0 1).real (Ioi x) := by
    rw [← hdiff, measureReal_sdiff (by simp) (measurableSet_singleton x)]
    simp only [measureReal_def, hnull, ENNReal.toReal_zero, sub_zero]
  rw [hmeas, gaussianCCDF_eq_measureReal_Ioi]

/-- Closed-form expression `gaussianCCDF x = TauCeti.Real.erfc (x / √2) / 2`. -/
lemma gaussianCCDF_eq_erfc (x : ℝ) :
    gaussianCCDF x = TauCeti.Real.erfc (x / √2) / 2 :=
  ProbabilityTheory.gaussianQ_eq_erfc_div_two x

/-- Positivity of `gaussianCCDF x` for all `x : ℝ`. -/
lemma gaussianCCDF_pos (x : ℝ) : 0 < gaussianCCDF x :=
  ProbabilityTheory.gaussianQ_pos x

/-- Upper bound `gaussianCCDF x < 1` for all `x : ℝ`. -/
lemma gaussianCCDF_lt_one (x : ℝ) : gaussianCCDF x < 1 :=
  ProbabilityTheory.gaussianQ_lt_one x

/-- Symmetry `gaussianCCDF (-x) = 1 - gaussianCCDF x`. -/
lemma gaussianCCDF_neg (x : ℝ) : gaussianCCDF (-x) = 1 - gaussianCCDF x :=
  ProbabilityTheory.gaussianQ_neg x

/-- Tail probability of `N(μ, v)` above `x` in terms of `gaussianCCDF` for nonzero `v`. -/
lemma measureReal_Ioi_gaussianReal_eq_gaussianCCDF (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianReal μ v).real (Ioi x) = gaussianCCDF ((x - μ) / √(v : ℝ)) := by
  have harg : (μ - x) / √(v : ℝ) = -((x - μ) / √(v : ℝ)) := by ring
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ hv x, harg,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg, gaussianCCDF_def]

/-- Total count of samples `∑ ℓ, m ℓ`. -/
def totalSamples {L : ℕ} (m : Fin L → ℕ) : ℕ :=
  ∑ ℓ : Fin L, m ℓ

/-- Unfolding formula for `totalSamples`. -/
lemma totalSamples_def {L : ℕ} (m : Fin L → ℕ) : totalSamples m = ∑ ℓ : Fin L, m ℓ := rfl

/-- Maximum number of records `m^★ := max_{ℓ ∈ [L]} m_ℓ` contributed by any user (`prelim.tex:15`).
Returns `0` when `L = 0`. -/
def maxUserSamples {L : ℕ} (m : Fin L → ℕ) : ℕ :=
  if hL : 0 < L then
    (Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ m
  else 0

/-- Minimum number of records `m_⋆ := min_{ℓ ∈ [L]} m_ℓ` contributed by any user (`prelim.tex:15`).
Returns `0` when `L = 0`. -/
def minUserSamples {L : ℕ} (m : Fin L → ℕ) : ℕ :=
  if hL : 0 < L then
    (Finset.univ : Finset (Fin L)).inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ m
  else 0

lemma maxUserSamples_pos_def {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ) :
    maxUserSamples m =
      (Finset.univ : Finset (Fin L)).sup' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ m := by
  simp [maxUserSamples, hL]

lemma minUserSamples_pos_def {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ) :
    minUserSamples m =
      (Finset.univ : Finset (Fin L)).inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ m := by
  simp [minUserSamples, hL]

lemma le_maxUserSamples {L : ℕ} (m : Fin L → ℕ) (ℓ : Fin L) : m ℓ ≤ maxUserSamples m := by
  have hL : 0 < L := ℓ.isLt.trans_le' (Nat.zero_le _)
  rw [maxUserSamples_pos_def hL]
  exact Finset.le_sup' m (Finset.mem_univ ℓ)

lemma minUserSamples_le {L : ℕ} (m : Fin L → ℕ) (ℓ : Fin L) : minUserSamples m ≤ m ℓ := by
  have hL : 0 < L := ℓ.isLt.trans_le' (Nat.zero_le _)
  rw [minUserSamples_pos_def hL]
  exact Finset.inf'_le m (Finset.mem_univ ℓ)

lemma exists_eq_maxUserSamples {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ) :
    ∃ ℓ : Fin L, m ℓ = maxUserSamples m := by
  rw [maxUserSamples_pos_def hL]
  obtain ⟨ℓ, _, hℓ⟩ :=
    Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Fin L))) ⟨⟨0, hL⟩, Finset.mem_univ _⟩ m
  exact ⟨ℓ, hℓ.symm⟩

lemma exists_eq_minUserSamples {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ) :
    ∃ ℓ : Fin L, m ℓ = minUserSamples m := by
  rw [minUserSamples_pos_def hL]
  obtain ⟨ℓ, _, hℓ⟩ :=
    Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin L))) ⟨⟨0, hL⟩, Finset.mem_univ _⟩ m
  exact ⟨ℓ, hℓ.symm⟩

lemma minUserSamples_le_maxUserSamples {L : ℕ} (m : Fin L → ℕ) :
    minUserSamples m ≤ maxUserSamples m := by
  by_cases hL : 0 < L
  · exact (minUserSamples_le m ⟨0, hL⟩).trans (le_maxUserSamples m ⟨0, hL⟩)
  · simp [minUserSamples, maxUserSamples, hL]

lemma maxUserSamples_le_iff {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ) (k : ℕ) :
    maxUserSamples m ≤ k ↔ ∀ ℓ : Fin L, m ℓ ≤ k := by
  rw [maxUserSamples_pos_def hL]
  exact ⟨fun h ℓ ↦ (Finset.le_sup' m (Finset.mem_univ ℓ)).trans h,
    fun h ↦ Finset.sup'_le _ _ fun ℓ _ ↦ h ℓ⟩

lemma le_minUserSamples_iff {L : ℕ} (hL : 0 < L) (m : Fin L → ℕ) (k : ℕ) :
    k ≤ minUserSamples m ↔ ∀ ℓ : Fin L, k ≤ m ℓ := by
  rw [minUserSamples_pos_def hL]
  exact ⟨fun h ℓ ↦ h.trans (Finset.inf'_le m (Finset.mem_univ ℓ)),
    fun h ↦ Finset.le_inf' _ _ fun ℓ _ ↦ h ℓ⟩

lemma totalSamples_pos {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) :
    0 < totalSamples m := by
  rw [totalSamples_def]
  exact Finset.sum_pos (fun ℓ _ ↦ hm ℓ) ⟨⟨0, hL⟩, Finset.mem_univ _⟩

lemma minUserSamples_pos {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) :
    0 < minUserSamples m :=
  (le_minUserSamples_iff hL m 1).mpr fun ℓ ↦ hm ℓ

lemma maxUserSamples_pos {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) :
    0 < maxUserSamples m :=
  lt_of_lt_of_le (minUserSamples_pos hL hm) (minUserSamples_le_maxUserSamples m)

end NotationAndSetup

section DatabaseAndQueries

/-- User-level database `D = {(u_ℓ, S_j^(ℓ)) : ℓ ∈ Fin L, j ∈ Fin (m ℓ)}` where user `ℓ`
contributes `m ℓ` real-valued speed samples (`prelim.tex:17`). -/
abbrev UserDatabase {L : ℕ} (m : Fin L → ℕ) : Type :=
  (ℓ : Fin L) → Fin (m ℓ) → ℝ

/-- Predicate stating that every record `S_j^(ℓ)` in `D` lies in `[0, U]` (`prelim.tex:15`). -/
def InBoundedRange {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (D : UserDatabase m) : Prop :=
  ∀ (ℓ : Fin L) (j : Fin (m ℓ)), D ℓ j ∈ Set.Icc 0 U

@[simp, grind =]
lemma inBoundedRange_iff {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (D : UserDatabase m) :
    InBoundedRange U D ↔ ∀ (ℓ : Fin L) (j : Fin (m ℓ)), 0 ≤ D ℓ j ∧ D ℓ j ≤ U := by
  simp [InBoundedRange, Set.mem_Icc]

/-- Sample average query `f(D) = (∑ ℓ, m ℓ)⁻¹ * ∑ ℓ, ∑ j, S_j^(ℓ)`
(`prelim.tex:20-23`). -/
noncomputable def sampleAverage {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) : ℝ :=
  (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D ℓ j) / (totalSamples m : ℝ)

lemma sampleAverage_def {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) :
    sampleAverage D = (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D ℓ j) / (totalSamples m : ℝ) := rfl

/-- Bridge expressing `sampleAverage D` in terms of `ProbabilityTheory.sampleMean` over the
dependent sigma type `(ℓ : Fin L) × Fin (m ℓ)`. -/
lemma sampleAverage_eq_sampleMean {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) :
    sampleAverage D = sampleMean (fun p : (ℓ : Fin L) × Fin (m ℓ) ↦ D p.1 p.2) := by
  rw [sampleAverage_def, sampleMean_apply, totalSamples_def, Fintype.sum_sigma,
    Fintype.card_sigma]
  simp

lemma sampleAverage_nonneg {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {D : UserDatabase m}
    (hD : InBoundedRange U D) : 0 ≤ sampleAverage D := by
  rw [sampleAverage_eq_sampleMean]
  exact sampleMean_nonneg_of_forall_nonneg fun p ↦ (hD p.1 p.2).1

lemma sampleAverage_le {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ}
    {D : UserDatabase m} (hD : InBoundedRange U D) : sampleAverage D ≤ U := by
  have : Nonempty ((ℓ : Fin L) × Fin (m ℓ)) := ⟨⟨⟨0, hL⟩, ⟨0, hm ⟨0, hL⟩⟩⟩⟩
  rw [sampleAverage_eq_sampleMean]
  exact sampleMean_le_of_forall_le fun p ↦ (hD p.1 p.2).2

/-- Two databases `D₁, D₂` are user-level neighbors (`prelim.tex:29`) if there exists `ℓ₀ : Fin L`
such that `D₁ ℓ₀ ≠ D₂ ℓ₀` and `D₁ ℓ = D₂ ℓ` for all `ℓ ≠ ℓ₀`. -/
def UserLevelNeighbors {L : ℕ} {m : Fin L → ℕ} (D₁ D₂ : UserDatabase m) : Prop :=
  ∃ ℓ₀ : Fin L, D₁ ℓ₀ ≠ D₂ ℓ₀ ∧ ∀ ℓ : Fin L, ℓ ≠ ℓ₀ → D₁ ℓ = D₂ ℓ

@[simp, grind =]
lemma userLevelNeighbors_iff {L : ℕ} {m : Fin L → ℕ} (D₁ D₂ : UserDatabase m) :
    UserLevelNeighbors D₁ D₂ ↔
      ∃ ℓ₀ : Fin L, D₁ ℓ₀ ≠ D₂ ℓ₀ ∧ ∀ ℓ : Fin L, ℓ ≠ ℓ₀ → D₁ ℓ = D₂ ℓ := Iff.rfl

lemma UserLevelNeighbors.symm {L : ℕ} {m : Fin L → ℕ} {D₁ D₂ : UserDatabase m}
    (h : UserLevelNeighbors D₁ D₂) : UserLevelNeighbors D₂ D₁ := by
  rcases h with ⟨ℓ₀, hne, heq⟩
  exact ⟨ℓ₀, hne.symm, fun ℓ hℓ ↦ (heq ℓ hℓ).symm⟩

/-- Relaxed user-level adjacency (agreeing outside at most one user `ℓ₀`), matching
`InformationTheory.AdjacentDatasets`. -/
def UserLevelAdjacent {L : ℕ} {m : Fin L → ℕ} (D₁ D₂ : UserDatabase m) : Prop :=
  ∃ ℓ₀ : Fin L, ∀ ℓ : Fin L, ℓ ≠ ℓ₀ → D₁ ℓ = D₂ ℓ

lemma UserLevelNeighbors.userLevelAdjacent {L : ℕ} {m : Fin L → ℕ} {D₁ D₂ : UserDatabase m}
    (h : UserLevelNeighbors D₁ D₂) : UserLevelAdjacent D₁ D₂ :=
  let ⟨ℓ₀, _, heq⟩ := h
  ⟨ℓ₀, heq⟩

lemma UserLevelAdjacent.eq_or_userLevelNeighbors {L : ℕ} {m : Fin L → ℕ} {D₁ D₂ : UserDatabase m}
    (h : UserLevelAdjacent D₁ D₂) : D₁ = D₂ ∨ UserLevelNeighbors D₁ D₂ := by
  classical
  rcases h with ⟨ℓ₀, heq⟩
  by_cases h0 : D₁ ℓ₀ = D₂ ℓ₀
  · left; ext ℓ j; by_cases hℓ : ℓ = ℓ₀
    · subst hℓ; exact congrFun h0 j
    · exact congrFun (heq ℓ hℓ) j
  · right; exact ⟨ℓ₀, h0, heq⟩

lemma userLevelNeighbors_update {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (ℓ₀ : Fin L)
    {v : Fin (m ℓ₀) → ℝ} (hv : D ℓ₀ ≠ v) :
    UserLevelNeighbors D (Function.update D ℓ₀ v) :=
  ⟨ℓ₀, by simpa using hv, fun ℓ hℓ ↦ by simp [Function.update_of_ne hℓ]⟩

/-- Definition II.1 (`prelim.tex:31-36`): a randomized mechanism `M : UserDatabase m → Measure ℝ`
is user-level `ε`-DP over `[0, U]`-bounded databases if `M D₁` and `M D₂` are
`(ε, 0)`-indistinguishable in `InformationTheory.IsApproxIndistinguishable`. -/
def UserLevelDP {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (M : UserDatabase m → Measure ℝ) (ε : ℝ) : Prop :=
  ∀ ⦃D₁ D₂ : UserDatabase m⦄, InBoundedRange U D₁ → InBoundedRange U D₂ →
    UserLevelNeighbors D₁ D₂ → IsApproxIndistinguishable ε 0 (M D₁) (M D₂)

lemma userLevelDP_def {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (M : UserDatabase m → Measure ℝ) (ε : ℝ) :
    UserLevelDP U M ε = (∀ ⦃D₁ D₂ : UserDatabase m⦄, InBoundedRange U D₁ → InBoundedRange U D₂ →
      UserLevelNeighbors D₁ D₂ → IsApproxIndistinguishable ε 0 (M D₁) (M D₂)) := rfl

lemma UserLevelDP.mono {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {M : UserDatabase m → Measure ℝ}
    {ε₁ ε₂ : ℝ} (hM : UserLevelDP U M ε₁) (hε : ε₁ ≤ ε₂) : UserLevelDP U M ε₂ :=
  fun _ _ h1 h2 hnbr ↦ (hM h1 h2 hnbr).mono hε le_rfl

lemma UserLevelDP.isApproxIndistinguishable_of_adjacent {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    {M : UserDatabase m → Measure ℝ} {ε : ℝ} (hM : UserLevelDP U M ε) (hε : 0 ≤ ε)
    (hfin : ∀ D, InBoundedRange U D → IsFiniteMeasure (M D))
    {D₁ D₂ : UserDatabase m} (h1 : InBoundedRange U D₁) (h2 : InBoundedRange U D₂)
    (hadj : UserLevelAdjacent D₁ D₂) :
    IsApproxIndistinguishable ε 0 (M D₁) (M D₂) := by
  rcases hadj.eq_or_userLevelNeighbors with rfl | hnbr
  · have := hfin D₁ h1
    exact isApproxIndistinguishable_refl (M D₁) hε le_rfl
  · exact hM h1 h2 hnbr

/-- Bridge identifying `UserLevelDP` with `InformationTheory.IsRelationDP` over the bounded
user-level neighbor relation (`AdaptiveComposition`). -/
@[simp]
theorem userLevelDP_iff_isRelationDP {L : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (M : UserDatabase m → Measure ℝ) (ε : ℝ) :
    UserLevelDP U M ε ↔
      InformationTheory.IsRelationDP
        (fun D₁ D₂ : UserDatabase m ↦
          InBoundedRange U D₁ ∧ InBoundedRange U D₂ ∧ UserLevelNeighbors D₁ D₂)
        M ε 0 := by
  rw [userLevelDP_def, InformationTheory.isRelationDP_iff]
  exact ⟨fun h _ _ ⟨h1, h2, hnbr⟩ ↦ h h1 h2 hnbr, fun h _ _ h1 h2 hnbr ↦ h _ _ ⟨h1, h2, hnbr⟩⟩

/-- Definition II.2 (`prelim.tex:38-44`): user-level sensitivity `Δ_g` of `g : UserDatabase m → ℝ`
over `[0, U]`-bounded user-level neighbors, defined as the supremum `sSup` of `|g D₁ - g D₂|`. -/
noncomputable def userLevelSensitivity {L : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (g : UserDatabase m → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ D₁ D₂ : UserDatabase m,
    InBoundedRange U D₁ ∧ InBoundedRange U D₂ ∧ UserLevelNeighbors D₁ D₂ ∧
      r = |g D₁ - g D₂|}

lemma userLevelSensitivity_def {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (g : UserDatabase m → ℝ) :
    userLevelSensitivity U g = sSup {r : ℝ | ∃ D₁ D₂ : UserDatabase m,
      InBoundedRange U D₁ ∧ InBoundedRange U D₂ ∧ UserLevelNeighbors D₁ D₂ ∧
        r = |g D₁ - g D₂|} := rfl

/-- Upper-bound characterization of `userLevelSensitivity`: if `0 ≤ Δ` and `|g D₁ - g D₂| ≤ Δ`
for all bounded user-level neighbors, then `userLevelSensitivity U g ≤ Δ`. -/
lemma userLevelSensitivity_le {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {g : UserDatabase m → ℝ}
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hle : ∀ ⦃D₁ D₂ : UserDatabase m⦄, InBoundedRange U D₁ → InBoundedRange U D₂ →
      UserLevelNeighbors D₁ D₂ → |g D₁ - g D₂| ≤ Δ) :
    userLevelSensitivity U g ≤ Δ := by
  rw [userLevelSensitivity_def]
  refine Real.sSup_le ?_ hΔ
  rintro r ⟨D₁, D₂, h1, h2, hnbr, rfl⟩
  exact hle h1 h2 hnbr

/-- Lower bound on `userLevelSensitivity` from any concrete pair of bounded user-level neighbors,
provided all neighbor differences are bounded above. -/
lemma le_userLevelSensitivity {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {g : UserDatabase m → ℝ}
    {B : ℝ} (hB : ∀ ⦃D₁ D₂ : UserDatabase m⦄, InBoundedRange U D₁ → InBoundedRange U D₂ →
      UserLevelNeighbors D₁ D₂ → |g D₁ - g D₂| ≤ B)
    {D₁ D₂ : UserDatabase m} (h1 : InBoundedRange U D₁) (h2 : InBoundedRange U D₂)
    (hnbr : UserLevelNeighbors D₁ D₂) :
    |g D₁ - g D₂| ≤ userLevelSensitivity U g := by
  rw [userLevelSensitivity_def]
  refine le_csSup ⟨B, ?_⟩ ⟨D₁, D₂, h1, h2, hnbr, rfl⟩
  rintro r ⟨E₁, E₂, he1, he2, henbr, rfl⟩
  exact hB he1 he2 henbr

lemma abs_sub_le_userLevelSensitivity {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {g : UserDatabase m → ℝ}
    {B : ℝ} (hB : ∀ ⦃D₁ D₂ : UserDatabase m⦄, InBoundedRange U D₁ → InBoundedRange U D₂ →
      UserLevelNeighbors D₁ D₂ → |g D₁ - g D₂| ≤ B)
    {D₁ D₂ : UserDatabase m} (h1 : InBoundedRange U D₁) (h2 : InBoundedRange U D₂)
    (hnbr : UserLevelNeighbors D₁ D₂) :
    |g D₁ - g D₂| ≤ userLevelSensitivity U g :=
  le_userLevelSensitivity hB h1 h2 hnbr

lemma userLevelSensitivity_nonneg {L : ℕ} {m : Fin L → ℕ} (U : ℝ) (g : UserDatabase m → ℝ) :
    0 ≤ userLevelSensitivity U g := by
  rw [userLevelSensitivity_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, _, _, rfl⟩
  exact abs_nonneg _

lemma exists_userLevelNeighbors_of_pos {L : ℕ} (_hL : 0 < L) {m : Fin L → ℕ} {U : ℝ} (hU : 0 < U)
    {ℓ₀ : Fin L} (hm0 : 0 < m ℓ₀) :
    ∃ D₁ D₂ : UserDatabase m, InBoundedRange U D₁ ∧ InBoundedRange U D₂ ∧
      UserLevelNeighbors D₁ D₂ ∧ D₁ ℓ₀ = (fun _ ↦ U) ∧ D₂ ℓ₀ = (fun _ ↦ 0) ∧
      (∀ ℓ, ℓ ≠ ℓ₀ → D₁ ℓ = (fun _ ↦ 0) ∧ D₂ ℓ = (fun _ ↦ 0)) := by
  classical
  let D₁ : UserDatabase m := fun ℓ _ ↦ if ℓ = ℓ₀ then U else 0
  let D₂ : UserDatabase m := fun _ _ ↦ 0
  have h1 : InBoundedRange U D₁ := by
    rw [inBoundedRange_iff]
    intro ℓ j
    dsimp [D₁]
    split_ifs
    · exact ⟨hU.le, le_rfl⟩
    · exact ⟨le_rfl, hU.le⟩
  have h2 : InBoundedRange U D₂ := by
    rw [inBoundedRange_iff]
    intro ℓ j
    exact ⟨le_rfl, hU.le⟩
  have hne : D₁ ℓ₀ ≠ D₂ ℓ₀ := by
    intro heq
    have h0 := congr_fun heq ⟨0, hm0⟩
    simp [D₁, D₂] at h0
    linarith
  have hnbr : UserLevelNeighbors D₁ D₂ :=
    ⟨ℓ₀, hne, fun ℓ hℓ ↦ by ext j; simp [D₁, D₂, hℓ]⟩
  exact ⟨D₁, D₂, h1, h2, hnbr, by ext j; simp [D₁], rfl,
    fun ℓ hℓ ↦ ⟨by ext j; simp [D₁, hℓ], rfl⟩⟩

/-- Eq. `(2)` (`prelim.tex:46`): exact user-level sensitivity of `sampleAverage`:
`Δ_f = U * m^★ / ∑ ℓ, m_ℓ` whenever `L > 0`, `m ℓ > 0` for all `ℓ`, and `0 < U`. -/
theorem userLevelSensitivity_sampleAverage {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U : ℝ} (hU : 0 < U) :
    userLevelSensitivity U (sampleAverage (m := m)) =
      U * (maxUserSamples m : ℝ) / (totalSamples m : ℝ) := by
  have htot : (0 : ℝ) < totalSamples m := Nat.cast_pos.mpr (totalSamples_pos hL hm)
  have hbound : ∀ ⦃D₁ D₂ : UserDatabase m⦄, InBoundedRange U D₁ → InBoundedRange U D₂ →
      UserLevelNeighbors D₁ D₂ →
      |sampleAverage D₁ - sampleAverage D₂| ≤
        U * (maxUserSamples m : ℝ) / (totalSamples m : ℝ) := by
    intro D₁ D₂ h1 h2 ⟨ℓ₀, _, heq⟩
    have hdiff :
        sampleAverage D₁ - sampleAverage D₂ =
          (∑ j : Fin (m ℓ₀), (D₁ ℓ₀ j - D₂ ℓ₀ j)) / (totalSamples m : ℝ) := by
      rw [sampleAverage_def, sampleAverage_def, ← sub_div]
      congr 1
      have hsub :
          (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D₁ ℓ j) -
            (∑ ℓ : Fin L, ∑ j : Fin (m ℓ), D₂ ℓ j) =
          ∑ ℓ : Fin L, ((∑ j : Fin (m ℓ), D₁ ℓ j) - (∑ j : Fin (m ℓ), D₂ ℓ j)) :=
        (Finset.sum_sub_distrib (s := Finset.univ)
          (f := fun ℓ : Fin L ↦ ∑ j : Fin (m ℓ), D₁ ℓ j)
          (g := fun ℓ : Fin L ↦ ∑ j : Fin (m ℓ), D₂ ℓ j)).symm
      rw [hsub, Finset.sum_eq_single ℓ₀
        (fun ℓ _ hℓ ↦ by simp [heq ℓ hℓ]) (by simp), Finset.sum_sub_distrib]
    rw [hdiff, abs_div, abs_of_pos htot]
    refine div_le_div_of_nonneg_right ?_ htot.le
    calc
      |∑ j : Fin (m ℓ₀), (D₁ ℓ₀ j - D₂ ℓ₀ j)|
          ≤ ∑ j : Fin (m ℓ₀), |D₁ ℓ₀ j - D₂ ℓ₀ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (m ℓ₀), U := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1j := (inBoundedRange_iff U D₁).mp h1 ℓ₀ j
          have h2j := (inBoundedRange_iff U D₂).mp h2 ℓ₀ j
          rw [abs_le]
          constructor <;> linarith
      _ = (m ℓ₀ : ℝ) * U := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (maxUserSamples m : ℝ) * U := by
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_maxUserSamples m ℓ₀)) hU.le
      _ = U * (maxUserSamples m : ℝ) := mul_comm _ _
  refine le_antisymm ?_ ?_
  · exact userLevelSensitivity_le (div_nonneg (mul_nonneg hU.le (Nat.cast_nonneg _)) htot.le) hbound
  · obtain ⟨ℓ₀, hℓ₀⟩ := exists_eq_maxUserSamples hL m
    obtain ⟨D₁, D₂, h1, h2, hnbr, hD10, hD20, hother⟩ :=
      exists_userLevelNeighbors_of_pos hL hU (hm ℓ₀)
    have hval :
        |sampleAverage D₁ - sampleAverage D₂| =
          U * (maxUserSamples m : ℝ) / (totalSamples m : ℝ) := by
      have hdiff :
          sampleAverage D₁ - sampleAverage D₂ =
            (∑ j : Fin (m ℓ₀), (D₁ ℓ₀ j - D₂ ℓ₀ j)) / (totalSamples m : ℝ) := by
        rw [sampleAverage_def, sampleAverage_def, ← sub_div]
        congr 1
        rw [← Finset.sum_sub_distrib]
        have hother_sum : ∀ ℓ : Fin L, ℓ ≠ ℓ₀ →
            (∑ j : Fin (m ℓ), D₁ ℓ j) - (∑ j : Fin (m ℓ), D₂ ℓ j) = 0 := by
          intro ℓ hℓ
          obtain ⟨ha, hb⟩ := hother ℓ hℓ
          simp [ha, hb]
        rw [Finset.sum_eq_single ℓ₀ (fun ℓ _ hℓ ↦ hother_sum ℓ hℓ) (by simp),
          Finset.sum_sub_distrib]
      rw [hdiff, hD10, hD20]
      simp only [sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hℓ₀]
      rw [abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hU.le) htot.le), mul_comm]
    rw [← hval]
    exact le_userLevelSensitivity hbound h1 h2 hnbr

/-- General Laplace mechanism `M_g^{Lap}(D) = g(D) + Z` with `Z ~ Lap(Δ_g / ε)`, represented as
the canonical measure `TauCeti.Probability.laplaceMeasure (g D) (Δ / ε)` (`prelim.tex:52-56`). -/
noncomputable def laplaceMechanism {L : ℕ} {m : Fin L → ℕ}
    (g : UserDatabase m → ℝ) (Δ ε : ℝ) (D : UserDatabase m) : Measure ℝ :=
  TauCeti.Probability.laplaceMeasure (g D) (Δ / ε)

lemma laplaceMechanism_def {L : ℕ} {m : Fin L → ℕ}
    (g : UserDatabase m → ℝ) (Δ ε : ℝ) (D : UserDatabase m) :
    laplaceMechanism g Δ ε D = TauCeti.Probability.laplaceMeasure (g D) (Δ / ε) := rfl

lemma isProbabilityMeasure_laplaceMechanism {L : ℕ} {m : Fin L → ℕ}
    (g : UserDatabase m → ℝ) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε) (D : UserDatabase m) :
    IsProbabilityMeasure (laplaceMechanism g Δ ε D) :=
  TauCeti.Probability.isProbabilityMeasure_laplaceMeasure (div_pos hΔ hε) (g D)

/-- Equivalence showing that `laplaceMechanism g Δ ε D` coincides with pushing `Lap(Δ / ε)` forward
under `z ↦ g D + z`. -/
lemma laplaceMechanism_eq_map_add {L : ℕ} {m : Fin L → ℕ}
    (g : UserDatabase m → ℝ) (Δ ε : ℝ) (D : UserDatabase m) :
    laplaceMechanism g Δ ε D =
      (TauCeti.Probability.laplaceMeasure 0 (Δ / ε)).map (fun z ↦ g D + z) := by
  have hcomm : (fun z : ℝ ↦ g D + z) = (· + g D) := funext fun z ↦ add_comm (g D) z
  rw [hcomm, TauCeti.Probability.laplaceMeasure_map_add_const, zero_add, laplaceMechanism_def]

/-- Theorem II.1 (`prelim.tex:50-57`): For any `g` with `0 < Δ_g` and `ε > 0`,
`M_g^{Lap}` is user-level `ε`-DP. More generally, any upper bound `Δ ≥ |g D₁ - g D₂|` with
`0 < Δ` yields user-level `ε`-DP. -/
theorem isUserLevelDP_laplaceMechanism_of_le {L : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (g : UserDatabase m → ℝ) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hg : ∀ ⦃D₁ D₂ : UserDatabase m⦄, InBoundedRange U D₁ → InBoundedRange U D₂ →
      UserLevelNeighbors D₁ D₂ → |g D₁ - g D₂| ≤ Δ) :
    UserLevelDP U (laplaceMechanism g Δ ε) ε :=
  (userLevelDP_iff_isRelationDP U (laplaceMechanism g Δ ε) ε).mpr
    (InformationTheory.isRelationDP_laplaceScalar hΔ hε fun _ _ ⟨h1, h2, hnbr⟩ ↦ hg h1 h2 hnbr)

private lemma bddAbove_userLevelSensitivity_of_pos {L : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (g : UserDatabase m → ℝ) (hΔ : 0 < userLevelSensitivity U g) :
    BddAbove {r : ℝ | ∃ D₁ D₂ : UserDatabase m,
      InBoundedRange U D₁ ∧ InBoundedRange U D₂ ∧ UserLevelNeighbors D₁ D₂ ∧
        r = |g D₁ - g D₂|} := by
  by_contra hnot
  rw [userLevelSensitivity_def, Real.sSup_of_not_bddAbove hnot] at hΔ
  exact lt_irrefl 0 hΔ

/-- Theorem II.1 (`prelim.tex:50-57`): `M_g^{Lap}` with exact sensitivity
`Δ = userLevelSensitivity U g > 0` is user-level `ε`-DP. -/
theorem isUserLevelDP_laplaceMechanism {L : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (g : UserDatabase m → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hΔ : 0 < userLevelSensitivity U g) :
    UserLevelDP U (laplaceMechanism g (userLevelSensitivity U g) ε) ε :=
  isUserLevelDP_laplaceMechanism_of_le U g hΔ hε fun D₁ D₂ h1 h2 hnbr ↦
    le_csSup (bddAbove_userLevelSensitivity_of_pos U g hΔ) ⟨D₁, D₂, h1, h2, hnbr, rfl⟩

/-- For `0 < b`, `laplaceMeasure μ b` assigns mass `0` to every singleton `{x}` (since it is
absolutely continuous with respect to Lebesgue volume). -/
lemma laplaceMeasure_singleton_eq_zero {μ b x : ℝ} :
    TauCeti.Probability.laplaceMeasure μ b {x} = 0 := by
  rw [TauCeti.Probability.laplaceMeasure_eq_withDensity,
    withDensity_apply _ (measurableSet_singleton x),
    Measure.restrict_singleton, lintegral_smul_measure, Real.volume_singleton, zero_smul]

/-- For `0 < b` and `μ ≤ x`, `(laplaceMeasure μ b).real (Ici x) = Real.exp (-(x - μ) / b) / 2`. -/
lemma measureReal_Ici_laplaceMeasure_of_ge {μ b x : ℝ} (hb : 0 < b) (hx : μ ≤ x) :
    (TauCeti.Probability.laplaceMeasure μ b).real (Set.Ici x) =
      Real.exp (-(x - μ) / b) / 2 := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ
  have hdiff : Set.Ici x \ {x} = Set.Ioi x := by
    ext y
    simp only [mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2), fun h ↦ ⟨h.le, h.ne'⟩⟩
  have hmeas : (TauCeti.Probability.laplaceMeasure μ b).real (Set.Ici x) =
      (TauCeti.Probability.laplaceMeasure μ b).real (Set.Ioi x) := by
    rw [← hdiff, measureReal_sdiff (by simp) (measurableSet_singleton x)]
    simp only [measureReal_def, laplaceMeasure_singleton_eq_zero, ENNReal.toReal_zero, sub_zero]
  rw [hmeas, TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb hx]

/-- Two-sided Laplace tail formula: for `0 < b`, `0 ≤ t`, and any `μ`,
`(laplaceMeasure μ b).real {x | t ≤ |x - μ|} = Real.exp (-t / b)`. -/
theorem measureReal_abs_sub_ge_laplaceMeasure_eq {μ b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (TauCeti.Probability.laplaceMeasure μ b).real {x : ℝ | t ≤ |x - μ|} = Real.exp (-t / b) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ b) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hb μ
  have hset : {x : ℝ | t ≤ |x - μ|} = Set.Ici (μ + t) ∪ Set.Iic (μ - t) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  rw [hset]
  by_cases ht0 : t = 0
  · subst ht0
    have hunion : Set.Ici (μ + 0) ∪ Set.Iic (μ - 0) = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_univ, iff_true, add_zero,
        sub_zero]; exact le_total _ _
    rw [hunion, probReal_univ, neg_zero, zero_div, Real.exp_zero]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hdisj : Disjoint (Set.Ici (μ + t)) (Set.Iic (μ - t)) := by
      rw [Set.disjoint_iff]
      intro x ⟨h1, h2⟩
      simp only [Set.mem_Ici, Set.mem_Iic] at h1 h2
      linarith
    rw [measureReal_union hdisj measurableSet_Iic (measure_ne_top _ _) (measure_ne_top _ _),
      measureReal_Ici_laplaceMeasure_of_ge hb (by linarith),
      TauCeti.Probability.measureReal_Iic_laplaceMeasure_of_le hb (by linarith)]
    have h1 : -((μ + t) - μ) / b = -t / b := by ring
    have h2 : ((μ - t) - μ) / b = -t / b := by ring
    rw [h1, h2]
    ring

/-- Proposition II.1 (`prelim.tex:62-68`): For any `g : UserDatabase m → ℝ`, sensitivity bound
`0 < Δ`, privacy parameter `0 < ε`, and confidence parameter `δ ∈ (0, 1]`,
`Pr[|M_g^{Lap}(D) - g(D)| ≥ Δ * ln(1/δ) / ε] ≤ δ`. -/
theorem laplaceMechanism_tail_le {L : ℕ} {m : Fin L → ℕ}
    (g : UserDatabase m → ℝ) {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (D : UserDatabase m) :
    (laplaceMechanism g Δ ε D).real
        {y : ℝ | Δ * Real.log (1 / δ) / ε ≤ |y - g D|} ≤ δ := by
  have hb : 0 < Δ / ε := div_pos hΔ hε
  have hlog_nonneg : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ0 hδ1)
  have ht : 0 ≤ Δ * Real.log (1 / δ) / ε := div_nonneg (mul_nonneg hΔ.le hlog_nonneg) hε.le
  rw [laplaceMechanism_def, measureReal_abs_sub_ge_laplaceMeasure_eq hb ht]
  have harg : -(Δ * Real.log (1 / δ) / ε) / (Δ / ε) = Real.log δ := by
    have hΔne : Δ ≠ 0 := hΔ.ne'
    have hεne : ε ≠ 0 := hε.ne'
    rw [one_div, Real.log_inv]
    field_simp
  rw [harg, Real.exp_log hδ0]

/-- Extended-real version of Proposition II.1 (`prelim.tex:62-68`) covering all `δ ∈ [0, 1]`
under the convention `ln(1 / 0) = ⊤` in `EReal`. -/
theorem laplaceMechanism_tail_ereal_le {L : ℕ} {m : Fin L → ℕ}
    (g : UserDatabase m → ℝ) {Δ ε δ : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (D : UserDatabase m) :
    (laplaceMechanism g Δ ε D).real
        {y : ℝ | (if δ = 0 then (⊤ : EReal) else ↑(Δ * Real.log (1 / δ) / ε)) ≤
          (|y - g D| : ℝ)} ≤ δ := by
  by_cases hδ : δ = 0
  · subst hδ
    have hempty :
        {y : ℝ | (if (0 : ℝ) = 0 then (⊤ : EReal) else ↑(Δ * Real.log (1 / 0) / ε)) ≤
          (|y - g D| : ℝ)} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, ↓reduceIte, Set.mem_empty_iff_false, iff_false]
      exact not_le_of_gt (EReal.coe_lt_top |y - g D|)
    rw [hempty, measureReal_empty]
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδ)
    have hset :
        {y : ℝ | (if δ = 0 then (⊤ : EReal) else ↑(Δ * Real.log (1 / δ) / ε)) ≤
          (|y - g D| : ℝ)} =
        {y : ℝ | Δ * Real.log (1 / δ) / ε ≤ |y - g D|} := by
      ext y
      simp only [Set.mem_ofPred_eq, hδ, ↓reduceIte, EReal.coe_le_coe_iff]
    rw [hset]
    exact laplaceMechanism_tail_le g hΔ hε hδ_pos hδ1 D

/-- At `δ = 0`, Mathlib's totalized `1 / 0 = 0` and `Real.log 0 = 0` make the literal real
inequality in Proposition II.1 (`prelim.tex:62-68`) false, since the event is all of `ℝ` and has
probability `1 > 0`. -/
theorem not_laplaceMechanism_tail_le_at_zero {L : ℕ} {m : Fin L → ℕ}
    (g : UserDatabase m → ℝ) {Δ ε : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε)
    (D : UserDatabase m) :
    ¬ ((laplaceMechanism g Δ ε D).real
        {y : ℝ | Δ * Real.log (1 / (0 : ℝ)) / ε ≤ |y - g D|} ≤ 0) := by
  have _ : IsProbabilityMeasure (laplaceMechanism g Δ ε D) :=
    isProbabilityMeasure_laplaceMechanism g hΔ hε D
  have huniv :
      {y : ℝ | Δ * Real.log (1 / (0 : ℝ)) / ε ≤ |y - g D|} = Set.univ := by
    ext y
    simp only [div_zero, Real.log_zero, mul_zero, zero_div, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]
    exact abs_nonneg _
  rw [huniv, probReal_univ]
  norm_num

/-- Expected absolute deviation `E[|Z|] = b` for `Z ~ Lap(b)` (`results.tex:30`, `minimax.tex:10`).
Specialized from `TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure` at `n = 1`. -/
lemma integral_abs_sub_laplaceMeasure {μ b : ℝ} (hb : 0 < b) :
    ∫ y, |y - μ| ∂TauCeti.Probability.laplaceMeasure μ b = b := by
  simpa using TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb μ 1

lemma integral_abs_laplaceMeasure {b : ℝ} (hb : 0 < b) :
    ∫ y, |y| ∂TauCeti.Probability.laplaceMeasure 0 b = b := by
  simpa using integral_abs_sub_laplaceMeasure (μ := 0) hb

end DatabaseAndQueries

section MedianAndNotation

/-- Upper/canonical sample median of a nonempty tuple (`ProbabilityTheory.centralSampleMedian`). -/
noncomputable def paperMedian {n : ℕ} [NeZero n] (x : Fin n → ℝ) : ℝ :=
  ProbabilityTheory.centralSampleMedian x

lemma paperMedian_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    paperMedian x = ProbabilityTheory.centralSampleMedian x := rfl

/-- Key counting lower bound used in Lemma III.2 (`alg.tex:175`): for any nonempty finite sample
`x : Fin n → ℝ`, at least `⌈n / 2⌉` coordinates satisfy `x i ≥ centralSampleMedian x`. -/
theorem card_ge_centralSampleMedian_ge_ceil_half {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    (n + 1) / 2 ≤ (Finset.univ.filter fun i : Fin n ↦ centralSampleMedian x ≤ x i).card := by
  have hn : 0 < n := NeZero.pos n
  let k1 : Fin n := ⟨(n - 1) / 2, by omega⟩
  let k2 : Fin n := ⟨n / 2, by omega⟩
  have hk_le : k1 ≤ k2 := by
    change (n - 1) / 2 ≤ n / 2
    omega
  have hos_le : TauCeti.orderStatistic k1 x ≤ TauCeti.orderStatistic k2 x := by
    rw [TauCeti.orderStatistic_def, TauCeti.orderStatistic_def]
    exact Tuple.monotone_sort x hk_le
  have hmed_le : centralSampleMedian x ≤ TauCeti.orderStatistic k2 x := by
    rw [centralSampleMedian_def]
    linarith
  have hlt_card : (Finset.univ.filter fun i : Fin n ↦ x i < TauCeti.orderStatistic k2 x).card ≤
      (k2 : ℕ) := by
    by_contra hcon
    rw [not_le] at hcon
    have hlt := (TauCeti.orderStatistic_lt_iff k2 x (TauCeti.orderStatistic k2 x)).mpr hcon
    exact lt_irrefl _ hlt
  have hpart : (Finset.univ.filter fun i : Fin n ↦ x i < TauCeti.orderStatistic k2 x).card +
      (Finset.univ.filter fun i : Fin n ↦ ¬ x i < TauCeti.orderStatistic k2 x).card = n := by
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ x i < TauCeti.orderStatistic k2 x)
  have hsub : (Finset.univ.filter fun i : Fin n ↦ ¬ x i < TauCeti.orderStatistic k2 x) ⊆
      Finset.univ.filter fun i : Fin n ↦ centralSampleMedian x ≤ x i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi ⊢
    exact hmed_le.trans hi
  have hcard_k2 : (n + 1) / 2 ≤
      (Finset.univ.filter fun i : Fin n ↦ ¬ x i < TauCeti.orderStatistic k2 x).card := by
    have hk2_val : (k2 : ℕ) = n / 2 := rfl
    omega
  exact hcard_k2.trans (Finset.card_le_card hsub)

/-- Counterexample showing that `prelim.tex:3`'s exact-equality condition
`|{i ∈ [n] : x_i ≥ x}| = ⌈n/2⌉` can have no real solution `x` when sample values repeat, e.g.
for `(2, 2, 2)`, whereas `paperMedian x = 2` satisfies `⌈3/2⌉ < |{i : paperMedian x ≤ x i}|`. -/
theorem paperMedian_tie_card_gt_ceil_half :
    let x : Fin 3 → ℝ := ![2, 2, 2]
    (∀ v : ℝ, (Finset.univ.filter fun i : Fin 3 ↦ v ≤ x i).card ≠ (3 + 1) / 2) ∧
      paperMedian x = 2 ∧
      (3 + 1) / 2 < (Finset.univ.filter fun i : Fin 3 ↦ paperMedian x ≤ x i).card := by
  intro x
  have hconst : x = fun _ ↦ (2 : ℝ) := by
    ext i
    fin_cases i <;> rfl
  have hmed : paperMedian x = 2 := by
    rw [paperMedian_def, hconst]
    exact centralSampleMedian_const 2
  refine ⟨?_, hmed, ?_⟩
  · intro v hv
    by_cases hv2 : v ≤ 2
    · have huniv : (Finset.univ.filter fun i : Fin 3 ↦ v ≤ x i) = Finset.univ := by
        ext i
        fin_cases i <;> simp [x, hv2]
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hv
      omega
    · have hempty : (Finset.univ.filter fun i : Fin 3 ↦ v ≤ x i) = ∅ := by
        ext i
        fin_cases i <;> simp [x, hv2]
      rw [hempty, Finset.card_empty] at hv
      omega
  · rw [hmed]
    have huniv : (Finset.univ.filter fun i : Fin 3 ↦ (2 : ℝ) ≤ x i) = Finset.univ := by
      ext i
      fin_cases i <;> simp [x]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    omega

lemma card_ge_paperMedian_ge_ceil_half {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    (n + 1) / 2 ≤ (Finset.univ.filter fun i : Fin n ↦ paperMedian x ≤ x i).card :=
  card_ge_centralSampleMedian_ge_ceil_half x

end MedianAndNotation

end Papers.arxiv_2401_15906
