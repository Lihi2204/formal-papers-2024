module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Perez-Reche, "Impact of
   heterogeneity on infection probability: Insights from single-hit dose-response models",
   arXiv:2404.00822 (v1), https://arxiv.org/abs/2404.00822. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# General Single-Hit Dose-Response Model

This module formalizes the general single-hit dose-response framework from Section 2 of
Francisco J. Perez-Reche, *Impact of heterogeneity on infection probability: Insights from
single-hit dose-response models* (`arXiv:2404.00822v1`), proved entirely under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2404.00822».withinHostInfectionProb`,
  `Papers.«arxiv-2404.00822».withinHostInfectionProbFinset`,
  `Papers.«arxiv-2404.00822».withinHostInfectionProbUnit`: single-host infection probability
  `P_h = 1 - ∏ i, (1 - x_i)` for independent microbial infection events, with evaluation and
  `[0, 1]` range lemmas.
* `Papers.«arxiv-2404.00822».populationInfectionMeasure`,
  `Papers.«arxiv-2404.00822».isProbabilityMeasure_populationInfectionMeasure`,
  `Papers.«arxiv-2404.00822».integral_populationInfectionMeasure`,
  `Papers.«arxiv-2404.00822».variance_populationInfectionMeasure`: multi-host Poisson-binomial
  infection count law on `ℕ`, connecting directly to `TauCeti.Probability.poissonBinomialMeasure`
  to establish its mean `∑ h, P_h` and variance `∑ h, P_h * (1 - P_h)`.
* `Papers.«arxiv-2404.00822».sampleMeanInfectivity`,
  `Papers.«arxiv-2404.00822».centralMomentInfectivity`,
  `Papers.«arxiv-2404.00822».withinHostInfectionProb_eq_one_sub_mul_exp_tsum_centralMoment`,
  `Papers.«arxiv-2404.00822».withinHostInfectionProb_eq_one_sub_mul_exp_cond_tsum_centralMoment`,
  `Papers.«arxiv-2404.00822».withinHostInfectionProb_tendsto_partialSums_centralMoment`:
  sample mean and central moments of within-host infectivities, together with the repaired
  logarithmic central-moment series expansion (unconditional under strict lower bound
  `2 * x̄ - 1 < x_i < 1`, and conditional / partial-sum under non-strict `2 * x̄ - 1 ≤ x_i < 1`).
* `Papers.«arxiv-2404.00822».withinHostInfectionProb_series_not_summable_counterexample`,
  `Papers.«arxiv-2404.00822».withinHostInfectionProb_series_not_summable_boundary`:
  explicit counterexample `x = ![1/100, 4/5, 4/5]` inside `(0, 1)^3` where the central-moment
  series fails to converge (both unconditionally and conditionally) and disagrees with the `tsum`
  formula, plus the boundary witness `x = ![0, 3/4, 3/4]` separating conditional and
  unconditional summability.
* `Papers.«arxiv-2404.00822».withinHostInfectionProb_ge_homogeneous`,
  `Papers.«arxiv-2404.00822».withinHostInfectionProb_eq_homogeneous_iff`,
  `Papers.«arxiv-2404.00822».withinHostInfectionProb_gt_homogeneous_of_exists_ne`,
  `Papers.«arxiv-2404.00822».withinHostInfectionProb_witness_heterogeneous`:
  proof that within-host heterogeneity in infectivity enhances infection probability, with strict
  inequality whenever infectivities are not all equal and an explicit two-microbe witness.

## Source correspondence

* Section 2 (`\label{sec:General-SingleHit}`), Eqs. `eq:Ph_general` and `eq:E-Var_general`,
  Lemma `lemma:Formula_Ph` (`\label{eq:Ph_general_theorem}`), and Theorem `th:Within-Host-Inf` of
  `arXiv:2404.00822v1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter

open scoped Topology unitInterval

namespace Papers.arxiv_2404_00822

/-! ### Single-host infection probability -/

/-- Single-host infection probability over an arbitrary finite index set `s : Finset ι` of
microbes with infectivities `x : ι → ℝ`. -/
def withinHostInfectionProbFinset {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ℝ :=
  1 - ∏ i ∈ s, (1 - x i)

/-- Unfolding lemma for `withinHostInfectionProbFinset`. -/
theorem withinHostInfectionProbFinset_def {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    withinHostInfectionProbFinset s x = 1 - ∏ i ∈ s, (1 - x i) :=
  rfl

/-- An empty microbial dose gives zero infection probability. -/
@[simp, grind =]
theorem withinHostInfectionProbFinset_empty {ι : Type*} (x : ι → ℝ) :
    withinHostInfectionProbFinset ∅ x = 0 := by
  simp [withinHostInfectionProbFinset]

/-- A single-microbe dose over `{i}` gives infection probability `x i`. -/
@[simp]
theorem withinHostInfectionProbFinset_singleton {ι : Type*} (i : ι) (x : ι → ℝ) :
    withinHostInfectionProbFinset {i} x = x i := by
  simp [withinHostInfectionProbFinset]

/-- Homogeneous microbial infectivities over `s` yield the binomial hit probability
`1 - (1 - p) ^ s.card`. -/
@[simp]
theorem withinHostInfectionProbFinset_const {ι : Type*} (s : Finset ι) (p : ℝ) :
    withinHostInfectionProbFinset s (fun _ ↦ p) = 1 - (1 - p) ^ s.card := by
  simp [withinHostInfectionProbFinset]

/-- When all infectivities in `s` lie in `[0, 1]`, the single-host infection probability is
nonnegative. -/
theorem withinHostInfectionProbFinset_nonneg {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ withinHostInfectionProbFinset s x := by
  rw [withinHostInfectionProbFinset_def, sub_nonneg]
  exact Finset.prod_le_one₀ (fun i hi ↦ sub_nonneg.mpr (hx i hi).2)
    (fun i hi ↦ sub_le_self 1 (hx i hi).1)

/-- When all infectivities in `s` satisfy `x i ≤ 1`, the single-host infection probability is
at most `1`. -/
theorem withinHostInfectionProbFinset_le_one {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ s, x i ≤ 1) :
    withinHostInfectionProbFinset s x ≤ 1 := by
  rw [withinHostInfectionProbFinset_def, sub_le_self_iff]
  exact Finset.prod_nonneg fun i hi ↦ sub_nonneg.mpr (hx i hi)

/-- When all infectivities in `s` lie in `[0, 1]`, the single-host infection probability lies
in `[0, 1]`. -/
theorem withinHostInfectionProbFinset_mem_Icc {ι : Type*} {s : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ s, x i ∈ Set.Icc (0 : ℝ) 1) :
    withinHostInfectionProbFinset s x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨withinHostInfectionProbFinset_nonneg hx,
    withinHostInfectionProbFinset_le_one fun i hi ↦ (hx i hi).2⟩

/-- Single-host infection probability for a dose of `n` microbes with infectivities
`x : Fin n → ℝ`. -/
def withinHostInfectionProb {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  1 - ∏ i, (1 - x i)

/-- Unfolding lemma for `withinHostInfectionProb`. -/
theorem withinHostInfectionProb_def {n : ℕ} (x : Fin n → ℝ) :
    withinHostInfectionProb x = 1 - ∏ i, (1 - x i) :=
  rfl

/-- Bridge between `withinHostInfectionProb` and `withinHostInfectionProbFinset`. -/
theorem withinHostInfectionProb_eq_finset {n : ℕ} (x : Fin n → ℝ) :
    withinHostInfectionProb x = withinHostInfectionProbFinset Finset.univ x :=
  rfl

/-- A zero-microbe dose gives zero infection probability. -/
@[simp, grind =]
theorem withinHostInfectionProb_zero (x : Fin 0 → ℝ) :
    withinHostInfectionProb x = 0 := by
  simp [withinHostInfectionProb]

/-- A single-microbe dose gives infection probability equal to that microbe's infectivity. -/
@[simp]
theorem withinHostInfectionProb_one (x : Fin 1 → ℝ) :
    withinHostInfectionProb x = x 0 := by
  simp [withinHostInfectionProb]

/-- Homogeneous within-host infectivity `p` across `n` microbes gives `1 - (1 - p) ^ n`. -/
@[simp]
theorem withinHostInfectionProb_const (n : ℕ) (p : ℝ) :
    withinHostInfectionProb (fun _ : Fin n ↦ p) = 1 - (1 - p) ^ n := by
  simp [withinHostInfectionProb]

/-- When all within-host infectivities lie in `[0, 1]`, the infection probability is
nonnegative. -/
theorem withinHostInfectionProb_nonneg {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ withinHostInfectionProb x :=
  withinHostInfectionProbFinset_nonneg fun i _ ↦ hx i

/-- When all within-host infectivities satisfy `x i ≤ 1`, the infection probability is
at most `1`. -/
theorem withinHostInfectionProb_le_one {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ≤ 1) :
    withinHostInfectionProb x ≤ 1 :=
  withinHostInfectionProbFinset_le_one fun i _ ↦ hx i

/-- When all within-host infectivities lie in `[0, 1]`, the infection probability lies
in `[0, 1]`. -/
theorem withinHostInfectionProb_mem_Icc {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    withinHostInfectionProb x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨withinHostInfectionProb_nonneg hx, withinHostInfectionProb_le_one fun i ↦ (hx i).2⟩

/-- Single-host infection probability on `unitInterval`-valued infectivities `x : Fin n → I`. -/
def withinHostInfectionProbUnit {n : ℕ} (x : Fin n → unitInterval) : unitInterval :=
  ⟨withinHostInfectionProb (fun i ↦ (x i : ℝ)),
    withinHostInfectionProb_mem_Icc fun i ↦ (x i).2⟩

/-- Unfolding lemma for `withinHostInfectionProbUnit`. -/
theorem withinHostInfectionProbUnit_def {n : ℕ} (x : Fin n → unitInterval) :
    withinHostInfectionProbUnit x =
      ⟨withinHostInfectionProb (fun i ↦ (x i : ℝ)),
        withinHostInfectionProb_mem_Icc fun i ↦ (x i).2⟩ :=
  rfl

/-- Unfolding lemma for the real coercion of `withinHostInfectionProbUnit`. -/
@[simp, grind =]
theorem coe_withinHostInfectionProbUnit {n : ℕ} (x : Fin n → unitInterval) :
    (withinHostInfectionProbUnit x : ℝ) = withinHostInfectionProb (fun i ↦ (x i : ℝ)) :=
  rfl

/-- A zero-microbe dose has unit-interval infection probability `0`. -/
@[simp, grind =]
theorem withinHostInfectionProbUnit_zero (x : Fin 0 → unitInterval) :
    withinHostInfectionProbUnit x = 0 :=
  Subtype.ext (by simp)

/-- Homogeneous unit-interval infectivity `p` across `n` microbes gives `1 - (1 - p) ^ n`. -/
theorem coe_withinHostInfectionProbUnit_const (n : ℕ) (p : unitInterval) :
    (withinHostInfectionProbUnit (fun _ : Fin n ↦ p) : ℝ) = 1 - (1 - (p : ℝ)) ^ n := by
  simp

/-! ### Multi-host Poisson-binomial infection count -/

/-- Distribution of the number of infected hosts in a population of `H` independent hosts,
where host `h` ingests `n h` microbes with infectivities `x h : Fin (n h) → I`. -/
def populationInfectionMeasure {H : ℕ} (n : Fin H → ℕ)
    (x : (h : Fin H) → Fin (n h) → unitInterval) : Measure ℕ :=
  TauCeti.Probability.poissonBinomialMeasure fun h ↦ withinHostInfectionProbUnit (x h)

/-- Unfolding lemma for `populationInfectionMeasure`. -/
theorem populationInfectionMeasure_def {H : ℕ} (n : Fin H → ℕ)
    (x : (h : Fin H) → Fin (n h) → unitInterval) :
    populationInfectionMeasure n x =
      TauCeti.Probability.poissonBinomialMeasure fun h ↦ withinHostInfectionProbUnit (x h) :=
  rfl

/-- The multi-host infection count measure is a probability measure. -/
instance isProbabilityMeasure_populationInfectionMeasure {H : ℕ} (n : Fin H → ℕ)
    (x : (h : Fin H) → Fin (n h) → unitInterval) :
    IsProbabilityMeasure (populationInfectionMeasure n x) :=
  TauCeti.Probability.isProbabilityMeasure_poissonBinomialMeasure _

private theorem hasLaw_natCast_populationInfectionMeasure {H : ℕ} (n : Fin H → ℕ)
    (x : (h : Fin H) → Fin (n h) → unitInterval) :
    HasLaw (Nat.cast : ℕ → ℝ) ((populationInfectionMeasure n x).map (Nat.cast : ℕ → ℝ))
      (populationInfectionMeasure n x) :=
  ⟨Measurable.of_discrete.aemeasurable, rfl⟩

/-- Expected number of infected hosts under `populationInfectionMeasure`: `E(I) = ∑ h, P_h`. -/
@[simp]
theorem integral_populationInfectionMeasure {H : ℕ} (n : Fin H → ℕ)
    (x : (h : Fin H) → Fin (n h) → unitInterval) :
    ∫ k : ℕ, (k : ℝ) ∂populationInfectionMeasure n x =
      ∑ h : Fin H, (withinHostInfectionProbUnit (x h) : ℝ) := by
  rw [(hasLaw_natCast_populationInfectionMeasure n x).integral_eq]
  exact TauCeti.Probability.integral_id_map_cast_poissonBinomialMeasure _

/-- Expected number of infected hosts under the real-cast pushforward of
`populationInfectionMeasure`. -/
theorem integral_id_map_cast_populationInfectionMeasure {H : ℕ} (n : Fin H → ℕ)
    (x : (h : Fin H) → Fin (n h) → unitInterval) :
    ∫ y : ℝ, y ∂(populationInfectionMeasure n x).map (Nat.cast : ℕ → ℝ) =
      ∑ h : Fin H, (withinHostInfectionProbUnit (x h) : ℝ) :=
  TauCeti.Probability.integral_id_map_cast_poissonBinomialMeasure _

/-- Variance of the number of infected hosts under `populationInfectionMeasure`:
`Var(I) = ∑ h, P_h * (1 - P_h)`. -/
@[simp]
theorem variance_populationInfectionMeasure {H : ℕ} (n : Fin H → ℕ)
    (x : (h : Fin H) → Fin (n h) → unitInterval) :
    variance (Nat.cast : ℕ → ℝ) (populationInfectionMeasure n x) =
      ∑ h : Fin H, (withinHostInfectionProbUnit (x h) : ℝ) *
        (1 - (withinHostInfectionProbUnit (x h) : ℝ)) := by
  rw [(hasLaw_natCast_populationInfectionMeasure n x).variance_eq]
  exact TauCeti.Probability.variance_id_map_cast_poissonBinomialMeasure _

/-- Variance of the number of infected hosts under the real-cast pushforward of
`populationInfectionMeasure`. -/
theorem variance_id_map_cast_populationInfectionMeasure {H : ℕ} (n : Fin H → ℕ)
    (x : (h : Fin H) → Fin (n h) → unitInterval) :
    variance id ((populationInfectionMeasure n x).map (Nat.cast : ℕ → ℝ)) =
      ∑ h : Fin H, (withinHostInfectionProbUnit (x h) : ℝ) *
        (1 - (withinHostInfectionProbUnit (x h) : ℝ)) :=
  TauCeti.Probability.variance_id_map_cast_poissonBinomialMeasure _

/-- When every host ingests the same number of microbes `m` with identical infectivity `p`,
`populationInfectionMeasure` reduces to the binomial distribution. -/
theorem populationInfectionMeasure_const (H m : ℕ) (p : unitInterval) :
    populationInfectionMeasure (fun _ : Fin H ↦ m) (fun _ _ ↦ p) =
      ProbabilityTheory.binomial H (withinHostInfectionProbUnit (fun _ : Fin m ↦ p)) := by
  simp [populationInfectionMeasure]

/-! ### Sample mean, central moments, and logarithmic series expansion -/

/-- Sample mean infectivity `x̄ = n⁻¹ * ∑ i, x i` of a dose of `n` microbes. -/
def sampleMeanInfectivity {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, x i

/-- Unfolding lemma for `sampleMeanInfectivity`. -/
theorem sampleMeanInfectivity_def {n : ℕ} (x : Fin n → ℝ) :
    sampleMeanInfectivity x = (n : ℝ)⁻¹ * ∑ i, x i :=
  rfl

/-- Sample mean infectivity of a zero-microbe dose is `0`. -/
@[simp, grind =]
theorem sampleMeanInfectivity_zero (x : Fin 0 → ℝ) :
    sampleMeanInfectivity x = 0 := by
  simp [sampleMeanInfectivity]

/-- Sample mean infectivity of a homogeneous positive dose equals the common infectivity. -/
@[simp]
theorem sampleMeanInfectivity_const {n : ℕ} (hn : 0 < n) (p : ℝ) :
    sampleMeanInfectivity (fun _ : Fin n ↦ p) = p := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [sampleMeanInfectivity, hn0]

/-- If `0 < n` and `x i < 1` for all `i`, then `sampleMeanInfectivity x < 1`. -/
theorem sampleMeanInfectivity_lt_one {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i < 1) :
    sampleMeanInfectivity x < 1 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hsum : ∑ i : Fin n, x i < ∑ _ : Fin n, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hx i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    at hsum
  rw [sampleMeanInfectivity_def]
  calc
    (n : ℝ)⁻¹ * ∑ i, x i < (n : ℝ)⁻¹ * n :=
      mul_lt_mul_of_pos_left hsum (inv_pos.mpr hn0)
    _ = 1 := inv_mul_cancel₀ hn0.ne'

/-- If `0 < n` and `x i ≤ 1` for all `i`, then `sampleMeanInfectivity x ≤ 1`. -/
theorem sampleMeanInfectivity_le_one {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ≤ 1) :
    sampleMeanInfectivity x ≤ 1 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ i : Fin n, x i ≤ ∑ _ : Fin n, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ hx i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    at hsum
  rw [sampleMeanInfectivity_def]
  calc
    (n : ℝ)⁻¹ * ∑ i, x i ≤ (n : ℝ)⁻¹ * n :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn0.le)
    _ = 1 := inv_mul_cancel₀ hn0.ne'

/-- If `0 ≤ x i` for all `i`, then `0 ≤ sampleMeanInfectivity x`. -/
theorem sampleMeanInfectivity_nonneg {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    0 ≤ sampleMeanInfectivity x :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun i _ ↦ hx i)

/-- The `k`-th central moment `M_k = n⁻¹ * ∑ i, (x i - x̄) ^ k` of within-host infectivities. -/
def centralMomentInfectivity {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, (x i - sampleMeanInfectivity x) ^ k

/-- Unfolding lemma for `centralMomentInfectivity`. -/
theorem centralMomentInfectivity_def {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    centralMomentInfectivity x k = (n : ℝ)⁻¹ * ∑ i, (x i - sampleMeanInfectivity x) ^ k :=
  rfl

/-- Central moments of a zero-microbe dose vanish. -/
@[simp, grind =]
theorem centralMomentInfectivity_zero_index (x : Fin 0 → ℝ) (k : ℕ) :
    centralMomentInfectivity x k = 0 := by
  simp [centralMomentInfectivity]

/-- The `0`-th central moment of a nonempty dose equals `1`. -/
@[simp, grind =]
theorem centralMomentInfectivity_zero_order {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    centralMomentInfectivity x 0 = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp [centralMomentInfectivity, hn0]

/-- The first central moment of within-host infectivities is identically `0`. -/
@[simp, grind =]
theorem centralMomentInfectivity_one {n : ℕ} (x : Fin n → ℝ) :
    centralMomentInfectivity x 1 = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [centralMomentInfectivity]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [centralMomentInfectivity, pow_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sampleMeanInfectivity]
    field_simp [hn0]
    ring

private theorem abs_log_two_sub_alternating_sum_le (N : ℕ) :
    |Real.log 2 - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (k + 1 : ℝ)| ≤
      1 / (N + 1 : ℝ) := by
  let F : ℝ → ℝ := fun t ↦
    Real.log (1 + t) - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (k + 1) / (k + 1 : ℝ)
  let G : ℝ → ℝ := fun t ↦ t ^ (N + 1) / (N + 1 : ℝ)
  have hderiv : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt F ((-y) ^ N / (1 + y)) y := by
    intro y hy
    have hy1 : 0 < 1 + y := by linarith [hy.1]
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + y)) y := by
      simpa using ((hasDerivAt_id y).const_add 1).log hy1.ne'
    have hterm : ∀ k ∈ Finset.range N,
        HasDerivAt (fun t : ℝ ↦ (-1 : ℝ) ^ k * t ^ (k + 1) / (k + 1 : ℝ)) ((-y) ^ k) y := by
      intro k _
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      refine (((hasDerivAt_pow (k + 1) y).const_mul ((-1 : ℝ) ^ k)).div_const
        (k + 1 : ℝ)).congr_deriv ?_
      push_cast
      rw [neg_eq_neg_one_mul y, mul_pow]
      field_simp [hk]
    have hpoly : HasDerivAt
        (fun t : ℝ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (k + 1) / (k + 1 : ℝ))
        (∑ k ∈ Finset.range N, (-y) ^ k) y :=
      HasDerivAt.fun_sum hterm
    have hny : -y ≠ 1 := by linarith [hy.1]
    have hgeom : ∑ k ∈ Finset.range N, (-y) ^ k = (1 - (-y) ^ N) / (1 + y) := by
      rw [geom_sum_eq hny]
      have hneg1 : (-1 : ℝ) - y ≠ 0 := by linarith [hy1]
      field_simp [hneg1, hy1.ne']
      ring
    refine (hlog.sub hpoly).congr_deriv ?_
    rw [hgeom]
    field_simp [hy1.ne']
    ring
  have hG : ∀ y : ℝ, HasDerivAt G (y ^ N) y := by
    intro y
    have hN : (N : ℝ) + 1 ≠ 0 := by positivity
    refine ((hasDerivAt_pow (N + 1) y).div_const (N + 1 : ℝ)).congr_deriv ?_
    push_cast
    field_simp [hN]
  have hmono_sub : MonotoneOn (fun t ↦ G t - F t) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun y hy ↦ ((hG y).sub (hderiv y hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ ((hG y).sub (hderiv y (interior_subset hy))).hasDerivWithinAt) ?_
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := interior_subset hy
    have h1y : 1 ≤ 1 + y := by linarith [hyIcc.1]
    have hbound : (-y) ^ N / (1 + y) ≤ y ^ N := by
      calc
        (-y) ^ N / (1 + y) ≤ |(-y) ^ N| / (1 + y) :=
          div_le_div_of_nonneg_right (le_abs_self _) (by linarith [hyIcc.1])
        _ = y ^ N / (1 + y) := by
          rw [abs_pow, abs_neg, abs_of_nonneg hyIcc.1]
        _ ≤ y ^ N / 1 :=
          div_le_div_of_nonneg_left (pow_nonneg hyIcc.1 N) zero_lt_one h1y
        _ = y ^ N := div_one _
    exact sub_nonneg.mpr hbound
  have hmono_add : MonotoneOn (fun t ↦ G t + F t) (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun y hy ↦ ((hG y).add (hderiv y hy)).continuousAt.continuousWithinAt)
      (fun y hy ↦ ((hG y).add (hderiv y (interior_subset hy))).hasDerivWithinAt) ?_
    intro y hy
    have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 := interior_subset hy
    have h1y : 1 ≤ 1 + y := by linarith [hyIcc.1]
    have hbound : -((-y) ^ N / (1 + y)) ≤ y ^ N := by
      calc
        -((-y) ^ N / (1 + y)) ≤ |(-y) ^ N| / (1 + y) := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (neg_le_abs _) (by linarith [hyIcc.1])
        _ = y ^ N / (1 + y) := by
          rw [abs_pow, abs_neg, abs_of_nonneg hyIcc.1]
        _ ≤ y ^ N / 1 :=
          div_le_div_of_nonneg_left (pow_nonneg hyIcc.1 N) zero_lt_one h1y
        _ = y ^ N := div_one _
    linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hGF0 : G 0 = 0 ∧ F 0 = 0 := by
    simp [G, F]
  have hsub1 : G 0 - F 0 ≤ G 1 - F 1 := hmono_sub h0 h1 zero_le_one
  have hadd1 : G 0 + F 0 ≤ G 1 + F 1 := hmono_add h0 h1 zero_le_one
  have hG1 : G 1 = 1 / (N + 1 : ℝ) := by simp [G]
  have hF1 : F 1 = Real.log 2 - ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (k + 1 : ℝ) := by
    simp only [F, one_add_one_eq_two, one_pow, mul_one]
  rw [← hF1, abs_le]
  constructor <;> linarith

private theorem tendsto_pow_div_log_of_neg_one_le_lt_one {z : ℝ}
    (hz1 : -1 ≤ z) (hz2 : z < 1) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, z ^ (k + 1) / (k + 1 : ℝ))
      atTop (𝓝 (-Real.log (1 - z))) := by
  rcases eq_or_lt_of_le hz1 with rfl | hz1'
  · have hlim : Tendsto
        (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (k + 1 : ℝ))
        atTop (𝓝 (Real.log 2)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact abs_log_two_sub_alternating_sum_le N
    have hneg := hlim.neg
    have hsub : (1 : ℝ) - (-1) = 2 := by norm_num
    rw [hsub]
    refine hneg.congr fun N ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ']
    ring
  · exact (Real.hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr ⟨hz1', hz2⟩)).tendsto_sum_nat

private theorem hasSum_conditional_pow_div_log {z : ℝ} (hz1 : -1 ≤ z) (hz2 : z < 1) :
    HasSum (fun k : ℕ ↦ z ^ (k + 1) / (k + 1 : ℝ)) (-Real.log (1 - z))
      (SummationFilter.conditional ℕ) := by
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff]
  exact tendsto_pow_div_log_of_neg_one_le_lt_one hz1 hz2

private theorem centralMomentInfectivity_term_eq {n : ℕ} (x : Fin n → ℝ) (k : ℕ) :
    centralMomentInfectivity x (k + 1) /
        ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1)) =
      ∑ i : Fin n, (n : ℝ)⁻¹ *
        (((x i - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x)) ^ (k + 1) /
          (k + 1 : ℝ)) := by
  rw [centralMomentInfectivity_def, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_pow, div_div, mul_comm ((1 - sampleMeanInfectivity x) ^ (k + 1)) (k + 1 : ℝ)]

private theorem sum_neg_log_one_sub_ratio {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i < 1) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        (-Real.log (1 - (x i - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x))) =
      Real.log (1 - sampleMeanInfectivity x) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 - x i) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmean : 0 < 1 - sampleMeanInfectivity x :=
    sub_pos.mpr (sampleMeanInfectivity_lt_one hn hx)
  have hlog : ∀ i : Fin n,
      -Real.log (1 - (x i - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x)) =
        Real.log (1 - sampleMeanInfectivity x) - Real.log (1 - x i) := by
    intro i
    have hxi : 0 < 1 - x i := sub_pos.mpr (hx i)
    have hratio : 1 - (x i - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x) =
        (1 - x i) / (1 - sampleMeanInfectivity x) := by
      field_simp [hmean.ne']
      ring
    rw [hratio, Real.log_div hxi.ne' hmean.ne']
    ring
  simp_rw [hlog, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub]
  field_simp [hn0]

private theorem one_sub_pow_mul_exp_neg_mul_log {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i < 1) :
    1 - (1 - sampleMeanInfectivity x) ^ n * Real.exp (-(n : ℝ) *
        (Real.log (1 - sampleMeanInfectivity x) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 - x i))) =
      withinHostInfectionProb x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hmean : 0 < 1 - sampleMeanInfectivity x :=
    sub_pos.mpr (sampleMeanInfectivity_lt_one hn hx)
  have harg : -(n : ℝ) * (Real.log (1 - sampleMeanInfectivity x) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 - x i)) =
      (∑ i : Fin n, Real.log (1 - x i)) - (n : ℝ) * Real.log (1 - sampleMeanInfectivity x) := by
    field_simp [hn0]
    ring
  rw [harg, Real.exp_sub, Real.exp_sum, Real.exp_nat_mul, Real.exp_log hmean]
  have hprod : ∏ i : Fin n, Real.exp (Real.log (1 - x i)) = ∏ i : Fin n, (1 - x i) :=
    Finset.prod_congr rfl fun i _ ↦ Real.exp_log (sub_pos.mpr (hx i))
  rw [hprod]
  have hpow : (1 - sampleMeanInfectivity x) ^ n ≠ 0 := pow_ne_zero n hmean.ne'
  rw [withinHostInfectionProb_def]
  field_simp [hpow]

private theorem hasSum_conditional_centralMoment
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 2 * sampleMeanInfectivity x - 1 ≤ x i ∧ x i < 1) :
    HasSum (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1)))
      (Real.log (1 - sampleMeanInfectivity x) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 - x i))
      (SummationFilter.conditional ℕ) := by
  have hx1 : ∀ i, x i < 1 := fun i ↦ (hx i).2
  have hmean : 0 < 1 - sampleMeanInfectivity x :=
    sub_pos.mpr (sampleMeanInfectivity_lt_one hn hx1)
  have hterm : (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))) =
      fun k : ℕ ↦ ∑ i : Fin n, (n : ℝ)⁻¹ *
        (((x i - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x)) ^ (k + 1) /
          (k + 1 : ℝ)) :=
    funext (centralMomentInfectivity_term_eq x)
  rw [hterm, ← sum_neg_log_one_sub_ratio hn hx1, Finset.mul_sum]
  refine hasSum_sum fun i _ ↦ ?_
  have hz1 : -1 ≤ (x i - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x) := by
    rw [le_div_iff₀ hmean]
    linarith [(hx i).1]
  have hz2 : (x i - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x) < 1 := by
    rw [div_lt_one hmean]
    linarith [(hx i).2]
  exact (hasSum_conditional_pow_div_log hz1 hz2).mul_left (n : ℝ)⁻¹

/-- Repaired logarithmic central-moment series expansion of `withinHostInfectionProb` for
unconditional sums: when `0 < n` and `2 * x̄ - 1 < x i < 1` for every `i`, the central-moment
series is unconditionally summable and equals `withinHostInfectionProb x`. -/
theorem withinHostInfectionProb_eq_one_sub_mul_exp_tsum_centralMoment
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 2 * sampleMeanInfectivity x - 1 < x i ∧ x i < 1) :
    Summable (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))) ∧
    withinHostInfectionProb x =
      1 - (1 - sampleMeanInfectivity x) ^ n * Real.exp (-(n : ℝ) * ∑' k : ℕ,
        centralMomentInfectivity x (k + 1) /
          ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))) := by
  have hx1 : ∀ i, x i < 1 := fun i ↦ (hx i).2
  have hmean : 0 < 1 - sampleMeanInfectivity x :=
    sub_pos.mpr (sampleMeanInfectivity_lt_one hn hx1)
  have hterm : (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))) =
      fun k : ℕ ↦ ∑ i : Fin n, (n : ℝ)⁻¹ *
        (((x i - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x)) ^ (k + 1) /
          (k + 1 : ℝ)) :=
    funext (centralMomentInfectivity_term_eq x)
  have hhas : HasSum (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1)))
      (∑ i : Fin n, (n : ℝ)⁻¹ *
        (-Real.log (1 - (x i - sampleMeanInfectivity x) /
          (1 - sampleMeanInfectivity x)))) := by
    rw [hterm]
    refine hasSum_sum fun i _ ↦ ?_
    have habs : |(x i - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x)| < 1 := by
      rw [abs_div, abs_of_pos hmean, div_lt_one hmean, abs_lt]
      constructor <;> linarith [(hx i).1, (hx i).2]
    exact (Real.hasSum_pow_div_log_of_abs_lt_one habs).mul_left (n : ℝ)⁻¹
  refine ⟨hhas.summable, ?_⟩
  rw [hhas.tsum_eq, ← Finset.mul_sum, sum_neg_log_one_sub_ratio hn hx1,
    one_sub_pow_mul_exp_neg_mul_log hn hx1]

/-- Conditional-summation version of the logarithmic central-moment expansion of
`withinHostInfectionProb`: under the non-strict lower bound `2 * x̄ - 1 ≤ x i < 1`, the series
converges with respect to `SummationFilter.conditional ℕ` and reproduces
`withinHostInfectionProb x`. -/
theorem withinHostInfectionProb_eq_one_sub_mul_exp_cond_tsum_centralMoment
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 2 * sampleMeanInfectivity x - 1 ≤ x i ∧ x i < 1) :
    Summable (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1)))
      (SummationFilter.conditional ℕ) ∧
    withinHostInfectionProb x =
      1 - (1 - sampleMeanInfectivity x) ^ n * Real.exp (-(n : ℝ) *
        ∑'[SummationFilter.conditional ℕ] k : ℕ,
          centralMomentInfectivity x (k + 1) /
            ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))) := by
  have hx1 : ∀ i, x i < 1 := fun i ↦ (hx i).2
  have hhas := hasSum_conditional_centralMoment hn x hx
  refine ⟨hhas.summable, ?_⟩
  rw [hhas.tsum_eq, one_sub_pow_mul_exp_neg_mul_log hn hx1]

/-- Ordered partial-sum convergence of the central-moment series under `2 * x̄ - 1 ≤ x i < 1`. -/
theorem withinHostInfectionProb_tendsto_partialSums_centralMoment
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, 2 * sampleMeanInfectivity x - 1 ≤ x i ∧ x i < 1) :
    Tendsto (fun N : ℕ ↦ 1 - (1 - sampleMeanInfectivity x) ^ n * Real.exp (-(n : ℝ) *
        ∑ k ∈ Finset.range N, centralMomentInfectivity x (k + 1) /
          ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))))
      atTop (𝓝 (withinHostInfectionProb x)) := by
  have hx1 : ∀ i, x i < 1 := fun i ↦ (hx i).2
  have hsum := hasSum_conditional_centralMoment hn x hx
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff] at hsum
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-(n : ℝ) *
      ∑ k ∈ Finset.range N, centralMomentInfectivity x (k + 1) /
        ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))))
      atTop (𝓝 (Real.exp (-(n : ℝ) * (Real.log (1 - sampleMeanInfectivity x) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 - x i))))) :=
    (Real.continuous_exp.tendsto _).comp (hsum.const_mul (-(n : ℝ)))
  have hlim : Tendsto (fun N : ℕ ↦ 1 - (1 - sampleMeanInfectivity x) ^ n *
      Real.exp (-(n : ℝ) * ∑ k ∈ Finset.range N, centralMomentInfectivity x (k + 1) /
        ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))))
      atTop (𝓝 (1 - (1 - sampleMeanInfectivity x) ^ n *
        Real.exp (-(n : ℝ) * (Real.log (1 - sampleMeanInfectivity x) -
          (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 - x i))))) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 - sampleMeanInfectivity x) ^ n)).mul hexp)
  rwa [one_sub_pow_mul_exp_neg_mul_log hn hx1] at hlim

private theorem not_summable_of_not_tendsto_zero {f : ℕ → ℝ}
    (hf : ¬ Tendsto f atTop (𝓝 0)) :
    ¬ Summable f :=
  fun h ↦ hf h.tendsto_atTop_zero

private theorem not_summable_conditional_of_not_tendsto_zero {f : ℕ → ℝ}
    (hf : ¬ Tendsto f atTop (𝓝 0)) :
    ¬ Summable f (SummationFilter.conditional ℕ) := by
  rintro ⟨a, ha⟩
  rw [HasSum, SummationFilter.conditional_filter_eq_map_range, Filter.tendsto_map'_iff] at ha
  have hshift : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), f k) atTop (𝓝 a) :=
    ha.comp (Filter.tendsto_add_atTop_nat 1)
  have hdiff : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range (N + 1), f k) -
      ∑ k ∈ Finset.range N, f k) atTop (𝓝 (a - a)) :=
    hshift.sub ha
  simp only [Finset.sum_range_succ_sub_sum, sub_self] at hdiff
  exact hf hdiff

/-- Explicit interior counterexample in `(0, 1)^3` showing that the unrestricted central-moment
series diverges and the `tsum` formula fails when `x i < 2 * x̄ - 1`: for
`x = ![1/100, 4/5, 4/5]`, `(x 0 - x̄) / (1 - x̄) = -158 / 139 < -1`, so the series is neither
unconditionally nor conditionally summable and `withinHostInfectionProb x` differs from the
right-hand side. -/
theorem withinHostInfectionProb_series_not_summable_counterexample :
    let x : Fin 3 → ℝ := ![1 / 100, 4 / 5, 4 / 5]
    (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧
    ¬ Summable (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))) ∧
    ¬ Summable (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1)))
      (SummationFilter.conditional ℕ) ∧
    withinHostInfectionProb x ≠
      1 - (1 - sampleMeanInfectivity x) ^ 3 * Real.exp (-(3 : ℝ) * ∑' k : ℕ,
        centralMomentInfectivity x (k + 1) /
          ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))) := by
  intro x
  have hx_mem : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> norm_num [x]
  have hmean : sampleMeanInfectivity x = 161 / 300 := by
    simp [sampleMeanInfectivity, Fin.sum_univ_three, x]
    norm_num
  have hterm : ∀ k : ℕ, centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1)) =
      (1 / 3 : ℝ) * (((-158 / 139 : ℝ) ^ (k + 1) + 2 * (79 / 139 : ℝ) ^ (k + 1)) /
        (k + 1 : ℝ)) := by
    intro k
    rw [centralMomentInfectivity_term_eq x k, Fin.sum_univ_three]
    have hz0 : (x 0 - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x) = -158 / 139 := by
      rw [hmean]
      norm_num [x]
    have hz1 : (x 1 - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x) = 79 / 139 := by
      rw [hmean]
      norm_num [x]
    have hz2 : (x 2 - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x) = 79 / 139 := by
      rw [hmean]
      norm_num [x]
    rw [hz0, hz1, hz2]
    norm_num
    ring
  have hnot_lim : ¬ Tendsto (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))) atTop (𝓝 0) := by
    intro hlim
    have hlim_abs := hlim.norm
    rw [norm_zero] at hlim_abs
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim_abs) (55 / 2224 : ℝ) (by norm_num)
    let k : ℕ := max K 15
    have hkK : K ≤ k := le_max_left K 15
    have hk15 : (15 : ℝ) ≤ k := by exact_mod_cast le_max_right K 15
    have hkpos : (0 : ℝ) < k + 1 := by positivity
    have hbern : 1 + (k + 1 : ℝ) * (19 / 139 : ℝ) ≤ (158 / 139 : ℝ) ^ (k + 1) := by
      have h1 : (158 / 139 : ℝ) = 1 + 19 / 139 := by norm_num
      rw [h1]
      simpa [Nat.cast_add, Nat.cast_one] using
        one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 19 / 139) (k + 1)
    have htail : |2 * (79 / 139 : ℝ) ^ (k + 1)| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num), abs_pow, abs_of_pos (by norm_num)]
      have hpow1 : (79 / 139 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hnum_lin : (k + 1 : ℝ) * (19 / 139 : ℝ) - 1 ≤
        |(-158 / 139 : ℝ) ^ (k + 1) + 2 * (79 / 139 : ℝ) ^ (k + 1)| := by
      have htri : |(-158 / 139 : ℝ) ^ (k + 1)| - |2 * (79 / 139 : ℝ) ^ (k + 1)| ≤
          |(-158 / 139 : ℝ) ^ (k + 1) + 2 * (79 / 139 : ℝ) ^ (k + 1)| := by
        have h := abs_add_le
          ((-158 / 139 : ℝ) ^ (k + 1) + 2 * (79 / 139 : ℝ) ^ (k + 1))
          (-(2 * (79 / 139 : ℝ) ^ (k + 1)))
        simp only [add_neg_cancel_right, abs_neg] at h
        linarith
      have habs1 : |(-158 / 139 : ℝ) ^ (k + 1)| = (158 / 139 : ℝ) ^ (k + 1) := by
        rw [abs_pow, abs_div, abs_neg]
        norm_num
      rw [habs1] at htri
      linarith
    have h1 : (19 / 139 - 1 / (k + 1 : ℝ)) ≤
        |(-158 / 139 : ℝ) ^ (k + 1) + 2 * (79 / 139 : ℝ) ^ (k + 1)| / (k + 1 : ℝ) := by
      rw [le_div_iff₀ hkpos]
      have hsub : (19 / 139 - 1 / (k + 1 : ℝ)) * (k + 1 : ℝ) =
          (k + 1 : ℝ) * (19 / 139) - 1 := by
        field_simp [hkpos.ne']
      linarith
    have h2 : (165 / 2224 : ℝ) ≤ 19 / 139 - 1 / (k + 1 : ℝ) := by
      have hinv : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 / 16 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hlow : (55 / 2224 : ℝ) ≤ ‖centralMomentInfectivity x (k + 1) /
        ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))‖ := by
      rw [hterm k, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num), abs_div,
        abs_of_pos hkpos]
      calc
        (55 / 2224 : ℝ) = (1 / 3 : ℝ) * (165 / 2224) := by norm_num
        _ ≤ (1 / 3 : ℝ) * (19 / 139 - 1 / (k + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ (1 / 3 : ℝ) *
            (|(-158 / 139 : ℝ) ^ (k + 1) + 2 * (79 / 139 : ℝ) ^ (k + 1)| / (k + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hlt := hK k hkK
    rw [Real.dist_eq, sub_zero, abs_norm] at hlt
    linarith
  have hnotsum : ¬ Summable (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))) :=
    not_summable_of_not_tendsto_zero hnot_lim
  have hnotsum_cond : ¬ Summable (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1)))
      (SummationFilter.conditional ℕ) :=
    not_summable_conditional_of_not_tendsto_zero hnot_lim
  refine ⟨hx_mem, hnotsum, hnotsum_cond, ?_⟩
  rw [tsum_eq_zero_of_not_summable hnotsum, mul_zero, Real.exp_zero, mul_one, hmean]
  simp only [withinHostInfectionProb, Fin.prod_univ_three, x]
  norm_num

/-- Boundary witness `x = ![0, 3/4, 3/4]` satisfying `2 * x̄ - 1 ≤ x i < 1` (with equality
`2 * x̄ - 1 = 0 = x 0` at index `0`): the central-moment series is conditionally summable
(so `withinHostInfectionProb_eq_one_sub_mul_exp_cond_tsum_centralMoment` applies), but not
unconditionally summable in `ℝ`, demonstrating why strict `<` is required for unconditional
`Summable` and `tsum`. -/
theorem withinHostInfectionProb_series_not_summable_boundary :
    let x : Fin 3 → ℝ := ![0, 3 / 4, 3 / 4]
    (∀ i, 2 * sampleMeanInfectivity x - 1 ≤ x i ∧ x i < 1) ∧
    Summable (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1)))
      (SummationFilter.conditional ℕ) ∧
    ¬ Summable (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))) := by
  intro x
  have hmean : sampleMeanInfectivity x = 1 / 2 := by
    simp [sampleMeanInfectivity, Fin.sum_univ_three, x]
    norm_num
  have hx : ∀ i, 2 * sampleMeanInfectivity x - 1 ≤ x i ∧ x i < 1 := by
    intro i
    rw [hmean]
    fin_cases i <;> norm_num [x]
  refine ⟨hx, (withinHostInfectionProb_eq_one_sub_mul_exp_cond_tsum_centralMoment
    (by norm_num : 0 < 3) x hx).1, ?_⟩
  intro hsum
  have hterm : (fun k : ℕ ↦ centralMomentInfectivity x (k + 1) /
      ((k + 1 : ℝ) * (1 - sampleMeanInfectivity x) ^ (k + 1))) =
      fun k : ℕ ↦ (1 / 3 : ℝ) * ((-1 : ℝ) ^ (k + 1) / (k + 1 : ℝ)) +
        (2 / 3 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) / (k + 1 : ℝ)) := by
    ext k
    rw [centralMomentInfectivity_term_eq x k, Fin.sum_univ_three]
    have hz0 : (x 0 - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x) = -1 := by
      rw [hmean]
      norm_num [x]
    have hz1 : (x 1 - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x) = 1 / 2 := by
      rw [hmean]
      norm_num [x]
    have hz2 : (x 2 - sampleMeanInfectivity x) / (1 - sampleMeanInfectivity x) = 1 / 2 := by
      rw [hmean]
      norm_num [x]
    rw [hz0, hz1, hz2]
    norm_num
    ring
  rw [hterm] at hsum
  have htail : Summable (fun k : ℕ ↦ (2 / 3 : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) / (k + 1 : ℝ))) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).summable.mul_left
      (2 / 3 : ℝ)
  have halt : Summable (fun k : ℕ ↦ (-1 : ℝ) ^ (k + 1) / (k + 1 : ℝ)) := by
    have h1 := (hsum.sub htail).mul_left (3 : ℝ)
    refine h1.congr fun k ↦ ?_
    ring
  have hharm : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := by
    refine halt.norm.congr fun k ↦ ?_
    have hk : (0 : ℝ) < k + 1 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hk]
    simp [one_div]
  exact Real.not_summable_natCast_inv
    ((summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ)⁻¹)).mp hharm)

/-! ### Within-host heterogeneity enhances infection probability -/

/-- Within-host heterogeneity in infectivity enhances infection probability: for any dose
`n : ℕ` and infectivities `x : Fin n → ℝ` in `[0, 1]`,
`1 - (1 - x̄) ^ n ≤ withinHostInfectionProb x`. -/
theorem withinHostInfectionProb_ge_homogeneous {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    1 - (1 - sampleMeanInfectivity x) ^ n ≤ withinHostInfectionProb x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let w : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
    let z : Fin n → ℝ := fun i ↦ 1 - x i
    have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := fun _ _ ↦ inv_nonneg.mpr hn0.le
    have hw' : ∑ i ∈ Finset.univ, w i = 1 := by
      simp [w, hn0.ne']
    have hz : ∀ i ∈ Finset.univ, 0 ≤ z i := fun i _ ↦ sub_nonneg.mpr (hx i).2
    have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw hw' hz
    have hlhs : ∏ i : Fin n, z i ^ w i = (∏ i : Fin n, (1 - x i)) ^ (n : ℝ)⁻¹ := by
      simpa [w, z] using
        (Real.finsetProd_rpow Finset.univ (fun i ↦ 1 - x i)
          (fun i _ ↦ sub_nonneg.mpr (hx i).2) (n : ℝ)⁻¹)
    have hrhs : ∑ i : Fin n, w i * z i = 1 - sampleMeanInfectivity x := by
      simp only [w, z, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sampleMeanInfectivity_def]
      field_simp [hn0.ne']
    rw [hlhs, hrhs] at hamgm
    have hprod_nonneg : 0 ≤ ∏ i : Fin n, (1 - x i) :=
      Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hx i).2
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hprod_nonneg _) hamgm n
    have hcancel : ((∏ i : Fin n, (1 - x i)) ^ (n : ℝ)⁻¹) ^ n = ∏ i : Fin n, (1 - x i) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_nonneg, inv_mul_cancel₀ hn0.ne',
        Real.rpow_one]
    rw [hcancel] at hpow
    rw [withinHostInfectionProb_def]
    exact sub_le_sub_left hpow 1

/-- Equality characterization for within-host heterogeneity: for `0 < n` and infectivities
in `[0, 1]`, `withinHostInfectionProb x = 1 - (1 - x̄) ^ n` if and only if all microbes have
identical infectivity `x i = x̄`. -/
theorem withinHostInfectionProb_eq_homogeneous_iff {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    withinHostInfectionProb x = 1 - (1 - sampleMeanInfectivity x) ^ n ↔
      ∀ i, x i = sampleMeanInfectivity x := by
  constructor
  · intro heq
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [withinHostInfectionProb_def] at heq
    have hprod_eq : ∏ i : Fin n, (1 - x i) = (1 - sampleMeanInfectivity x) ^ n := by
      linarith
    have hprod_nonneg : 0 ≤ ∏ i : Fin n, (1 - x i) :=
      Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hx i).2
    have hmean_nonneg : 0 ≤ 1 - sampleMeanInfectivity x :=
      sub_nonneg.mpr (sampleMeanInfectivity_le_one hn fun i ↦ (hx i).2)
    have hrpow_eq : (∏ i : Fin n, (1 - x i)) ^ (n : ℝ)⁻¹ = 1 - sampleMeanInfectivity x := by
      rw [hprod_eq, ← Real.rpow_natCast, ← Real.rpow_mul hmean_nonneg,
        mul_inv_cancel₀ hn0.ne', Real.rpow_one]
    let w : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
    let z : Fin n → ℝ := fun i ↦ 1 - x i
    have hw : ∀ i ∈ Finset.univ, 0 < w i := fun _ _ ↦ inv_pos.mpr hn0
    have hw' : ∑ i ∈ Finset.univ, w i = 1 := by
      simp [w, hn0.ne']
    have hz : ∀ i ∈ Finset.univ, 0 ≤ z i := fun i _ ↦ sub_nonneg.mpr (hx i).2
    have hlhs : ∏ i : Fin n, z i ^ w i = (∏ i : Fin n, (1 - x i)) ^ (n : ℝ)⁻¹ := by
      simpa [w, z] using
        (Real.finsetProd_rpow Finset.univ (fun i ↦ 1 - x i)
          (fun i _ ↦ sub_nonneg.mpr (hx i).2) (n : ℝ)⁻¹)
    have hrhs : ∑ i : Fin n, w i * z i = 1 - sampleMeanInfectivity x := by
      simp only [w, z, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sampleMeanInfectivity_def]
      field_simp [hn0.ne']
    have hamgm_eq : ∏ i ∈ Finset.univ, z i ^ w i = ∑ i ∈ Finset.univ, w i * z i := by
      rw [hlhs, hrhs, hrpow_eq]
    have hconst := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ w z hw hw' hz).mp
      hamgm_eq
    intro j
    have hj := hconst j (Finset.mem_univ j)
    rw [hrhs] at hj
    dsimp [z] at hj
    linarith
  · intro hconst
    rw [withinHostInfectionProb_def]
    have hprod : ∏ i : Fin n, (1 - x i) = (1 - sampleMeanInfectivity x) ^ n := by
      calc
        ∏ i : Fin n, (1 - x i) = ∏ _ : Fin n, (1 - sampleMeanInfectivity x) :=
          Finset.prod_congr rfl fun i _ ↦ by rw [hconst i]
        _ = (1 - sampleMeanInfectivity x) ^ n := by simp
    rw [hprod]

/-- Strict within-host heterogeneity strictly increases infection probability: whenever `0 < n`,
all infectivities lie in `[0, 1]`, and `x i ≠ x j` for some `i, j`, we have
`1 - (1 - x̄) ^ n < withinHostInfectionProb x`. -/
theorem withinHostInfectionProb_gt_homogeneous_of_exists_ne
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hne : ∃ i j, x i ≠ x j) :
    1 - (1 - sampleMeanInfectivity x) ^ n < withinHostInfectionProb x := by
  refine lt_of_le_of_ne (withinHostInfectionProb_ge_homogeneous x hx) ?_
  intro heq
  have hconst := (withinHostInfectionProb_eq_homogeneous_iff hn x hx).mp heq.symm
  obtain ⟨i, j, hij⟩ := hne
  exact hij ((hconst i).trans (hconst j).symm)

/-- Full strict-inequality characterization for within-host heterogeneity: for `0 < n` and
infectivities in `[0, 1]`, `1 - (1 - x̄) ^ n < withinHostInfectionProb x` if and only if
some two microbes have distinct infectivities. -/
theorem withinHostInfectionProb_gt_homogeneous_iff
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    1 - (1 - sampleMeanInfectivity x) ^ n < withinHostInfectionProb x ↔
      ∃ i j, x i ≠ x j := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have hmean : ∀ i, x i = sampleMeanInfectivity x := by
      intro i
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp only [sampleMeanInfectivity_def]
      have hsum : ∑ j : Fin n, x j = ∑ _ : Fin n, x i :=
        Finset.sum_congr rfl fun j _ ↦ (hno i j).symm
      rw [hsum]
      simp [hn0]
    have heq := (withinHostInfectionProb_eq_homogeneous_iff hn x hx).mpr hmean
    linarith
  · exact withinHostInfectionProb_gt_homogeneous_of_exists_ne hn x hx

/-- Concrete intended-domain witness demonstrating strict enhancement of infection probability
under within-host heterogeneity: for `x = ![1/5, 3/5]`, `withinHostInfectionProb x = 17/25`
while the homogeneous dose with the same mean infectivity `2/5` has infection probability
`16/25 < 17/25`. -/
theorem withinHostInfectionProb_witness_heterogeneous :
    let x : Fin 2 → ℝ := ![1 / 5, 3 / 5]
    (∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) ∧
    withinHostInfectionProb x = 17 / 25 ∧
    1 - (1 - sampleMeanInfectivity x) ^ 2 = 16 / 25 ∧
    1 - (1 - sampleMeanInfectivity x) ^ 2 < withinHostInfectionProb x := by
  intro x
  have hx_mem : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
    intro i
    fin_cases i <;> norm_num [x]
  have hprob : withinHostInfectionProb x = 17 / 25 := by
    simp [withinHostInfectionProb, Fin.prod_univ_two, x]
    norm_num
  have hhom : 1 - (1 - sampleMeanInfectivity x) ^ 2 = 16 / 25 := by
    simp [sampleMeanInfectivity, Fin.sum_univ_two, x]
    norm_num
  refine ⟨hx_mem, hprob, hhom, ?_⟩
  rw [hprob, hhom]
  norm_num

end Papers.arxiv_2404_00822
