module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2403_16328.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Total Variation Relative Compactness, Tightness, and Lipschitz Sandwiching

This module formalizes total variation relative compactness, uniform tightness of indexed families
of measures (bridged to Mathlib's `MeasureTheory.IsTightMeasureSet`), and uniform Lipschitz
sandwiching of common continuity sets.

## Main declarations

* `Papers.arxiv_2403_16328.IsTVRelativelyCompact`: sequential relative compactness of a family of
  measures in the total variation metric.
* `Papers.arxiv_2403_16328.IsTightFamilyMeasures`: uniform tightness of an indexed family of
  measures.
* `Papers.arxiv_2403_16328.isTightFamilyMeasures_iff_isTightMeasureSet`: equivalence with
  `MeasureTheory.IsTightMeasureSet (Set.range ν)`.
* `Papers.arxiv_2403_16328.IsTVRelativelyCompact.isTightFamilyMeasures`: total variation relative
  compactness implies uniform tightness on proper metric spaces.
* `Papers.arxiv_2403_16328.exists_lipschitz_sandwich_of_isTVRelativelyCompact`: uniform Lipschitz
  sandwiching of common continuity sets under total variation relative compactness.

## Source correspondence

Formalizes Assumption `(A1)`, uniform tightness,
and the Lipschitz sandwich lemma from `arXiv:2403.16328`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter Set BoundedContinuousFunction Metric
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2403_16328

/-! ### Helper lemmas for real suprema -/

private lemma iSup_nonneg_of_nonneg {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ⨆ i, f i := by
  by_cases hι : Nonempty ι
  · by_cases hb : BddAbove (range f)
    · exact (hf hι.some).trans (le_ciSup hb hι.some)
    · rw [Real.iSup_of_not_bddAbove hb]
  · rw [not_nonempty_iff] at hι
    simp

private lemma iSup_lt_of_forall_le {ι : Type*} {f : ι → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∃ c < ε, ∀ i, f i ≤ c) : ⨆ i, f i < ε := by
  obtain ⟨c, hc, hle⟩ := h
  by_cases hι : Nonempty ι
  · exact (ciSup_le hle).trans_lt hc
  · rw [not_nonempty_iff] at hι
    simpa using hε

private lemma tendsto_iSup_zero_iff {ι : Type*} {f : ℕ → ι → ℝ}
    (hf_nonneg : ∀ n p, 0 ≤ f n p) (hf_bdd : ∀ n, BddAbove (range (f n))) :
    Tendsto (fun n ↦ ⨆ p, f n p) atTop (𝓝 0) ↔
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ p, f n p < ε := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn p ↦ ?_⟩
    have h0 : 0 ≤ ⨆ q, f n q := iSup_nonneg_of_nonneg (hf_nonneg n)
    have hlt : ⨆ q, f n q < ε := by
      simpa [Real.dist_eq, abs_of_nonneg h0] using hN n hn
    exact (le_ciSup (hf_bdd n) p).trans_lt hlt
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h0 : 0 ≤ ⨆ q, f n q := iSup_nonneg_of_nonneg (hf_nonneg n)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact iSup_lt_of_forall_le hε ⟨ε / 2, half_lt_self hε, fun p ↦ (hN n hn p).le⟩

/-! ### Total variation relative compactness and uniform tightness -/

section TVRelativeCompactnessAndTightness

variable {ι E : Type*} [MeasurableSpace E]

/-- A family of measures `ν : ι → Measure E` is relatively compact in the total variation metric if
every sequence `k ↦ ν (p k)` admits a subsequence converging in total variation to some probability
measure `ρ`. -/
def IsTVRelativelyCompact (ν : ι → Measure E) : Prop :=
  ∀ p : ℕ → ι, ∃ (φ : ℕ → ℕ) (ρ : Measure E),
    StrictMono φ ∧ IsProbabilityMeasure ρ ∧ Tendsto (fun k ↦ tvDist (ν (p (φ k))) ρ) atTop (𝓝 0)

/-- Definitional unfolding of `IsTVRelativelyCompact`. -/
theorem isTVRelativelyCompact_def (ν : ι → Measure E) :
    IsTVRelativelyCompact ν ↔
      ∀ p : ℕ → ι, ∃ (φ : ℕ → ℕ) (ρ : Measure E),
        StrictMono φ ∧ IsProbabilityMeasure ρ ∧
          Tendsto (fun k ↦ tvDist (ν (p (φ k))) ρ) atTop (𝓝 0) :=
  Iff.rfl

private lemma iSup_abs_measureReal_sub_le_tvDist (μ ρ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] :
    (⨆ (C : Set E) (_ : MeasurableSet C), |μ.real C - ρ.real C|) ≤ tvDist μ ρ := by
  refine ciSup_le fun C ↦ ?_
  by_cases hC : MeasurableSet C
  · rw [ciSup_pos hC]
    exact abs_measureReal_sub_le_tvDist hC
  · rw [ciSup_neg hC, Real.sSup_empty]
    exact tvDist_nonneg

private lemma tvDist_le_two_mul_iSup_abs_measureReal_sub (μ ρ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] :
    tvDist μ ρ ≤ 2 * ⨆ (C : Set E) (_ : MeasurableSet C), |μ.real C - ρ.real C| := by
  set M := ⨆ (C : Set E) (_ : MeasurableSet C), |μ.real C - ρ.real C|
  have hM_bdd :
      BddAbove (range fun C : Set E ↦ ⨆ (_ : MeasurableSet C), |μ.real C - ρ.real C|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨C, rfl⟩
    dsimp only
    by_cases hC : MeasurableSet C
    · rw [ciSup_pos hC]
      calc |μ.real C - ρ.real C|
        _ ≤ |μ.real C| + |ρ.real C| := abs_sub _ _
        _ = μ.real C + ρ.real C := by
          rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
        _ ≤ 1 + 1 := add_le_add measureReal_le_one measureReal_le_one
        _ = 2 := by norm_num
    · rw [ciSup_neg hC, Real.sSup_empty]
      norm_num
  have hM_nonneg : 0 ≤ M := by
    have h0 : 0 ≤ ⨆ (_ : MeasurableSet (∅ : Set E)), |μ.real ∅ - ρ.real ∅| := by
      rw [ciSup_pos MeasurableSet.empty]
      exact abs_nonneg _
    exact h0.trans (le_ciSup hM_bdd ∅)
  have h_etv : etvDist μ ρ ≤ 2 * ENNReal.ofReal M := by
    rw [etvDist_le_two_mul_iff (by simp)]
    intro A hA
    have hle : |μ.real A - ρ.real A| ≤ M := by
      have h1 : |μ.real A - ρ.real A| = ⨆ (_ : MeasurableSet A), |μ.real A - ρ.real A| := by
        rw [ciSup_pos hA]
      rw [h1]
      exact le_ciSup hM_bdd A
    have hsub : μ.real A ≤ ρ.real A + M := by
      linarith [(le_abs_self (μ.real A - ρ.real A)).trans hle]
    have h1 := ENNReal.ofReal_le_ofReal hsub
    rw [ENNReal.ofReal_add measureReal_nonneg hM_nonneg,
      ofReal_measureReal, ofReal_measureReal] at h1
    exact h1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h_etv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hM_nonneg] at h2
  exact h2

/-- Sequential relative compactness in total variation is equivalent to sequential relative
compactness under the supremum distance over measurable events. -/
theorem isTVRelativelyCompact_iff_sup_measurable {ν : ι → Measure E}
    [∀ p, IsProbabilityMeasure (ν p)] :
    IsTVRelativelyCompact ν ↔
      ∀ p : ℕ → ι, ∃ (φ : ℕ → ℕ) (ρ : Measure E),
        StrictMono φ ∧ IsProbabilityMeasure ρ ∧
          Tendsto (fun k ↦ ⨆ (C : Set E) (_ : MeasurableSet C),
            |(ν (p (φ k))).real C - ρ.real C|) atTop (𝓝 0) := by
  refine forall_congr' fun p ↦ exists_congr fun φ ↦ exists_congr fun ρ ↦
    and_congr_right fun _ ↦ and_congr_right fun hρ ↦ ?_
  have hnonneg : ∀ k, 0 ≤ ⨆ (C : Set E) (_ : MeasurableSet C),
      |(ν (p (φ k))).real C - ρ.real C| := by
    intro k
    refine iSup_nonneg_of_nonneg fun C ↦ ?_
    by_cases hC : MeasurableSet C
    · rw [ciSup_pos hC]; exact abs_nonneg _
    · rw [ciSup_neg hC, Real.sSup_empty]
  constructor
  · intro htend
    exact squeeze_zero hnonneg
      (fun k ↦ iSup_abs_measureReal_sub_le_tvDist (ν (p (φ k))) ρ) htend
  · intro htend
    have h2 : Tendsto (fun k ↦ 2 * ⨆ (C : Set E) (_ : MeasurableSet C),
        |(ν (p (φ k))).real C - ρ.real C|) atTop (𝓝 0) := by
      simpa using htend.const_mul 2
    exact squeeze_zero (fun _ ↦ tvDist_nonneg)
      (fun k ↦ tvDist_le_two_mul_iSup_abs_measureReal_sub (ν (p (φ k))) ρ) h2

/-- A constant family of probability measures is relatively compact in total variation. -/
theorem isTVRelativelyCompact_const (ρ : Measure E) [IsProbabilityMeasure ρ] :
    IsTVRelativelyCompact (fun _ : ι ↦ ρ) := by
  intro _
  refine ⟨id, ρ, strictMono_id, ‹_›, ?_⟩
  simp

/-- A family of measures `ν : ι → Measure E` on a topological space is uniformly tight if for every
`ε > 0` there is a compact set `K` with `1 - ε < (ν p).real K` for every `p : ι`. -/
def IsTightFamilyMeasures [TopologicalSpace E] (ν : ι → Measure E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ p : ι, 1 - ε < (ν p).real K

/-- Definitional unfolding of `IsTightFamilyMeasures`. -/
theorem isTightFamilyMeasures_def [TopologicalSpace E] (ν : ι → Measure E) :
    IsTightFamilyMeasures ν ↔
      ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ p : ι, 1 - ε < (ν p).real K :=
  Iff.rfl

/-- For probability measures on a `T2Space` with `OpensMeasurableSpace`, `IsTightFamilyMeasures ν`
is equivalent to Mathlib's `IsTightMeasureSet (range ν)`. -/
theorem isTightFamilyMeasures_iff_isTightMeasureSet [TopologicalSpace E] [T2Space E]
    [OpensMeasurableSpace E] {ν : ι → Measure E} [∀ p, IsProbabilityMeasure (ν p)] :
    IsTightFamilyMeasures ν ↔ IsTightMeasureSet (range ν) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h ε hε
    by_cases htop : ε = ∞
    · exact ⟨∅, isCompact_empty, by simp [htop]⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      obtain ⟨K, hK, hKν⟩ := h ε.toReal hε_pos
      refine ⟨K, hK, ?_⟩
      rintro _ ⟨p, rfl⟩
      have hcompl : (ν p).real Kᶜ = 1 - (ν p).real K := by
        rw [probReal_compl_eq_one_sub hK.isClosed.measurableSet]
      have hle_real : (ν p).real Kᶜ ≤ ε.toReal := by
        linarith [hKν p]
      have h1 := ENNReal.ofReal_le_ofReal hle_real
      rwa [ofReal_measureReal, ENNReal.ofReal_toReal htop] at h1
  · intro h ε hε
    obtain ⟨K, hK, hKν⟩ := h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε))
    refine ⟨K, hK, fun p ↦ ?_⟩
    have hle : ν p Kᶜ ≤ ENNReal.ofReal (ε / 2) := hKν (ν p) (mem_range_self p)
    have hle_real : (ν p).real Kᶜ ≤ ε / 2 := by
      have := ENNReal.toReal_mono (by simp) hle
      rwa [ENNReal.toReal_ofReal (half_pos hε).le] at this
    rw [probReal_compl_eq_one_sub hK.isClosed.measurableSet] at hle_real
    linarith

/-- On a proper metric space, a total-variation relatively compact family of probability measures is
uniformly tight. -/
theorem IsTVRelativelyCompact.isTightFamilyMeasures
    [MetricSpace E] [ProperSpace E] [OpensMeasurableSpace E] [Nonempty E]
    {ν : ι → Measure E} [∀ p, IsProbabilityMeasure (ν p)]
    (hν : IsTVRelativelyCompact ν) : IsTightFamilyMeasures ν := by
  intro ε hε
  obtain ⟨x₀⟩ := ‹Nonempty E›
  by_contra hnot
  push Not at hnot
  have hstep : ∀ n : ℕ, ∃ p : ι, (ν p).real (closedBall x₀ (n : ℝ)) ≤ 1 - ε := fun n ↦
    hnot (closedBall x₀ (n : ℝ)) (isCompact_closedBall x₀ (n : ℝ))
  choose p hp using hstep
  obtain ⟨φ, ρ, hφ_mono, hρ, htend⟩ := hν p
  have hball_tend : Tendsto (fun n : ℕ ↦ ρ (closedBall x₀ (n : ℝ))) atTop (𝓝 1) := by
    have hUnion : (⋃ n : ℕ, closedBall x₀ (n : ℝ)) = univ := by
      ext x
      simp only [mem_iUnion, mem_closedBall, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (dist x x₀)
      exact ⟨n, hn⟩
    have hmono : Monotone (fun n : ℕ ↦ closedBall x₀ (n : ℝ)) :=
      fun _ _ hmn ↦ closedBall_subset_closedBall (Nat.cast_le.mpr hmn)
    simpa [Function.comp_def, hUnion] using tendsto_measure_iUnion_atTop (μ := ρ) hmono
  have hball_real : Tendsto (fun n : ℕ ↦ ρ.real (closedBall x₀ (n : ℝ))) atTop (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ∞)).comp hball_tend
    simpa [Function.comp_def, Measure.real] using h
  have hsub_real : Tendsto (fun k ↦ ρ.real (closedBall x₀ (φ k : ℝ))) atTop (𝓝 1) :=
    hball_real.comp hφ_mono.tendsto_atTop
  have h1 : ∀ᶠ k in atTop, 1 - ε / 2 < ρ.real (closedBall x₀ (φ k : ℝ)) :=
    hsub_real.eventually (Ioi_mem_nhds (by linarith))
  have h2 : ∀ᶠ k in atTop, tvDist (ν (p (φ k))) ρ < ε / 2 :=
    htend.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  have hdiff : |(ν (p (φ k))).real (closedBall x₀ (φ k : ℝ)) -
      ρ.real (closedBall x₀ (φ k : ℝ))| ≤ tvDist (ν (p (φ k))) ρ :=
    abs_measureReal_sub_le_tvDist isClosed_closedBall.measurableSet
  have hpk := hp (φ k)
  linarith [neg_le_of_abs_le hdiff]

/-- On a proper metric space, a total-variation relatively compact family of probability measures
forms a tight set of measures in the sense of `MeasureTheory.IsTightMeasureSet`. -/
theorem IsTVRelativelyCompact.isTightMeasureSet
    [MetricSpace E] [ProperSpace E] [OpensMeasurableSpace E] [Nonempty E]
    {ν : ι → Measure E} [∀ p, IsProbabilityMeasure (ν p)]
    (hν : IsTVRelativelyCompact ν) : IsTightMeasureSet (range ν) :=
  isTightFamilyMeasures_iff_isTightMeasureSet.mp hν.isTightFamilyMeasures

/-- If `ν : ι → Measure E` is a uniformly tight family of measures and `c : ι → ℝ` is bounded,
then the product family `p ↦ (ν p).prod (Measure.dirac (c p))` is uniformly tight. -/
theorem IsTightFamilyMeasures.prod_dirac_of_bdd
    [TopologicalSpace E] {ν : ι → Measure E}
    (hν : IsTightFamilyMeasures ν) {c : ι → ℝ} (hc : ∃ M : ℝ, ∀ p, |c p| ≤ M) :
    IsTightFamilyMeasures (fun p ↦ (ν p).prod (Measure.dirac (c p))) := by
  obtain ⟨M, hM⟩ := hc
  intro ε hε
  obtain ⟨K, hK, hKν⟩ := hν ε hε
  refine ⟨K ×ˢ Icc (-M) M, hK.prod isCompact_Icc, fun p ↦ ?_⟩
  have hcp : c p ∈ Icc (-M) M := abs_le.mp (hM p)
  have hdirac : (Measure.dirac (c p)).real (Icc (-M) M) = 1 := by
    simp [Measure.real, Measure.dirac_apply' _ measurableSet_Icc, hcp]
  have hprod : ((ν p).prod (Measure.dirac (c p))).real (K ×ˢ Icc (-M) M) =
      (ν p).real K * (Measure.dirac (c p)).real (Icc (-M) M) := by
    simp [Measure.real, Measure.prod_prod]
  rw [hprod, hdirac, mul_one]
  exact hKν p

end TVRelativeCompactnessAndTightness

/-! ### Uniform Lipschitz sandwiching of continuity sets -/

section LipschitzSandwichMetric

variable {E : Type*} [PseudoMetricSpace E]

private noncomputable def lowerLipFun (A : Set E) (n : ℕ) (x : E) : ℝ :=
  min 1 ((n : ℝ) * infDist x Aᶜ)

private noncomputable def upperLipFun (A : Set E) (n : ℕ) (x : E) : ℝ :=
  max 0 (1 - (n : ℝ) * infDist x A)

private lemma lipschitzWith_lowerLipFun (A : Set E) (n : ℕ) :
    LipschitzWith (n : ℝ≥0) (lowerLipFun A n) := by
  have h1 : LipschitzWith (n : ℝ≥0) (fun x ↦ (n : ℝ) * infDist x Aᶜ) := by
    have hmul : LipschitzWith (n : ℝ≥0) (fun t : ℝ ↦ (n : ℝ) * t) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      rfl
    simpa [Function.comp_def] using hmul.comp (lipschitz_infDist_pt Aᶜ)
  exact ((LipschitzWith.const (1 : ℝ)).min h1).weaken (by simp)

private lemma lipschitzWith_upperLipFun (A : Set E) (n : ℕ) :
    LipschitzWith (n : ℝ≥0) (upperLipFun A n) := by
  have h1 : LipschitzWith (n : ℝ≥0) (fun x ↦ 1 - (n : ℝ) * infDist x A) := by
    have hsub : LipschitzWith (n : ℝ≥0) (fun t : ℝ ↦ 1 - (n : ℝ) * t) := by
      refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
      rw [Real.dist_eq, Real.dist_eq]
      have : (1 - (n : ℝ) * a) - (1 - (n : ℝ) * b) = (n : ℝ) * (b - a) := by ring
      rw [this, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_sub_comm]
      rfl
    simpa [Function.comp_def] using hsub.comp (lipschitz_infDist_pt A)
  exact ((LipschitzWith.const (0 : ℝ)).max h1).weaken (by simp)

private lemma lowerLipFun_nonneg (A : Set E) (n : ℕ) (x : E) : 0 ≤ lowerLipFun A n x :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) infDist_nonneg)

private lemma lowerLipFun_le_one (A : Set E) (n : ℕ) (x : E) : lowerLipFun A n x ≤ 1 :=
  min_le_left _ _

private lemma upperLipFun_nonneg (A : Set E) (n : ℕ) (x : E) : 0 ≤ upperLipFun A n x :=
  le_max_left _ _

private lemma upperLipFun_le_one (A : Set E) (n : ℕ) (x : E) : upperLipFun A n x ≤ 1 :=
  max_le zero_le_one (sub_le_self 1 (mul_nonneg (Nat.cast_nonneg n) infDist_nonneg))

private lemma lowerLipFun_le_indicator (A : Set E) (n : ℕ) (x : E) :
    lowerLipFun A n x ≤ A.indicator (1 : E → ℝ) x := by
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, Pi.one_apply]
    exact lowerLipFun_le_one A n x
  · rw [indicator_of_notMem hx]
    have h0 : infDist x Aᶜ = 0 := infDist_zero_of_mem hx
    simp [lowerLipFun, h0]

private lemma indicator_le_upperLipFun (A : Set E) (n : ℕ) (x : E) :
    A.indicator (1 : E → ℝ) x ≤ upperLipFun A n x := by
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, Pi.one_apply]
    have h0 : infDist x A = 0 := infDist_zero_of_mem hx
    simp [upperLipFun, h0]
  · rw [indicator_of_notMem hx]
    exact upperLipFun_nonneg A n x

private lemma upperLipFun_sub_lowerLipFun_le_indicator {A : Set E}
    (hAne : A.Nonempty) (hAcne : Aᶜ.Nonempty) (n : ℕ) (hn : 0 < n) (x : E) :
    upperLipFun A n x - lowerLipFun A n x ≤
      (cthickening (1 / (n : ℝ)) A ∩ cthickening (1 / (n : ℝ)) Aᶜ).indicator (1 : E → ℝ) x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1n_nonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  by_cases hmem : x ∈ cthickening (1 / (n : ℝ)) A ∩ cthickening (1 / (n : ℝ)) Aᶜ
  · rw [indicator_of_mem hmem, Pi.one_apply]
    linarith [upperLipFun_le_one A n x, lowerLipFun_nonneg A n x]
  · rw [indicator_of_notMem hmem]
    simp only [mem_inter_iff, not_and_or] at hmem
    rcases hmem with hA | hAc
    · have hx_notA : x ∉ A := fun hxA ↦ hA (self_subset_cthickening A hxA)
      have hlow : lowerLipFun A n x = 0 := by
        simp [lowerLipFun, infDist_zero_of_mem (Set.mem_compl hx_notA)]
      have hgt : 1 / (n : ℝ) < infDist x A := by
        rw [mem_cthickening_iff, not_le] at hA
        have hfin : infEDist x A ≠ ⊤ := infEDist_ne_top hAne
        have hlt := ENNReal.toReal_strict_mono hfin hA
        rwa [ENNReal.toReal_ofReal h1n_nonneg] at hlt
      have hge1 : 1 ≤ (n : ℝ) * infDist x A := by
        have := (div_lt_iff₀ hn_pos).mp hgt
        linarith
      have hup : upperLipFun A n x = 0 := by
        simp [upperLipFun, sub_nonpos.mpr hge1]
      linarith
    · have hxA : x ∈ A := by
        by_contra hx_notA
        exact hAc (self_subset_cthickening Aᶜ hx_notA)
      have hup : upperLipFun A n x = 1 := by
        simp [upperLipFun, infDist_zero_of_mem hxA]
      have hgt : 1 / (n : ℝ) < infDist x Aᶜ := by
        rw [mem_cthickening_iff, not_le] at hAc
        have hfin : infEDist x Aᶜ ≠ ⊤ := infEDist_ne_top hAcne
        have hlt := ENNReal.toReal_strict_mono hfin hAc
        rwa [ENNReal.toReal_ofReal h1n_nonneg] at hlt
      have hge1 : 1 ≤ (n : ℝ) * infDist x Aᶜ := by
        have := (div_lt_iff₀ hn_pos).mp hgt
        linarith
      have hlow : lowerLipFun A n x = 1 := by
        simp [lowerLipFun, hge1]
      linarith

private lemma iInter_cthickening_inter_compl_eq_frontier (A : Set E) :
    (⋂ n : ℕ, cthickening (1 / ((n + 1 : ℕ) : ℝ)) A ∩
      cthickening (1 / ((n + 1 : ℕ) : ℝ)) Aᶜ) = frontier A := by
  have hseq : ∀ B : Set E, (⋂ n : ℕ, cthickening (1 / ((n + 1 : ℕ) : ℝ)) B) = closure B := by
    intro B
    ext x
    simp only [mem_iInter, mem_cthickening_iff, mem_closure_iff_infEDist_zero]
    constructor
    · intro h
      refine le_antisymm ?_ zero_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
      have hle : ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) ≤ (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by simpa [Nat.cast_add, Nat.cast_one] using hn.le)
      exact (h n).trans hle
    · intro h0 n
      rw [h0]
      exact zero_le
  rw [iInter_inter_distrib, hseq A, hseq Aᶜ, frontier_eq_closure_inter_closure]

end LipschitzSandwichMetric

section LipschitzSandwich

variable {ι E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma tendsto_sup_cthickening_inter_compl_zero
    {ν : ι → Measure E} [∀ p, IsProbabilityMeasure (ν p)]
    (hν : IsTVRelativelyCompact ν) {A : Set E} (hA : ∀ p, ν p (frontier A) = 0) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      (ν p).real (cthickening (1 / ((n + 1 : ℕ) : ℝ)) A ∩
        cthickening (1 / ((n + 1 : ℕ) : ℝ)) Aᶜ)) atTop (𝓝 0) := by
  set S : ℕ → Set E := fun n ↦
    cthickening (1 / ((n + 1 : ℕ) : ℝ)) A ∩ cthickening (1 / ((n + 1 : ℕ) : ℝ)) Aᶜ
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n ↦
    isClosed_cthickening.measurableSet.inter isClosed_cthickening.measurableSet
  have hS_anti : Antitone S := by
    intro m n hmn
    have hle : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact inter_subset_inter (cthickening_mono hle A) (cthickening_mono hle Aᶜ)
  have hS_iInter : (⋂ n, S n) = frontier A := iInter_cthickening_inter_compl_eq_frontier A
  rw [tendsto_iSup_zero_iff (fun _ _ ↦ measureReal_nonneg) fun n ↦
    ⟨1, by rintro _ ⟨p, rfl⟩; exact measureReal_le_one⟩]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hchoose : ∀ k : ℕ, ∃ n ≥ k, ∃ p : ι, ε ≤ (ν p).real (S n) := hnot
  choose n hn p hp using hchoose
  obtain ⟨φ, ρ, hφ_mono, hρ, htend⟩ := hν p
  have hnφ_tend : Tendsto (fun k ↦ n (φ k)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ hn (φ k)) hφ_mono.tendsto_atTop
  have hρ_tend : Tendsto (fun m ↦ ρ (S m)) atTop (𝓝 (ρ (frontier A))) := by
    rw [← hS_iInter]
    exact tendsto_measure_iInter_atTop (fun m ↦ (hS_meas m).nullMeasurableSet) hS_anti
      ⟨0, measure_ne_top ρ _⟩
  have hρ_real : Tendsto (fun m ↦ ρ.real (S m)) atTop (𝓝 (ρ.real (frontier A))) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top ρ (frontier A))).comp hρ_tend
    simpa [Function.comp_def, Measure.real] using h
  have hρ_fr_zero : ρ.real (frontier A) = 0 := by
    have hfr_tend : Tendsto (fun k ↦ |(ν (p (φ k))).real (frontier A) - ρ.real (frontier A)|)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ abs_nonneg _)
        (fun k ↦ abs_measureReal_sub_le_tvDist isClosed_frontier.measurableSet) htend
    have h0 : ∀ k, (ν (p (φ k))).real (frontier A) = 0 := fun k ↦ by
      simp [Measure.real, hA (p (φ k))]
    simp_rw [h0, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg] at hfr_tend
    exact tendsto_nhds_unique tendsto_const_nhds hfr_tend
  rw [hρ_fr_zero] at hρ_real
  have hρ_sub : Tendsto (fun k ↦ ρ.real (S (n (φ k)))) atTop (𝓝 0) := hρ_real.comp hnφ_tend
  have h1 : ∀ᶠ k in atTop, ρ.real (S (n (φ k))) < ε / 2 :=
    hρ_sub.eventually (Iio_mem_nhds (half_pos hε))
  have h2 : ∀ᶠ k in atTop, tvDist (ν (p (φ k))) ρ < ε / 2 :=
    htend.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  have hdiff : |(ν (p (φ k))).real (S (n (φ k))) - ρ.real (S (n (φ k)))| ≤
      tvDist (ν (p (φ k))) ρ :=
    abs_measureReal_sub_le_tvDist (hS_meas (n (φ k)))
  have hpk := hp (φ k)
  linarith [le_abs_self ((ν (p (φ k))).real (S (n (φ k))) - ρ.real (S (n (φ k))))]

/-- **Uniform Lipschitz sandwiching of continuity sets**: under total variation relative compactness
of `ν : ι → Measure E`, for every Borel set `A` with `ν p (frontier A) = 0` for all `p` and every
`ε > 0`, there exist bounded `K`-Lipschitz functions `g, h : E →ᵇ ℝ` satisfying
`0 ≤ g ≤ I_A ≤ h ≤ 1` and `⨆ p, ∫ x, (h x - g x) ∂(ν p) < ε` (and pointwise `< ε` for every
`p`). -/
theorem exists_lipschitz_sandwich_of_isTVRelativelyCompact
    {ν : ι → Measure E} [∀ p, IsProbabilityMeasure (ν p)]
    (hν : IsTVRelativelyCompact ν) {A : Set E} (hA : ∀ p, ν p (frontier A) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g h : E →ᵇ ℝ) (K : ℝ≥0),
      LipschitzWith K g ∧ LipschitzWith K h ∧
      (∀ x, 0 ≤ g x) ∧
      (∀ x, g x ≤ A.indicator (1 : E → ℝ) x) ∧
      (∀ x, A.indicator (1 : E → ℝ) x ≤ h x) ∧
      (∀ x, h x ≤ 1) ∧
      (⨆ p : ι, ∫ x, (h x - g x) ∂(ν p)) < ε ∧
      (∀ p : ι, ∫ x, (h x - g x) ∂(ν p) < ε) := by
  by_cases hAne : A.Nonempty
  · by_cases hAcne : Aᶜ.Nonempty
    · have htend := tendsto_sup_cthickening_inter_compl_zero hν hA
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (ε / 2) (half_pos hε)
      set m : ℕ := N + 1
      have hm_pos : 0 < m := Nat.succ_pos N
      let g : E →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨lowerLipFun A m, (lipschitzWith_lowerLipFun A m).continuous⟩ 1 fun x y ↦ by
            change dist (lowerLipFun A m x) (lowerLipFun A m y) ≤ 1
            rw [Real.dist_eq]
            have hx0 := lowerLipFun_nonneg A m x
            have hx1 := lowerLipFun_le_one A m x
            have hy0 := lowerLipFun_nonneg A m y
            have hy1 := lowerLipFun_le_one A m y
            exact abs_le.mpr ⟨by linarith, by linarith⟩
      let h : E →ᵇ ℝ :=
        BoundedContinuousFunction.mkOfBound
          ⟨upperLipFun A m, (lipschitzWith_upperLipFun A m).continuous⟩ 1 fun x y ↦ by
            change dist (upperLipFun A m x) (upperLipFun A m y) ≤ 1
            rw [Real.dist_eq]
            have hx0 := upperLipFun_nonneg A m x
            have hx1 := upperLipFun_le_one A m x
            have hy0 := upperLipFun_nonneg A m y
            have hy1 := upperLipFun_le_one A m y
            exact abs_le.mpr ⟨by linarith, by linarith⟩
      set S : Set E :=
        cthickening (1 / (m : ℝ)) A ∩ cthickening (1 / (m : ℝ)) Aᶜ
      have hS_meas : MeasurableSet S :=
        isClosed_cthickening.measurableSet.inter isClosed_cthickening.measurableSet
      have hS_bdd : BddAbove (range fun p : ι ↦ (ν p).real S) :=
        ⟨1, by rintro _ ⟨p, rfl⟩; exact measureReal_le_one⟩
      have hsupS_nonneg : 0 ≤ ⨆ p : ι, (ν p).real S :=
        iSup_nonneg_of_nonneg fun _ ↦ measureReal_nonneg
      have hsupS_lt : (⨆ p : ι, (ν p).real S) < ε / 2 := by
        have hN' := hN N le_rfl
        rw [Real.dist_eq, sub_zero] at hN'
        change |⨆ p : ι, (ν p).real S| < ε / 2 at hN'
        rwa [abs_of_nonneg hsupS_nonneg] at hN'
      have hint_le : ∀ p : ι, ∫ x, (h x - g x) ∂(ν p) ≤ (ν p).real S := by
        intro p
        have h1 : ∫ x, (h x - g x) ∂(ν p) ≤ ∫ x, S.indicator (1 : E → ℝ) x ∂(ν p) :=
          integral_mono ((h.integrable (ν p)).sub (g.integrable (ν p)))
            ((integrable_const (1 : ℝ)).indicator hS_meas)
            (fun x ↦ upperLipFun_sub_lowerLipFun_le_indicator hAne hAcne m hm_pos x)
        simpa [integral_indicator_one hS_meas] using h1
      have hpt_le : ∀ p : ι, ∫ x, (h x - g x) ∂(ν p) ≤ ε / 2 := fun p ↦
        (hint_le p).trans ((le_ciSup hS_bdd p).trans hsupS_lt.le)
      refine ⟨g, h, (m : ℝ≥0), lipschitzWith_lowerLipFun A m, lipschitzWith_upperLipFun A m,
        lowerLipFun_nonneg A m, lowerLipFun_le_indicator A m, indicator_le_upperLipFun A m,
        upperLipFun_le_one A m, ?_, fun p ↦ (hpt_le p).trans_lt (half_lt_self hε)⟩
      exact iSup_lt_of_forall_le hε ⟨ε / 2, half_lt_self hε, hpt_le⟩
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hAcne
      subst hAcne
      refine ⟨BoundedContinuousFunction.const E 1, BoundedContinuousFunction.const E 1, 0,
        LipschitzWith.const 1, LipschitzWith.const 1, fun _ ↦ zero_le_one,
        fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ le_rfl, ?_, fun _ ↦ by simpa using hε⟩
      simpa using hε
  · rw [not_nonempty_iff_eq_empty] at hAne
    subst hAne
    refine ⟨BoundedContinuousFunction.const E 0, BoundedContinuousFunction.const E 0, 0,
      LipschitzWith.const 0, LipschitzWith.const 0, fun _ ↦ le_rfl,
      fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ zero_le_one, ?_, fun _ ↦ by simpa using hε⟩
    simpa using hε

end LipschitzSandwich

/-! ### Non-vacuity witness -/

section NonVacuity

private example (d : ℕ) :
    ∃ (μ : ℕ → ℕ → Measure (EuclideanSpace ℝ (Fin d)))
      (ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))),
      (∀ n p, IsProbabilityMeasure (μ n p)) ∧
      (∀ p, IsProbabilityMeasure (ν p)) ∧
      IsTVRelativelyCompact ν ∧
      IsTightFamilyMeasures ν ∧
      TendstoUniformlyInDistribution μ ν := by
  let ρ : Measure (EuclideanSpace ℝ (Fin d)) := Measure.dirac 0
  refine ⟨fun _ _ ↦ ρ, fun _ ↦ ρ, fun _ _ ↦ inferInstance, fun _ ↦ inferInstance,
    isTVRelativelyCompact_const ρ, (isTVRelativelyCompact_const ρ).isTightFamilyMeasures, ?_⟩
  rw [tendstoUniformlyInDistribution_def]
  intro f
  simp

private example :
    ∃ (g h : ℝ →ᵇ ℝ) (K : ℝ≥0),
      LipschitzWith K g ∧ LipschitzWith K h ∧
      (∀ x, 0 ≤ g x) ∧
      (∀ x, g x ≤ (Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) x) ∧
      (∀ x, (Ioi (1 : ℝ)).indicator (1 : ℝ → ℝ) x ≤ h x) ∧
      (∀ x, h x ≤ 1) ∧
      (⨆ _ : ℕ, ∫ x, (h x - g x) ∂(Measure.dirac (0 : ℝ))) < (1 / 2 : ℝ) := by
  have hfr : ∀ _ : ℕ, (Measure.dirac (0 : ℝ)) (frontier (Ioi (1 : ℝ))) = 0 := by
    intro _
    rw [frontier_Ioi, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp
  obtain ⟨g, h, K, hLg, hLh, hg0, hgle, hleh, hh1, hsup, _⟩ :=
    exists_lipschitz_sandwich_of_isTVRelativelyCompact
      (isTVRelativelyCompact_const (ι := ℕ) (Measure.dirac (0 : ℝ))) hfr
      (show (0 : ℝ) < 1 / 2 by norm_num)
  exact ⟨g, h, K, hLg, hLh, hg0, hgle, hleh, hh1, hsup⟩

end NonVacuity

end Papers.arxiv_2403_16328
