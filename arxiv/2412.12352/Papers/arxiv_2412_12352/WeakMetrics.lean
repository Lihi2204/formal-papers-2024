module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. V. Tikhonov, "On mixing actions of locally compact groups", arXiv:2412.12352,
https://arxiv.org/abs/2412.12352. Original paper copyright (c) 2024 S. V. Tikhonov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.Analysis.LectureErgodicTransformations.MeanDecorrelation
public import PaperLib.Dynamics.Ergodic.MeasureAutomorphism
public import Mathlib.Probability.ProductMeasure

import PaperLib.Dynamics.Ergodic.SkewShiftMixing
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Weak Metrics `d`, `a` and Koopman Operator Distance on `MeasureAlgebraAut μ`

This module formalizes Section 1 ("Metrics and pseudometrics of the space $\mathcal{A}$" and
the Koopman weak-operator interpretation) of S. V. Tikhonov's *On mixing actions of locally
compact groups* (`arXiv:2412.12352v1`, lines 98–114, 245–283, 331–374).

Given a probability measure space `(X, μ)` and a sequence `A : ℕ → MeasureAlgebra μ` (typically
with `DenseRange A`), we define the strong/weak metric `weakDist A` (`d`), its finite partial
pseudometrics `weakDistPartial A n` (`d_n`), the weak-operator metric `wotDist A` (`a`), its
finite partial pseudometrics `wotDistPartial A n` (`a_n`), and the weak-operator distances
`wotDistTheta A` (`a(T, Θ)`) and `wotDistThetaPartial A n` (`a_n(T, Θ)`) to the orthogonal
projection `constProj μ` (`Θ`) onto the constant subspace in `Lp ℝ 2 μ`.

## Main declarations

- `Papers.«arxiv-2412.12352».weakDist`, `Papers.«arxiv-2412.12352».weakDistPartial`,
  `Papers.«arxiv-2412.12352».wotDist`, `Papers.«arxiv-2412.12352».wotDistPartial`,
  `Papers.«arxiv-2412.12352».wotDistTheta`, `Papers.«arxiv-2412.12352».wotDistThetaPartial`,
  with `_def` lemmas, summability, metric axioms, uniform bounds (`≤ 2` and `≤ 1`),
  and uniform convergence (`weakDist_sub_weakDistPartial_le`, `wotDist_sub_wotDistPartial_le`,
  `wotDistTheta_sub_wotDistThetaPartial_le`).
- `Papers.«arxiv-2412.12352».measureAlgebraToLpTwo`, `Papers.«arxiv-2412.12352».constSubmodule`,
  `Papers.«arxiv-2412.12352».constProj`,
  `Papers.«arxiv-2412.12352».real_inner_koopman_indicator`,
  `Papers.«arxiv-2412.12352».real_inner_constProj_indicator`,
  `Papers.«arxiv-2412.12352».wotDist_eq_koopman`,
  `Papers.«arxiv-2412.12352».wotDistTheta_eq_koopman`:
  $L^2(\mu; \mathbb{R})$ Koopman-operator bridge connecting `wotDist` and `wotDistTheta` to
  inner products with indicator functions and `constProj μ` (`Θ`).
- `Papers.«arxiv-2412.12352».weakDistMetricSpace`, `Papers.«arxiv-2412.12352».wotDistMetricSpace`,
  `Papers.«arxiv-2412.12352».hasBasis_nhds_weakDist`,
  `Papers.«arxiv-2412.12352».hasBasis_nhds_weakDistPartial`,
  `Papers.«arxiv-2412.12352».isTopologicalBasis_weakDistPartial`,
  `Papers.«arxiv-2412.12352».weakDist_topology_eq_weak`,
  `Papers.«arxiv-2412.12352».hasBasis_nhds_wotDist`,
  `Papers.«arxiv-2412.12352».hasBasis_nhds_wotDistPartial`,
  `Papers.«arxiv-2412.12352».isTopologicalBasis_wotDistPartial`,
  `Papers.«arxiv-2412.12352».wotDist_topology_eq_weak`,
  `Papers.«arxiv-2412.12352».tendsto_weak_iff_tendsto_weakDist`,
  `Papers.«arxiv-2412.12352».tendsto_weak_iff_tendsto_wotDist`,
  `Papers.«arxiv-2412.12352».tendsto_wotDistTheta_iff`:
  topological equivalence of `weakDist` (`d`), `wotDist` (`a`), and their partial pseudometrics
  (`d_n`, `a_n`) with the canonical weak topology `MeasureAlgebraAut.instTopologicalSpace`.
- `Papers.«arxiv-2412.12352».completeSpace_weakDistMetricSpace`,
  `Papers.«arxiv-2412.12352».separableSpace_weakDistMetricSpace`,
  `Papers.«arxiv-2412.12352».not_completeSpace_wotDist_of_exists_mixing`,
  `Papers.«arxiv-2412.12352».not_completeSpace_wotDist_bernoulli`:
  Polishness (completeness and separability) of `(MeasureAlgebraAut μ, weakDist A)` and
  non-completeness of `(MeasureAlgebraAut μ, wotDist A)`.

## Source correspondence

`main.tex`:
- Introduction (lines 98–114): `weakDist`, `wotDist`.
- Section 1, general remarks (lines 245–283): `constProj`, `real_inner_koopman_indicator`,
  `real_inner_constProj_indicator`, `wotDist_eq_koopman`, `wotDistTheta`,
  `wotDistTheta_eq_koopman`, `tendsto_wotDistTheta_iff`.
- Section 1, metrics and pseudometrics of `𝒜` (lines 331–374): `weakDistPartial`,
  `wotDistPartial`, `wotDist_le_weakDist`, `weakDist_le_two`,
  `wotDist_sub_wotDistPartial_le`, `weakDist_sub_weakDistPartial_le`,
  `hasBasis_nhds_wotDistPartial`, `hasBasis_nhds_weakDistPartial`,
  `isTopologicalBasis_wotDistPartial`, `isTopologicalBasis_weakDistPartial`,
  `weakDist_topology_eq_weak`, `wotDist_topology_eq_weak`, `completeSpace_weakDistMetricSpace`,
  `separableSpace_weakDistMetricSpace`, `not_completeSpace_wotDist_of_exists_mixing`,
  `not_completeSpace_wotDist_bernoulli`.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal symmDiff Topology

namespace Papers.arxiv_2412_12352

section ElementaryBounds

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma tsum_half_pow_succ : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = 1 := by
  have hshift : (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1)) = (1 / 2 : ℝ) * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
    simp only [pow_succ']; exact summable_geometric_two.tsum_mul_left (1 / 2 : ℝ)
  rw [hshift, tsum_geometric_two]; norm_num

private lemma summable_half_pow_succ : Summable (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) := by
  simpa only [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)

private lemma tsum_half_pow_tail (n : ℕ) :
    (∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (n + 1) + 1)) = (1 / 2 : ℝ) ^ (n + 1) := by
  have heq : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + (n + 1) + 1)) =
      fun i ↦ (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (n + 1) := by
    ext i; rw [← pow_add]; ring_nf
  rw [heq, summable_half_pow_succ.tsum_mul_right, tsum_half_pow_succ, one_mul]

private lemma sum_half_pow_range_lt_one (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1)) < 1 := by
  have hsplit := summable_half_pow_succ.sum_add_tsum_nat_add (n + 1)
  have hpos : 0 < ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + (n + 1) + 1) := by
    rw [tsum_half_pow_tail n]; positivity
  linarith [tsum_half_pow_succ]

private lemma measure_ne_top_measureAlgebra [IsFiniteMeasure μ] (a : MeasureAlgebra μ) :
    a.measure ≠ ∞ := by
  induction a using MeasureAlgebra.ind with | _ S _ =>
  rw [MeasureAlgebra.measure_mk]; exact measure_ne_top μ S

private lemma measure_toReal_le_one [IsProbabilityMeasure μ] (a : MeasureAlgebra μ) :
    a.measure.toReal ≤ 1 := by
  have hmono : a.measure ≤ (⊤ : MeasureAlgebra μ).measure := MeasureAlgebra.measure_mono le_top
  rw [MeasureAlgebra.measure_top, measure_univ] at hmono
  exact ENNReal.toReal_mono ENNReal.one_ne_top hmono

private lemma dist_measureAlgebra_le_one [IsProbabilityMeasure μ] (a b : MeasureAlgebra μ) :
    dist a b ≤ 1 := by
  rw [MeasureAlgebra.dist_eq]; exact measure_toReal_le_one (a ∆ b)

private lemma measure_inf_toReal_sub_le_dist [IsFiniteMeasure μ] (a b c : MeasureAlgebra μ) :
    |(a ⊓ c).measure.toReal - (b ⊓ c).measure.toReal| ≤ dist a b := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  induction c using MeasureAlgebra.ind with | _ C hC =>
  rw [← MeasureAlgebra.mk_inter, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
    MeasureAlgebra.measure_mk, MeasureAlgebra.dist_mk_mk]
  refine abs_sub_le_iff.mpr ⟨(le_measureReal_sdiff (measure_ne_top μ _)).trans (measureReal_mono
    (fun _ ⟨⟨hA', _⟩, hBC⟩ ↦ Or.inl ⟨hA', fun hB' ↦ hBC ⟨hB', ‹_›⟩⟩) (measure_ne_top μ _)),
    (le_measureReal_sdiff (measure_ne_top μ _)).trans (measureReal_mono
    (fun _ ⟨⟨hB', _⟩, hAC⟩ ↦ Or.inr ⟨hB', fun hA' ↦ hAC ⟨hA', ‹_›⟩⟩) (measure_ne_top μ _))⟩

private lemma measure_inf_toReal_sub_right_le_dist [IsFiniteMeasure μ] (a b c : MeasureAlgebra μ) :
    |(a ⊓ b).measure.toReal - (a ⊓ c).measure.toReal| ≤ dist b c := by
  rw [inf_comm a b, inf_comm a c]; exact measure_inf_toReal_sub_le_dist b c a

private lemma dist_eq_two_mul_sub_inf [IsFiniteMeasure μ] (a b : MeasureAlgebra μ)
    (hab : a.measure = b.measure) :
    dist a b = 2 * (b.measure.toReal - (a ⊓ b).measure.toReal) := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  rw [MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk] at hab
  rw [MeasureAlgebra.dist_mk_mk, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk,
    MeasureAlgebra.measure_mk, measureReal_symmDiff_eq hA hB]
  have h1 := measureReal_sdiff_add_inter (μ := μ) (s := A) hB (measure_ne_top μ A)
  have h2 := measureReal_sdiff_add_inter (μ := μ) (s := B) hA (measure_ne_top μ B)
  have hAB_eq : μ.real A = μ.real B := by simp only [measureReal_def, hab]
  rw [inter_comm B A] at h2
  change μ.real (A \ B) + μ.real (B \ A) = 2 * (μ.real B - μ.real (A ∩ B)); linarith

private lemma abs_inf_sub_mul_le_one [IsProbabilityMeasure μ] (a b : MeasureAlgebra μ) :
    |(a ⊓ b).measure.toReal - a.measure.toReal * b.measure.toReal| ≤ 1 := by
  have h1 : 0 ≤ (a ⊓ b).measure.toReal := ENNReal.toReal_nonneg
  have h2 : (a ⊓ b).measure.toReal ≤ 1 := measure_toReal_le_one _
  have h3 : 0 ≤ a.measure.toReal * b.measure.toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have h4 : a.measure.toReal * b.measure.toReal ≤ 1 :=
    (mul_le_mul (measure_toReal_le_one a) (measure_toReal_le_one b) ENNReal.toReal_nonneg
      zero_le_one).trans_eq (one_mul 1)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ElementaryBounds

/-! ### 1. Definitions of `d`, `d_n`, `a`, `a_n`, and `a(T, Θ)` -/

section Definitions

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The strong/weak metric `d(T, S)` on `MeasureAlgebraAut μ` with respect to `A`. -/
noncomputable def weakDist [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) : ℝ :=
  ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (dist (T (A i)) (S (A i)) + dist (T⁻¹ (A i)) (S⁻¹ (A i)))

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».weakDist`. -/
theorem weakDist_def [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (T S : MeasureAlgebraAut μ) :
    weakDist A T S = ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) *
      (dist (T (A i)) (S (A i)) + dist (T⁻¹ (A i)) (S⁻¹ (A i))) := rfl

/-- The `n`-th finite partial pseudometric `d_n(T, S)` truncating `weakDist` to `i ≤ n`. -/
noncomputable def weakDistPartial [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T S : MeasureAlgebraAut μ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    (1 / 2 : ℝ) ^ (i + 1) * (dist (T (A i)) (S (A i)) + dist (T⁻¹ (A i)) (S⁻¹ (A i)))

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».weakDistPartial`. -/
theorem weakDistPartial_def [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T S : MeasureAlgebraAut μ) :
    weakDistPartial A n T S = ∑ i ∈ Finset.range (n + 1),
      (1 / 2 : ℝ) ^ (i + 1) * (dist (T (A i)) (S (A i)) + dist (T⁻¹ (A i)) (S⁻¹ (A i))) := rfl

/-- The weak-operator metric `a(T, S)` on `MeasureAlgebraAut μ` with respect to `A`. -/
noncomputable def wotDist (A : ℕ → MeasureAlgebra μ) (T S : MeasureAlgebraAut μ) : ℝ :=
  ∑' i : ℕ, ∑' j : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
    |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal|

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».wotDist`. -/
theorem wotDist_def (A : ℕ → MeasureAlgebra μ) (T S : MeasureAlgebraAut μ) :
    wotDist A T S = ∑' i : ℕ, ∑' j : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
      |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal| := rfl

/-- The `n`-th finite partial pseudometric `a_n(T, S)` truncating `wotDist` to `i ≤ n, j ≤ n`. -/
noncomputable def wotDistPartial (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T S : MeasureAlgebraAut μ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
      |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal|

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».wotDistPartial`. -/
theorem wotDistPartial_def (A : ℕ → MeasureAlgebra μ) (n : ℕ) (T S : MeasureAlgebraAut μ) :
    wotDistPartial A n T S = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
        |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal| := rfl

/-- The weak-operator distance `a(T, Θ)` from `T` to the constant projection `Θ` on `L²(μ)`. -/
noncomputable def wotDistTheta (A : ℕ → MeasureAlgebra μ) (T : MeasureAlgebraAut μ) : ℝ :=
  ∑' i : ℕ, ∑' j : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
    |(T (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal|

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».wotDistTheta`. -/
theorem wotDistTheta_def (A : ℕ → MeasureAlgebra μ) (T : MeasureAlgebraAut μ) :
    wotDistTheta A T = ∑' i : ℕ, ∑' j : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
      |(T (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal| := rfl

/-- The `n`-th finite partial distance `a_n(T, Θ)` truncating `wotDistTheta` to `i ≤ n, j ≤ n`. -/
noncomputable def wotDistThetaPartial (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T : MeasureAlgebraAut μ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
      |(T (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal|

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».wotDistThetaPartial`. -/
theorem wotDistThetaPartial_def (A : ℕ → MeasureAlgebra μ) (n : ℕ) (T : MeasureAlgebraAut μ) :
    wotDistThetaPartial A n T = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
      (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
        |(T (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal| := rfl

end Definitions

/-! ### 2. Summability, Metric Laws, Bounds, and Uniform Convergence -/

section Properties

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma weakDist_term_nonneg [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) (i : ℕ) :
    0 ≤ (1 / 2 : ℝ) ^ (i + 1) * (dist (T (A i)) (S (A i)) + dist (T⁻¹ (A i)) (S⁻¹ (A i))) :=
  mul_nonneg (by positivity) (add_nonneg dist_nonneg dist_nonneg)

private lemma weakDist_term_le [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) (i : ℕ) :
    (1 / 2 : ℝ) ^ (i + 1) * (dist (T (A i)) (S (A i)) + dist (T⁻¹ (A i)) (S⁻¹ (A i))) ≤
      2 * (1 / 2 : ℝ) ^ (i + 1) :=
  (mul_le_mul_of_nonneg_left
    (add_le_add (dist_measureAlgebra_le_one _ _) (dist_measureAlgebra_le_one _ _))
    (by positivity)).trans_eq (by ring)

/-- Summability of the series defining `Papers.«arxiv-2412.12352».weakDist`. -/
theorem summable_weakDist [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) :
    Summable (fun i : ℕ ↦
      (1 / 2 : ℝ) ^ (i + 1) * (dist (T (A i)) (S (A i)) + dist (T⁻¹ (A i)) (S⁻¹ (A i)))) :=
  Summable.of_nonneg_of_le (weakDist_term_nonneg A T S) (weakDist_term_le A T S)
    (summable_half_pow_succ.mul_left 2)

private lemma wotDist_inner_term_nonneg (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) (i j : ℕ) :
    0 ≤ (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
      |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal| :=
  mul_nonneg (by positivity) (abs_nonneg _)

private lemma wotDist_inner_term_le [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) (i j : ℕ) :
    (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
      |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal| ≤
      (1 / 2 : ℝ) ^ (i + 1) * dist (T (A i)) (S (A i)) * (1 / 2 : ℝ) ^ (j + 1) :=
  (mul_le_mul_of_nonneg_left (measure_inf_toReal_sub_le_dist _ _ _)
    (by positivity)).trans_eq (by ring)

/-- Inner summability over `j` for `Papers.«arxiv-2412.12352».wotDist`. -/
theorem summable_wotDist_inner [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) (i : ℕ) :
    Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
      |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal|) :=
  Summable.of_nonneg_of_le (wotDist_inner_term_nonneg A T S i) (wotDist_inner_term_le A T S i)
    (summable_half_pow_succ.mul_left _)

private lemma wotDist_inner_tsum_le [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) (i : ℕ) :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
        |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal|) ≤
      (1 / 2 : ℝ) ^ (i + 1) * dist (T (A i)) (S (A i)) :=
  ((summable_wotDist_inner A T S i).tsum_le_tsum (wotDist_inner_term_le A T S i)
    (summable_half_pow_succ.mul_left _)).trans_eq
    (by rw [summable_half_pow_succ.tsum_mul_left, tsum_half_pow_succ, mul_one])

/-- Outer summability over `i` for `Papers.«arxiv-2412.12352».wotDist`. -/
theorem summable_wotDist_outer [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) :
    Summable (fun i : ℕ ↦ ∑' j : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
      |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal|) :=
  Summable.of_nonneg_of_le (fun i ↦ tsum_nonneg (wotDist_inner_term_nonneg A T S i))
    (fun i ↦ (wotDist_inner_tsum_le A T S i).trans
      ((mul_le_mul_of_nonneg_left (dist_measureAlgebra_le_one _ _) (by positivity)).trans_eq
        (mul_one _)))
    summable_half_pow_succ

/-- Product summability over `ℕ × ℕ` for `Papers.«arxiv-2412.12352».wotDist`. -/
theorem summable_wotDist_prod [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) :
    Summable (fun p : ℕ × ℕ ↦ (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (p.2 + 1) *
      |(T (A p.1) ⊓ A p.2).measure.toReal - (S (A p.1) ⊓ A p.2).measure.toReal|) :=
  (summable_prod_of_nonneg fun p ↦ wotDist_inner_term_nonneg A T S p.1 p.2).mpr
    ⟨summable_wotDist_inner A T S, summable_wotDist_outer A T S⟩

private lemma wotDistTheta_inner_term_nonneg (A : ℕ → MeasureAlgebra μ)
    (T : MeasureAlgebraAut μ) (i j : ℕ) :
    0 ≤ (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
      |(T (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal| :=
  mul_nonneg (by positivity) (abs_nonneg _)

private lemma wotDistTheta_inner_term_le [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T : MeasureAlgebraAut μ) (i j : ℕ) :
    (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
      |(T (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal| ≤
      (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) := by
  have hle :
      |(T (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal| ≤ 1 := by
    simpa only [T.measure_apply] using abs_inf_sub_mul_le_one (T (A i)) (A j)
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (mul_one _)

/-- Inner summability over `j` for `Papers.«arxiv-2412.12352».wotDistTheta`. -/
theorem summable_wotDistTheta_inner [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T : MeasureAlgebraAut μ) (i : ℕ) :
    Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
      |(T (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal|) :=
  Summable.of_nonneg_of_le (wotDistTheta_inner_term_nonneg A T i)
    (wotDistTheta_inner_term_le A T i) (summable_half_pow_succ.mul_left _)

/-- Outer summability over `i` for `Papers.«arxiv-2412.12352».wotDistTheta`. -/
theorem summable_wotDistTheta_outer [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T : MeasureAlgebraAut μ) :
    Summable (fun i : ℕ ↦ ∑' j : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
      |(T (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal|) :=
  Summable.of_nonneg_of_le (fun i ↦ tsum_nonneg (wotDistTheta_inner_term_nonneg A T i))
    (fun i ↦ ((summable_wotDistTheta_inner A T i).tsum_le_tsum (wotDistTheta_inner_term_le A T i)
      (summable_half_pow_succ.mul_left _)).trans_eq
      (by rw [summable_half_pow_succ.tsum_mul_left, tsum_half_pow_succ, mul_one]))
    summable_half_pow_succ

/-- Product summability over `ℕ × ℕ` for `Papers.«arxiv-2412.12352».wotDistTheta`. -/
theorem summable_wotDistTheta_prod [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T : MeasureAlgebraAut μ) :
    Summable (fun p : ℕ × ℕ ↦ (1 / 2 : ℝ) ^ (p.1 + 1) * (1 / 2 : ℝ) ^ (p.2 + 1) *
      |(T (A p.1) ⊓ A p.2).measure.toReal - (A p.1).measure.toReal * (A p.2).measure.toReal|) :=
  (summable_prod_of_nonneg fun p ↦ wotDistTheta_inner_term_nonneg A T p.1 p.2).mpr
    ⟨summable_wotDistTheta_inner A T, summable_wotDistTheta_outer A T⟩

theorem weakDist_nonneg [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) : 0 ≤ weakDist A T S :=
  tsum_nonneg (weakDist_term_nonneg A T S)

@[simp]
theorem weakDist_self [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (T : MeasureAlgebraAut μ) :
    weakDist A T T = 0 := by simp [weakDist_def]

theorem weakDist_comm [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (T S : MeasureAlgebraAut μ) :
    weakDist A T S = weakDist A S T :=
  tsum_congr fun i ↦ by rw [dist_comm (T (A i)) (S (A i)), dist_comm (T⁻¹ (A i)) (S⁻¹ (A i))]

private lemma weakDist_term_triangle [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T U S : MeasureAlgebraAut μ) (i : ℕ) :
    (1 / 2 : ℝ) ^ (i + 1) * (dist (T (A i)) (S (A i)) + dist (T⁻¹ (A i)) (S⁻¹ (A i))) ≤
      (1 / 2 : ℝ) ^ (i + 1) * (dist (T (A i)) (U (A i)) + dist (T⁻¹ (A i)) (U⁻¹ (A i))) +
        (1 / 2 : ℝ) ^ (i + 1) * (dist (U (A i)) (S (A i)) + dist (U⁻¹ (A i)) (S⁻¹ (A i))) := by
  have h1 := dist_triangle (T (A i)) (U (A i)) (S (A i))
  have h2 := dist_triangle (T⁻¹ (A i)) (U⁻¹ (A i)) (S⁻¹ (A i))
  have hw : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (i + 1) := by positivity
  calc (1 / 2 : ℝ) ^ (i + 1) * (dist (T (A i)) (S (A i)) + dist (T⁻¹ (A i)) (S⁻¹ (A i)))
      ≤ (1 / 2 : ℝ) ^ (i + 1) *
          ((dist (T (A i)) (U (A i)) + dist (U (A i)) (S (A i))) +
            (dist (T⁻¹ (A i)) (U⁻¹ (A i)) + dist (U⁻¹ (A i)) (S⁻¹ (A i)))) := by gcongr
    _ = _ := by ring

theorem weakDist_triangle [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T U S : MeasureAlgebraAut μ) : weakDist A T S ≤ weakDist A T U + weakDist A U S := by
  rw [weakDist_def, weakDist_def, weakDist_def,
    ← (summable_weakDist A T U).tsum_add (summable_weakDist A U S)]
  exact (summable_weakDist A T S).tsum_le_tsum (weakDist_term_triangle A T U S)
    ((summable_weakDist A T U).add (summable_weakDist A U S))

theorem weakDist_inv_inv [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) : weakDist A T⁻¹ S⁻¹ = weakDist A T S :=
  tsum_congr fun i ↦ by rw [inv_inv, inv_inv, add_comm (dist (T⁻¹ (A i)) _)]

theorem weakDistPartial_nonneg [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T S : MeasureAlgebraAut μ) : 0 ≤ weakDistPartial A n T S :=
  Finset.sum_nonneg fun i _ ↦ weakDist_term_nonneg A T S i

@[simp]
theorem weakDistPartial_self [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T : MeasureAlgebraAut μ) : weakDistPartial A n T T = 0 := by simp [weakDistPartial_def]

theorem weakDistPartial_comm [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T S : MeasureAlgebraAut μ) : weakDistPartial A n T S = weakDistPartial A n S T :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [dist_comm (T (A i)) (S (A i)), dist_comm (T⁻¹ (A i)) (S⁻¹ (A i))]

theorem weakDistPartial_triangle [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T U S : MeasureAlgebraAut μ) :
    weakDistPartial A n T S ≤ weakDistPartial A n T U + weakDistPartial A n U S := by
  rw [weakDistPartial_def, weakDistPartial_def, weakDistPartial_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ weakDist_term_triangle A T U S i

theorem wotDist_nonneg (A : ℕ → MeasureAlgebra μ) (T S : MeasureAlgebraAut μ) :
    0 ≤ wotDist A T S :=
  tsum_nonneg fun i ↦ tsum_nonneg (wotDist_inner_term_nonneg A T S i)

@[simp]
theorem wotDist_self (A : ℕ → MeasureAlgebra μ) (T : MeasureAlgebraAut μ) :
    wotDist A T T = 0 := by simp [wotDist_def]

theorem wotDist_comm (A : ℕ → MeasureAlgebra μ) (T S : MeasureAlgebraAut μ) :
    wotDist A T S = wotDist A S T :=
  tsum_congr fun i ↦ tsum_congr fun j ↦ by rw [abs_sub_comm]

private lemma weighted_abs_triangle {w x y z : ℝ} (hw : 0 ≤ w) :
    w * |x - z| ≤ w * |x - y| + w * |y - z| :=
  (mul_le_mul_of_nonneg_left (abs_sub_le x y z) hw).trans_eq (mul_add _ _ _)

private lemma double_tsum_le_add {f g h : ℕ → ℕ → ℝ}
    (hf : ∀ i, Summable (f i)) (hg : ∀ i, Summable (g i)) (hh : ∀ i, Summable (h i))
    (hfo : Summable (fun i ↦ ∑' j, f i j)) (hgo : Summable (fun i ↦ ∑' j, g i j))
    (hho : Summable (fun i ↦ ∑' j, h i j)) (hle : ∀ i j, f i j ≤ g i j + h i j) :
    (∑' i, ∑' j, f i j) ≤ (∑' i, ∑' j, g i j) + ∑' i, ∑' j, h i j := by
  rw [← hgo.tsum_add hho]
  refine hfo.tsum_le_tsum (fun i ↦ ?_) (hgo.add hho)
  rw [← (hg i).tsum_add (hh i)]
  exact (hf i).tsum_le_tsum (hle i) ((hg i).add (hh i))

theorem wotDist_triangle [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T U S : MeasureAlgebraAut μ) : wotDist A T S ≤ wotDist A T U + wotDist A U S :=
  double_tsum_le_add (summable_wotDist_inner A T S) (summable_wotDist_inner A T U)
    (summable_wotDist_inner A U S) (summable_wotDist_outer A T S)
    (summable_wotDist_outer A T U) (summable_wotDist_outer A U S)
    fun _ _ ↦ weighted_abs_triangle (by positivity)

theorem wotDistPartial_nonneg (A : ℕ → MeasureAlgebra μ) (n : ℕ) (T S : MeasureAlgebraAut μ) :
    0 ≤ wotDistPartial A n T S :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ wotDist_inner_term_nonneg A T S i j

@[simp]
theorem wotDistPartial_self (A : ℕ → MeasureAlgebra μ) (n : ℕ) (T : MeasureAlgebraAut μ) :
    wotDistPartial A n T T = 0 := by simp [wotDistPartial_def]

theorem wotDistPartial_comm (A : ℕ → MeasureAlgebra μ) (n : ℕ) (T S : MeasureAlgebraAut μ) :
    wotDistPartial A n T S = wotDistPartial A n S T :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [abs_sub_comm]

theorem wotDistPartial_triangle (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T U S : MeasureAlgebraAut μ) :
    wotDistPartial A n T S ≤ wotDistPartial A n T U + wotDistPartial A n U S := by
  rw [wotDistPartial_def, wotDistPartial_def, wotDistPartial_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ weighted_abs_triangle (by positivity)

theorem wotDistTheta_nonneg (A : ℕ → MeasureAlgebra μ) (T : MeasureAlgebraAut μ) :
    0 ≤ wotDistTheta A T :=
  tsum_nonneg fun i ↦ tsum_nonneg (wotDistTheta_inner_term_nonneg A T i)

theorem wotDistThetaPartial_nonneg (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T : MeasureAlgebraAut μ) : 0 ≤ wotDistThetaPartial A n T :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ wotDistTheta_inner_term_nonneg A T i j

/-- Triangle inequality with the constant projection `Θ`: `a(T, Θ) ≤ a(T, S) + a(S, Θ)`. -/
theorem wotDistTheta_le_add [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) : wotDistTheta A T ≤ wotDist A T S + wotDistTheta A S :=
  double_tsum_le_add (summable_wotDistTheta_inner A T) (summable_wotDist_inner A T S)
    (summable_wotDistTheta_inner A S) (summable_wotDistTheta_outer A T)
    (summable_wotDist_outer A T S) (summable_wotDistTheta_outer A S)
    fun _ _ ↦ weighted_abs_triangle (by positivity)

/-- Reverse triangle inequality through `Θ`: `a(T, S) ≤ a(T, Θ) + a(S, Θ)`. -/
theorem wotDist_le_wotDistTheta_add [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) : wotDist A T S ≤ wotDistTheta A T + wotDistTheta A S :=
  double_tsum_le_add (summable_wotDist_inner A T S) (summable_wotDistTheta_inner A T)
    (summable_wotDistTheta_inner A S) (summable_wotDist_outer A T S)
    (summable_wotDistTheta_outer A T) (summable_wotDistTheta_outer A S) fun i j ↦ by
      simpa only [abs_sub_comm ((A i).measure.toReal * (A j).measure.toReal)] using
        weighted_abs_triangle (by positivity) (x := (T (A i) ⊓ A j).measure.toReal)
          (y := (A i).measure.toReal * (A j).measure.toReal) (z := (S (A i) ⊓ A j).measure.toReal)

/-- Uniform upper bound `d(T, S) ≤ 2` on a probability space. -/
theorem weakDist_le_two [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) : weakDist A T S ≤ 2 := by
  rw [weakDist_def]
  exact ((summable_weakDist A T S).tsum_le_tsum (weakDist_term_le A T S)
    (summable_half_pow_succ.mul_left 2)).trans_eq
    (by rw [summable_half_pow_succ.tsum_mul_left, tsum_half_pow_succ, mul_one])

/-- Comparison inequality `a(T, S) ≤ d(T, S)`. -/
theorem wotDist_le_weakDist [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) : wotDist A T S ≤ weakDist A T S := by
  rw [wotDist_def, weakDist_def]
  exact (summable_wotDist_outer A T S).tsum_le_tsum (fun i ↦ (wotDist_inner_tsum_le A T S i).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dist_nonneg) (by positivity)))
    (summable_weakDist A T S)

/-- Comparison inequality for finite truncations: `a_n(T, S) ≤ d_n(T, S)`. -/
theorem wotDistPartial_le_weakDistPartial [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T S : MeasureAlgebraAut μ) : wotDistPartial A n T S ≤ weakDistPartial A n T S := by
  rw [wotDistPartial_def, weakDistPartial_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsum_le := Finset.sum_le_sum (s := Finset.range (n + 1))
    fun j _ ↦ wotDist_inner_term_le A T S i j
  calc (∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
        |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal|)
      ≤ (1 / 2 : ℝ) ^ (i + 1) * dist (T (A i)) (S (A i)) *
          ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (j + 1) := by
        simpa only [Finset.mul_sum] using hsum_le
    _ ≤ (1 / 2 : ℝ) ^ (i + 1) * dist (T (A i)) (S (A i)) * 1 :=
        mul_le_mul_of_nonneg_left (sum_half_pow_range_lt_one n).le
          (mul_nonneg (by positivity) dist_nonneg)
    _ ≤ (1 / 2 : ℝ) ^ (i + 1) * (dist (T (A i)) (S (A i)) + dist (T⁻¹ (A i)) (S⁻¹ (A i))) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dist_nonneg)
          (by positivity)

/-- Uniform upper bound `a(T, S) ≤ 1`. -/
theorem wotDist_le_one [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T S : MeasureAlgebraAut μ) : wotDist A T S ≤ 1 := by
  rw [wotDist_def]
  exact ((summable_wotDist_outer A T S).tsum_le_tsum (fun i ↦
    (wotDist_inner_tsum_le A T S i).trans ((mul_le_mul_of_nonneg_left
      (dist_measureAlgebra_le_one _ _) (by positivity)).trans_eq (mul_one _)))
    summable_half_pow_succ).trans_eq tsum_half_pow_succ

/-- Uniform upper bound `a(T, Θ) ≤ 1`. -/
theorem wotDistTheta_le_one [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (T : MeasureAlgebraAut μ) : wotDistTheta A T ≤ 1 := by
  rw [wotDistTheta_def]
  exact ((summable_wotDistTheta_outer A T).tsum_le_tsum (fun i ↦
    ((summable_wotDistTheta_inner A T i).tsum_le_tsum
      (wotDistTheta_inner_term_le A T i) (summable_half_pow_succ.mul_left _)).trans_eq
      (by rw [summable_half_pow_succ.tsum_mul_left, tsum_half_pow_succ, mul_one]))
    summable_half_pow_succ).trans_eq tsum_half_pow_succ

theorem weakDistPartial_mono [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ) {n m : ℕ} (hnm : n ≤ m)
    (T S : MeasureAlgebraAut μ) : weakDistPartial A n T S ≤ weakDistPartial A m T S :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hnm))
    (fun i _ _ ↦ weakDist_term_nonneg A T S i)

theorem weakDistPartial_le_weakDist [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T S : MeasureAlgebraAut μ) : weakDistPartial A n T S ≤ weakDist A T S :=
  (summable_weakDist A T S).sum_le_tsum (Finset.range (n + 1))
    (fun i _ ↦ weakDist_term_nonneg A T S i)

/-- Uniform tail estimate for `d_n`: `d(T, S) - d_n(T, S) ≤ (1 / 2) ^ n`. -/
theorem weakDist_sub_weakDistPartial_le [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T S : MeasureAlgebraAut μ) : weakDist A T S - weakDistPartial A n T S ≤ (1 / 2 : ℝ) ^ n := by
  let f : ℕ → ℝ := fun i ↦
    (1 / 2 : ℝ) ^ (i + 1) * (dist (T (A i)) (S (A i)) + dist (T⁻¹ (A i)) (S⁻¹ (A i)))
  have hsumm : Summable f := summable_weakDist A T S
  have hdiff : weakDist A T S - weakDistPartial A n T S = ∑' i : ℕ, f (i + (n + 1)) := by
    rw [weakDist_def, weakDistPartial_def]
    exact sub_eq_iff_eq_add'.mpr (hsumm.sum_add_tsum_nat_add (n + 1)).symm
  rw [hdiff]
  calc
    ∑' i : ℕ, f (i + (n + 1))
        ≤ ∑' i : ℕ, 2 * (1 / 2 : ℝ) ^ (i + (n + 1) + 1) :=
          ((summable_nat_add_iff (n + 1)).mpr hsumm).tsum_le_tsum
            (fun i ↦ weakDist_term_le A T S (i + (n + 1)))
            (((summable_nat_add_iff (n + 1)).mpr summable_half_pow_succ).mul_left 2)
    _ = (1 / 2 : ℝ) ^ n := by
          rw [((summable_nat_add_iff (n + 1)).mpr summable_half_pow_succ).tsum_mul_left 2,
            tsum_half_pow_tail n, pow_succ']; ring

theorem wotDistPartial_mono (A : ℕ → MeasureAlgebra μ) {n m : ℕ} (hnm : n ≤ m)
    (T S : MeasureAlgebraAut μ) : wotDistPartial A n T S ≤ wotDistPartial A m T S := by
  rw [wotDistPartial_def, wotDistPartial_def]
  have h1 : ∀ i, (∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
        |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal|) ≤
      ∑ j ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
        |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal| := fun i ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hnm))
      (fun j _ _ ↦ wotDist_inner_term_nonneg A T S i j)
  exact (Finset.sum_le_sum fun i _ ↦ h1 i).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hnm))
      (fun i _ _ ↦ Finset.sum_nonneg fun j _ ↦ wotDist_inner_term_nonneg A T S i j))

private lemma double_sum_le_tsum_of_nonneg {f : ℕ → ℕ → ℝ}
    (hf_nonneg : ∀ i j, 0 ≤ f i j) (hf_inner : ∀ i, Summable (f i))
    (hf_outer : Summable (fun i ↦ ∑' j, f i j)) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), f i j ≤ ∑' i, ∑' j, f i j :=
  (Finset.sum_le_sum fun i _ ↦
    (hf_inner i).sum_le_tsum (Finset.range (n + 1)) (fun j _ ↦ hf_nonneg i j)).trans
    (hf_outer.sum_le_tsum (Finset.range (n + 1)) (fun i _ ↦ tsum_nonneg (hf_nonneg i)))

private lemma double_tsum_sub_partial_le {f : ℕ → ℕ → ℝ}
    (hf_le : ∀ i j, f i j ≤ (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1))
    (hf_inner : ∀ i, Summable (f i)) (hf_outer : Summable (fun i ↦ ∑' j, f i j)) (n : ℕ) :
    (∑' i, ∑' j, f i j) - ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), f i j ≤
      (1 / 2 : ℝ) ^ n := by
  have houter_split := hf_outer.sum_add_tsum_nat_add (n + 1)
  have hdiff : (∑' i, ∑' j, f i j) -
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), f i j =
      (∑ i ∈ Finset.range (n + 1), ∑' j, f i (j + (n + 1))) +
        ∑' i, ∑' j, f (i + (n + 1)) j := by
    have hsplit_fin : ∑ i ∈ Finset.range (n + 1), ∑' j, f i j =
        (∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), f i j) +
          ∑ i ∈ Finset.range (n + 1), ∑' j, f i (j + (n + 1)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ ((hf_inner i).sum_add_tsum_nat_add (n + 1)).symm
    linarith [houter_split, hsplit_fin]
  have hpart1 : ∑ i ∈ Finset.range (n + 1), ∑' j, f i (j + (n + 1)) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    have hi_le : ∀ i ∈ Finset.range (n + 1),
        ∑' j, f i (j + (n + 1)) ≤ (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (n + 1) := fun i _ ↦
      (((summable_nat_add_iff (n + 1)).mpr (hf_inner i)).tsum_le_tsum (fun j ↦ by
        simpa only [add_assoc, add_comm 1 (n + 1)] using hf_le i (j + (n + 1)))
        (((summable_nat_add_iff (n + 1)).mpr summable_half_pow_succ).mul_left _)).trans_eq
        (by rw [((summable_nat_add_iff (n + 1)).mpr summable_half_pow_succ).tsum_mul_left,
          tsum_half_pow_tail n])
    exact ((Finset.sum_le_sum hi_le).trans_eq (Finset.sum_mul _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_right (sum_half_pow_range_lt_one n).le (by positivity)).trans_eq
        (one_mul _))
  have hpart2 : ∑' i, ∑' j, f (i + (n + 1)) j ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    have hi_le : ∀ i, ∑' j, f (i + (n + 1)) j ≤ (1 / 2 : ℝ) ^ (i + (n + 1) + 1) := fun i ↦
      ((hf_inner (i + (n + 1))).tsum_le_tsum (hf_le (i + (n + 1)))
        (summable_half_pow_succ.mul_left _)).trans_eq
        (by rw [summable_half_pow_succ.tsum_mul_left, tsum_half_pow_succ, mul_one])
    exact (((summable_nat_add_iff (n + 1)).mpr hf_outer).tsum_le_tsum hi_le
      ((summable_nat_add_iff (n + 1)).mpr summable_half_pow_succ)).trans_eq (tsum_half_pow_tail n)
  rw [hdiff]; linarith [show (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n by
    rw [pow_succ']; ring]

theorem wotDistPartial_le_wotDist [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T S : MeasureAlgebraAut μ) : wotDistPartial A n T S ≤ wotDist A T S :=
  double_sum_le_tsum_of_nonneg (wotDist_inner_term_nonneg A T S) (summable_wotDist_inner A T S)
    (summable_wotDist_outer A T S) n

/-- Uniform tail estimate for `a_n`: `a(T, S) - a_n(T, S) ≤ (1 / 2) ^ n`. -/
theorem wotDist_sub_wotDistPartial_le [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ) (n : ℕ)
    (T S : MeasureAlgebraAut μ) :
    wotDist A T S - wotDistPartial A n T S ≤ (1 / 2 : ℝ) ^ n := by
  refine double_tsum_sub_partial_le (fun i j ↦ ?_)
    (summable_wotDist_inner A T S) (summable_wotDist_outer A T S) n
  exact (wotDist_inner_term_le A T S i j).trans (by
    rw [mul_assoc, mul_comm (dist (T (A i)) (S (A i))), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (dist_measureAlgebra_le_one _ _)
      (by positivity)).trans_eq (mul_one _))

theorem wotDistThetaPartial_le_wotDistTheta [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    (n : ℕ) (T : MeasureAlgebraAut μ) : wotDistThetaPartial A n T ≤ wotDistTheta A T :=
  double_sum_le_tsum_of_nonneg (wotDistTheta_inner_term_nonneg A T)
    (summable_wotDistTheta_inner A T) (summable_wotDistTheta_outer A T) n

/-- Uniform tail estimate for `a_n(T, Θ)`: `a(T, Θ) - a_n(T, Θ) ≤ (1 / 2) ^ n`. -/
theorem wotDistTheta_sub_wotDistThetaPartial_le [IsProbabilityMeasure μ]
    (A : ℕ → MeasureAlgebra μ) (n : ℕ) (T : MeasureAlgebraAut μ) :
    wotDistTheta A T - wotDistThetaPartial A n T ≤ (1 / 2 : ℝ) ^ n :=
  double_tsum_sub_partial_le (wotDistTheta_inner_term_le A T)
    (summable_wotDistTheta_inner A T) (summable_wotDistTheta_outer A T) n

end Properties

/-! ### 3. Koopman Operator and Orthogonal Projection `Θ` in `Lp ℝ 2 μ` -/

section KoopmanBridge

variable {X : Type*} [MeasurableSpace X]

/-- Canonical indicator embedding from `MeasureAlgebra μ` into `Lp ℝ 2 μ` for a finite measure. -/
noncomputable def measureAlgebraToLpTwo (μ : Measure X) [IsFiniteMeasure μ]
    (a : MeasureAlgebra μ) : Lp ℝ 2 μ :=
  Quotient.lift (fun A ↦ indicatorConstLp 2 A.2 (measure_ne_top μ A.1) (1 : ℝ))
    (fun A B h ↦ Lp.ext <| by
      have hae : (A.1 : Set X) =ᵐ[μ] B.1 := measure_symmDiff_eq_zero_iff.mp h
      filter_upwards [@indicatorConstLp_coeFn _ _ _ 2 μ _ A.1 A.2 (measure_ne_top μ A.1) (1 : ℝ),
        @indicatorConstLp_coeFn _ _ _ 2 μ _ B.1 B.2 (measure_ne_top μ B.1) (1 : ℝ), hae] with
        x hAx hBx hAB
      rw [hAx, hBx]
      by_cases hxA : x ∈ A.1
      · have hxB : x ∈ B.1 := hAB.mp hxA
        simp [hxA, hxB]
      · have hxB : x ∉ B.1 := mt hAB.mpr hxA
        simp [hxA, hxB]) a

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».measureAlgebraToLpTwo`. -/
theorem measureAlgebraToLpTwo_def (μ : Measure X) [IsFiniteMeasure μ] (a : MeasureAlgebra μ) :
    measureAlgebraToLpTwo μ a =
      Quotient.lift (fun A ↦ indicatorConstLp 2 A.2 (measure_ne_top μ A.1) (1 : ℝ))
        (fun A B h ↦ Lp.ext <| by
          have hae : (A.1 : Set X) =ᵐ[μ] B.1 := measure_symmDiff_eq_zero_iff.mp h
          filter_upwards
            [@indicatorConstLp_coeFn _ _ _ 2 μ _ A.1 A.2 (measure_ne_top μ A.1) (1 : ℝ),
             @indicatorConstLp_coeFn _ _ _ 2 μ _ B.1 B.2 (measure_ne_top μ B.1) (1 : ℝ), hae]
            with x hAx hBx hAB
          rw [hAx, hBx]
          by_cases hxA : x ∈ A.1
          · have hxB : x ∈ B.1 := hAB.mp hxA
            simp [hxA, hxB]
          · have hxB : x ∉ B.1 := mt hAB.mpr hxA
            simp [hxA, hxB]) a := rfl

@[simp, grind =]
theorem measureAlgebraToLpTwo_mk (μ : Measure X) [IsFiniteMeasure μ] {A : Set X}
    (hA : MeasurableSet A) :
    measureAlgebraToLpTwo μ (MeasureAlgebra.mk μ A hA) =
      indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℝ) := rfl

/-- The `L²` inner product of indicator classes `measureAlgebraToLpTwo μ a` and
`measureAlgebraToLpTwo μ b` equals `(a ⊓ b).measure.toReal`. -/
@[simp, grind =]
theorem real_inner_measureAlgebraToLpTwo (μ : Measure X) [IsFiniteMeasure μ]
    (a b : MeasureAlgebra μ) :
    ⟪measureAlgebraToLpTwo μ a, measureAlgebraToLpTwo μ b⟫_ℝ = (a ⊓ b).measure.toReal := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  rw [measureAlgebraToLpTwo_mk, measureAlgebraToLpTwo_mk,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hA hB,
    ← MeasureAlgebra.mk_inter μ hA hB, MeasureAlgebra.measure_mk, measureReal_def]

/-- The closed 1-dimensional subspace of constant functions in `Lp ℝ 2 μ`. -/
noncomputable def constSubmodule (μ : Measure X) [IsFiniteMeasure μ] :
    Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.span ℝ {Lp.const 2 μ (1 : ℝ)}

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».constSubmodule`. -/
theorem constSubmodule_def (μ : Measure X) [IsFiniteMeasure μ] :
    constSubmodule μ = Submodule.span ℝ {Lp.const 2 μ (1 : ℝ)} := rfl

/-- Orthogonal projection `Θ` onto the subspace of constant functions in `Lp ℝ 2 μ`. -/
noncomputable def constProj (μ : Measure X) [IsFiniteMeasure μ] :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  have : FiniteDimensional ℝ (constSubmodule μ) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  have : CompleteSpace (constSubmodule μ) := FiniteDimensional.completeSpace ℝ _
  (constSubmodule μ).starProjection

/-- Definitional unfolding of `Papers.«arxiv-2412.12352».constProj`. -/
theorem constProj_def (μ : Measure X) [IsFiniteMeasure μ] :
    constProj μ =
      (have : FiniteDimensional ℝ (constSubmodule μ) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
      have : CompleteSpace (constSubmodule μ) := FiniteDimensional.completeSpace ℝ _
      (constSubmodule μ).starProjection) := rfl

private lemma norm_lp_const_one (μ : Measure X) [IsProbabilityMeasure μ] :
    ‖(Lp.const 2 μ (1 : ℝ) : Lp ℝ 2 μ)‖ = 1 := by
  rw [Lp.norm_const (p := (2 : ℝ≥0∞)) (μ := μ) (1 : ℝ) two_ne_zero, norm_one, probReal_univ,
    Real.one_rpow, mul_one]

/-- On a probability space,
`⟪constProj μ (measureAlgebraToLpTwo μ a), measureAlgebraToLpTwo μ b⟫_ℝ` equals
`a.measure.toReal * b.measure.toReal`. -/
@[simp, grind =]
theorem real_inner_constProj_indicator (μ : Measure X) [IsProbabilityMeasure μ]
    (a b : MeasureAlgebra μ) :
    ⟪constProj μ (measureAlgebraToLpTwo μ a), measureAlgebraToLpTwo μ b⟫_ℝ =
      a.measure.toReal * b.measure.toReal := by
  have : FiniteDimensional ℝ (constSubmodule μ) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  have : CompleteSpace (constSubmodule μ) := FiniteDimensional.completeSpace ℝ _
  have hproj_apply : constProj μ (measureAlgebraToLpTwo μ a) =
      (Submodule.span ℝ {Lp.const 2 μ (1 : ℝ)}).starProjection (measureAlgebraToLpTwo μ a) := by
    rw [constProj_def]; rfl
  rw [hproj_apply, Submodule.starProjection_unit_singleton ℝ (norm_lp_const_one μ),
    inner_smul_left, RCLike.conj_to_real]
  have hinner : ∀ c : MeasureAlgebra μ,
      ⟪Lp.const 2 μ (1 : ℝ), measureAlgebraToLpTwo μ c⟫_ℝ = c.measure.toReal := fun c ↦ by
    induction c using MeasureAlgebra.ind with | _ C hC =>
    rw [measureAlgebraToLpTwo_mk, ← indicatorConstLp_univ,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one MeasurableSet.univ hC,
      Set.univ_inter, MeasureAlgebra.measure_mk, measureReal_def]
  rw [hinner a, hinner b]

/-- For a measure-preserving map `T` and a realization `Φ : MeasureAlgebraAut μ`,
`⟪Lp.compMeasurePreserving T hT (measureAlgebraToLpTwo μ a), measureAlgebraToLpTwo μ b⟫_ℝ`
equals `(Φ a ⊓ b).measure.toReal`. -/
theorem real_inner_koopman_indicator (μ : Measure X) [IsFiniteMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) (Φ : MeasureAlgebraAut μ)
    (hΦ : ∀ (A : Set X) (hA : MeasurableSet A),
      MeasureAlgebra.mk μ (T ⁻¹' A) (hT.measurable hA) = Φ (MeasureAlgebra.mk μ A hA))
    (a b : MeasureAlgebra μ) :
    ⟪Lp.compMeasurePreserving T hT (measureAlgebraToLpTwo μ a), measureAlgebraToLpTwo μ b⟫_ℝ =
      (Φ a ⊓ b).measure.toReal := by
  induction a using MeasureAlgebra.ind with | _ A hA =>
  induction b using MeasureAlgebra.ind with | _ B hB =>
  rw [measureAlgebraToLpTwo_mk, measureAlgebraToLpTwo_mk,
    Lp.indicatorConstLp_compMeasurePreserving hA (measure_ne_top μ A) (1 : ℝ) hT,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one (hT.measurable hA) hB, measureReal_def,
    ← MeasureAlgebra.measure_mk (T ⁻¹' A ∩ B) ((hT.measurable hA).inter hB),
    MeasureAlgebra.mk_inter μ (hT.measurable hA) hB, hΦ A hA]

/-- Koopman weak-operator formula for `wotDist`. -/
theorem wotDist_eq_koopman {μ : Measure X} [IsFiniteMeasure μ] (A : ℕ → MeasureAlgebra μ)
    {T S : X → X} (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (Φ Ψ : MeasureAlgebraAut μ)
    (hΦ : ∀ (E : Set X) (hE : MeasurableSet E),
      MeasureAlgebra.mk μ (T ⁻¹' E) (hT.measurable hE) = Φ (MeasureAlgebra.mk μ E hE))
    (hΨ : ∀ (E : Set X) (hE : MeasurableSet E),
      MeasureAlgebra.mk μ (S ⁻¹' E) (hS.measurable hE) = Ψ (MeasureAlgebra.mk μ E hE)) :
    wotDist A Φ Ψ =
      ∑' i : ℕ, ∑' j : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
        |⟪Lp.compMeasurePreserving T hT (measureAlgebraToLpTwo μ (A i)),
            measureAlgebraToLpTwo μ (A j)⟫_ℝ -
          ⟪Lp.compMeasurePreserving S hS (measureAlgebraToLpTwo μ (A i)),
            measureAlgebraToLpTwo μ (A j)⟫_ℝ| := by
  rw [wotDist_def]; refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  rw [real_inner_koopman_indicator μ hT Φ hΦ, real_inner_koopman_indicator μ hS Ψ hΨ]

/-- Koopman weak-operator formula for `wotDistTheta`. -/
theorem wotDistTheta_eq_koopman {μ : Measure X} [IsProbabilityMeasure μ] (A : ℕ → MeasureAlgebra μ)
    {T : X → X} (hT : MeasurePreserving T μ μ) (Φ : MeasureAlgebraAut μ)
    (hΦ : ∀ (E : Set X) (hE : MeasurableSet E),
      MeasureAlgebra.mk μ (T ⁻¹' E) (hT.measurable hE) = Φ (MeasureAlgebra.mk μ E hE)) :
    wotDistTheta A Φ =
      ∑' i : ℕ, ∑' j : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
        |⟪Lp.compMeasurePreserving T hT (measureAlgebraToLpTwo μ (A i)),
            measureAlgebraToLpTwo μ (A j)⟫_ℝ -
          ⟪constProj μ (measureAlgebraToLpTwo μ (A i)),
            measureAlgebraToLpTwo μ (A j)⟫_ℝ| := by
  rw [wotDistTheta_def]; refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
  rw [real_inner_koopman_indicator μ hT Φ hΦ, real_inner_constProj_indicator μ]

end KoopmanBridge

/-! ### 4. Point Separation and Topological Equivalence with the Weak Topology -/

section TopologyEquivalence

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private lemma measure_inf_eq_of_forall_dense {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A)
    {a b : MeasureAlgebra μ}
    (h : ∀ j : ℕ, (a ⊓ A j).measure.toReal = (b ⊓ A j).measure.toReal) (c : MeasureAlgebra μ) :
    (a ⊓ c).measure.toReal = (b ⊓ c).measure.toReal := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.mp (hA.closure_eq ▸ mem_univ c)
    (ε / 2) (half_pos hε)
  have h1 := measure_inf_toReal_sub_right_le_dist a c (A j)
  have h2 := measure_inf_toReal_sub_right_le_dist b (A j) c
  have h3 : (a ⊓ A j).measure.toReal - (b ⊓ A j).measure.toReal = 0 := sub_eq_zero.mpr (h j)
  rw [Real.dist_eq]
  have htri1 := abs_sub_le (a ⊓ c).measure.toReal (a ⊓ A j).measure.toReal (b ⊓ c).measure.toReal
  have htri2 := abs_sub_le (a ⊓ A j).measure.toReal (b ⊓ A j).measure.toReal (b ⊓ c).measure.toReal
  rw [dist_comm (A j) c] at h2; rw [h3, abs_zero] at htri2; linarith

private lemma eq_zero_of_tsum_nonneg_eq_zero {f : ℕ → ℝ} (hf : Summable f)
    (hf0 : ∀ i, 0 ≤ f i) (hsum : (∑' i, f i) = 0) (i : ℕ) : f i = 0 :=
  le_antisymm ((hf.le_tsum i fun k _ ↦ hf0 k).trans_eq hsum) (hf0 i)

/-- Point separation for `wotDist`: when `DenseRange A`, `wotDist A T S = 0 ↔ T = S`. -/
theorem wotDist_eq_zero_iff {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A)
    {T S : MeasureAlgebraAut μ} : wotDist A T S = 0 ↔ T = S := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ wotDist_self A T⟩
  have houter : ∀ i : ℕ, ∑' j : ℕ, (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
      |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal| = 0 :=
    eq_zero_of_tsum_nonneg_eq_zero (summable_wotDist_outer A T S)
      (fun i ↦ tsum_nonneg (wotDist_inner_term_nonneg A T S i)) h0
  have hinner : ∀ i j : ℕ,
      (T (A i) ⊓ A j).measure.toReal = (S (A i) ⊓ A j).measure.toReal := fun i j ↦ by
    have hij := eq_zero_of_tsum_nonneg_eq_zero (summable_wotDist_inner A T S i)
      (wotDist_inner_term_nonneg A T S i) (houter i) j
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) := by positivity
    rw [mul_eq_zero] at hij
    exact sub_eq_zero.mp (abs_eq_zero.mp (hij.resolve_left hpos.ne'))
  have heq_dense : ∀ i : ℕ, T (A i) = S (A i) := fun i ↦ by
    have hinf := measure_inf_eq_of_forall_dense hA (hinner i) (T (A i))
    rw [inf_idem] at hinf
    have hdist : dist (S (A i)) (T (A i)) = 0 := by
      rw [dist_eq_two_mul_sub_inf (S (A i)) (T (A i)) (by simp), ← hinf, sub_self, mul_zero]
    exact (dist_eq_zero.mp hdist).symm
  ext a
  exact congrFun (hA.equalizer T.isometry.continuous S.isometry.continuous (funext heq_dense)) a

/-- Point separation for `weakDist`: when `DenseRange A`, `weakDist A T S = 0 ↔ T = S`. -/
theorem weakDist_eq_zero_iff {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A)
    {T S : MeasureAlgebraAut μ} : weakDist A T S = 0 ↔ T = S :=
  ⟨fun h0 ↦ (wotDist_eq_zero_iff hA).mp
    (le_antisymm ((wotDist_le_weakDist A T S).trans_eq h0) (wotDist_nonneg A T S)),
   fun h ↦ h ▸ weakDist_self A T⟩

private lemma finset_inf_pos_and_le {α : Type*} (I : Finset α) (r : (a : α) → a ∈ I → ℝ)
    (hr_pos : ∀ a ha, 0 < r a ha) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ a (ha : a ∈ I), δ₀ ≤ r a ha := by
  classical
  by_cases hI : I.Nonempty
  · refine ⟨I.inf' hI (fun a ↦ if ha : a ∈ I then r a ha else 1), ?_, fun a ha ↦ ?_⟩
    · rw [Finset.lt_inf'_iff]; intro a ha; simp only [ha, ↓reduceDIte]; exact hr_pos a ha
    · have hinf := Finset.inf'_le (fun x ↦ if hx : x ∈ I then r x hx else 1) ha
      simpa only [ha, ↓reduceDIte] using hinf
  · exact ⟨1, zero_lt_one, fun a ha ↦ False.elim (hI ⟨a, ha⟩)⟩

private lemma weak_nhds_finset_balls (T : MeasureAlgebraAut μ) {s : Set (MeasureAlgebraAut μ)}
    (hs : s ∈ 𝓝 T) :
    ∃ (I : Finset (MeasureAlgebra μ)) (δ₀ : ℝ), 0 < δ₀ ∧
      {S : MeasureAlgebraAut μ | ∀ a ∈ I, dist (S a) (T a) < δ₀} ⊆ s := by
  classical
  rw [MeasureAlgebraAut.isInducing_coeFn.nhds_eq_comap, mem_comap] at hs
  obtain ⟨U, hU_mem, hU_sub⟩ := hs; rw [nhds_pi, Filter.mem_pi] at hU_mem
  obtain ⟨Iset, hI_fin, t, ht_mem, ht_sub⟩ := hU_mem
  let I : Finset (MeasureAlgebra μ) := hI_fin.toFinset
  choose r hr_pos hr_sub using fun a (_ : a ∈ I) ↦ Metric.mem_nhds_iff.mp (ht_mem a)
  obtain ⟨δ₀, hδ₀, hδ₀_le⟩ := finset_inf_pos_and_le I r hr_pos
  refine ⟨I, δ₀, hδ₀, fun S hS ↦ hU_sub (ht_sub fun a ha ↦ ?_)⟩
  have ha_mem : a ∈ I := hI_fin.mem_toFinset.mpr ha
  exact hr_sub a ha_mem ((hS a ha_mem).trans_le (hδ₀_le a ha_mem))

private lemma hasBasis_nhds_weak_of_bound {A : ℕ → MeasureAlgebra μ}
    (hA : DenseRange A) (T : MeasureAlgebraAut μ) :
    (𝓝 T).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {S : MeasureAlgebraAut μ | weakDist A T S < ε}) := by
  classical
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · obtain ⟨I, δ₀, hδ₀, hI_sub⟩ := weak_nhds_finset_balls T hs
    choose idx hidx using fun a : I ↦
      Metric.mem_closure_range_iff.mp (hA.closure_eq ▸ mem_univ a.1) (δ₀ / 3) (by positivity)
    let N : ℕ := I.attach.sup idx
    refine ⟨(1 / 2 : ℝ) ^ (N + 1) * (δ₀ / 3), by positivity, fun S hS ↦ hI_sub fun a ha_mem ↦ ?_⟩
    simp only [mem_ofPred_eq] at hS
    let i := idx ⟨a, ha_mem⟩
    have hi_le : i ≤ N := Finset.le_sup (Finset.mem_attach I ⟨a, ha_mem⟩)
    have hterm_le : (1 / 2 : ℝ) ^ (i + 1) * dist (T (A i)) (S (A i)) ≤ weakDist A T S :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dist_nonneg) (by positivity)).trans
        ((summable_weakDist A T S).le_tsum i (fun k _ ↦ weakDist_term_nonneg A T S k))
    have hpow_ge : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ (i + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ hi_le)
    have hdist_A : dist (T (A i)) (S (A i)) < δ₀ / 3 :=
      lt_of_mul_lt_mul_left (((mul_le_mul_of_nonneg_right hpow_ge dist_nonneg).trans
        hterm_le).trans_lt hS) (by positivity)
    have h1 : dist a (A i) < δ₀ / 3 := hidx ⟨a, ha_mem⟩
    calc dist (S a) (T a)
        ≤ dist (S a) (S (A i)) + dist (S (A i)) (T (A i)) + dist (T (A i)) (T a) :=
          dist_triangle4 _ _ _ _
      _ = dist a (A i) + dist (T (A i)) (S (A i)) + dist a (A i) := by
          rw [S.dist_apply, T.dist_apply, dist_comm (A i) a, dist_comm (S (A i))]
      _ < δ₀ := by linarith
  · rintro ⟨ε, hε, hsub⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    have hball_S : ∀ i ∈ Finset.range (n + 1),
        {S : MeasureAlgebraAut μ | dist (S (A i)) (T (A i)) < ε / 4} ∈ 𝓝 T := fun i _ ↦
      (MeasureAlgebraAut.continuous_eval (A i)).continuousAt.tendsto
        (Metric.ball_mem_nhds (T (A i)) (by positivity))
    have hball_inv : ∀ i ∈ Finset.range (n + 1),
        {S : MeasureAlgebraAut μ | dist (S⁻¹ (A i)) (T⁻¹ (A i)) < ε / 4} ∈ 𝓝 T := fun i _ ↦
      ((MeasureAlgebraAut.continuous_eval (A i)).comp continuous_inv).continuousAt.tendsto
        (Metric.ball_mem_nhds (T⁻¹ (A i)) (by positivity))
    refine mem_of_superset (Filter.inter_mem
      ((Filter.biInter_mem (Finset.finite_toSet (Finset.range (n + 1)))).mpr hball_S)
      ((Filter.biInter_mem (Finset.finite_toSet (Finset.range (n + 1)))).mpr hball_inv))
      fun S hS ↦ hsub ?_
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq] at hS
    have hpart_lt : weakDistPartial A n T S < ε / 2 := by
      rw [weakDistPartial_def]
      have hle_sum :
          ∑ i ∈ Finset.range (n + 1),
              (1 / 2 : ℝ) ^ (i + 1) * (dist (T (A i)) (S (A i)) + dist (T⁻¹ (A i)) (S⁻¹ (A i))) ≤
            ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) * (ε / 2) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have h1 : dist (T (A i)) (S (A i)) < ε / 4 := by rw [dist_comm]; exact hS.1 i hi
        have h2 : dist (T⁻¹ (A i)) (S⁻¹ (A i)) < ε / 4 := by rw [dist_comm]; exact hS.2 i hi
        gcongr; linarith
      calc ∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1) *
            (dist (T (A i)) (S (A i)) + dist (T⁻¹ (A i)) (S⁻¹ (A i)))
          ≤ (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1)) * (ε / 2) :=
            hle_sum.trans_eq (Finset.sum_mul _ _ _).symm
        _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right (sum_half_pow_range_lt_one n) (half_pos hε)
        _ = ε / 2 := one_mul _
    change weakDist A T S < ε; linarith [weakDist_sub_weakDistPartial_le A n T S]

private lemma hasBasis_nhds_wot_of_bound {A : ℕ → MeasureAlgebra μ}
    (hA : DenseRange A) (T : MeasureAlgebraAut μ) :
    (𝓝 T).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {S : MeasureAlgebraAut μ | wotDist A T S < ε}) := by
  classical
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · obtain ⟨I, δ₀, hδ₀, hI_sub⟩ := weak_nhds_finset_balls T hs
    choose idxA hidxA using fun a : I ↦
      Metric.mem_closure_range_iff.mp (hA.closure_eq ▸ mem_univ a.1) (δ₀ / 6) (by positivity)
    choose idxJ hidxJ using fun a : I ↦
      Metric.mem_closure_range_iff.mp (hA.closure_eq ▸ mem_univ (T (A (idxA a))))
        (δ₀ ^ 2 / 432) (by positivity)
    let N : ℕ := max (I.attach.sup idxA) (I.attach.sup idxJ)
    refine ⟨(1 / 2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1) * (δ₀ ^ 2 / 216), by positivity,
      fun S hS ↦ hI_sub fun a ha_mem ↦ ?_⟩
    simp only [mem_ofPred_eq] at hS
    let i := idxA ⟨a, ha_mem⟩; let j := idxJ ⟨a, ha_mem⟩
    have hi_le : i ≤ N :=
      le_trans (Finset.le_sup (Finset.mem_attach I ⟨a, ha_mem⟩)) (le_max_left _ _)
    have hj_le : j ≤ N :=
      le_trans (Finset.le_sup (Finset.mem_attach I ⟨a, ha_mem⟩)) (le_max_right _ _)
    have hterm_le :
        (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
            |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal| ≤
          wotDist A T S :=
      ((summable_wotDist_inner A T S i).le_tsum j
        (fun k _ ↦ wotDist_inner_term_nonneg A T S i k)).trans
        ((summable_wotDist_outer A T S).le_tsum i
          (fun k _ ↦ tsum_nonneg (wotDist_inner_term_nonneg A T S k)))
    have hpow_i : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ (i + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ hi_le)
    have hpow_j : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ (j + 1) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_succ hj_le)
    have hdiff_ij : |(T (A i) ⊓ A j).measure.toReal - (S (A i) ⊓ A j).measure.toReal| <
        δ₀ ^ 2 / 216 :=
      lt_of_mul_lt_mul_left (((mul_le_mul_of_nonneg_right
        (mul_le_mul hpow_i hpow_j (by positivity) (by positivity)) (abs_nonneg _)).trans
        hterm_le).trans_lt hS) (by positivity)
    have hJ : dist (T (A i)) (A j) < δ₀ ^ 2 / 432 := hidxJ ⟨a, ha_mem⟩
    have hinf_diff :
        (T (A i)).measure.toReal - (S (A i) ⊓ T (A i)).measure.toReal < δ₀ ^ 2 / 72 := by
      have hT_err := measure_inf_toReal_sub_right_le_dist (T (A i)) (T (A i)) (A j)
      have hS_err := measure_inf_toReal_sub_right_le_dist (S (A i)) (A j) (T (A i))
      rw [inf_idem] at hT_err; rw [dist_comm (A j) (T (A i))] at hS_err
      have htri1 : (T (A i)).measure.toReal - (S (A i) ⊓ T (A i)).measure.toReal ≤
          |(T (A i)).measure.toReal - (S (A i) ⊓ T (A i)).measure.toReal| := le_abs_self _
      have htri2 := abs_sub_le (T (A i)).measure.toReal (T (A i) ⊓ A j).measure.toReal
        (S (A i) ⊓ T (A i)).measure.toReal
      have htri3 := abs_sub_le (T (A i) ⊓ A j).measure.toReal (S (A i) ⊓ A j).measure.toReal
        (S (A i) ⊓ T (A i)).measure.toReal
      have hpos : 0 < δ₀ ^ 2 := sq_pos_of_pos hδ₀; linarith
    have hdist_sq : dist (S (A i)) (T (A i)) ^ 2 < (δ₀ / 3) ^ 2 := by
      have hdeq := dist_eq_two_mul_sub_inf (S (A i)) (T (A i)) (by simp)
      have hdist_lt : dist (S (A i)) (T (A i)) < δ₀ ^ 2 / 36 := by linarith
      have hdist_le_one : dist (S (A i)) (T (A i)) ≤ 1 := dist_measureAlgebra_le_one _ _
      nlinarith [dist_nonneg (x := S (A i)) (y := T (A i))]
    have hdist_Ai : dist (S (A i)) (T (A i)) < δ₀ / 3 := by
      nlinarith [dist_nonneg (x := S (A i)) (y := T (A i))]
    have hi_approx : dist a (A i) < δ₀ / 6 := hidxA ⟨a, ha_mem⟩
    calc dist (S a) (T a)
        ≤ dist (S a) (S (A i)) + dist (S (A i)) (T (A i)) + dist (T (A i)) (T a) :=
          dist_triangle4 _ _ _ _
      _ = dist a (A i) + dist (S (A i)) (T (A i)) + dist a (A i) := by
          rw [S.dist_apply, T.dist_apply, dist_comm (A i) a]
      _ < δ₀ := by linarith
  · rintro ⟨ε, hε, hsub⟩
    exact mem_of_superset ((hasBasis_nhds_weak_of_bound hA T).mem_of_mem hε)
      fun S hS ↦ hsub (lt_of_le_of_lt (wotDist_le_weakDist A T S) hS)

/-- Metric space structure on `MeasureAlgebraAut μ` induced by `weakDist A` (non-instance). -/
@[instance_reducible]
noncomputable def weakDistMetricSpace {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A) :
    MetricSpace (MeasureAlgebraAut μ) :=
  MetricSpace.ofDistTopology (weakDist A) (weakDist_self A) (weakDist_comm A)
    (weakDist_triangle A) (fun s ↦ by
      rw [isOpen_iff_mem_nhds]
      exact forall₂_congr fun T _ ↦ (hasBasis_nhds_weak_of_bound hA T).mem_iff)
    (fun _ _ h ↦ (weakDist_eq_zero_iff hA).mp h)

/-- Metric space structure on `MeasureAlgebraAut μ` induced by `wotDist A` (non-instance). -/
@[instance_reducible]
noncomputable def wotDistMetricSpace {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A) :
    MetricSpace (MeasureAlgebraAut μ) :=
  MetricSpace.ofDistTopology (wotDist A) (wotDist_self A) (wotDist_comm A)
    (wotDist_triangle A) (fun s ↦ by
      rw [isOpen_iff_mem_nhds]
      exact forall₂_congr fun T _ ↦ (hasBasis_nhds_wot_of_bound hA T).mem_iff)
    (fun _ _ h ↦ (wotDist_eq_zero_iff hA).mp h)

/-- The topology of `weakDistMetricSpace hA` equals `MeasureAlgebraAut.instTopologicalSpace`. -/
theorem weakDist_topology_eq_weak {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A) :
    (weakDistMetricSpace hA).toUniformSpace.toTopologicalSpace =
      MeasureAlgebraAut.instTopologicalSpace := rfl

/-- The topology of `wotDistMetricSpace hA` equals `MeasureAlgebraAut.instTopologicalSpace`. -/
theorem wotDist_topology_eq_weak {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A) :
    (wotDistMetricSpace hA).toUniformSpace.toTopologicalSpace =
      MeasureAlgebraAut.instTopologicalSpace := rfl

/-- In the weak topology, `weakDist`-balls around `T` form a neighborhood basis of `T`. -/
theorem hasBasis_nhds_weakDist {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A)
    (T : MeasureAlgebraAut μ) :
    (𝓝 T).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {S : MeasureAlgebraAut μ | weakDist A T S < ε}) :=
  hasBasis_nhds_weak_of_bound hA T

/-- In the weak topology, `wotDist`-balls around `T` form a neighborhood basis of `T`. -/
theorem hasBasis_nhds_wotDist {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A)
    (T : MeasureAlgebraAut μ) :
    (𝓝 T).HasBasis (fun ε : ℝ ↦ 0 < ε) (fun ε ↦ {S : MeasureAlgebraAut μ | wotDist A T S < ε}) :=
  hasBasis_nhds_wot_of_bound hA T

private lemma hasBasis_nhds_of_uniform_partial {b : MeasureAlgebraAut μ → MeasureAlgebraAut μ → ℝ}
    {bn : ℕ → MeasureAlgebraAut μ → MeasureAlgebraAut μ → ℝ}
    (hb_basis : ∀ T : MeasureAlgebraAut μ, (𝓝 T).HasBasis (fun ε : ℝ ↦ 0 < ε)
      (fun ε ↦ {S | b T S < ε}))
    (hmono : ∀ n T S, bn n T S ≤ b T S)
    (hunif : ∀ n T S, b T S - bn n T S ≤ (1 / 2 : ℝ) ^ n)
    (T : MeasureAlgebraAut μ) :
    (𝓝 T).HasBasis (fun p : ℕ × ℝ ↦ 0 < p.2)
      (fun p ↦ {S : MeasureAlgebraAut μ | bn p.1 T S < p.2}) := by
  refine ⟨fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · obtain ⟨ε, hε, hsub⟩ := (hb_basis T).mem_iff.mp hs
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨(n, ε / 2), half_pos hε, fun S hS ↦ hsub ?_⟩
    simp only [mem_ofPred_eq] at hS ⊢; linarith [hunif n T S]
  · rintro ⟨⟨n, ε⟩, hε, hsub⟩
    refine (hb_basis T).mem_iff.mpr ⟨ε, hε, fun S hS ↦ hsub ?_⟩
    simp only [mem_ofPred_eq] at hS ⊢; exact (hmono n T S).trans_lt hS

/-- In the weak topology, finite-truncation `d_n`-balls form a neighborhood basis of `T`. -/
theorem hasBasis_nhds_weakDistPartial {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A)
    (T : MeasureAlgebraAut μ) :
    (𝓝 T).HasBasis (fun p : ℕ × ℝ ↦ 0 < p.2)
      (fun p ↦ {S : MeasureAlgebraAut μ | weakDistPartial A p.1 T S < p.2}) :=
  hasBasis_nhds_of_uniform_partial (hasBasis_nhds_weakDist hA)
    (weakDistPartial_le_weakDist A) (weakDist_sub_weakDistPartial_le A) T

/-- In the weak topology, finite-truncation `a_n`-balls form a neighborhood basis of `T`. -/
theorem hasBasis_nhds_wotDistPartial {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A)
    (T : MeasureAlgebraAut μ) :
    (𝓝 T).HasBasis (fun p : ℕ × ℝ ↦ 0 < p.2)
      (fun p ↦ {S : MeasureAlgebraAut μ | wotDistPartial A p.1 T S < p.2}) :=
  hasBasis_nhds_of_uniform_partial (hasBasis_nhds_wotDist hA)
    (wotDistPartial_le_wotDist A) (wotDist_sub_wotDistPartial_le A) T

private lemma isTopologicalBasis_of_partial_basis
    {bn : ℕ → MeasureAlgebraAut μ → MeasureAlgebraAut μ → ℝ}
    (hself : ∀ n T, bn n T T = 0) (htri : ∀ n T U S, bn n T S ≤ bn n T U + bn n U S)
    (hbasis : ∀ T, (𝓝 T).HasBasis (fun p : ℕ × ℝ ↦ 0 < p.2) (fun p ↦ {S | bn p.1 T S < p.2})) :
    IsTopologicalBasis {U | ∃ (n : ℕ) (T : MeasureAlgebraAut μ) (ε : ℝ),
      0 < ε ∧ U = {S | bn n T S < ε}} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨n, T, ε, -, rfl⟩
    refine isOpen_iff_mem_nhds.mpr fun S hS ↦
      mem_of_superset ((hbasis S).mem_of_mem (i := (n, ε - bn n T S)) (sub_pos.mpr hS))
        fun S' hS' ↦ by simp only [mem_ofPred_eq] at hS' ⊢; linarith [htri n T S S']
  · intro T U hTU hU
    obtain ⟨⟨n, ε⟩, hε, hsub⟩ := (hbasis T).mem_iff.mp (hU.mem_nhds hTU)
    exact ⟨_, ⟨n, T, ε, hε, rfl⟩, by simp [hself, hε], hsub⟩

/-- The finite-truncation `d_n`-balls form a topological basis for the weak topology. -/
theorem isTopologicalBasis_weakDistPartial {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A) :
    IsTopologicalBasis {U | ∃ (n : ℕ) (T : MeasureAlgebraAut μ) (ε : ℝ),
      0 < ε ∧ U = {S | weakDistPartial A n T S < ε}} :=
  isTopologicalBasis_of_partial_basis (weakDistPartial_self A) (weakDistPartial_triangle A)
    (hasBasis_nhds_weakDistPartial hA)

/-- The finite-truncation `a_n`-balls form a topological basis for the weak topology. -/
theorem isTopologicalBasis_wotDistPartial {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A) :
    IsTopologicalBasis {U | ∃ (n : ℕ) (T : MeasureAlgebraAut μ) (ε : ℝ),
      0 < ε ∧ U = {S | wotDistPartial A n T S < ε}} :=
  isTopologicalBasis_of_partial_basis (wotDistPartial_self A) (wotDistPartial_triangle A)
    (hasBasis_nhds_wotDistPartial hA)

/-- Weak convergence `Tendsto f l (𝓝 T)` is equivalent to `weakDist A (f x) T → 0`. -/
theorem tendsto_weak_iff_tendsto_weakDist {α : Type*} {A : ℕ → MeasureAlgebra μ}
    (hA : DenseRange A) {f : α → MeasureAlgebraAut μ} {l : Filter α} {T : MeasureAlgebraAut μ} :
    Tendsto f l (𝓝 T) ↔ Tendsto (fun x ↦ weakDist A (f x) T) l (𝓝 0) := by
  rw [(hasBasis_nhds_weakDist hA T).tendsto_right_iff, Metric.tendsto_nhds]
  exact forall₂_congr fun ε hε ↦ by
    simp only [mem_ofPred_eq, Real.dist_0_eq_abs, abs_of_nonneg (weakDist_nonneg A _ _),
      weakDist_comm A _ T]

/-- Weak convergence `Tendsto f l (𝓝 T)` is equivalent to `wotDist A (f x) T → 0`. -/
theorem tendsto_weak_iff_tendsto_wotDist {α : Type*} {A : ℕ → MeasureAlgebra μ}
    (hA : DenseRange A) {f : α → MeasureAlgebraAut μ} {l : Filter α} {T : MeasureAlgebraAut μ} :
    Tendsto f l (𝓝 T) ↔ Tendsto (fun x ↦ wotDist A (f x) T) l (𝓝 0) := by
  rw [(hasBasis_nhds_wotDist hA T).tendsto_right_iff, Metric.tendsto_nhds]
  exact forall₂_congr fun ε hε ↦ by
    simp only [mem_ofPred_eq, Real.dist_0_eq_abs, abs_of_nonneg (wotDist_nonneg A _ _),
      wotDist_comm A _ T]

/-- Mixing criterion via `wotDistTheta`: `a(f g, Θ) → 0` along `l` if and only if
`μ(f g a ⊓ b) → μ(a) μ(b)` for all `a, b : MeasureAlgebra μ`. -/
theorem tendsto_wotDistTheta_iff {α : Type*} {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A)
    {f : α → MeasureAlgebraAut μ} {l : Filter α} :
    Tendsto (fun g ↦ wotDistTheta A (f g)) l (𝓝 0) ↔
      ∀ a b : MeasureAlgebra μ,
        Tendsto (fun g ↦ (f g a ⊓ b).measure.toReal) l
          (𝓝 (a.measure.toReal * b.measure.toReal)) := by
  constructor
  · intro hwot a b; rw [Metric.tendsto_nhds] at hwot ⊢; intro ε hε
    obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp (hA.closure_eq ▸ mem_univ a)
      (ε / 6) (by positivity)
    obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.mp (hA.closure_eq ▸ mem_univ b)
      (ε / 6) (by positivity)
    filter_upwards [hwot _ (by positivity :
        0 < (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) * (ε / 3))] with g hg
    rw [Real.dist_0_eq_abs, abs_of_nonneg (wotDistTheta_nonneg A (f g))] at hg
    have hterm_le :
        (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
            |(f g (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal| ≤
          wotDistTheta A (f g) :=
      ((summable_wotDistTheta_inner A (f g) i).le_tsum j
        (fun k _ ↦ wotDistTheta_inner_term_nonneg A (f g) i k)).trans
        ((summable_wotDistTheta_outer A (f g)).le_tsum i
          (fun k _ ↦ tsum_nonneg (wotDistTheta_inner_term_nonneg A (f g) k)))
    have hcore :
        |(f g (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal| < ε / 3 :=
      lt_of_mul_lt_mul_left (hterm_le.trans_lt hg) (by positivity)
    have herr_fg :
        |(f g a ⊓ b).measure.toReal - (f g (A i) ⊓ A j).measure.toReal| < ε / 3 := by
      have h1 := measure_inf_toReal_sub_le_dist (f g a) (f g (A i)) b
      have h2 := measure_inf_toReal_sub_right_le_dist (f g (A i)) b (A j)
      rw [(f g).dist_apply] at h1
      have htri := abs_sub_le (f g a ⊓ b).measure.toReal (f g (A i) ⊓ b).measure.toReal
        (f g (A i) ⊓ A j).measure.toReal
      linarith
    have herr_prod :
        |a.measure.toReal * b.measure.toReal - (A i).measure.toReal * (A j).measure.toReal| <
          ε / 3 := by
      have hda : |a.measure.toReal - (A i).measure.toReal| < ε / 6 := by
        simpa only [inf_top_eq] using (measure_inf_toReal_sub_le_dist a (A i) ⊤).trans_lt hi
      have hdb : |b.measure.toReal - (A j).measure.toReal| < ε / 6 := by
        simpa only [inf_top_eq] using (measure_inf_toReal_sub_le_dist b (A j) ⊤).trans_lt hj
      have hsplit :
          a.measure.toReal * b.measure.toReal - (A i).measure.toReal * (A j).measure.toReal =
            (a.measure.toReal - (A i).measure.toReal) * b.measure.toReal +
              (A i).measure.toReal * (b.measure.toReal - (A j).measure.toReal) := by ring
      rw [hsplit]
      have hb_le : |b.measure.toReal| ≤ 1 :=
        (abs_of_nonneg ENNReal.toReal_nonneg).symm ▸ measure_toReal_le_one _
      have hAi_le : |(A i).measure.toReal| ≤ 1 :=
        (abs_of_nonneg ENNReal.toReal_nonneg).symm ▸ measure_toReal_le_one _
      calc
        |(a.measure.toReal - (A i).measure.toReal) * b.measure.toReal +
            (A i).measure.toReal * (b.measure.toReal - (A j).measure.toReal)|
            ≤ |a.measure.toReal - (A i).measure.toReal| * |b.measure.toReal| +
                |(A i).measure.toReal| * |b.measure.toReal - (A j).measure.toReal| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |a.measure.toReal - (A i).measure.toReal| * 1 +
              1 * |b.measure.toReal - (A j).measure.toReal| := by gcongr
        _ < ε / 3 := by linarith
    rw [Real.dist_eq]
    have htri1 := abs_sub_le (f g a ⊓ b).measure.toReal (f g (A i) ⊓ A j).measure.toReal
      (a.measure.toReal * b.measure.toReal)
    have htri2 := abs_sub_le (f g (A i) ⊓ A j).measure.toReal
      ((A i).measure.toReal * (A j).measure.toReal) (a.measure.toReal * b.measure.toReal)
    rw [abs_sub_comm ((A i).measure.toReal * (A j).measure.toReal)] at htri2; linarith
  · intro hmix; rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    have hfin : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1), ∀ᶠ g in l,
        |(f g (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal| <
          ε / 2 := fun i _ j _ ↦ by
      simpa only [Real.dist_eq] using
        Metric.tendsto_nhds.mp (hmix (A i) (A j)) (ε / 2) (half_pos hε)
    have hev : ∀ᶠ g in l, ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1),
        |(f g (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal| <
          ε / 2 := by
      rw [eventually_all_finset]; intro i hi
      rw [eventually_all_finset]; exact fun j hj ↦ hfin i hi j hj
    filter_upwards [hev] with g hg
    rw [Real.dist_0_eq_abs, abs_of_nonneg (wotDistTheta_nonneg A (f g))]
    have hpart_lt : wotDistThetaPartial A n (f g) < ε / 2 := by
      rw [wotDistThetaPartial_def]
      have hsum_le :
          ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) *
                |(f g (A i) ⊓ A j).measure.toReal - (A i).measure.toReal * (A j).measure.toReal| ≤
            ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) * (ε / 2) :=
        Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left (hg i hi j hj).le (by positivity)
      have hgeom_lt := sum_half_pow_range_lt_one n
      have hgeom_le : (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1)) ≤ 1 := hgeom_lt.le
      have hfact : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            (1 / 2 : ℝ) ^ (i + 1) * (1 / 2 : ℝ) ^ (j + 1) * (ε / 2) =
          (∑ i ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (i + 1)) *
            ((∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (j + 1)) * (ε / 2)) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      have hpos : 0 < ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (j + 1) :=
        Finset.sum_pos (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
      exact (hsum_le.trans_eq hfact).trans_lt
        ((mul_lt_mul_of_pos_right hgeom_lt (mul_pos hpos (half_pos hε))).trans_le
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom_le (half_pos hε).le)
            zero_le_one).trans_eq (by ring)))
    linarith [wotDistTheta_sub_wotDistThetaPartial_le A n (f g)]

end TopologyEquivalence

/-! ### 5. Completeness and Separability of `d`, and Non-Completeness of `a` -/

section CompletenessAndSeparability

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private lemma dist_sup_le_measureAlgebra' (a₁ a₂ b₁ b₂ : MeasureAlgebra μ) :
    dist (a₁ ⊔ b₁) (a₂ ⊔ b₂) ≤ dist a₁ a₂ + dist b₁ b₂ := by
  have hsub : (a₁ ⊔ b₁) ∆ (a₂ ⊔ b₂) ≤ (a₁ ∆ a₂) ⊔ (b₁ ∆ b₂) := by
    rw [symmDiff_def, sup_le_iff, sdiff_le_iff, sdiff_le_iff]
    refine ⟨sup_le ?_ ?_, sup_le ?_ ?_⟩
    · exact (le_symmDiff_sup_right a₁ a₂).trans
        (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_left))
    · exact (le_symmDiff_sup_right b₁ b₂).trans
        (sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right))
    · exact (le_symmDiff_sup_left a₁ a₂).trans
        (sup_le (le_sup_of_le_right le_sup_left) (le_sup_of_le_left le_sup_left))
    · exact (le_symmDiff_sup_left b₁ b₂).trans
        (sup_le (le_sup_of_le_right le_sup_right) (le_sup_of_le_left le_sup_right))
  rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq]
  have h1 := MeasureAlgebra.measure_mono hsub
  have h2 : ((a₁ ∆ a₂) ⊔ (b₁ ∆ b₂)).measure ≤ (a₁ ∆ a₂).measure + (b₁ ∆ b₂).measure :=
    le_self_add.trans (MeasureAlgebra.measure_sup_add_measure_inf (a₁ ∆ a₂) (b₁ ∆ b₂)).le
  have hf1 := measure_ne_top_measureAlgebra (a₁ ∆ a₂)
  have hf2 := measure_ne_top_measureAlgebra (b₁ ∆ b₂)
  rw [← ENNReal.toReal_add hf1 hf2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩) (h1.trans h2)

private lemma cauchySeq_eval_of_weakDist {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A)
    {T : ℕ → MeasureAlgebraAut μ}
    (hT : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, weakDist A (T m) (T n) < ε)
    (a : MeasureAlgebra μ) : CauchySeq (fun k ↦ T k a) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp (hA.closure_eq ▸ mem_univ a)
    (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := hT ((1 / 2 : ℝ) ^ (i + 1) * (ε / 3)) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hle : (1 / 2 : ℝ) ^ (i + 1) * dist (T m (A i)) (T n (A i)) ≤ weakDist A (T m) (T n) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dist_nonneg) (by positivity)).trans
      ((summable_weakDist A (T m) (T n)).le_tsum i
        (fun k _ ↦ weakDist_term_nonneg A (T m) (T n) k))
  have h2 : dist (T m (A i)) (T n (A i)) < ε / 3 :=
    lt_of_mul_lt_mul_left (hle.trans_lt (hN m hm n hn)) (by positivity)
  have h1 : dist (T m a) (T m (A i)) < ε / 3 := by rw [(T m).dist_apply]; exact hi
  have h3 : dist (T n (A i)) (T n a) < ε / 3 := by
    rw [(T n).dist_apply, dist_comm (A i) a]; exact hi
  calc dist (T m a) (T n a)
      ≤ dist (T m a) (T m (A i)) + dist (T m (A i)) (T n (A i)) + dist (T n (A i)) (T n a) :=
        dist_triangle4 _ _ _ _
    _ < ε := by linarith

/-- `(MeasureAlgebraAut μ, weakDist A)` is a complete metric space whenever `DenseRange A`. -/
theorem completeSpace_weakDistMetricSpace {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A) :
    @CompleteSpace (MeasureAlgebraAut μ) (weakDistMetricSpace hA).toUniformSpace := by
  classical
  let _ : MetricSpace (MeasureAlgebraAut μ) := weakDistMetricSpace hA
  refine Metric.complete_of_cauchySeq_tendsto fun T hT_cauchy ↦ ?_
  have hT_eps : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, weakDist A (T m) (T n) < ε :=
    Metric.cauchySeq_iff.mp hT_cauchy
  have hTinv_eps : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, weakDist A (T m)⁻¹ (T n)⁻¹ < ε := by
    simpa only [weakDist_inv_inv] using hT_eps
  choose F hF using fun a ↦ cauchySeq_tendsto_of_complete (cauchySeq_eval_of_weakDist hA hT_eps a)
  choose G hG using fun a ↦
    cauchySeq_tendsto_of_complete (cauchySeq_eval_of_weakDist hA hTinv_eps a)
  have hadj : ∀ a b : MeasureAlgebra μ, dist (F a) b = dist a (G b) := fun a b ↦ by
    have h1 := (hF a).dist (tendsto_const_nhds (x := b))
    have h2 := (tendsto_const_nhds (x := a)).dist (hG b)
    have heq : ∀ k : ℕ, dist (T k a) b = dist a ((T k)⁻¹ b) := fun k ↦ by
      calc dist (T k a) b = dist (T k a) (T k ((T k)⁻¹ b)) := by
            rw [MeasureAlgebraAut.apply_inv_apply]
        _ = dist a ((T k)⁻¹ b) := (T k).dist_apply _ _
    simp_rw [heq] at h1; exact tendsto_nhds_unique h1 h2
  have hGF : ∀ a : MeasureAlgebra μ, G (F a) = a := fun a ↦
    dist_eq_zero.mp (by rw [dist_comm, ← hadj, dist_self])
  have hFG : ∀ b : MeasureAlgebra μ, F (G b) = b := fun b ↦
    dist_eq_zero.mp (by rw [hadj, dist_self])
  have hF_meas : ∀ a : MeasureAlgebra μ, (F a).measure = a.measure := fun a ↦ by
    have hreal : (F a).measure.toReal = a.measure.toReal := by
      have h1 := (hF a).dist (tendsto_const_nhds (x := (⊥ : MeasureAlgebra μ)))
      have h2 : Tendsto (fun k ↦ dist (T k a) (⊥ : MeasureAlgebra μ)) atTop (𝓝 (dist a ⊥)) := by
        have heq : ∀ k : ℕ, dist (T k a) ⊥ = dist a ⊥ := fun k ↦ by
          rw [MeasureAlgebra.dist_eq, MeasureAlgebra.dist_eq, symmDiff_bot, symmDiff_bot,
            (T k).measure_apply]
        simp_rw [heq]; exact tendsto_const_nhds
      simpa only [MeasureAlgebra.dist_eq, symmDiff_bot] using tendsto_nhds_unique h1 h2
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top_measureAlgebra (F a))
      (measure_ne_top_measureAlgebra a)).mp hreal
  have hF_sup : ∀ a b : MeasureAlgebra μ, F (a ⊔ b) = F a ⊔ F b := fun a b ↦ by
    refine tendsto_nhds_unique (hF (a ⊔ b)) ?_
    simp_rw [fun k ↦ (T k).map_sup a b]
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ dist_sup_le_measureAlgebra' (T k a) (F a) (T k b) (F b)) ?_
    simpa only [add_zero] using
      (tendsto_iff_dist_tendsto_zero.mp (hF a)).add (tendsto_iff_dist_tendsto_zero.mp (hF b))
  let Φ : MeasureAlgebraAut μ :=
    { toOrderIso :=
        { toFun := F, invFun := G, left_inv := hGF, right_inv := hFG,
          map_rel_iff' := fun {a b} ↦ by
            change F a ≤ F b ↔ a ≤ b
            rw [← sup_eq_right, ← sup_eq_right, ← hF_sup]
            exact ⟨fun h ↦ by simpa only [hGF] using congrArg G h, fun h ↦ congrArg F h⟩ }
      measure_map := hF_meas }
  exact ⟨Φ, MeasureAlgebraAut.isInducing_coeFn.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hF)⟩

/-- `(MeasureAlgebraAut μ, weakDist A)` is a separable metric space whenever `DenseRange A`. -/
theorem separableSpace_weakDistMetricSpace {A : ℕ → MeasureAlgebra μ} (hA : DenseRange A) :
    @SeparableSpace (MeasureAlgebraAut μ)
      (weakDistMetricSpace hA).toUniformSpace.toTopologicalSpace := by
  have : SeparableSpace (MeasureAlgebra μ) := hA.separableSpace'
  rw [weakDist_topology_eq_weak]; exact inferInstance

/-- On any probability space admitting a strongly mixing invertible transformation `T` and an event
of measure strictly between `0` and `1`, `(MeasureAlgebraAut μ, wotDist A)` is NOT complete. -/
theorem not_completeSpace_wotDist_of_exists_mixing {A : ℕ → MeasureAlgebra μ}
    (hA : DenseRange A) (hE : ∃ a : MeasureAlgebra μ, a.measure.toReal ≠ 0 ∧ a.measure.toReal ≠ 1)
    (hmix : ∃ Φ : MeasureAlgebraAut μ, ∀ a b : MeasureAlgebra μ,
      Tendsto (fun n : ℕ ↦ ((Φ ^ n) a ⊓ b).measure.toReal) atTop
        (𝓝 (a.measure.toReal * b.measure.toReal))) :
    ¬ @CompleteSpace (MeasureAlgebraAut μ) (wotDistMetricSpace hA).toUniformSpace := by
  let _ : MetricSpace (MeasureAlgebraAut μ) := wotDistMetricSpace hA
  intro hcomp; obtain ⟨e, he0, he1⟩ := hE; obtain ⟨Φ, hΦ⟩ := hmix
  have htheta : Tendsto (fun n : ℕ ↦ wotDistTheta A (Φ ^ n)) atTop (𝓝 0) :=
    (tendsto_wotDistTheta_iff hA).mpr hΦ
  have hcauchy : CauchySeq (fun n : ℕ ↦ Φ ^ n) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htheta (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' : wotDistTheta A (Φ ^ m) < ε / 2 := by
      simpa only [Real.dist_0_eq_abs, abs_of_nonneg (wotDistTheta_nonneg A _)] using hN m hm
    have hn' : wotDistTheta A (Φ ^ n) < ε / 2 := by
      simpa only [Real.dist_0_eq_abs, abs_of_nonneg (wotDistTheta_nonneg A _)] using hN n hn
    change wotDist A (Φ ^ m) (Φ ^ n) < ε
    exact (wotDist_le_wotDistTheta_add A _ _).trans_lt (by linarith)
  obtain ⟨Ψ, hΨ⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hΨ_theta : wotDistTheta A Ψ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (wotDistTheta_nonneg A Ψ)
    have hwot_tend : Tendsto (fun n : ℕ ↦ wotDist A Ψ (Φ ^ n)) atTop (𝓝 0) :=
      (tendsto_iff_dist_tendsto_zero.mp hΨ).congr fun n ↦ wotDist_comm A (Φ ^ n) Ψ
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hwot_tend (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htheta (ε / 2) (half_pos hε)
    have h1 : wotDist A Ψ (Φ ^ max N₁ N₂) < ε / 2 := by
      simpa only [Real.dist_0_eq_abs, abs_of_nonneg (wotDist_nonneg A _ _)] using
        hN₁ (max N₁ N₂) (le_max_left _ _)
    have h2 : wotDistTheta A (Φ ^ max N₁ N₂) < ε / 2 := by
      simpa only [Real.dist_0_eq_abs, abs_of_nonneg (wotDistTheta_nonneg A _)] using
        hN₂ (max N₁ N₂) (le_max_right _ _)
    exact (wotDistTheta_le_add A Ψ (Φ ^ max N₁ N₂)).trans (by linarith)
  have hzero_const : Tendsto (fun _ : ℕ ↦ wotDistTheta A Ψ) atTop (𝓝 0) := by
    rw [hΨ_theta]; exact tendsto_const_nhds
  have heq : (Ψ e ⊓ Ψ e).measure.toReal = e.measure.toReal * (Ψ e).measure.toReal :=
    tendsto_nhds_unique tendsto_const_nhds ((tendsto_wotDistTheta_iff hA).mp hzero_const e (Ψ e))
  rw [inf_idem, Ψ.measure_apply] at heq
  have hmul : e.measure.toReal * (1 - e.measure.toReal) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).elim he0 (fun h ↦ he1 (by linarith))

/-- Concrete witness of non-completeness of `wotDist A` on the two-sided fair Bernoulli shift
`(ℤ → Bool, Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure)`. -/
theorem not_completeSpace_wotDist_bernoulli :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ uniformBoolMeasure
    ∀ (A : ℕ → MeasureAlgebra μ) (hA : DenseRange A),
      ¬ @CompleteSpace (MeasureAlgebraAut μ) (wotDistMetricSpace hA).toUniformSpace := by
  intro μ A hA; have _ : IsProbabilityMeasure μ := inferInstance
  refine not_completeSpace_wotDist_of_exists_mixing hA ?_ ?_
  · let E : Set (ℤ → Bool) := (fun x : ℤ → Bool ↦ x 0) ⁻¹' {true}
    have hE_meas : MeasurableSet E := measurable_pi_apply 0 (measurableSet_singleton true)
    refine ⟨MeasureAlgebra.mk μ E hE_meas, ?_⟩
    have hμE : μ E = (2 : ℝ≥0∞)⁻¹ := by
      rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton true),
        Measure.infinitePi_map_eval, uniformBoolMeasure_singleton]
    rw [MeasureAlgebra.measure_mk, hμE]; norm_num
  · let T : (ℤ → Bool) → (ℤ → Bool) := coordShift (fun k : ℤ ↦ k + 1)
    let S : (ℤ → Bool) → (ℤ → Bool) := coordShift (fun k : ℤ ↦ k + (-1))
    have hT_mp : MeasurePreserving T μ μ :=
      measurePreserving_coordShift_infinitePi uniformBoolMeasure (add_left_injective (1 : ℤ))
    have hS_mp : MeasurePreserving S μ μ :=
      measurePreserving_coordShift_infinitePi uniformBoolMeasure (add_left_injective (-1 : ℤ))
    have hST : S ∘ T =ᵐ[μ] id := EventuallyEq.of_eq (funext fun x ↦ funext fun k ↦ by
      change coordShift (fun k : ℤ ↦ k + (-1)) (coordShift (fun k : ℤ ↦ k + 1) x) k = x k
      rw [coordShift_apply, coordShift_apply, add_assoc]; exact congrArg x (by omega))
    have hTS : T ∘ S =ᵐ[μ] id := EventuallyEq.of_eq (funext fun x ↦ funext fun k ↦ by
      change coordShift (fun k : ℤ ↦ k + 1) (coordShift (fun k : ℤ ↦ k + (-1)) x) k = x k
      rw [coordShift_apply, coordShift_apply, add_assoc]; exact congrArg x (by omega))
    refine ⟨MeasureAlgebraAut.ofMeasurePreserving T S hT_mp hS_mp hST hTS, fun a b ↦ ?_⟩
    induction a using MeasureAlgebra.ind with | _ E hE =>
    induction b using MeasureAlgebra.ind with | _ F hF =>
    have hpow : ∀ n : ℕ, (MeasureAlgebraAut.ofMeasurePreserving T S hT_mp hS_mp hST hTS ^ n)
        (MeasureAlgebra.mk μ E hE) =
          MeasureAlgebra.mk μ (T^[n] ⁻¹' E) ((hT_mp.iterate n).measurable hE) := fun n ↦ by
      induction n with
      | zero => rw [pow_zero, MeasureAlgebraAut.one_apply]; rfl
      | succ n ih =>
        rw [pow_succ, MeasureAlgebraAut.mul_apply, ih, MeasureAlgebraAut.ofMeasurePreserving_apply]
        rfl
    have heq_seq : (fun n : ℕ ↦ ((MeasureAlgebraAut.ofMeasurePreserving T S hT_mp hS_mp hST hTS ^ n)
          (MeasureAlgebra.mk μ E hE) ⊓ MeasureAlgebra.mk μ F hF).measure.toReal) =
        fun n : ℕ ↦ μ.real (T^[n] ⁻¹' E ∩ F) * μ.real Set.univ := funext fun n ↦ by
      rw [hpow n, ← MeasureAlgebra.mk_inter, MeasureAlgebra.measure_mk, measureReal_def,
        probReal_univ, mul_one]
    rw [heq_seq, MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk, ← measureReal_def,
      ← measureReal_def]
    exact (isStronglyMixing_coordShift_add_infinitePi uniformBoolMeasure (a := (1 : ℤ))
      (fun n hn ↦ by simpa using hn)).tendsto_measureReal_inter hE hF

end CompletenessAndSeparability

end Papers.arxiv_2412_12352
