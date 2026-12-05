module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bikram Adhikary and Md Abu Talhamainuddin Ansary, "A Tunneling Method for Nonlinear Multi-objective
Optimization Problems", arXiv:2407.04436 (2025-10-03 revision; formatted for Annals of Mathematical
Sciences and Applications, 2026), https://arxiv.org/abs/2407.04436. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_04436.Algorithm
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Performance Profiles and Multi-Objective Quality Metrics

This module formalizes the Dolan–Moré performance profiles and the five multi-objective quality
indicators in Section 4 (lines 445–478) of Bikram Adhikary and Md Abu Talhamainuddin Ansary,
*A Tunneling Method for Nonlinear Multi-objective Optimization Problems* (`arXiv:2407.04436`,
`2025-10-03` revision `tunnel_amsa_final.tex`, formatted for *Annals of Mathematical Sciences and
Applications*, 2026):

- **Performance ratios and cumulative profiles** over both `ℝ`
  (`Papers.arxiv_2407_04436.performanceRatio`, `Papers.arxiv_2407_04436.performanceProfile`) and
  `ℝ≥0∞` (`Papers.arxiv_2407_04436.performanceRatioENNReal`,
  `Papers.arxiv_2407_04436.performanceProfileENNReal`), explicitly guarding `⊤` failure sentinels
  and zero denominators so failed or suboptimal runs are never misclassified via totalized division.
- **Purity metric** (`Papers.arxiv_2407_04436.purityMetric` in `ℝ≥0∞`), proving
  `1 ≤ purityMetric`, `purityMetric = ⊤ ↔ refFront ∩ solverFront = ∅`, and
  `purityMetric = 1 ↔ refFront.Nonempty ∧ refFront ⊆ solverFront`.
- **Front-level spread metrics** (`Papers.arxiv_2407_04436.sortedObjSeq`,
  `Papers.arxiv_2407_04436.augmentedObjVals`, `Papers.arxiv_2407_04436.orderedGaps`,
  `Papers.arxiv_2407_04436.frontObjGaps`, `Papers.arxiv_2407_04436.gammaSpread`,
  `Papers.arxiv_2407_04436.deltaSpreadCoord`, `Papers.arxiv_2407_04436.deltaSpread`), sorting each
  solver's approximate front in every objective coordinate, adjoining the pooled multi-solver
  extreme minimum and maximum, and proving nonnegativity and the exact zero-spread uniformity
  characterization (`Papers.arxiv_2407_04436.deltaSpreadCoord_eq_zero_iff`).
- **Monte Carlo hypervolume and inverse hypervolume**
  (`Papers.arxiv_2407_04436.dominatedSampleIndices`, `Papers.arxiv_2407_04436.mcHypervolume`,
  `Papers.arxiv_2407_04436.invMcHypervolume`) over genuine approximate Pareto fronts
  `Finset (Fin m → ℝ)` and sample sequences in objective space, proving invariance under
  `filterNondominated`, front-dominance monotonicity, and `[0, 1]` bounds, together with the
  **function-evaluation efficiency metric** (`Papers.arxiv_2407_04436.funcEvalMetric`).

## Main declarations

- `Papers.arxiv_2407_04436.performanceRatio`, `Papers.arxiv_2407_04436.performanceProfile`,
  `Papers.arxiv_2407_04436.performanceRatioENNReal`,
  `Papers.arxiv_2407_04436.performanceProfileENNReal`,
  `Papers.arxiv_2407_04436.one_le_performanceRatio`,
  `Papers.arxiv_2407_04436.one_le_performanceRatioENNReal`,
  `Papers.arxiv_2407_04436.performanceRatioENNReal_eq_top_iff`,
  `Papers.arxiv_2407_04436.performanceProfile_nonneg`,
  `Papers.arxiv_2407_04436.performanceProfile_le_one`,
  `Papers.arxiv_2407_04436.performanceProfile_mono`,
  `Papers.arxiv_2407_04436.performanceProfileENNReal_mono`,
  `Papers.arxiv_2407_04436.performanceProfileENNReal_eq_zero_of_forall_top`.
- `Papers.arxiv_2407_04436.purityMetric`, `Papers.arxiv_2407_04436.one_le_purityMetric`,
  `Papers.arxiv_2407_04436.purityMetric_eq_top_iff`,
  `Papers.arxiv_2407_04436.purityMetric_eq_one_iff`.
- `Papers.arxiv_2407_04436.sortedObjSeq`, `Papers.arxiv_2407_04436.augmentedObjVals`,
  `Papers.arxiv_2407_04436.orderedGaps`, `Papers.arxiv_2407_04436.frontObjGaps`,
  `Papers.arxiv_2407_04436.gammaSpread`, `Papers.arxiv_2407_04436.deltaSpreadCoord`,
  `Papers.arxiv_2407_04436.deltaSpread`, `Papers.arxiv_2407_04436.gammaSpread_nonneg`,
  `Papers.arxiv_2407_04436.deltaSpread_nonneg`,
  `Papers.arxiv_2407_04436.deltaSpreadCoord_eq_zero_iff`.
- `Papers.arxiv_2407_04436.dominatedSampleIndices`, `Papers.arxiv_2407_04436.mcHypervolume`,
  `Papers.arxiv_2407_04436.invMcHypervolume`,
  `Papers.arxiv_2407_04436.mcHypervolume_filterNondominated`,
  `Papers.arxiv_2407_04436.mcHypervolume_mono_front`,
  `Papers.arxiv_2407_04436.mcHypervolume_mem_Icc`, `Papers.arxiv_2407_04436.funcEvalMetric`,
  `Papers.arxiv_2407_04436.funcEvalMetric_eq_top_iff`.

## Source correspondence

Anchored to `tunnel_amsa_final.tex` (Section 4, lines 445–478):

- Performance ratios and cumulative profiles (lines 447–453):
  `Papers.arxiv_2407_04436.performanceRatio`, `Papers.arxiv_2407_04436.performanceProfile`,
  `Papers.arxiv_2407_04436.performanceRatioENNReal`,
  `Papers.arxiv_2407_04436.performanceProfileENNReal`.
- Purity metric (lines 454–458): `Papers.arxiv_2407_04436.purityMetric`,
  `Papers.arxiv_2407_04436.one_le_purityMetric`, `Papers.arxiv_2407_04436.purityMetric_eq_top_iff`,
  `Papers.arxiv_2407_04436.purityMetric_eq_one_iff`.
- `Γ`-spread and `Δ`-spread metrics (lines 459–466): `Papers.arxiv_2407_04436.sortedObjSeq`,
  `Papers.arxiv_2407_04436.augmentedObjVals`, `Papers.arxiv_2407_04436.orderedGaps`,
  `Papers.arxiv_2407_04436.frontObjGaps`, `Papers.arxiv_2407_04436.gammaSpread`,
  `Papers.arxiv_2407_04436.deltaSpreadCoord`, `Papers.arxiv_2407_04436.deltaSpread`,
  `Papers.arxiv_2407_04436.gammaSpread_nonneg`, `Papers.arxiv_2407_04436.deltaSpread_nonneg`,
  `Papers.arxiv_2407_04436.deltaSpreadCoord_eq_zero_iff`.
- Monte Carlo hypervolume and inverse hypervolume (lines 467–468):
  `Papers.arxiv_2407_04436.dominatedSampleIndices`, `Papers.arxiv_2407_04436.mcHypervolume`,
  `Papers.arxiv_2407_04436.invMcHypervolume`,
  `Papers.arxiv_2407_04436.mcHypervolume_filterNondominated`,
  `Papers.arxiv_2407_04436.mcHypervolume_mono_front`,
  `Papers.arxiv_2407_04436.mcHypervolume_mem_Icc`.
- Function-evaluation efficiency metric (lines 469–477): `Papers.arxiv_2407_04436.funcEvalMetric`,
  `Papers.arxiv_2407_04436.funcEvalMetric_eq_top_iff`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2407_04436

section PerformanceMetrics

/-- Extended-nonnegative performance ratio `metric p s / min_{s' ∈ solvers} metric p s'` in `ℝ≥0∞`
for a real-valued metric on a nonempty solver set `solvers`, explicitly guarding zero or
nonpositive denominators: returns `ENNReal.ofReal (metric p s / mBest)` when `0 < mBest`, `1` when
`mBest = 0 ∧ metric p s = 0`, and `⊤` otherwise. -/
noncomputable def performanceRatio {ι σ : Type*} (solvers : Finset σ) (hS : solvers.Nonempty)
    (metric : ι → σ → ℝ) (p : ι) (s : σ) : ℝ≥0∞ :=
  let mBest := solvers.inf' hS (fun s' ↦ metric p s')
  if 0 < mBest then ENNReal.ofReal (metric p s / mBest)
  else if mBest = 0 ∧ metric p s = 0 then 1
  else ⊤

/-- Definitional unfolding of `Papers.arxiv_2407_04436.performanceRatio`. -/
theorem performanceRatio_def {ι σ : Type*} (solvers : Finset σ) (hS : solvers.Nonempty)
    (metric : ι → σ → ℝ) (p : ι) (s : σ) :
    performanceRatio solvers hS metric p s =
      let mBest := solvers.inf' hS (fun s' ↦ metric p s')
      if 0 < mBest then ENNReal.ofReal (metric p s / mBest)
      else if mBest = 0 ∧ metric p s = 0 then 1
      else ⊤ := rfl

/-- When all solver measurements on problem `p` are strictly positive, `performanceRatio` coincides
with `ENNReal.ofReal (metric p s / min_{s' ∈ solvers} metric p s')`. -/
theorem performanceRatio_eq_ofReal_div_of_pos {ι σ : Type*} {solvers : Finset σ}
    (hS : solvers.Nonempty) {metric : ι → σ → ℝ} {p : ι} {s : σ}
    (hpos : ∀ s' ∈ solvers, 0 < metric p s') :
    performanceRatio solvers hS metric p s =
      ENNReal.ofReal (metric p s / solvers.inf' hS (fun s' ↦ metric p s')) := by
  unfold performanceRatio
  have hmin : 0 < solvers.inf' hS (fun s' ↦ metric p s') := (Finset.lt_inf'_iff hS).mpr hpos
  simp [hmin]

/-- For every `s ∈ solvers`, `1 ≤ performanceRatio solvers hS metric p s` unconditionally (no
totalized `x / 0 = 0` artifact occurs even when `min_{s'} metric p s' = 0`). -/
theorem one_le_performanceRatio {ι σ : Type*} {solvers : Finset σ} (hS : solvers.Nonempty)
    {metric : ι → σ → ℝ} {p : ι} {s : σ} (hs : s ∈ solvers) :
    1 ≤ performanceRatio solvers hS metric p s := by
  unfold performanceRatio
  dsimp only
  split_ifs with hpos hzero
  · rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [one_le_div hpos]
    exact Finset.inf'_le (fun s' ↦ metric p s') hs
  · exact le_rfl
  · exact le_top

/-- If the best solver achieves `0` on problem `p` while solver `s` has `0 < metric p s`,
`performanceRatio` evaluates to `⊤` (rather than totalized `0`). -/
theorem performanceRatio_eq_top_of_best_zero_of_pos {ι σ : Type*} {solvers : Finset σ}
    (hS : solvers.Nonempty) {metric : ι → σ → ℝ} {p : ι} {s : σ}
    (hbest0 : solvers.inf' hS (fun s' ↦ metric p s') = 0) (hps : 0 < metric p s) :
    performanceRatio solvers hS metric p s = ⊤ := by
  unfold performanceRatio
  dsimp only
  rw [hbest0]
  simp [hps.ne']

/-- Cumulative performance profile `|{p ∈ probs : performanceRatio ≤ ENNReal.ofReal τ}| / |probs|`
at a finite threshold `τ : ℝ` over a finite test-problem suite `probs`. Using `ENNReal.ofReal τ`
ensures `⊤`-valued ratios are never counted as solved for any real threshold `τ`. -/
noncomputable def performanceProfile {ι σ : Type*} (probs : Finset ι) (solvers : Finset σ)
    (hS : solvers.Nonempty) (metric : ι → σ → ℝ) (s : σ) (τ : ℝ) : ℝ := by
  classical
  exact ((probs.filter fun p ↦
      performanceRatio solvers hS metric p s ≤ ENNReal.ofReal τ).card : ℝ) /
    (probs.card : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.performanceProfile`. -/
theorem performanceProfile_def {ι σ : Type*} (probs : Finset ι) (solvers : Finset σ)
    (hS : solvers.Nonempty) (metric : ι → σ → ℝ) (s : σ) (τ : ℝ) :
    performanceProfile probs solvers hS metric s τ = by
      classical
      exact ((probs.filter fun p ↦
          performanceRatio solvers hS metric p s ≤ ENNReal.ofReal τ).card : ℝ) /
        (probs.card : ℝ) := rfl

/-- Nonnegativity of `Papers.arxiv_2407_04436.performanceProfile`. -/
theorem performanceProfile_nonneg {ι σ : Type*} (probs : Finset ι) (solvers : Finset σ)
    (hS : solvers.Nonempty) (metric : ι → σ → ℝ) (s : σ) (τ : ℝ) :
    0 ≤ performanceProfile probs solvers hS metric s τ := by
  classical
  unfold performanceProfile
  positivity

/-- Upper bound `performanceProfile ≤ 1` on a nonempty problem suite `probs`. -/
theorem performanceProfile_le_one {ι σ : Type*} {probs : Finset ι} (hP : probs.Nonempty)
    (solvers : Finset σ) (hS : solvers.Nonempty) (metric : ι → σ → ℝ) (s : σ) (τ : ℝ) :
    performanceProfile probs solvers hS metric s τ ≤ 1 := by
  classical
  unfold performanceProfile
  have hpos : (0 : ℝ) < (probs.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_filter_le probs _

/-- Monotonicity of `Papers.arxiv_2407_04436.performanceProfile` in the threshold `τ`. -/
theorem performanceProfile_mono {ι σ : Type*} (probs : Finset ι) (solvers : Finset σ)
    (hS : solvers.Nonempty) (metric : ι → σ → ℝ) (s : σ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    performanceProfile probs solvers hS metric s τ₁ ≤
      performanceProfile probs solvers hS metric s τ₂ := by
  classical
  unfold performanceProfile
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (probs.filter fun p ↦
        performanceRatio solvers hS metric p s ≤ ENNReal.ofReal τ₁) ⊆
      probs.filter fun p ↦
        performanceRatio solvers hS metric p s ≤ ENNReal.ofReal τ₂ := fun p hp ↦ by
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.trans (ENNReal.ofReal_le_ofReal hτ)⟩
  exact_mod_cast Finset.card_le_card hsub

/-- For `s ∈ solvers` and any threshold `τ < 1`, `performanceProfile = 0` because every ratio is
at least `1`. -/
theorem performanceProfile_eq_zero_of_lt_one {ι σ : Type*} (probs : Finset ι)
    {solvers : Finset σ} (hS : solvers.Nonempty) (metric : ι → σ → ℝ) {s : σ} (hs : s ∈ solvers)
    {τ : ℝ} (hτ : τ < 1) :
    performanceProfile probs solvers hS metric s τ = 0 := by
  classical
  unfold performanceProfile
  have hemp : (probs.filter fun p ↦
      performanceRatio solvers hS metric p s ≤ ENNReal.ofReal τ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hle
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal τ := (one_le_performanceRatio hS hs).trans hle
    rcases le_or_gt τ 0 with hτ0 | hτ0
    · rw [ENNReal.ofReal_of_nonpos hτ0] at h1
      exact not_le.mpr zero_lt_one h1
    · rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hτ0.le] at h1
      linarith
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- On a nonempty problem suite `probs`, `performanceProfile = 1` whenever every problem's
performance ratio for solver `s` is at most `ENNReal.ofReal τ`. -/
theorem performanceProfile_eq_one_of_forall_le {ι σ : Type*} {probs : Finset ι}
    (hP : probs.Nonempty) (solvers : Finset σ) (hS : solvers.Nonempty) (metric : ι → σ → ℝ)
    (s : σ) {τ : ℝ}
    (hall : ∀ p ∈ probs, performanceRatio solvers hS metric p s ≤ ENNReal.ofReal τ) :
    performanceProfile probs solvers hS metric s τ = 1 := by
  classical
  unfold performanceProfile
  rw [Finset.filter_true_of_mem hall]
  have hne : (probs.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hP.card_pos.ne'
  exact div_self hne

/-- Extended-nonnegative performance ratio in `ℝ≥0∞` for `ℝ≥0∞`-valued metrics (such as
`purityMetric`, `invMcHypervolume`, and `funcEvalMetric`), explicitly guarding `metric p s = ⊤`
(returning `⊤` even if all solvers fail on problem `p`, avoiding `⊤ / ⊤ = 0`) and `mBest = 0`
(returning `1` if `metric p s = 0` and `⊤` otherwise). -/
noncomputable def performanceRatioENNReal {ι σ : Type*} (solvers : Finset σ)
    (hS : solvers.Nonempty) (metric : ι → σ → ℝ≥0∞) (p : ι) (s : σ) : ℝ≥0∞ :=
  let mBest := solvers.inf' hS (fun s' ↦ metric p s')
  if metric p s = ⊤ then ⊤
  else if mBest = 0 then (if metric p s = 0 then 1 else ⊤)
  else metric p s / mBest

/-- Definitional unfolding of `Papers.arxiv_2407_04436.performanceRatioENNReal`. -/
theorem performanceRatioENNReal_def {ι σ : Type*} (solvers : Finset σ)
    (hS : solvers.Nonempty) (metric : ι → σ → ℝ≥0∞) (p : ι) (s : σ) :
    performanceRatioENNReal solvers hS metric p s =
      let mBest := solvers.inf' hS (fun s' ↦ metric p s')
      if metric p s = ⊤ then ⊤
      else if mBest = 0 then (if metric p s = 0 then 1 else ⊤)
      else metric p s / mBest := rfl

/-- For every `s ∈ solvers`, `1 ≤ performanceRatioENNReal solvers hS metric p s`. -/
theorem one_le_performanceRatioENNReal {ι σ : Type*} {solvers : Finset σ} (hS : solvers.Nonempty)
    {metric : ι → σ → ℝ≥0∞} {p : ι} {s : σ} (hs : s ∈ solvers) :
    1 ≤ performanceRatioENNReal solvers hS metric p s := by
  unfold performanceRatioENNReal
  dsimp only
  split_ifs with htop h0 hps0
  · exact le_top
  · exact le_rfl
  · exact le_top
  · have hmBest_le : solvers.inf' hS (fun s' ↦ metric p s') ≤ metric p s :=
      Finset.inf'_le (fun s' ↦ metric p s') hs
    have hmBest_top : solvers.inf' hS (fun s' ↦ metric p s') ≠ ⊤ :=
      ne_top_of_le_ne_top htop hmBest_le
    rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl hmBest_top), one_mul]
    exact hmBest_le

/-- Characterization of infinite performance ratio in `ℝ≥0∞`: `performanceRatioENNReal = ⊤` iff
either `metric p s = ⊤` (solver `s` failed) or the best solver achieved `0` while `metric p s ≠ 0`.
In particular, when all solvers fail (`metric p s' = ⊤`), every solver's ratio is `⊤`. -/
@[simp, grind =]
theorem performanceRatioENNReal_eq_top_iff {ι σ : Type*} {solvers : Finset σ}
    (hS : solvers.Nonempty) {metric : ι → σ → ℝ≥0∞} {p : ι} {s : σ} :
    performanceRatioENNReal solvers hS metric p s = ⊤ ↔
      metric p s = ⊤ ∨ (solvers.inf' hS (fun s' ↦ metric p s') = 0 ∧ metric p s ≠ 0) := by
  unfold performanceRatioENNReal
  dsimp only
  split_ifs with htop h0 hps0
  · simp [htop]
  · simp [h0, hps0]
  · simp [h0, hps0]
  · constructor
    · intro hdiv
      exfalso
      exact ENNReal.div_ne_top htop h0 hdiv
    · rintro (ht | ⟨hz, _⟩)
      · exact absurd ht htop
      · exact absurd hz h0

/-- Cumulative performance profile
`|{p ∈ probs : performanceRatioENNReal ≤ ENNReal.ofReal τ}| / |probs|` at a finite threshold
`τ : ℝ` for an `ℝ≥0∞`-valued metric (such as `purityMetric`, `invMcHypervolume`, or
`funcEvalMetric`). Failed runs (`performanceRatioENNReal = ⊤`) are never counted as solved for any
real threshold `τ`. -/
noncomputable def performanceProfileENNReal {ι σ : Type*} (probs : Finset ι) (solvers : Finset σ)
    (hS : solvers.Nonempty) (metric : ι → σ → ℝ≥0∞) (s : σ) (τ : ℝ) : ℝ := by
  classical
  exact ((probs.filter fun p ↦
      performanceRatioENNReal solvers hS metric p s ≤ ENNReal.ofReal τ).card : ℝ) /
    (probs.card : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.performanceProfileENNReal`. -/
theorem performanceProfileENNReal_def {ι σ : Type*} (probs : Finset ι) (solvers : Finset σ)
    (hS : solvers.Nonempty) (metric : ι → σ → ℝ≥0∞) (s : σ) (τ : ℝ) :
    performanceProfileENNReal probs solvers hS metric s τ = by
      classical
      exact ((probs.filter fun p ↦
          performanceRatioENNReal solvers hS metric p s ≤ ENNReal.ofReal τ).card : ℝ) /
        (probs.card : ℝ) := rfl

/-- Monotonicity of `performanceProfileENNReal` in the real threshold `τ`. -/
theorem performanceProfileENNReal_mono {ι σ : Type*} (probs : Finset ι) (solvers : Finset σ)
    (hS : solvers.Nonempty) (metric : ι → σ → ℝ≥0∞) (s : σ) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) :
    performanceProfileENNReal probs solvers hS metric s τ₁ ≤
      performanceProfileENNReal probs solvers hS metric s τ₂ := by
  classical
  unfold performanceProfileENNReal
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (probs.filter fun p ↦
        performanceRatioENNReal solvers hS metric p s ≤ ENNReal.ofReal τ₁) ⊆
      probs.filter fun p ↦
        performanceRatioENNReal solvers hS metric p s ≤ ENNReal.ofReal τ₂ := fun p hp ↦ by
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.trans (ENNReal.ofReal_le_ofReal hτ)⟩
  exact_mod_cast Finset.card_le_card hsub

/-- When solver `s` fails (`metric p s = ⊤`) on every problem `p ∈ probs`, its cumulative
performance profile `performanceProfileENNReal` is identically `0` for every real threshold `τ`. -/
theorem performanceProfileENNReal_eq_zero_of_forall_top {ι σ : Type*} {probs : Finset ι}
    (solvers : Finset σ) (hS : solvers.Nonempty) {metric : ι → σ → ℝ≥0∞} {s : σ} (τ : ℝ)
    (htop : ∀ p ∈ probs, metric p s = ⊤) :
    performanceProfileENNReal probs solvers hS metric s τ = 0 := by
  classical
  unfold performanceProfileENNReal
  have hemp : (probs.filter fun p ↦
      performanceRatioENNReal solvers hS metric p s ≤ ENNReal.ofReal τ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp hle
    have hr : performanceRatioENNReal solvers hS metric p s = ⊤ :=
      (performanceRatioENNReal_eq_top_iff hS).mpr (Or.inl (htop p hp))
    rw [hr, top_le_iff] at hle
    exact ENNReal.ofReal_ne_top hle
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Purity metric `|refFront| / |refFront ∩ solverFront|` in `ℝ≥0∞`, taking value `⊤` when
`refFront ∩ solverFront = ∅`. -/
noncomputable def purityMetric {α : Type*} [DecidableEq α] (refFront solverFront : Finset α) :
    ℝ≥0∞ :=
  if (refFront ∩ solverFront).card = 0 then ⊤
  else (refFront.card : ℝ≥0∞) / ((refFront ∩ solverFront).card : ℝ≥0∞)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.purityMetric`. -/
theorem purityMetric_def {α : Type*} [DecidableEq α] (refFront solverFront : Finset α) :
    purityMetric refFront solverFront =
      if (refFront ∩ solverFront).card = 0 then ⊤
      else (refFront.card : ℝ≥0∞) / ((refFront ∩ solverFront).card : ℝ≥0∞) := rfl

/-- `purityMetric refFront solverFront = ⊤` iff `refFront ∩ solverFront = ∅`. -/
@[simp, grind =]
theorem purityMetric_eq_top_iff {α : Type*} [DecidableEq α] {refFront solverFront : Finset α} :
    purityMetric refFront solverFront = ⊤ ↔ refFront ∩ solverFront = ∅ := by
  unfold purityMetric
  split_ifs with h0
  · simp [Finset.card_eq_zero.mp h0]
  · constructor
    · intro htop
      exfalso
      have hne : ((refFront ∩ solverFront).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0
      have hfin : (refFront.card : ℝ≥0∞) / ((refFront ∩ solverFront).card : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hne
      exact hfin htop
    · intro hemp
      exact absurd (Finset.card_eq_zero.mpr hemp) h0

/-- The purity metric is always at least `1` (`|refFront ∩ solverFront| ≤ |refFront|`). -/
theorem one_le_purityMetric {α : Type*} [DecidableEq α] (refFront solverFront : Finset α) :
    1 ≤ purityMetric refFront solverFront := by
  unfold purityMetric
  split_ifs with h0
  · exact le_top
  · have hpos : (0 : ℝ≥0∞) < ((refFront ∩ solverFront).card : ℝ≥0∞) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    have hle : ((refFront ∩ solverFront).card : ℝ≥0∞) ≤ (refFront.card : ℝ≥0∞) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_left
    rw [ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact hle

/-- Equality `purityMetric refFront solverFront = 1` holds iff `refFront` is nonempty and
`refFront ⊆ solverFront`. -/
theorem purityMetric_eq_one_iff {α : Type*} [DecidableEq α] {refFront solverFront : Finset α} :
    purityMetric refFront solverFront = 1 ↔ refFront.Nonempty ∧ refFront ⊆ solverFront := by
  unfold purityMetric
  split_ifs with h0
  · constructor
    · intro h; exact absurd h ENNReal.top_ne_one
    · rintro ⟨hne, hsub⟩
      have hinter : refFront ∩ solverFront = refFront := Finset.inter_eq_left.mpr hsub
      rw [hinter] at h0
      exact absurd (Finset.card_eq_zero.mp h0) hne.ne_empty
  · have hpos : (0 : ℝ≥0∞) < ((refFront ∩ solverFront).card : ℝ≥0∞) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    have hfin : ((refFront ∩ solverFront).card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.div_eq_one_iff hpos.ne' hfin, Nat.cast_inj]
    constructor
    · intro hcard
      have heq : refFront ∩ solverFront = refFront :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard.le
      have hne : refFront.Nonempty := by
        rw [← heq]
        exact Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
      exact ⟨hne, Finset.inter_eq_left.mp heq⟩
    · rintro ⟨_, hsub⟩
      rw [Finset.inter_eq_left.mpr hsub]

/-- Non-decreasingly sorted sequence of the `j`-th objective values across a finite approximate
front `F : Finset (Fin m → ℝ)`, indexed by `Fin F.card`. -/
noncomputable def sortedObjSeq {m : ℕ} (F : Finset (Fin m → ℝ)) (j : Fin m) : Fin F.card → ℝ :=
  (fun i : Fin F.card ↦ (F.equivFin.symm i : Fin m → ℝ) j) ∘
    Tuple.sort (fun i : Fin F.card ↦ (F.equivFin.symm i : Fin m → ℝ) j)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.sortedObjSeq`. -/
theorem sortedObjSeq_def {m : ℕ} (F : Finset (Fin m → ℝ)) (j : Fin m) :
    sortedObjSeq F j =
      ((fun i : Fin F.card ↦ (F.equivFin.symm i : Fin m → ℝ) j) ∘
        Tuple.sort (fun i : Fin F.card ↦ (F.equivFin.symm i : Fin m → ℝ) j)) := rfl

/-- `sortedObjSeq F j` is monotone non-decreasing (`f_j(x^1) ≤ ⋯ ≤ f_j(x^N)`). -/
theorem sortedObjSeq_mono {m : ℕ} (F : Finset (Fin m → ℝ)) (j : Fin m) :
    Monotone (sortedObjSeq F j) := by
  rw [sortedObjSeq_def]
  exact Tuple.monotone_sort (fun i : Fin F.card ↦ (F.equivFin.symm i : Fin m → ℝ) j)

/-- Every entry of `sortedObjSeq F j` is the `j`-th coordinate of a member of `F`. -/
theorem sortedObjSeq_mem {m : ℕ} (F : Finset (Fin m → ℝ)) (j : Fin m) (i : Fin F.card) :
    ∃ x ∈ F, x j = sortedObjSeq F j i := by
  let raw : Fin F.card → ℝ := fun r ↦ (F.equivFin.symm r : Fin m → ℝ) j
  exact ⟨(F.equivFin.symm (Tuple.sort raw i) : Fin m → ℝ), (F.equivFin.symm _).2, rfl⟩

/-- Every element `x ∈ F` has its `j`-th coordinate realized in `sortedObjSeq F j`. -/
theorem exists_sortedObjSeq_eq {m : ℕ} (F : Finset (Fin m → ℝ)) (j : Fin m) {x : Fin m → ℝ}
    (hx : x ∈ F) : ∃ i : Fin F.card, sortedObjSeq F j i = x j := by
  let idx : Fin F.card := F.equivFin ⟨x, hx⟩
  let raw : Fin F.card → ℝ := fun r ↦ (F.equivFin.symm r : Fin m → ℝ) j
  refine ⟨(Tuple.sort raw).symm idx, ?_⟩
  change raw (Tuple.sort raw ((Tuple.sort raw).symm idx)) = x j
  rw [Equiv.apply_symm_apply]
  simp [raw, idx]

/-- Augmented `(N + 2)`-element sequence of `j`-th objective values for solver `s`, placing the
pooled minimum `min_{x ∈ ⋃_{s'} F_{p,s'}} x_j` at index `0`, the `N = |approxFront s|` sorted
objective values of `approxFront s` at indices `1, ..., N`, and the pooled maximum
`max_{x ∈ ⋃_{s'} F_{p,s'}} x_j` at index `N + 1`. -/
noncomputable def augmentedObjVals {m : ℕ} {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ))
    (hPool : (pooledFront solvers approxFront).Nonempty)
    (s : σ) (j : Fin m) (i : Fin ((approxFront s).card + 2)) : ℝ :=
  let pool := pooledFront solvers approxFront
  if i.1 = 0 then pool.inf' hPool fun x ↦ x j
  else if hN : i.1 - 1 < (approxFront s).card then
    sortedObjSeq (approxFront s) j ⟨i.1 - 1, hN⟩
  else pool.sup' hPool fun x ↦ x j

/-- Definitional unfolding of `Papers.arxiv_2407_04436.augmentedObjVals`. -/
theorem augmentedObjVals_def {m : ℕ} {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ))
    (hPool : (pooledFront solvers approxFront).Nonempty)
    (s : σ) (j : Fin m) (i : Fin ((approxFront s).card + 2)) :
    augmentedObjVals solvers approxFront hPool s j i =
      let pool := pooledFront solvers approxFront
      if i.1 = 0 then pool.inf' hPool fun x ↦ x j
      else if hN : i.1 - 1 < (approxFront s).card then
        sortedObjSeq (approxFront s) j ⟨i.1 - 1, hN⟩
      else pool.sup' hPool fun x ↦ x j := rfl

/-- Left extreme value of `Papers.arxiv_2407_04436.augmentedObjVals` at index `0`. -/
@[simp, grind =]
theorem augmentedObjVals_zero {m : ℕ} {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ))
    (hPool : (pooledFront solvers approxFront).Nonempty) (s : σ) (j : Fin m) :
    augmentedObjVals solvers approxFront hPool s j 0 =
      (pooledFront solvers approxFront).inf' hPool fun x ↦ x j := by
  simp [augmentedObjVals]

/-- Right extreme value of `Papers.arxiv_2407_04436.augmentedObjVals` at `Fin.last (N + 1)`. -/
@[simp, grind =]
theorem augmentedObjVals_last {m : ℕ} {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ))
    (hPool : (pooledFront solvers approxFront).Nonempty) (s : σ) (j : Fin m) :
    augmentedObjVals solvers approxFront hPool s j (Fin.last ((approxFront s).card + 1)) =
      (pooledFront solvers approxFront).sup' hPool fun x ↦ x j := by
  simp [augmentedObjVals]

/-- For every solver `s ∈ solvers` and objective `j : Fin m`, `augmentedObjVals` is monotone
non-decreasing across all `N + 2` indices (`f_j(x^0) ≤ f_j(x^1) ≤ ⋯ ≤ f_j(x^N) ≤ f_j(x^{N+1})`). -/
theorem augmentedObjVals_mono {m : ℕ} {σ : Type*} {solvers : Finset σ}
    {approxFront : σ → Finset (Fin m → ℝ)}
    (hPool : (pooledFront solvers approxFront).Nonempty)
    {s : σ} (hs : s ∈ solvers) (j : Fin m) :
    Monotone (augmentedObjVals solvers approxFront hPool s j) := by
  intro a b hab
  have hle : a.1 ≤ b.1 := hab
  dsimp [augmentedObjVals]
  have hmem_pool : ∀ idx : Fin (approxFront s).card,
      ∃ x ∈ pooledFront solvers approxFront, x j = sortedObjSeq (approxFront s) j idx :=
    fun idx ↦ by
      obtain ⟨x, hx, hxj⟩ := sortedObjSeq_mem (approxFront s) j idx
      exact ⟨x, mem_pooledFront_iff.mpr ⟨s, hs, hx⟩, hxj⟩
  have hfMin_le_fMax :
      ((pooledFront solvers approxFront).inf' hPool fun x ↦ x j) ≤
        (pooledFront solvers approxFront).sup' hPool fun x ↦ x j := by
    obtain ⟨x0, hx0⟩ := hPool
    exact (Finset.inf'_le (fun x ↦ x j) hx0).trans (Finset.le_sup' (fun x ↦ x j) hx0)
  by_cases ha0 : a.1 = 0
  · simp only [ha0, ↓reduceIte]
    by_cases hb0 : b.1 = 0
    · simp only [hb0, ↓reduceIte, le_rfl]
    · simp only [hb0, ↓reduceIte]
      split_ifs with hbN
      · obtain ⟨x, hx, hxj⟩ := hmem_pool ⟨b.1 - 1, hbN⟩
        rw [← hxj]
        exact Finset.inf'_le (fun y ↦ y j) hx
      · exact hfMin_le_fMax
  · have hb0 : b.1 ≠ 0 := by omega
    simp only [ha0, hb0, ↓reduceIte]
    split_ifs with haN hbN hbN2
    · have hidx : (⟨a.1 - 1, haN⟩ : Fin (approxFront s).card) ≤ ⟨b.1 - 1, hbN⟩ := by
        change a.1 - 1 ≤ b.1 - 1
        omega
      exact sortedObjSeq_mono (approxFront s) j hidx
    · obtain ⟨x, hx, hxj⟩ := hmem_pool ⟨a.1 - 1, haN⟩
      rw [← hxj]
      exact Finset.le_sup' (fun y ↦ y j) hx
    · omega
    · exact le_rfl

/-- Consecutive gap differences `vals (i + 1) - vals i` for `N + 2` ordered objective values
(comprising the extreme lower value `vals 0`, `N` sorted front values, and the extreme upper value
`vals (N + 1)`). -/
def orderedGaps {N : ℕ} (vals : Fin (N + 2) → ℝ) (i : Fin (N + 1)) : ℝ :=
  vals i.succ - vals i.castSucc

/-- Definitional unfolding of `Papers.arxiv_2407_04436.orderedGaps`. -/
theorem orderedGaps_def {N : ℕ} (vals : Fin (N + 2) → ℝ) (i : Fin (N + 1)) :
    orderedGaps vals i = vals i.succ - vals i.castSucc := rfl

/-- Evaluation of `Papers.arxiv_2407_04436.orderedGaps`. -/
@[simp, grind =]
theorem orderedGaps_apply {N : ℕ} (vals : Fin (N + 2) → ℝ) (i : Fin (N + 1)) :
    orderedGaps vals i = vals i.succ - vals i.castSucc := rfl

/-- When `vals` is monotone non-decreasing, all `orderedGaps vals i` are nonnegative. -/
theorem orderedGaps_nonneg {N : ℕ} {vals : Fin (N + 2) → ℝ} (hmono : Monotone vals)
    (i : Fin (N + 1)) : 0 ≤ orderedGaps vals i :=
  sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i))

/-- Telescoping sum of `Papers.arxiv_2407_04436.orderedGaps`: `∑_{i=0}^N (vals (i + 1) - vals i) =
vals (N + 1) - vals 0`. -/
theorem sum_orderedGaps {N : ℕ} (vals : Fin (N + 2) → ℝ) :
    ∑ i : Fin (N + 1), orderedGaps vals i = vals (Fin.last (N + 1)) - vals 0 := by
  induction N with
  | zero =>
    simp [orderedGaps]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i : Fin (n + 2) ↦ vals i.castSucc)
    have hcongr : ∑ i : Fin (n + 1), orderedGaps vals i.castSucc =
        ∑ i : Fin (n + 1), orderedGaps (fun j : Fin (n + 2) ↦ vals j.castSucc) i :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hcongr, hprev]
    dsimp [orderedGaps]
    ring

/-- Per-coordinate consecutive gap sequence `δ_{i,j} = f_j(x^{i+1}) - f_j(x^i)` (`i = 0, ..., N`)
computed directly from solver `s`'s sorted approximate front `approxFront s` and the pooled
multi-solver extreme objective values. -/
noncomputable def frontObjGaps {m : ℕ} {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ))
    (hPool : (pooledFront solvers approxFront).Nonempty)
    (s : σ) (j : Fin m) : Fin ((approxFront s).card + 1) → ℝ :=
  orderedGaps (augmentedObjVals solvers approxFront hPool s j)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.frontObjGaps`. -/
theorem frontObjGaps_def {m : ℕ} {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ))
    (hPool : (pooledFront solvers approxFront).Nonempty)
    (s : σ) (j : Fin m) :
    frontObjGaps solvers approxFront hPool s j =
      orderedGaps (augmentedObjVals solvers approxFront hPool s j) := rfl

/-- Nonnegativity of all front-level objective gaps `frontObjGaps` for `s ∈ solvers`. -/
theorem frontObjGaps_nonneg {m : ℕ} {σ : Type*} {solvers : Finset σ}
    {approxFront : σ → Finset (Fin m → ℝ)}
    (hPool : (pooledFront solvers approxFront).Nonempty) {s : σ} (hs : s ∈ solvers)
    (j : Fin m) (i : Fin ((approxFront s).card + 1)) :
    0 ≤ frontObjGaps solvers approxFront hPool s j i :=
  orderedGaps_nonneg (augmentedObjVals_mono hPool hs j) i

/-- Front-level `Γ`-spread metric `\max_{j ∈ \Lambda_m} \max_{i ∈ \{0, ..., N\}} δ_{i,j}` computed
directly from `approxFront s` and the pooled multi-solver extreme objective bounds (`m ≥ 1`). -/
noncomputable def gammaSpread {m : ℕ} [NeZero m] {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ))
    (hPool : (pooledFront solvers approxFront).Nonempty) (s : σ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
    Finset.univ.sup' Finset.univ_nonempty fun i : Fin ((approxFront s).card + 1) ↦
      frontObjGaps solvers approxFront hPool s j i

/-- Definitional unfolding of `Papers.arxiv_2407_04436.gammaSpread`. -/
theorem gammaSpread_def {m : ℕ} [NeZero m] {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ))
    (hPool : (pooledFront solvers approxFront).Nonempty) (s : σ) :
    gammaSpread solvers approxFront hPool s =
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
        Finset.univ.sup' Finset.univ_nonempty fun i : Fin ((approxFront s).card + 1) ↦
          frontObjGaps solvers approxFront hPool s j i := rfl

/-- For every solver `s ∈ solvers`, `0 ≤ gammaSpread solvers approxFront hPool s`. -/
theorem gammaSpread_nonneg {m : ℕ} [NeZero m] {σ : Type*} {solvers : Finset σ}
    {approxFront : σ → Finset (Fin m → ℝ)}
    (hPool : (pooledFront solvers approxFront).Nonempty) {s : σ} (hs : s ∈ solvers) :
    0 ≤ gammaSpread solvers approxFront hPool s := by
  unfold gammaSpread
  exact (frontObjGaps_nonneg hPool hs 0 0).trans
    ((Finset.le_sup'
      (fun i : Fin ((approxFront s).card + 1) ↦ frontObjGaps solvers approxFront hPool s 0 i)
      (Finset.mem_univ (0 : Fin ((approxFront s).card + 1)))).trans
      (Finset.le_sup'
        (fun j : Fin m ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦
          frontObjGaps solvers approxFront hPool s j i)
        (Finset.mem_univ (0 : Fin m))))

/-- Single-objective `Δ`-spread uniformity ratio
`(δ_{0,j} + δ_{N,j} + ∑_{i=1}^{N-1} |δ_{i,j} - δBar_j|) / (δ_{0,j} + δ_{N,j} + (N - 1) δBar_j)`
for `k = N - 1` interior gaps `δInt : Fin k → ℝ` with arithmetic mean `δBar` and extreme boundary
gaps `δLeft, δRight`. -/
noncomputable def deltaSpreadCoord {k : ℕ} (δLeft δRight : ℝ) (δInt : Fin k → ℝ) : ℝ :=
  let δBar : ℝ := (∑ i : Fin k, δInt i) / (k : ℝ)
  (δLeft + δRight + ∑ i : Fin k, |δInt i - δBar|) / (δLeft + δRight + (k : ℝ) * δBar)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.deltaSpreadCoord`. -/
theorem deltaSpreadCoord_def {k : ℕ} (δLeft δRight : ℝ) (δInt : Fin k → ℝ) :
    deltaSpreadCoord δLeft δRight δInt =
      let δBar : ℝ := (∑ i : Fin k, δInt i) / (k : ℝ)
      (δLeft + δRight + ∑ i : Fin k, |δInt i - δBar|) / (δLeft + δRight + (k : ℝ) * δBar) := rfl

/-- Front-level multi-objective `Δ`-spread metric computed directly from `approxFront s` and the
pooled multi-solver extreme objective bounds across all objectives `j : Fin m` (`m ≥ 1`), setting
`δ_{0,j} = frontObjGaps ... 0`, `δ_{N,j} = frontObjGaps ... (Fin.last N)`, and interior gaps
`δ_{r+1,j}` for `r : Fin (N - 1)`. -/
noncomputable def deltaSpread {m : ℕ} [NeZero m] {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ))
    (hPool : (pooledFront solvers approxFront).Nonempty) (s : σ) : ℝ :=
  let N := (approxFront s).card
  let gaps := frontObjGaps solvers approxFront hPool s
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
    deltaSpreadCoord (gaps j 0) (gaps j (Fin.last N))
      (fun r : Fin (N - 1) ↦ gaps j ⟨r.1 + 1, by omega⟩)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.deltaSpread`. -/
theorem deltaSpread_def {m : ℕ} [NeZero m] {σ : Type*} (solvers : Finset σ)
    (approxFront : σ → Finset (Fin m → ℝ))
    (hPool : (pooledFront solvers approxFront).Nonempty) (s : σ) :
    deltaSpread solvers approxFront hPool s =
      let N := (approxFront s).card
      let gaps := frontObjGaps solvers approxFront hPool s
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin m ↦
        deltaSpreadCoord (gaps j 0) (gaps j (Fin.last N))
          (fun r : Fin (N - 1) ↦ gaps j ⟨r.1 + 1, by omega⟩) := rfl

/-- Nonnegativity of `deltaSpreadCoord` for `k ≥ 1` when boundary and interior gaps are
nonnegative and the total extreme range `δLeft + δRight + ∑ i, δInt i` is strictly positive. -/
theorem deltaSpreadCoord_nonneg {k : ℕ} (hk : 0 < k) {δLeft δRight : ℝ} {δInt : Fin k → ℝ}
    (hL : 0 ≤ δLeft) (hR : 0 ≤ δRight)
    (hrange : 0 < δLeft + δRight + ∑ i : Fin k, δInt i) :
    0 ≤ deltaSpreadCoord δLeft δRight δInt := by
  unfold deltaSpreadCoord
  dsimp only
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hden_eq : δLeft + δRight + (k : ℝ) * ((∑ i : Fin k, δInt i) / (k : ℝ)) =
      δLeft + δRight + ∑ i : Fin k, δInt i := by
    rw [mul_div_cancel₀ _ hk_ne]
  rw [hden_eq]
  have hnum_nn : 0 ≤ δLeft + δRight + ∑ i : Fin k, |δInt i - (∑ r, δInt r) / (k : ℝ)| :=
    add_nonneg (add_nonneg hL hR) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  exact div_nonneg hnum_nn hrange.le

/-- Zero-spread characterization: for `k ≥ 1`, nonnegative boundary gaps `δLeft, δRight`, and
positive total range `0 < δLeft + δRight + ∑ i, δInt i`, `deltaSpreadCoord δLeft δRight δInt = 0`
iff both boundary gaps vanish and all interior gaps are equal to their mean. -/
theorem deltaSpreadCoord_eq_zero_iff {k : ℕ} (hk : 0 < k) {δLeft δRight : ℝ} {δInt : Fin k → ℝ}
    (hL : 0 ≤ δLeft) (hR : 0 ≤ δRight)
    (hrange : 0 < δLeft + δRight + ∑ i : Fin k, δInt i) :
    deltaSpreadCoord δLeft δRight δInt = 0 ↔
      δLeft = 0 ∧ δRight = 0 ∧ ∀ i : Fin k, δInt i = (∑ r : Fin k, δInt r) / (k : ℝ) := by
  unfold deltaSpreadCoord
  dsimp only
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hden_eq : δLeft + δRight + (k : ℝ) * ((∑ i : Fin k, δInt i) / (k : ℝ)) =
      δLeft + δRight + ∑ i : Fin k, δInt i := by
    rw [mul_div_cancel₀ _ hk_ne]
  rw [hden_eq, div_eq_zero_iff]
  have hsum_abs_nn : 0 ≤ ∑ i : Fin k, |δInt i - (∑ r, δInt r) / (k : ℝ)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  constructor
  · rintro (hnum | hden)
    · have hL0 : δLeft = 0 := by linarith
      have hR0 : δRight = 0 := by linarith
      have hsum0 : ∑ i : Fin k, |δInt i - (∑ r, δInt r) / (k : ℝ)| = 0 := by linarith
      refine ⟨hL0, hR0, fun i ↦ ?_⟩
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg _).mp hsum0 i
        (Finset.mem_univ i)
      exact sub_eq_zero.mp (abs_eq_zero.mp hi0)
    · linarith
  · rintro ⟨rfl, rfl, hall⟩
    left
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        |δInt i - (∑ r : Fin k, δInt r) / (k : ℝ)| = 0 := fun i _ ↦ by
      rw [hall i, sub_self, abs_zero]
    simp [Finset.sum_eq_zero hterm]

private lemma sum_boundary_add_interior_gaps {N : ℕ} (hN : 2 ≤ N) (g : Fin (N + 1) → ℝ) :
    g 0 + g (Fin.last N) + ∑ r : Fin (N - 1), g ⟨r.1 + 1, by omega⟩ =
      ∑ i : Fin (N + 1), g i := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  have hrhs : ∑ i : Fin (k + 3), g i =
      g 0 + (∑ r : Fin (k + 1), g ⟨r.1 + 1, by omega⟩) + g (Fin.last (k + 2)) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hmid : ∑ i : Fin (k + 1), g i.castSucc.succ =
        ∑ r : Fin (k + 1), g ⟨r.1 + 1, by omega⟩ :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    have hlast : g (Fin.last (k + 1)).succ = g (Fin.last (k + 2)) := rfl
    rw [hmid, hlast]
    ring
  change g 0 + g (Fin.last (k + 2)) + ∑ r : Fin (k + 1), g ⟨r.1 + 1, by omega⟩ =
    ∑ i : Fin (k + 3), g i
  rw [hrhs]
  ring

/-- Nonnegativity of the front-level `Δ`-spread metric for solver `s ∈ solvers` whenever
`2 ≤ (approxFront s).card` (`N - 1 ≥ 1`) and every objective `j : Fin m` has strictly positive
pooled range `min_{x ∈ pool} x_j < max_{x ∈ pool} x_j`. -/
theorem deltaSpread_nonneg {m : ℕ} [NeZero m] {σ : Type*} {solvers : Finset σ}
    {approxFront : σ → Finset (Fin m → ℝ)}
    (hPool : (pooledFront solvers approxFront).Nonempty) {s : σ} (hs : s ∈ solvers)
    (hcard : 2 ≤ (approxFront s).card)
    (hrange : ∀ j : Fin m,
      ((pooledFront solvers approxFront).inf' hPool fun x ↦ x j) <
        (pooledFront solvers approxFront).sup' hPool fun x ↦ x j) :
    0 ≤ deltaSpread solvers approxFront hPool s := by
  unfold deltaSpread
  dsimp only
  have hk : 0 < (approxFront s).card - 1 := by omega
  have hsum_pos :
      0 < frontObjGaps solvers approxFront hPool s 0 0 +
          frontObjGaps solvers approxFront hPool s 0 (Fin.last (approxFront s).card) +
          ∑ r : Fin ((approxFront s).card - 1),
            frontObjGaps solvers approxFront hPool s 0 ⟨r.1 + 1, by omega⟩ := by
    rw [sum_boundary_add_interior_gaps hcard, frontObjGaps_def, sum_orderedGaps,
      augmentedObjVals_last, augmentedObjVals_zero]
    exact sub_pos.mpr (hrange 0)
  have h0 := deltaSpreadCoord_nonneg hk (frontObjGaps_nonneg hPool hs 0 0)
    (frontObjGaps_nonneg hPool hs 0 (Fin.last (approxFront s).card)) hsum_pos
  exact h0.trans
    (Finset.le_sup'
      (fun j : Fin m ↦
        deltaSpreadCoord (frontObjGaps solvers approxFront hPool s j 0)
          (frontObjGaps solvers approxFront hPool s j (Fin.last (approxFront s).card))
          (fun r : Fin ((approxFront s).card - 1) ↦
            frontObjGaps solvers approxFront hPool s j ⟨r.1 + 1, by omega⟩))
      (Finset.mem_univ (0 : Fin m)))

/-- Sample indices `i : Fin nSamples` whose objective-space sample point `samples i` (drawn from
the hyper-rectangle between the ideal point and reference point `P_ref`) is Pareto-dominated by at
least one vector `y` in the approximate Pareto front `front`. -/
noncomputable def dominatedSampleIndices {m nSamples : ℕ} (front : Finset (Fin m → ℝ))
    (samples : Fin nSamples → (Fin m → ℝ)) : Finset (Fin nSamples) := by
  classical exact Finset.univ.filter fun i ↦ ∃ y ∈ front, Dominates y (samples i)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.dominatedSampleIndices`. -/
theorem dominatedSampleIndices_def {m nSamples : ℕ} (front : Finset (Fin m → ℝ))
    (samples : Fin nSamples → (Fin m → ℝ)) :
    dominatedSampleIndices front samples =
      by classical exact Finset.univ.filter fun i ↦ ∃ y ∈ front, Dominates y (samples i) := rfl

/-- Membership characterization for `Papers.arxiv_2407_04436.dominatedSampleIndices`. -/
@[simp, grind =]
theorem mem_dominatedSampleIndices_iff {m nSamples : ℕ} {front : Finset (Fin m → ℝ)}
    {samples : Fin nSamples → (Fin m → ℝ)} {i : Fin nSamples} :
    i ∈ dominatedSampleIndices front samples ↔ ∃ y ∈ front, Dominates y (samples i) := by
  classical
  simp [dominatedSampleIndices]

/-- Filtering dominated points out of a finite candidate set `S` leaves `dominatedSampleIndices`
unchanged. -/
@[simp]
theorem dominatedSampleIndices_filterNondominated {m nSamples : ℕ} (S : Finset (Fin m → ℝ))
    (samples : Fin nSamples → (Fin m → ℝ)) :
    dominatedSampleIndices (filterNondominated S) samples =
      dominatedSampleIndices S samples := by
  ext i
  simp only [mem_dominatedSampleIndices_iff]
  constructor
  · rintro ⟨y, hy, hdom⟩
    exact ⟨y, filterNondominated_subset S hy, hdom⟩
  · rintro ⟨z, hz, hdom⟩
    obtain ⟨y, hy, hyle⟩ := exists_le_mem_filterNondominated hz
    refine ⟨y, hy, ?_⟩
    rw [dominates_iff_lt] at hdom ⊢
    exact lt_of_le_of_lt hyle hdom

/-- Monte Carlo hypervolume estimator `|dominatedSampleIndices front samples| / nSamples` for an
approximate Pareto front `front : Finset (Fin m → ℝ)` over `nSamples` objective-space sample points
`samples : Fin nSamples → (Fin m → ℝ)`. -/
noncomputable def mcHypervolume {m nSamples : ℕ} (front : Finset (Fin m → ℝ))
    (samples : Fin nSamples → (Fin m → ℝ)) : ℝ :=
  ((dominatedSampleIndices front samples).card : ℝ) / (nSamples : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.mcHypervolume`. -/
theorem mcHypervolume_def {m nSamples : ℕ} (front : Finset (Fin m → ℝ))
    (samples : Fin nSamples → (Fin m → ℝ)) :
    mcHypervolume front samples =
      ((dominatedSampleIndices front samples).card : ℝ) / (nSamples : ℝ) := rfl

/-- Inverse Monte Carlo hypervolume metric `nSamples / |dominatedSampleIndices front samples|` in
`ℝ≥0∞` (`1 / hv_{p,s}`), taking `⊤` when `front` dominates zero sample points. -/
noncomputable def invMcHypervolume {m nSamples : ℕ} (front : Finset (Fin m → ℝ))
    (samples : Fin nSamples → (Fin m → ℝ)) : ℝ≥0∞ :=
  if (dominatedSampleIndices front samples).card = 0 then ⊤
  else (nSamples : ℝ≥0∞) / ((dominatedSampleIndices front samples).card : ℝ≥0∞)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.invMcHypervolume`. -/
theorem invMcHypervolume_def {m nSamples : ℕ} (front : Finset (Fin m → ℝ))
    (samples : Fin nSamples → (Fin m → ℝ)) :
    invMcHypervolume front samples =
      if (dominatedSampleIndices front samples).card = 0 then ⊤
      else (nSamples : ℝ≥0∞) / ((dominatedSampleIndices front samples).card : ℝ≥0∞) := rfl

/-- `invMcHypervolume front samples = ⊤` iff `front` dominates none of the sample points. -/
@[simp, grind =]
theorem invMcHypervolume_eq_top_iff {m nSamples : ℕ} {front : Finset (Fin m → ℝ)}
    {samples : Fin nSamples → (Fin m → ℝ)} :
    invMcHypervolume front samples = ⊤ ↔ dominatedSampleIndices front samples = ∅ := by
  unfold invMcHypervolume
  split_ifs with h0
  · simp [Finset.card_eq_zero.mp h0]
  · constructor
    · intro htop
      exfalso
      have hne : ((dominatedSampleIndices front samples).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0
      exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hne htop
    · intro hemp
      exact absurd (Finset.card_eq_zero.mpr hemp) h0

/-- Invariance of `Papers.arxiv_2407_04436.mcHypervolume` under `filterNondominated`. -/
@[simp]
theorem mcHypervolume_filterNondominated {m nSamples : ℕ} (S : Finset (Fin m → ℝ))
    (samples : Fin nSamples → (Fin m → ℝ)) :
    mcHypervolume (filterNondominated S) samples = mcHypervolume S samples := by
  simp [mcHypervolume]

/-- Front-dominance monotonicity of `mcHypervolume`: if every point in `front₁` is weakly
dominated (`y₂ ≤ y₁`) by some point in `front₂`, then `mcHypervolume front₁ samples ≤
mcHypervolume front₂ samples`. -/
theorem mcHypervolume_mono_front {m nSamples : ℕ} {front₁ front₂ : Finset (Fin m → ℝ)}
    (hdom : ∀ y₁ ∈ front₁, ∃ y₂ ∈ front₂, ∀ k : Fin m, y₂ k ≤ y₁ k)
    (samples : Fin nSamples → (Fin m → ℝ)) :
    mcHypervolume front₁ samples ≤ mcHypervolume front₂ samples := by
  unfold mcHypervolume
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : dominatedSampleIndices front₁ samples ⊆ dominatedSampleIndices front₂ samples :=
    fun i hi ↦ by
      obtain ⟨y₁, hy₁, hlt⟩ := mem_dominatedSampleIndices_iff.mp hi
      obtain ⟨y₂, hy₂, hle⟩ := hdom y₁ hy₁
      refine mem_dominatedSampleIndices_iff.mpr ⟨y₂, hy₂, ?_⟩
      rw [dominates_iff_lt] at hlt ⊢
      exact lt_of_le_of_lt hle hlt
  exact_mod_cast Finset.card_le_card hsub

/-- For `0 < nSamples`, the Monte Carlo hypervolume of any approximate Pareto front `front` lies in
`[0, 1]`. -/
theorem mcHypervolume_mem_Icc {m nSamples : ℕ} (hpos : 0 < nSamples)
    (front : Finset (Fin m → ℝ)) (samples : Fin nSamples → (Fin m → ℝ)) :
    0 ≤ mcHypervolume front samples ∧ mcHypervolume front samples ≤ 1 := by
  unfold mcHypervolume
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (Nat.cast_pos.mpr hpos)]
  have hle : (dominatedSampleIndices front samples).card ≤ nSamples := by
    simpa using (dominatedSampleIndices front samples).card_le_univ
  exact_mod_cast hle

/-- Function-evaluation efficiency metric `totalEvals / |solverFront ∩ refFront|` in `ℝ≥0∞`,
taking `⊤` when `solverFront ∩ refFront = ∅`. -/
noncomputable def funcEvalMetric {α : Type*} [DecidableEq α]
    (totalEvals : ℕ) (refFront solverFront : Finset α) : ℝ≥0∞ :=
  if (solverFront ∩ refFront).card = 0 then ⊤
  else (totalEvals : ℝ≥0∞) / ((solverFront ∩ refFront).card : ℝ≥0∞)

/-- Definitional unfolding of `Papers.arxiv_2407_04436.funcEvalMetric`. -/
theorem funcEvalMetric_def {α : Type*} [DecidableEq α]
    (totalEvals : ℕ) (refFront solverFront : Finset α) :
    funcEvalMetric totalEvals refFront solverFront =
      if (solverFront ∩ refFront).card = 0 then ⊤
      else (totalEvals : ℝ≥0∞) / ((solverFront ∩ refFront).card : ℝ≥0∞) := rfl

/-- `funcEvalMetric totalEvals refFront solverFront = ⊤` iff `solverFront ∩ refFront = ∅`. -/
@[simp, grind =]
theorem funcEvalMetric_eq_top_iff {α : Type*} [DecidableEq α]
    {totalEvals : ℕ} {refFront solverFront : Finset α} :
    funcEvalMetric totalEvals refFront solverFront = ⊤ ↔ solverFront ∩ refFront = ∅ := by
  unfold funcEvalMetric
  split_ifs with h0
  · simp [Finset.card_eq_zero.mp h0]
  · constructor
    · intro htop
      exfalso
      have hne : ((solverFront ∩ refFront).card : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0
      exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hne htop
    · intro hemp
      exact absurd (Finset.card_eq_zero.mpr hemp) h0

end PerformanceMetrics

end Papers.arxiv_2407_04436
