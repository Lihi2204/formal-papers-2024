module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Francis C. Motta, Kevin McGoff, Breschine
Cummins, and Steven B. Haase, "Generalized Measures of Population Synchrony", arXiv:2406.15987
(v1), https://arxiv.org/abs/2406.15987v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2406_15987.Defs
public import Papers.arxiv_2406_15987.Examples

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort

/-!
# Generalized Measures of Population Synchrony: Empirical Distributions on the Circle

Formalization of Section 5.2 (`\label{ssec:computing_empirical_circle}`, Eq.
`\eqref{eq:wasserstein2_circle_formula}`, Proposition 8
`\label{prop:complexity_empirical_circle}`) and Appendix H
(`\label{app:proof_complexity_empirical_circle}`, Eq. `\eqref{appeq:wasserstein2_circle_formula}`,
Algorithm H.1 `\label{alg:empirical_circle_candidate_barycenters}`) of Francis C. Motta, Kevin
McGoff, Breschine Cummins, and Steven B. Haase, *Generalized Measures of Population Synchrony*
(`arXiv:2406.15987v1`).

## Main declarations

- `Papers.arxiv_2406_15987.empiricalCircleMeasure`:
  $\pi = \frac{1}{n} \sum_{i=1}^n \delta_{x_i}$ on `UnitAddCircle`.
- `Papers.arxiv_2406_15987.wassersteinEDist_sq_empiricalCircle` and
  `Papers.arxiv_2406_15987.wassersteinEDist_sq_empiricalCircle_piecewise`: Eq.
  `\eqref{eq:wasserstein2_circle_formula}` and Eq. `\eqref{appeq:wasserstein2_circle_formula}`.
- `Papers.arxiv_2406_15987.antipodalPoint`, `Papers.arxiv_2406_15987.shiftedPoint`,
  `Papers.arxiv_2406_15987.intervalCritical`, and `Papers.arxiv_2406_15987.clampCandidate`:
  antipodal partition, local branch shifts, convexity
  (`convexOn_integral_dist_sq_empiricalCircle`), derivative
  (`hasDerivAt_integral_dist_sq_empiricalCircle`), and exact minimization on antipode-free
  subintervals $[s, e] \subseteq [0, 1]$.
- `Papers.arxiv_2406_15987.empiricalCircleCandidates`,
  `Papers.arxiv_2406_15987.empiricalCircleCandidates_card_le`,
  `Papers.arxiv_2406_15987.frechetVariance_empiricalCircle_eq_inf'`, and
  `Papers.arxiv_2406_15987.populationSynchrony_empiricalCircle_eq`: Proposition 8 ($\le 2n + 1$
  candidates) and exact Fréchet variance and synchrony via repaired Algorithm H.1.
- `Papers.arxiv_2406_15987.sampleThreePoints_barycenter_witness`: concrete 3-point witness
  `![1 / 8, 3 / 4, 7 / 8]` with Fréchet variance `7 / 288` and barycenter `(11 / 12 : ℝ)`.

## Source correspondence

- Section 5.2 (lines 583–604): Eq. `\eqref{eq:wasserstein2_circle_formula}`
  (`wassersteinEDist_sq_empiricalCircle`, `wassersteinEDist_sq_empiricalCircle_piecewise`) and
  Proposition 8 (`empiricalCircleCandidates_nonempty`, `empiricalCircleCandidates_card_le`,
  `frechetVariance_empiricalCircle_eq_inf'`, `populationSynchrony_empiricalCircle_eq`,
  `prop_complexity_empiricalCircle`).
- Appendix H (lines 1932–2009): piecewise derivatives
  (`hasDerivAt_dist_sq_unitAddCircle_lt_half`, `hasDerivAt_dist_sq_unitAddCircle_gt_half`,
  `hasDerivAt_dist_sq_unitAddCircle_piecewise`), quadratic form and convexity
  (`dist_unitAddCircle_coe_sq_eq_shiftedPoint`, `convexOn_dist_sq_unitAddCircle`), interval
  optimization (`integral_dist_sq_empiricalCircle_eq_on_Icc`,
  `integral_dist_sq_empiricalCircle_clampCandidate_le`), and repaired Algorithm H.1
  (`antipodalPartition`, `empiricalCircleCandidates`).

## Formalization Notes

- Appendix H, Algorithm H.1 (`\label{alg:empirical_circle_candidate_barycenters}`,
  `arXiv:2406.15987v1`, lines 1993 and 1998–1999):
  1. Line 1993 iterates `j <- 1 to M - 2` over the 1-indexed sorted antipodal partition `ax` of
     length `M`, skipping the final subinterval `[ax[M - 1], ax[M]] = [ax[M - 1], 1]` despite
     allocating `ARRAY[1:M-1]` at line 1992. For distributions whose barycenter lies in
     `[ax[M - 1], 1]` (e.g. `sampleThreePoints` with barycenter `11 / 12 ∈ (5 / 8, 1)`), stopping
     at `M - 2` misses the true minimizer. The formalization processes all `M - 1` subintervals.
  2. Lines 1998–1999 test `x - (s + e) / 2 >= 0.5` without absolute values, unlike the proof at
     lines 1971–1973 (`|x_k - (s + e) / 2| > 1 / 2`). When `x <= s < (s + e) / 2`,
     `x - (s + e) / 2 < 0`, so line 1998 always yields `0`. Using `|x_i - (s + e) / 2| > 1 / 2`
     restores the exact derivative offset.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_15987

section EmpiricalMeasureAndFormula

private lemma isProbabilityMeasure_uniformOfFinset_univ (n : ℕ) [NeZero n] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) :=
  ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.div_self (Nat.cast_ne_zero.2 (NeZero.ne n)) (ENNReal.natCast_ne_top n)⟩

/-- The empirical probability measure $\pi = \frac{1}{n} \sum_{i=1}^n \delta_{x_i}$ on
`UnitAddCircle`, pushed forward from the uniform measure on `Fin n`. -/
def empiricalCircleMeasure {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    ProbabilityMeasure UnitAddCircle :=
  ⟨(Measure.uniformOfFinset (Finset.univ : Finset (Fin n))).map
      (fun i ↦ (x i : UnitAddCircle)), ⟨by
    have hm : Measurable (fun i : Fin n ↦ (x i : UnitAddCircle)) := measurable_of_countable _
    have hp := (isProbabilityMeasure_uniformOfFinset_univ n).measure_univ
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, hp]⟩⟩

/-- Definitional unfolding of `empiricalCircleMeasure`. -/
theorem empiricalCircleMeasure_def {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    (empiricalCircleMeasure x : Measure UnitAddCircle) =
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))).map
        (fun i ↦ (x i : UnitAddCircle)) := by
  rfl

/-- Explicit Dirac-sum representation `(1 / n) ∑ i, δ_{x_i}` of `empiricalCircleMeasure`. -/
theorem empiricalCircleMeasure_coe_eq_sum {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    (empiricalCircleMeasure x : Measure UnitAddCircle) =
      ∑ i : Fin n, (n : ℝ≥0∞)⁻¹ • Measure.dirac (x i : UnitAddCircle) := by
  classical
  let g : Fin n → UnitAddCircle := fun i ↦ (x i : UnitAddCircle)
  refine Measure.ext fun s hs ↦ ?_
  rw [empiricalCircleMeasure_def, Measure.map_apply (measurable_of_countable g) hs,
    Measure.uniformOfFinset_apply]
  simp only [sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs, Finset.card_univ,
    Fintype.card_fin]
  have hsum : (∑ i : Fin n, (n : ℝ≥0∞)⁻¹ * s.indicator 1 (g i)) =
      ∑ i ∈ Finset.univ with i ∈ g ⁻¹' s, (n : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : g i ∈ s <;> simp [Set.mem_preimage, hi]
  rw [show (∑ i : Fin n, (n : ℝ≥0∞)⁻¹ * s.indicator 1 (x i : UnitAddCircle)) =
      ∑ i : Fin n, (n : ℝ≥0∞)⁻¹ * s.indicator 1 (g i) from rfl,
    hsum, Finset.sum_const, nsmul_eq_mul, ENNReal.div_eq_inv_mul, mul_comm]

/-- Expectation of an `AEStronglyMeasurable` function `f` under `empiricalCircleMeasure x`. -/
theorem integral_empiricalCircleMeasure {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {f : UnitAddCircle → ℝ}
    (hf : AEStronglyMeasurable f (empiricalCircleMeasure x : Measure UnitAddCircle)) :
    ∫ z, f z ∂(empiricalCircleMeasure x : Measure UnitAddCircle) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, f (x i : UnitAddCircle) := by
  have hm : Measurable (fun i : Fin n ↦ (x i : UnitAddCircle)) := measurable_of_countable _
  have hprob := isProbabilityMeasure_uniformOfFinset_univ n
  rw [empiricalCircleMeasure_def, integral_map hm.aemeasurable hf,
    integral_fintype Integrable.of_finite]
  have hreal (i : Fin n) :
      (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))).real {i} = (n : ℝ)⁻¹ := by
    rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum]

/-- Expectation of `z ↦ dist z α ^ 2` under `empiricalCircleMeasure x`. -/
theorem integral_dist_sq_empiricalCircle {n : ℕ} [NeZero n] (x : Fin n → ℝ) (α : UnitAddCircle) :
    ∫ z, dist z α ^ 2 ∂(empiricalCircleMeasure x : Measure UnitAddCircle) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, dist (x i : UnitAddCircle) α ^ 2 :=
  integral_empiricalCircleMeasure x
    ((continuous_id.dist continuous_const).pow 2).aestronglyMeasurable

/-- Squared `2`-Wasserstein distance between `empiricalCircleMeasure x` and `δ_α` equals the
average squared circle distance. -/
theorem wassersteinEDist_sq_empiricalCircle_eq_integral {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (α : UnitAddCircle) :
    (TauCeti.wassersteinEDist 2 (empiricalCircleMeasure x : Measure UnitAddCircle)
        (Measure.dirac α)).toReal ^ 2 =
      ∫ z, dist z α ^ 2 ∂(empiricalCircleMeasure x : Measure UnitAddCircle) := by
  rw [toReal_wassersteinEDist_two_dirac _ α (integrable_dist_sq _ α),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Eq. `(\eqref{eq:wasserstein2_circle_formula})`: for `x_i ∈ [0, 1)` and `α ∈ [0, 1]`,
$W_2^2(\pi, \delta_\alpha) = \frac{1}{n} \sum_{i=1}^n \min(|x_i - \alpha|, 1 - |x_i - \alpha|)^2$.
-/
theorem wassersteinEDist_sq_empiricalCircle {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico 0 1) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    (TauCeti.wassersteinEDist 2 (empiricalCircleMeasure x : Measure UnitAddCircle)
        (Measure.dirac (α : UnitAddCircle))).toReal ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, min |x i - α| (1 - |x i - α|) ^ 2 := by
  rw [wassersteinEDist_sq_empiricalCircle_eq_integral, integral_dist_sq_empiricalCircle]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦
    by rw [dist_unitAddCircle_coe_Icc (Ico_subset_Icc_self (hx i)) hα]

/-- Piecewise Eq. `(\eqref{appeq:wasserstein2_circle_formula})` split at `|x_i - α| ≤ 1 / 2`. -/
theorem wassersteinEDist_sq_empiricalCircle_piecewise {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico 0 1) {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    (TauCeti.wassersteinEDist 2 (empiricalCircleMeasure x : Measure UnitAddCircle)
        (Measure.dirac (α : UnitAddCircle))).toReal ^ 2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        if |x i - α| ≤ 1 / 2 then |x i - α| ^ 2 else (1 - |x i - α|) ^ 2 := by
  rw [wassersteinEDist_sq_empiricalCircle x hx hα]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith)]

end EmpiricalMeasureAndFormula

section AntipodalAndShiftedQuadratic

/-- The antipodal point of `x` on `[0, 1)`, equal to `(x + 1 / 2) mod 1` for `x ∈ [0, 1)`. -/
def antipodalPoint (x : ℝ) : ℝ :=
  if x < 1 / 2 then x + 1 / 2 else x - 1 / 2

/-- Definitional unfolding of `antipodalPoint`. -/
theorem antipodalPoint_def (x : ℝ) :
    antipodalPoint x = if x < 1 / 2 then x + 1 / 2 else x - 1 / 2 := by
  rfl

/-- Evaluation of `antipodalPoint` when `x < 1 / 2`. -/
theorem antipodalPoint_of_lt {x : ℝ} (hx : x < 1 / 2) : antipodalPoint x = x + 1 / 2 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)

/-- Evaluation of `antipodalPoint` when `1 / 2 ≤ x`. -/
theorem antipodalPoint_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : antipodalPoint x = x - 1 / 2 :=
  ite_eq_right_iff.mpr fun h ↦ False.elim ((not_lt.2 hx) h)

/-- If `x ∈ [0, 1)`, then `antipodalPoint x ∈ [0, 1)`. -/
theorem antipodalPoint_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    antipodalPoint x ∈ Set.Ico 0 1 := by
  by_cases h : x < 1 / 2
  · rw [antipodalPoint_of_lt h]; exact ⟨by linarith [hx.1], by linarith⟩
  · rw [antipodalPoint_of_ge (not_lt.1 h)]; exact ⟨by linarith [not_lt.1 h], by linarith [hx.2]⟩

/-- On `[0, 1)`, `antipodalPoint x = Int.fract (x + 1 / 2)`. -/
theorem antipodalPoint_eq_fract {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    antipodalPoint x = Int.fract (x + 1 / 2) := by
  by_cases h : x < 1 / 2
  · rw [antipodalPoint_of_lt h, Int.fract_eq_self.2 ⟨by linarith [hx.1], by linarith⟩]
  · have hge := not_lt.1 h
    rw [antipodalPoint_of_ge hge, show x + 1 / 2 = (x - 1 / 2) + 1 by ring, Int.fract_add_one,
      Int.fract_eq_self.2 ⟨by linarith, by linarith [hx.2]⟩]

/-- As points on `UnitAddCircle`, `antipodalPoint x` equals
`((x + 1 / 2 : ℝ) : UnitAddCircle)`. -/
@[simp]
theorem coe_antipodalPoint (x : ℝ) :
    (antipodalPoint x : UnitAddCircle) = ((x + 1 / 2 : ℝ) : UnitAddCircle) := by
  by_cases h : x < 1 / 2
  · rw [antipodalPoint_of_lt h]
  · rw [antipodalPoint_of_ge (not_lt.1 h), show x + 1 / 2 = (x - 1 / 2) + 1 by ring,
      AddCircle.coe_add_period]

/-- `antipodalPoint` is involutive on `[0, 1)`. -/
theorem antipodalPoint_involutive {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    antipodalPoint (antipodalPoint x) = x := by
  by_cases h : x < 1 / 2
  · rw [antipodalPoint_of_lt h, antipodalPoint_of_ge (by linarith [hx.1])]; ring
  · rw [antipodalPoint_of_ge (not_lt.1 h), antipodalPoint_of_lt (by linarith [hx.2])]; ring

/-- On `ℝ`, `|x - antipodalPoint x| = 1 / 2`. -/
@[simp]
theorem abs_sub_antipodalPoint (x : ℝ) : |x - antipodalPoint x| = 1 / 2 := by
  by_cases h : x < 1 / 2
  · rw [antipodalPoint_of_lt h, show x - (x + 1 / 2) = -(1 / 2) by ring, abs_neg]; norm_num
  · rw [antipodalPoint_of_ge (not_lt.1 h), show x - (x - 1 / 2) = 1 / 2 by ring]; norm_num

/-- Local shift of `xi` relative to an antipode-free interval `[s, e]` with midpoint `m`. -/
def shiftedPoint (s m xi : ℝ) : ℝ :=
  if |xi - m| ≤ 1 / 2 then xi else if xi ≤ s then xi + 1 else xi - 1

/-- Definitional unfolding of `shiftedPoint`. -/
theorem shiftedPoint_def (s m xi : ℝ) :
    shiftedPoint s m xi =
      if |xi - m| ≤ 1 / 2 then xi else if xi ≤ s then xi + 1 else xi - 1 := by
  rfl

private lemma antipodeFree_branch_analysis {s e xi : ℝ} (hs0 : 0 ≤ s) (he1 : e ≤ 1)
    (hse : s < e) (hx : xi ∈ Set.Ico 0 1) (ha : antipodalPoint xi ∉ Set.Ioo s e) :
    let m := (s + e) / 2
    (|xi - m| ≤ 1 / 2 ∧ shiftedPoint s m xi = xi ∧ ∀ α ∈ Set.Icc s e, |xi - α| ≤ 1 / 2) ∨
    (1 / 2 < |xi - m| ∧ xi ≤ s ∧ shiftedPoint s m xi = xi + 1 ∧
      ∀ α ∈ Set.Icc s e, 1 / 2 ≤ α - xi ∧ α - xi ≤ 1) ∨
    (1 / 2 < |xi - m| ∧ s < xi ∧ shiftedPoint s m xi = xi - 1 ∧
      ∀ α ∈ Set.Icc s e, 1 / 2 ≤ xi - α ∧ xi - α ≤ 1) := by
  intro m
  have hm_gt : s < m := by dsimp [m]; linarith
  have hm_lt : m < e := by dsimp [m]; linarith
  by_cases hhalf : xi < 1 / 2
  · rw [antipodalPoint_of_lt hhalf] at ha
    rcases le_or_gt (xi + 1 / 2) s with hle | hgt
    · right; left
      have habs : 1 / 2 < |xi - m| := by
        rw [abs_sub_comm]; exact (by linarith : 1 / 2 < m - xi).trans_le (le_abs_self _)
      have hxis : xi ≤ s := by linarith
      refine ⟨habs, hxis, ?_, fun α hα ↦ ⟨by linarith [hα.1], by linarith [hα.2, hx.1]⟩⟩
      rw [shiftedPoint_def, ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.2 habs) h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxis))]
    · have he_le : e ≤ xi + 1 / 2 := not_lt.1 fun h ↦ ha ⟨hgt, h⟩
      left
      have habs : |xi - m| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith [hx.2]⟩
      refine ⟨habs, ?_, fun α hα ↦ abs_le.2 ⟨by linarith [hα.2], by linarith [hα.1]⟩⟩
      rw [shiftedPoint_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h habs))]
  · have hge := not_lt.1 hhalf
    rw [antipodalPoint_of_ge hge] at ha
    rcases le_or_gt (xi - 1 / 2) s with hle | hgt
    · left
      have habs : |xi - m| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith⟩
      refine ⟨habs, ?_, fun α hα ↦ abs_le.2 ⟨by linarith [hα.2], by linarith [hα.1]⟩⟩
      rw [shiftedPoint_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h habs))]
    · have he_le : e ≤ xi - 1 / 2 := not_lt.1 fun h ↦ ha ⟨hgt, h⟩
      right; right
      have habs : 1 / 2 < |xi - m| := (by linarith : 1 / 2 < xi - m).trans_le (le_abs_self _)
      have hsxi : s < xi := by linarith
      refine ⟨habs, hsxi, ?_, fun α hα ↦ ⟨by linarith [hα.2], by linarith [hα.1, hx.2]⟩⟩
      rw [shiftedPoint_def, ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.2 habs) h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.2 hsxi) h))]

/-- On any antipode-free subinterval `[s, e] ⊆ [0, 1]` (`s < e`), the squared circle distance
equals `(α - shiftedPoint s ((s + e) / 2) xi) ^ 2` for every `α ∈ [s, e]`. -/
theorem dist_unitAddCircle_coe_sq_eq_shiftedPoint {s e xi : ℝ} (hs0 : 0 ≤ s) (he1 : e ≤ 1)
    (hse : s < e) (hx : xi ∈ Set.Ico 0 1) (ha : antipodalPoint xi ∉ Set.Ioo s e)
    {α : ℝ} (hα : α ∈ Set.Icc s e) :
    dist (xi : UnitAddCircle) (α : UnitAddCircle) ^ 2 =
      (α - shiftedPoint s ((s + e) / 2) xi) ^ 2 := by
  have hα01 : α ∈ Set.Icc 0 1 := ⟨hs0.trans hα.1, hα.2.trans he1⟩
  rw [dist_unitAddCircle_coe_Icc (Ico_subset_Icc_self hx) hα01]
  rcases antipodeFree_branch_analysis hs0 he1 hse hx ha with
    ⟨_, hsh, hbound⟩ | ⟨_, _, hsh, hbound⟩ | ⟨_, _, hsh, hbound⟩
  · have hb := hbound α hα
    rw [hsh, min_eq_left (by linarith), sq_abs]; ring
  · obtain ⟨hb1, hb2⟩ := hbound α hα
    rw [hsh, abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring
  · obtain ⟨hb1, hb2⟩ := hbound α hα
    rw [hsh, abs_of_nonneg (by linarith), min_eq_right (by linarith)]; ring

private lemma convexOn_sub_sq (c : ℝ) : ConvexOn ℝ Set.univ (fun α : ℝ ↦ (α - c) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  change (a * x + b * y - c) ^ 2 ≤ a * (x - c) ^ 2 + b * (y - c) ^ 2
  have hbd : b = 1 - a := by linarith
  subst hbd
  nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]

/-- Each term `α ↦ dist (xi : UnitAddCircle) (α : UnitAddCircle) ^ 2` is convex on every
antipode-free subinterval `[s, e] ⊆ [0, 1]`. -/
theorem convexOn_dist_sq_unitAddCircle {s e xi : ℝ} (hs0 : 0 ≤ s) (he1 : e ≤ 1) (hse : s < e)
    (hx : xi ∈ Set.Ico 0 1) (ha : antipodalPoint xi ∉ Set.Ioo s e) :
    ConvexOn ℝ (Set.Icc s e) fun α : ℝ ↦ dist (xi : UnitAddCircle) (α : UnitAddCircle) ^ 2 :=
  ((convexOn_sub_sq _).subset (Set.subset_univ _) (convex_Icc s e)).congr fun _ hα ↦
    (dist_unitAddCircle_coe_sq_eq_shiftedPoint hs0 he1 hse hx ha hα).symm

private lemma hasDerivAt_sub_sq (c α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t - c) ^ 2) (2 * (α - c)) α := by
  simpa [Pi.pow_def] using ((hasDerivAt_id α).sub_const c).pow 2

/-- On `(s, e)` free of `antipodalPoint xi`,
`t ↦ dist (xi : UnitAddCircle) (t : UnitAddCircle) ^ 2` has derivative
`2 * (α - shiftedPoint s ((s + e) / 2) xi)` at `α ∈ (s, e)`. -/
theorem hasDerivAt_dist_sq_unitAddCircle {s e xi : ℝ} (hs0 : 0 ≤ s) (he1 : e ≤ 1) (hse : s < e)
    (hx : xi ∈ Set.Ico 0 1) (ha : antipodalPoint xi ∉ Set.Ioo s e) {α : ℝ}
    (hα : α ∈ Set.Ioo s e) :
    HasDerivAt (fun t : ℝ ↦ dist (xi : UnitAddCircle) (t : UnitAddCircle) ^ 2)
      (2 * (α - shiftedPoint s ((s + e) / 2) xi)) α := by
  refine (hasDerivAt_sub_sq _ α).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hα] with t ht
  exact dist_unitAddCircle_coe_sq_eq_shiftedPoint hs0 he1 hse hx ha (Ioo_subset_Icc_self ht)

/-- Piecewise derivative formula on `(s, e)` matching Appendix H. -/
theorem hasDerivAt_dist_sq_unitAddCircle_piecewise {s e xi : ℝ} (hs0 : 0 ≤ s) (he1 : e ≤ 1)
    (hse : s < e) (hx : xi ∈ Set.Ico 0 1) (ha : antipodalPoint xi ∉ Set.Ioo s e) {α : ℝ}
    (hα : α ∈ Set.Ioo s e) :
    HasDerivAt (fun t : ℝ ↦ dist (xi : UnitAddCircle) (t : UnitAddCircle) ^ 2)
      (if |xi - (s + e) / 2| ≤ 1 / 2 then 2 * (α - xi)
        else if xi ≤ s then 2 * (-1 + α - xi) else 2 * (1 + α - xi)) α := by
  convert hasDerivAt_dist_sq_unitAddCircle hs0 he1 hse hx ha hα using 1
  rw [shiftedPoint_def]; split_ifs <;> ring

/-- Derivative formula away from the antipodal point when `|xi - α| < 1 / 2` (Appendix H). -/
theorem hasDerivAt_dist_sq_unitAddCircle_lt_half {xi α : ℝ} (hx : xi ∈ Set.Ico 0 1)
    (hα : α ∈ Set.Ioo 0 1) (hlt : |xi - α| < 1 / 2) :
    HasDerivAt (fun t : ℝ ↦ dist (xi : UnitAddCircle) (t : UnitAddCircle) ^ 2)
      (2 * (α - xi)) α := by
  have hopen : IsOpen {t : ℝ | t ∈ Set.Ioo 0 1 ∧ |xi - t| < 1 / 2} :=
    isOpen_Ioo.inter (isOpen_lt (continuous_const.sub continuous_id).abs continuous_const)
  refine (hasDerivAt_sub_sq xi α).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds ⟨hα, hlt⟩] with t ht
  rw [dist_unitAddCircle_coe_Icc (Ico_subset_Icc_self hx) (Ioo_subset_Icc_self ht.1),
    min_eq_left (by linarith [ht.2]), sq_abs]; ring

/-- Derivative formula away from the antipodal point when `|xi - α| > 1 / 2` (Appendix H). -/
theorem hasDerivAt_dist_sq_unitAddCircle_gt_half {xi α : ℝ} (hx : xi ∈ Set.Ico 0 1)
    (hα : α ∈ Set.Ioo 0 1) (hgt : 1 / 2 < |xi - α|) :
    HasDerivAt (fun t : ℝ ↦ dist (xi : UnitAddCircle) (t : UnitAddCircle) ^ 2)
      (2 * (SignType.cast (SignType.sign (xi - α)) - (xi - α))) α := by
  rcases lt_or_gt_of_ne (show xi - α ≠ 0 by intro h0; simp [h0] at hgt; linarith) with hneg | hpos
  · have habs : 1 / 2 < α - xi := by rw [abs_of_neg hneg] at hgt; linarith
    have hsgn : (SignType.cast (SignType.sign (xi - α)) : ℝ) = -1 := by
      rw [sign_neg hneg]; simp
    have hopen : IsOpen {t : ℝ | t ∈ Set.Ioo 0 1 ∧ 1 / 2 < t - xi} :=
      isOpen_Ioo.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const))
    have hd := hasDerivAt_sub_sq (xi + 1) α
    rw [show 2 * (α - (xi + 1)) = 2 * (SignType.cast (SignType.sign (xi - α)) - (xi - α)) by
      rw [hsgn]; ring] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨hα, habs⟩] with t ht
    rw [dist_unitAddCircle_coe_Icc (Ico_subset_Icc_self hx) (Ioo_subset_Icc_self ht.1),
      show |xi - t| = t - xi by rw [abs_of_neg (by linarith [ht.2])]; ring,
      min_eq_right (by linarith [ht.2])]; ring
  · have habs : 1 / 2 < xi - α := by rw [abs_of_pos hpos] at hgt; exact hgt
    have hsgn : (SignType.cast (SignType.sign (xi - α)) : ℝ) = 1 := by
      rw [sign_pos hpos]; simp
    have hopen : IsOpen {t : ℝ | t ∈ Set.Ioo 0 1 ∧ 1 / 2 < xi - t} :=
      isOpen_Ioo.inter (isOpen_lt continuous_const (continuous_const.sub continuous_id))
    have hd := hasDerivAt_sub_sq (xi - 1) α
    rw [show 2 * (α - (xi - 1)) = 2 * (SignType.cast (SignType.sign (xi - α)) - (xi - α)) by
      rw [hsgn]; ring] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ⟨hα, habs⟩] with t ht
    rw [dist_unitAddCircle_coe_Icc (Ico_subset_Icc_self hx) (Ioo_subset_Icc_self ht.1),
      abs_of_pos (by linarith [ht.2]), min_eq_right (by linarith [ht.2])]; ring

end AntipodalAndShiftedQuadratic

section IntervalOptimization

/-- The exact critical point of
`α ↦ ∫ z, dist z (α : UnitAddCircle) ^ 2 ∂(empiricalCircleMeasure x)` on `[s, e]`. -/
def intervalCritical {n : ℕ} (s e : ℝ) (x : Fin n → ℝ) : ℝ := by
  classical
  exact ((∑ i : Fin n, x i) +
    ((Finset.univ.filter fun i : Fin n ↦
      1 / 2 < |x i - (s + e) / 2| ∧ x i ≤ s).card : ℝ) -
    ((Finset.univ.filter fun i : Fin n ↦
      1 / 2 < |x i - (s + e) / 2| ∧ s < x i).card : ℝ)) / n

/-- Definitional unfolding of `intervalCritical`. -/
theorem intervalCritical_def {n : ℕ} (s e : ℝ) (x : Fin n → ℝ) :
    intervalCritical s e x = by
      classical
      exact ((∑ i : Fin n, x i) +
        ((Finset.univ.filter fun i : Fin n ↦
          1 / 2 < |x i - (s + e) / 2| ∧ x i ≤ s).card : ℝ) -
        ((Finset.univ.filter fun i : Fin n ↦
          1 / 2 < |x i - (s + e) / 2| ∧ s < x i).card : ℝ)) / n := by
  rfl

/-- `intervalCritical s e x` is the average of `shiftedPoint s ((s + e) / 2) (x i)`. -/
theorem intervalCritical_eq_avg_shiftedPoint {n : ℕ} (s e : ℝ) (x : Fin n → ℝ) :
    intervalCritical s e x = (∑ i : Fin n, shiftedPoint s ((s + e) / 2) (x i)) / n := by
  classical
  rw [intervalCritical_def]
  let m := (s + e) / 2
  have hshift (i : Fin n) :
      shiftedPoint s m (x i) = x i +
        (if 1 / 2 < |x i - m| ∧ x i ≤ s then (1 : ℝ) else 0) -
        (if 1 / 2 < |x i - m| ∧ s < x i then (1 : ℝ) else 0) := by
    rw [shiftedPoint_def]
    by_cases h1 : |x i - m| ≤ 1 / 2
    · simp only [h1, not_lt.2 h1, false_and, ↓reduceIte, add_zero, sub_zero]
    · have hgt : 1 / 2 < |x i - m| := lt_of_not_ge h1
      by_cases h2 : x i ≤ s
      · simp only [h1, hgt, h2, not_lt.2 h2, and_self, and_false, ↓reduceIte, sub_zero]
      · simp only [h1, hgt, h2, lt_of_not_ge h2, and_self, and_false, ↓reduceIte, add_zero]
  dsimp only [m] at hshift
  simp_rw [hshift, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole]

private lemma avg_sub_sq_eq {n : ℕ} [NeZero n] (y : Fin n → ℝ) (α : ℝ) :
    let μ := (∑ i : Fin n, y i) / n
    (n : ℝ)⁻¹ * ∑ i : Fin n, (α - y i) ^ 2 =
      (α - μ) ^ 2 + ((n : ℝ)⁻¹ * ∑ i : Fin n, y i ^ 2 - μ ^ 2) := by
  intro μ
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hsum_y : ∑ i : Fin n, y i = (n : ℝ) * μ := by dsimp [μ]; field_simp [hn]
  have hsq : ∑ i : Fin n, (α - y i) ^ 2 =
      (n : ℝ) * α ^ 2 - 2 * α * (∑ i : Fin n, y i) + ∑ i : Fin n, y i ^ 2 := by
    have hfun : (fun i : Fin n ↦ (α - y i) ^ 2) =
        fun i : Fin n ↦ α ^ 2 - (2 * α) * y i + y i ^ 2 := by ext i; ring
    rw [hfun, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsq, hsum_y]; field_simp [hn]; ring

/-- On `[s, e] ⊆ [0, 1]` free of antipodal points, the expected squared distance equals
`(α - intervalCritical s e x) ^ 2 + C` for a constant `C` independent of `α ∈ [s, e]`. -/
theorem integral_dist_sq_empiricalCircle_eq_on_Icc {n : ℕ} [NeZero n] {s e : ℝ}
    (hs0 : 0 ≤ s) (he1 : e ≤ 1) (hse : s < e) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Ico 0 1)
    (ha : ∀ i, antipodalPoint (x i) ∉ Set.Ioo s e) {α : ℝ} (hα : α ∈ Set.Icc s e) :
    ∫ z, dist z (α : UnitAddCircle) ^ 2 ∂(empiricalCircleMeasure x : Measure UnitAddCircle) =
      (α - intervalCritical s e x) ^ 2 +
        ((n : ℝ)⁻¹ * ∑ i : Fin n, shiftedPoint s ((s + e) / 2) (x i) ^ 2 -
          intervalCritical s e x ^ 2) := by
  let y : Fin n → ℝ := fun i ↦ shiftedPoint s ((s + e) / 2) (x i)
  rw [integral_dist_sq_empiricalCircle]
  have hterm : ∑ i : Fin n, dist (x i : UnitAddCircle) (α : UnitAddCircle) ^ 2 =
      ∑ i : Fin n, (α - y i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦
      dist_unitAddCircle_coe_sq_eq_shiftedPoint hs0 he1 hse (hx i) (ha i) hα
  rw [hterm, avg_sub_sq_eq y α, ← intervalCritical_eq_avg_shiftedPoint]

/-- On any antipode-free subinterval `[s, e] ⊆ [0, 1]`,
`α ↦ ∫ z, dist z (α : UnitAddCircle) ^ 2 ∂(empiricalCircleMeasure x)` is convex on `[s, e]`. -/
theorem convexOn_integral_dist_sq_empiricalCircle {n : ℕ} [NeZero n] {s e : ℝ}
    (hs0 : 0 ≤ s) (he1 : e ≤ 1) (hse : s < e) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Ico 0 1)
    (ha : ∀ i, antipodalPoint (x i) ∉ Set.Ioo s e) :
    ConvexOn ℝ (Set.Icc s e) fun α : ℝ ↦
      ∫ z, dist z (α : UnitAddCircle) ^ 2
        ∂(empiricalCircleMeasure x : Measure UnitAddCircle) := by
  let c := intervalCritical s e x
  let C := (n : ℝ)⁻¹ * ∑ i : Fin n, shiftedPoint s ((s + e) / 2) (x i) ^ 2 - c ^ 2
  have hconv : ConvexOn ℝ (Set.Icc s e) fun α : ℝ ↦ (α - c) ^ 2 + C :=
    ((convexOn_sub_sq c).subset (Set.subset_univ _) (convex_Icc s e)).add
      (convexOn_const C (convex_Icc s e))
  exact hconv.congr fun _ hα ↦
    (integral_dist_sq_empiricalCircle_eq_on_Icc hs0 he1 hse x hx ha hα).symm

/-- On `(s, e) ⊆ (0, 1)` free of antipodal points,
`t ↦ ∫ z, dist z (t : UnitAddCircle) ^ 2 ∂(empiricalCircleMeasure x)` has derivative
`2 * (α - intervalCritical s e x)` at `α ∈ (s, e)`. -/
theorem hasDerivAt_integral_dist_sq_empiricalCircle {n : ℕ} [NeZero n] {s e : ℝ}
    (hs0 : 0 ≤ s) (he1 : e ≤ 1) (hse : s < e) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Ico 0 1)
    (ha : ∀ i, antipodalPoint (x i) ∉ Set.Ioo s e) {α : ℝ} (hα : α ∈ Set.Ioo s e) :
    HasDerivAt
      (fun t : ℝ ↦
        ∫ z, dist z (t : UnitAddCircle) ^ 2 ∂(empiricalCircleMeasure x : Measure UnitAddCircle))
      (2 * (α - intervalCritical s e x)) α := by
  let c := intervalCritical s e x
  let C := (n : ℝ)⁻¹ * ∑ i : Fin n, shiftedPoint s ((s + e) / 2) (x i) ^ 2 - c ^ 2
  refine ((hasDerivAt_sub_sq c α).add_const C).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hα] with t ht
  exact integral_dist_sq_empiricalCircle_eq_on_Icc hs0 he1 hse x hx ha (Ioo_subset_Icc_self ht)

/-- Clamping a candidate critical value `c` to `[s, e]`. -/
def clampCandidate (s e c : ℝ) : ℝ :=
  if c < s then s else if e < c then e else c

/-- Definitional unfolding of `clampCandidate`. -/
theorem clampCandidate_def (s e c : ℝ) :
    clampCandidate s e c = if c < s then s else if e < c then e else c := by
  rfl

/-- `clampCandidate s e c ∈ [s, e]` whenever `s ≤ e`. -/
theorem clampCandidate_mem_Icc {s e : ℝ} (hse : s ≤ e) (c : ℝ) :
    clampCandidate s e c ∈ Set.Icc s e := by
  rw [clampCandidate_def]
  split_ifs with h1 h2
  · exact left_mem_Icc.2 hse
  · exact right_mem_Icc.2 hse
  · exact ⟨not_lt.1 h1, not_lt.1 h2⟩

/-- Either `clampCandidate s e c` equals an endpoint `s` or `e`, or `s < c ∧ c < e` and
`clampCandidate s e c = c`. -/
theorem clampCandidate_mem_or_endpoint {s e : ℝ} (c : ℝ) :
    clampCandidate s e c = s ∨ clampCandidate s e c = e ∨
      (s < c ∧ c < e ∧ clampCandidate s e c = c) := by
  rw [clampCandidate_def]
  split_ifs with h1 h2
  · left; rfl
  · right; left; rfl
  · rcases eq_or_lt_of_le (not_lt.1 h1) with rfl | hlt1
    · left; rfl
    · rcases eq_or_lt_of_le (not_lt.1 h2) with rfl | hlt2
      · right; left; rfl
      · right; right; exact ⟨hlt1, hlt2, rfl⟩

/-- `clampCandidate s e (intervalCritical s e x)` minimizes the squared-distance integral on
`[s, e]`. -/
theorem integral_dist_sq_empiricalCircle_clampCandidate_le {n : ℕ} [NeZero n] {s e : ℝ}
    (hs0 : 0 ≤ s) (he1 : e ≤ 1) (hse : s < e) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Ico 0 1)
    (ha : ∀ i, antipodalPoint (x i) ∉ Set.Ioo s e) {α : ℝ} (hα : α ∈ Set.Icc s e) :
    ∫ z, dist z (clampCandidate s e (intervalCritical s e x) : UnitAddCircle) ^ 2
        ∂(empiricalCircleMeasure x : Measure UnitAddCircle) ≤
      ∫ z, dist z (α : UnitAddCircle) ^ 2
        ∂(empiricalCircleMeasure x : Measure UnitAddCircle) := by
  let c := intervalCritical s e x
  let αstar := clampCandidate s e c
  rw [integral_dist_sq_empiricalCircle_eq_on_Icc hs0 he1 hse x hx ha
      (clampCandidate_mem_Icc hse.le c),
    integral_dist_sq_empiricalCircle_eq_on_Icc hs0 he1 hse x hx ha hα]
  have hsq : (αstar - c) ^ 2 ≤ (α - c) ^ 2 := by
    dsimp [αstar]; rw [clampCandidate_def]
    split_ifs with h1 h2
    · nlinarith [hα.1]
    · nlinarith [hα.2]
    · rw [sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
  linarith

/-- `IsMinOn` formulation of exact minimization on `[s, e]` at
`clampCandidate s e (intervalCritical s e x)`. -/
theorem isMinOn_integral_dist_sq_empiricalCircle_clampCandidate {n : ℕ} [NeZero n] {s e : ℝ}
    (hs0 : 0 ≤ s) (he1 : e ≤ 1) (hse : s < e) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Ico 0 1)
    (ha : ∀ i, antipodalPoint (x i) ∉ Set.Ioo s e) :
    IsMinOn
      (fun α : ℝ ↦
        ∫ z, dist z (α : UnitAddCircle) ^ 2 ∂(empiricalCircleMeasure x : Measure UnitAddCircle))
      (Set.Icc s e) (clampCandidate s e (intervalCritical s e x)) := fun _ hα ↦
  integral_dist_sq_empiricalCircle_clampCandidate_le hs0 he1 hse x hx ha hα

end IntervalOptimization

section CandidateAlgorithmAndComplexity

/-- The finite set of antipodal points `{antipodalPoint (x i) | i : Fin n}`. -/
def antipodeSet {n : ℕ} (x : Fin n → ℝ) : Finset ℝ := by
  classical
  exact Finset.univ.image fun i : Fin n ↦ antipodalPoint (x i)

/-- Definitional unfolding of `antipodeSet`. -/
theorem antipodeSet_def {n : ℕ} (x : Fin n → ℝ) :
    antipodeSet x = by
      classical
      exact Finset.univ.image fun i : Fin n ↦ antipodalPoint (x i) := by
  rfl

/-- Membership characterization for `antipodeSet`. -/
@[simp]
theorem mem_antipodeSet_iff {n : ℕ} (x : Fin n → ℝ) (y : ℝ) :
    y ∈ antipodeSet x ↔ ∃ i : Fin n, antipodalPoint (x i) = y := by
  classical
  rw [antipodeSet_def, Finset.mem_image]
  simp

/-- The finite set of partition points `{0, 1} ∪ antipodeSet x` of `[0, 1]`. -/
def antipodalPartitionSet {n : ℕ} (x : Fin n → ℝ) : Finset ℝ := by
  classical
  exact insert 0 (insert 1 (antipodeSet x))

/-- Definitional unfolding of `antipodalPartitionSet`. -/
theorem antipodalPartitionSet_def {n : ℕ} (x : Fin n → ℝ) :
    antipodalPartitionSet x = by
      classical
      exact insert 0 (insert 1 (antipodeSet x)) := by
  rfl

/-- Membership characterization for `antipodalPartitionSet`. -/
@[simp]
theorem mem_antipodalPartitionSet_iff {n : ℕ} (x : Fin n → ℝ) (y : ℝ) :
    y ∈ antipodalPartitionSet x ↔ y = 0 ∨ y = 1 ∨ y ∈ antipodeSet x := by
  classical
  rw [antipodalPartitionSet_def, Finset.mem_insert, Finset.mem_insert]

/-- Strictly increasing sorted list of partition points `0 = p_0 < p_1 < ... < p_k = 1`. -/
def antipodalPartition {n : ℕ} (x : Fin n → ℝ) : List ℝ := by
  classical
  exact (antipodalPartitionSet x).sort (· ≤ ·)

/-- Definitional unfolding of `antipodalPartition`. -/
theorem antipodalPartition_def {n : ℕ} (x : Fin n → ℝ) :
    antipodalPartition x = by
      classical
      exact (antipodalPartitionSet x).sort (· ≤ ·) := by
  rfl

/-- Adjacent pairs `(p_j, p_{j+1})` along a list `l : List ℝ`. -/
def adjacentPairs : List ℝ → List (ℝ × ℝ)
  | a :: b :: t => (a, b) :: adjacentPairs (b :: t)
  | _ => []

/-- Unfolding of `adjacentPairs` on the empty list. -/
@[simp]
theorem adjacentPairs_nil : adjacentPairs [] = [] := by
  rfl

/-- Unfolding of `adjacentPairs` on a singleton list. -/
@[simp]
theorem adjacentPairs_singleton (a : ℝ) : adjacentPairs [a] = [] := by
  rfl

/-- Unfolding of `adjacentPairs` on a list of length at least two. -/
@[simp]
theorem adjacentPairs_cons_cons (a b : ℝ) (t : List ℝ) :
    adjacentPairs (a :: b :: t) = (a, b) :: adjacentPairs (b :: t) := by
  rfl

private lemma adjacentPairs_length (l : List ℝ) :
    (adjacentPairs l).length = l.length - 1 := by
  match l with
  | [] => rfl
  | [_] => rfl
  | _ :: b :: t => simp [adjacentPairs, adjacentPairs_length (b :: t)]

private lemma mem_adjacentPairs_bounds {l : List ℝ} (hl : l.Pairwise (· < ·))
    {s e : ℝ} (hse : (s, e) ∈ adjacentPairs l) : s < e ∧ s ∈ l ∧ e ∈ l := by
  match l with
  | [] => simp [adjacentPairs] at hse
  | [_] => simp [adjacentPairs] at hse
  | a :: b :: t =>
    simp only [adjacentPairs, List.mem_cons, Prod.mk.injEq] at hse
    have hl' := List.pairwise_cons.1 hl
    rcases hse with ⟨rfl, rfl⟩ | htail
    · exact ⟨hl'.1 _ (by simp), by simp, by simp⟩
    · obtain ⟨hlt, hs, he⟩ := mem_adjacentPairs_bounds hl'.2 htail
      exact ⟨hlt, by simp [hs], by simp [he]⟩

private lemma notMem_Ioo_of_mem_adjacentPairs {l : List ℝ} (hl : l.Pairwise (· < ·))
    {s e : ℝ} (hse : (s, e) ∈ adjacentPairs l) {p : ℝ} (hp : p ∈ l) : p ∉ Set.Ioo s e := by
  match l with
  | [] => simp at hp
  | [_] => simp [adjacentPairs] at hse
  | a :: b :: t =>
    have hl' := List.pairwise_cons.1 hl
    simp only [adjacentPairs, List.mem_cons, Prod.mk.injEq] at hse
    rcases hse with ⟨rfl, rfl⟩ | htail
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | ht
      · exact fun h ↦ lt_irrefl _ h.1
      · exact fun h ↦ lt_irrefl _ h.2
      · exact fun h ↦ lt_asymm h.2 ((List.pairwise_cons.1 hl'.2).1 p ht)
    · rw [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact fun h ↦ lt_asymm h.1 (hl'.1 s (mem_adjacentPairs_bounds hl'.2 htail).2.1)
      · exact notMem_Ioo_of_mem_adjacentPairs hl'.2 htail hp'

private lemma exists_mem_adjacentPairs_Icc {l : List ℝ} (hl : l.Pairwise (· < ·))
    (hle : 2 ≤ l.length) {lo hi α : ℝ} (hlo : l.head? = some lo)
    (hhi : l.getLast? = some hi) (hlo_le : lo ≤ α) (hα_hi : α ≤ hi) :
    ∃ p ∈ adjacentPairs l, α ∈ Set.Icc p.1 p.2 := by
  match l with
  | [] => simp at hle
  | [_] => simp at hle
  | [a, b] =>
    simp only [List.head?_cons, Option.some.injEq] at hlo
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hhi
    exact ⟨(a, b), by simp [adjacentPairs], hlo ▸ hlo_le, hhi ▸ hα_hi⟩
  | a :: b :: c :: t =>
    simp only [List.head?_cons, Option.some.injEq] at hlo
    by_cases hαb : α ≤ b
    · exact ⟨(a, b), by simp [adjacentPairs], hlo ▸ hlo_le, hαb⟩
    · have hl' := (List.pairwise_cons.1 hl).2
      have hhi' : (b :: c :: t).getLast? = some hi := by
        simpa [List.getLast?_cons_cons] using hhi
      obtain ⟨p, hp, hpIcc⟩ :=
        exists_mem_adjacentPairs_Icc hl' (by simp) rfl hhi' (lt_of_not_ge hαb).le hα_hi
      exact ⟨p, List.mem_cons_of_mem _ hp, hpIcc⟩

private lemma head_adjacentPairs_mem {l : List ℝ} (hl : l.Pairwise (· < ·))
    (hle : 2 ≤ l.length) {lo : ℝ} (hlo : l.head? = some lo) :
    ∃ e₀, (lo, e₀) ∈ adjacentPairs l ∧ ∀ y ∈ l, y ≠ lo → e₀ ≤ y := by
  match l with
  | [] => simp at hle
  | [_] => simp at hle
  | a :: b :: t =>
    simp only [List.head?_cons, Option.some.injEq] at hlo
    subst hlo
    refine ⟨b, by simp [adjacentPairs], fun y hy hne ↦ ?_⟩
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | ht
    · exact False.elim (hne rfl)
    · exact le_rfl
    · exact ((List.pairwise_cons.1 (List.pairwise_cons.1 hl).2).1 y ht).le

private lemma last_adjacentPairs_mem {l : List ℝ} (hl : l.Pairwise (· < ·))
    (hle : 2 ≤ l.length) {hi : ℝ} (hhi : l.getLast? = some hi) :
    ∃ s₁, (s₁, hi) ∈ adjacentPairs l ∧ ∀ y ∈ l, y ≠ hi → y ≤ s₁ := by
  match l with
  | [] => simp at hle
  | [_] => simp at hle
  | [a, b] =>
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hhi
    subst hhi
    refine ⟨a, by simp [adjacentPairs], fun y hy hne ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact le_rfl
    · exact False.elim (hne rfl)
  | a :: b :: c :: t =>
    have hl' := (List.pairwise_cons.1 hl).2
    have hhi' : (b :: c :: t).getLast? = some hi := by
      simpa [List.getLast?_cons_cons] using hhi
    obtain ⟨s₁, hs₁, hmax⟩ := last_adjacentPairs_mem hl' (by simp) hhi'
    refine ⟨s₁, List.mem_cons_of_mem _ hs₁, fun y hy hne ↦ ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact ((List.pairwise_cons.1 hl).1 s₁ (mem_adjacentPairs_bounds hl' hs₁).2.1).le
    · exact hmax y hy' hne

private lemma length_filter_lt_of_exists_not {α : Type*} (l : List α) (p : α → Bool)
    (h : ∃ a ∈ l, p a = false) : (l.filter p).length + 1 ≤ l.length := by
  induction l with
  | nil => rcases h with ⟨_, hmem, _⟩; simp at hmem
  | cons x xs ih =>
    rcases h with ⟨a, ha, hpa⟩
    rcases List.mem_cons.1 ha with rfl | hxs
    · rw [List.filter_cons_of_neg (by simp [hpa])]
      exact Nat.add_le_add_right (List.length_filter_le p xs) 1
    · have ih' := ih ⟨a, hxs, hpa⟩
      by_cases hpx : p x = true
      · rw [List.filter_cons_of_pos hpx]
        simpa [List.length_cons] using Nat.add_le_add_right ih' 1
      · rw [List.filter_cons_of_neg hpx]; exact ih'.trans (Nat.le_succ _)

/-- Boundary candidates `{0} ∪ {antipodalPoint (x i) | i : Fin n}` on `UnitAddCircle`. -/
def empiricalCircleBoundary {n : ℕ} (x : Fin n → ℝ) : Finset UnitAddCircle := by
  classical
  exact insert 0 (Finset.univ.image fun i : Fin n ↦ (antipodalPoint (x i) : UnitAddCircle))

/-- Definitional unfolding of `empiricalCircleBoundary`. -/
theorem empiricalCircleBoundary_def {n : ℕ} (x : Fin n → ℝ) :
    empiricalCircleBoundary x = by
      classical
      exact insert 0
        (Finset.univ.image fun i : Fin n ↦ (antipodalPoint (x i) : UnitAddCircle)) := by
  rfl

/-- Membership characterization for `empiricalCircleBoundary`. -/
@[simp]
theorem mem_empiricalCircleBoundary_iff {n : ℕ} (x : Fin n → ℝ) (z : UnitAddCircle) :
    z ∈ empiricalCircleBoundary x ↔
      z = 0 ∨ ∃ i : Fin n, (antipodalPoint (x i) : UnitAddCircle) = z := by
  classical
  rw [empiricalCircleBoundary_def, Finset.mem_insert, Finset.mem_image]
  simp

/-- Repaired Algorithm H.1: boundary points
`empiricalCircleBoundary x` together with all strictly interior critical points across all
subintervals of `antipodalPartition x`. -/
def empiricalCircleCandidates {n : ℕ} (x : Fin n → ℝ) : Finset UnitAddCircle := by
  classical
  exact empiricalCircleBoundary x ∪
    (((adjacentPairs (antipodalPartition x)).filter fun p ↦
        p.1 < intervalCritical p.1 p.2 x ∧ intervalCritical p.1 p.2 x < p.2).map
      fun p ↦ (intervalCritical p.1 p.2 x : UnitAddCircle)).toFinset

/-- Definitional unfolding of `empiricalCircleCandidates`. -/
theorem empiricalCircleCandidates_def {n : ℕ} (x : Fin n → ℝ) :
    empiricalCircleCandidates x = by
      classical
      exact empiricalCircleBoundary x ∪
        (((adjacentPairs (antipodalPartition x)).filter fun p ↦
            p.1 < intervalCritical p.1 p.2 x ∧ intervalCritical p.1 p.2 x < p.2).map
          fun p ↦ (intervalCritical p.1 p.2 x : UnitAddCircle)).toFinset := by
  rfl

/-- `0 ∈ empiricalCircleCandidates x`, so `empiricalCircleCandidates x` is nonempty. -/
theorem empiricalCircleCandidates_nonempty {n : ℕ} (x : Fin n → ℝ) :
    (empiricalCircleCandidates x).Nonempty := by
  classical
  refine ⟨0, ?_⟩
  rw [empiricalCircleCandidates_def]
  exact Finset.mem_union_left _ (by simp)

private lemma antipodalPartitionSet_subset_Icc {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ico 0 1) : ∀ y ∈ antipodalPartitionSet x, y ∈ Set.Icc 0 1 := by
  intro y hy
  simp only [mem_antipodalPartitionSet_iff, mem_antipodeSet_iff] at hy
  rcases hy with rfl | rfl | ⟨i, rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact Ico_subset_Icc_self (antipodalPoint_mem_Ico (hx i))

private lemma one_notMem_antipodeSet {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ico 0 1) : (1 : ℝ) ∉ antipodeSet x := by
  intro h; rw [mem_antipodeSet_iff] at h
  rcases h with ⟨i, hi⟩; linarith [(antipodalPoint_mem_Ico (hx i)).2]

private lemma antipodalPartition_props {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Set.Ico 0 1) :
    (antipodalPartition x).Pairwise (· < ·) ∧ 2 ≤ (antipodalPartition x).length ∧
      (antipodalPartition x).head? = some 0 ∧ (antipodalPartition x).getLast? = some 1 ∧
      ∀ y, y ∈ antipodalPartition x ↔ y ∈ antipodalPartitionSet x := by
  classical
  have hl_lt : (antipodalPartition x).Pairwise (· < ·) := by
    rw [antipodalPartition_def]; exact (Finset.sortedLT_sort _).pairwise
  have hmem : ∀ y, y ∈ antipodalPartition x ↔ y ∈ antipodalPartitionSet x := fun y ↦ by
    rw [antipodalPartition_def, Finset.mem_sort]
  have hne : (antipodalPartitionSet x).Nonempty := ⟨0, by simp⟩
  have hcard : 2 ≤ (antipodalPartitionSet x).card := by
    have hsub : ({0, 1} : Finset ℝ) ⊆ antipodalPartitionSet x := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> simp
    exact (Finset.card_pair (zero_ne_one : (0 : ℝ) ≠ 1)).symm ▸ Finset.card_le_card hsub
  have hlen : 2 ≤ (antipodalPartition x).length := by
    rw [antipodalPartition_def, Finset.length_sort]; exact hcard
  have hmin : (antipodalPartitionSet x).min' hne = 0 :=
    le_antisymm (Finset.min'_le _ 0 (by simp))
      (Finset.le_min' _ _ _ fun y hy ↦ (antipodalPartitionSet_subset_Icc hx y hy).1)
  have hmax : (antipodalPartitionSet x).max' hne = 1 :=
    le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ (antipodalPartitionSet_subset_Icc hx y hy).2)
      (Finset.le_max' _ 1 (by simp))
  have hhead : (antipodalPartition x).head? = some 0 := by
    have hpos : 0 < (antipodalPartition x).length := by omega
    have h0' : (antipodalPartition x)[0] = 0 := by
      simp only [antipodalPartition_def]
      exact (@Finset.sorted_zero_eq_min' _ _ (antipodalPartitionSet x)
        (by simpa [antipodalPartition_def] using hpos)).trans hmin
    cases hl_eq : antipodalPartition x with
    | nil => simp [hl_eq] at hpos
    | cons a t => simpa [hl_eq] using h0'
  have hlast : (antipodalPartition x).getLast? = some 1 := by
    have hne_l : antipodalPartition x ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpos : (antipodalPartition x).length - 1 < (antipodalPartition x).length := by omega
    have h1' : (antipodalPartition x)[(antipodalPartition x).length - 1] = 1 := by
      simp only [antipodalPartition_def]
      exact (@Finset.sorted_last_eq_max' _ _ (antipodalPartitionSet x)
        (by simpa [antipodalPartition_def] using hpos)).trans hmax
    rw [List.getLast?_eq_some_getLast hne_l, List.getLast_eq_getElem]
    exact congrArg some h1'
  exact ⟨hl_lt, hlen, hhead, hlast, hmem⟩

private lemma intervalCritical_first_last_diff {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (h0 : (0 : ℝ) ∉ antipodeSet x)
    {e₀ s₁ : ℝ} (he₀_pos : 0 < e₀) (he₀_le : ∀ i, e₀ ≤ antipodalPoint (x i))
    (hs₁_lt : s₁ < 1) (hs₁_ge : ∀ i, antipodalPoint (x i) ≤ s₁) :
    intervalCritical s₁ 1 x = intervalCritical 0 e₀ x + 1 := by
  classical
  have hne_half : ∀ i : Fin n, x i ≠ 1 / 2 := fun i hi ↦ h0 <| by
    rw [mem_antipodeSet_iff]; refine ⟨i, ?_⟩
    rw [hi, antipodalPoint_of_ge le_rfl]; norm_num
  have hshift0 (i : Fin n) :
      shiftedPoint 0 ((0 + e₀) / 2) (x i) = x i - (if 1 / 2 < x i then (1 : ℝ) else 0) := by
    rw [shiftedPoint_def]
    by_cases hlt : x i < 1 / 2
    · have ha := he₀_le i; rw [antipodalPoint_of_lt hlt] at ha
      have habs : |x i - (0 + e₀) / 2| ≤ 1 / 2 :=
        abs_le.2 ⟨by linarith, by linarith⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h habs)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_asymm hlt h)), sub_zero]
    · have hgt : 1 / 2 < x i := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm (hne_half i))
      have ha := he₀_le i; rw [antipodalPoint_of_ge hgt.le] at ha
      have habs : 1 / 2 < |x i - (0 + e₀) / 2| :=
        (by linarith : 1 / 2 < x i - (0 + e₀) / 2).trans_le (le_abs_self _)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.2 habs) h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.2 (by linarith) h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt))]
  have hshift1 (i : Fin n) :
      shiftedPoint s₁ ((s₁ + 1) / 2) (x i) = x i + (if x i < 1 / 2 then (1 : ℝ) else 0) := by
    rw [shiftedPoint_def]
    by_cases hlt : x i < 1 / 2
    · have ha := hs₁_ge i; rw [antipodalPoint_of_lt hlt] at ha
      have habs : 1 / 2 < |x i - (s₁ + 1) / 2| := by
        rw [abs_sub_comm]
        exact (by linarith : 1 / 2 < (s₁ + 1) / 2 - x i).trans_le (le_abs_self _)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((not_le.2 habs) h)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by linarith))),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt))]
    · have hgt : 1 / 2 < x i := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm (hne_half i))
      have ha := hs₁_ge i; rw [antipodalPoint_of_ge hgt.le] at ha
      have habs : |x i - (s₁ + 1) / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h habs)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h)), add_zero]
  rw [intervalCritical_eq_avg_shiftedPoint, intervalCritical_eq_avg_shiftedPoint]
  simp_rw [hshift0, hshift1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hpart : (∑ i : Fin n, if x i < 1 / 2 then (1 : ℝ) else 0) +
      (∑ i : Fin n, if 1 / 2 < x i then (1 : ℝ) else 0) = n := by
    rw [← Finset.sum_add_distrib]
    have hterm (i : Fin n) :
        (if x i < 1 / 2 then (1 : ℝ) else 0) + (if 1 / 2 < x i then (1 : ℝ) else 0) = 1 := by
      by_cases hlt : x i < 1 / 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hlt)),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (lt_asymm hlt h)), add_zero]
      · have hgt : 1 / 2 < x i := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm (hne_half i))
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hlt h)),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hgt)), zero_add]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum_eq : (∑ i : Fin n, x i) + (∑ i : Fin n, if x i < 1 / 2 then (1 : ℝ) else 0) =
      ((∑ i : Fin n, x i) - ∑ i : Fin n, if 1 / 2 < x i then (1 : ℝ) else 0) + n := by
    linarith [hpart]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [hsum_eq, add_div, div_self hn]

/-- **Proposition 8 (`\label{prop:complexity_empirical_circle}`, complexity bound)**: For any
empirical sample `x : Fin n → ℝ` with `x i ∈ [0, 1)` (`n ≥ 1`), the repaired candidate set
`empiricalCircleCandidates x` has cardinality at most `2 * n + 1`. -/
theorem empiricalCircleCandidates_card_le {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico 0 1) :
    (empiricalCircleCandidates x).card ≤ 2 * n + 1 := by
  classical
  let l := antipodalPartition x
  let pred : ℝ × ℝ → Bool := fun p ↦
    decide (p.1 < intervalCritical p.1 p.2 x ∧ intervalCritical p.1 p.2 x < p.2)
  have hbound_card : (empiricalCircleBoundary x).card ≤ n + 1 := by
    rw [empiricalCircleBoundary_def]
    calc (insert 0 (Finset.univ.image fun i : Fin n ↦
            (antipodalPoint (x i) : UnitAddCircle))).card
        ≤ (Finset.univ.image fun i : Fin n ↦
            (antipodalPoint (x i) : UnitAddCircle)).card + 1 := Finset.card_insert_le _ _
      _ ≤ Finset.univ.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = n + 1 := by simp [Fintype.card_fin]
  have hint_card :
      (((adjacentPairs l).filter fun p ↦
          p.1 < intervalCritical p.1 p.2 x ∧ intervalCritical p.1 p.2 x < p.2).map
        fun p ↦ (intervalCritical p.1 p.2 x : UnitAddCircle)).toFinset.card ≤
      ((adjacentPairs l).filter pred).length := by
    have h1 := List.toFinset_card_le
      (((adjacentPairs l).filter fun p ↦
        p.1 < intervalCritical p.1 p.2 x ∧ intervalCritical p.1 p.2 x < p.2).map
        fun p ↦ (intervalCritical p.1 p.2 x : UnitAddCircle))
    rw [List.length_map] at h1
    simpa [pred] using h1
  have h1not : (1 : ℝ) ∉ antipodeSet x := one_notMem_antipodeSet hx
  have hint_le_n : ((adjacentPairs l).filter pred).length ≤ n := by
    by_cases h0 : (0 : ℝ) ∈ antipodeSet x
    · have hP : antipodalPartitionSet x = insert 1 (antipodeSet x) := by
        rw [antipodalPartitionSet_def, Finset.insert_comm, Finset.insert_eq_of_mem h0]
      have hl_len : l.length ≤ n + 1 := by
        dsimp only [l]
        rw [antipodalPartition_def, Finset.length_sort, hP, Finset.card_insert_of_notMem h1not,
          antipodeSet_def]
        exact (Nat.add_le_add_right Finset.card_image_le 1).trans_eq (by simp [Fintype.card_fin])
      calc ((adjacentPairs l).filter pred).length ≤ (adjacentPairs l).length :=
            List.length_filter_le _ _
        _ = l.length - 1 := adjacentPairs_length l
        _ ≤ n := by omega
    · have h0not' : (0 : ℝ) ∉ insert 1 (antipodeSet x) := by
        simpa [Finset.mem_insert, zero_ne_one] using h0
      have hl_len : l.length ≤ n + 2 := by
        dsimp only [l]
        rw [antipodalPartition_def, Finset.length_sort, antipodalPartitionSet_def,
          Finset.card_insert_of_notMem h0not', Finset.card_insert_of_notMem h1not,
          antipodeSet_def]
        exact (Nat.add_le_add_right Finset.card_image_le 2).trans_eq (by simp [Fintype.card_fin])
      obtain ⟨hl_lt, hlen, hhead, hlast, hmem⟩ := antipodalPartition_props hx
      obtain ⟨e₀, he₀_mem, he₀_min⟩ := head_adjacentPairs_mem hl_lt hlen hhead
      obtain ⟨s₁, hs₁_mem, hs₁_max⟩ := last_adjacentPairs_mem hl_lt hlen hlast
      have hdiff := intervalCritical_first_last_diff h0
        (mem_adjacentPairs_bounds hl_lt he₀_mem).1
        (fun i ↦ he₀_min _ ((hmem _).2 (by simp))
          fun heq ↦ h0 (heq ▸ (mem_antipodeSet_iff x _).2 ⟨i, rfl⟩))
        (mem_adjacentPairs_bounds hl_lt hs₁_mem).1
        (fun i ↦ hs₁_max _ ((hmem _).2 (by simp))
          fun heq ↦ h1not (heq ▸ (mem_antipodeSet_iff x _).2 ⟨i, rfl⟩))
      have hex_false : ∃ p ∈ adjacentPairs l, pred p = false := by
        by_cases hfirst : pred (0, e₀) = true
        · refine ⟨(s₁, 1), hs₁_mem, ?_⟩
          simp only [pred, decide_eq_true_eq] at hfirst
          simp only [pred, decide_eq_false_iff_not]
          intro hsec
          linarith [hfirst.1, hsec.2, hdiff]
        · exact ⟨(0, e₀), he₀_mem, Bool.eq_false_iff.2 hfirst⟩
      have hflt := length_filter_lt_of_exists_not (adjacentPairs l) pred hex_false
      rw [adjacentPairs_length l] at hflt
      omega
  rw [empiricalCircleCandidates_def]
  exact (Finset.card_union_le _ _).trans
    ((Nat.add_le_add hbound_card (hint_card.trans hint_le_n)).trans_eq (by ring))

/-- Every `empiricalCircleMeasure x` supported on `[0, 1)` attains its Fréchet variance at a point
in `empiricalCircleCandidates x`. -/
theorem exists_mem_empiricalCircleCandidates_isFrechetBarycenter {n : ℕ} [NeZero n]
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Ico 0 1) :
    ∃ α ∈ empiricalCircleCandidates x,
      TauCeti.IsFrechetBarycenter 2 (empiricalCircleMeasure x : Measure UnitAddCircle) α := by
  classical
  have hle_any : ∀ α : UnitAddCircle, ∃ β ∈ empiricalCircleCandidates x,
      ∫ z, dist z β ^ 2 ∂(empiricalCircleMeasure x : Measure UnitAddCircle) ≤
        ∫ z, dist z α ^ 2 ∂(empiricalCircleMeasure x : Measure UnitAddCircle) := by
    intro α
    have h_univ : ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 1 = Set.univ := by
      simpa using AddCircle.coe_image_Icc_eq (1 : ℝ) 0
    have hα_mem : α ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 1 := h_univ ▸ Set.mem_univ _
    rcases hα_mem with ⟨t, ht, rfl⟩
    obtain ⟨hl_lt, hlen, hhead, hlast, hmem⟩ := antipodalPartition_props hx
    obtain ⟨⟨s, e⟩, hp_mem, ht_Icc⟩ :=
      exists_mem_adjacentPairs_Icc hl_lt hlen hhead hlast ht.1 ht.2
    have hbounds := mem_adjacentPairs_bounds hl_lt hp_mem
    have hs01 := antipodalPartitionSet_subset_Icc hx s ((hmem s).1 hbounds.2.1)
    have he01 := antipodalPartitionSet_subset_Icc hx e ((hmem e).1 hbounds.2.2)
    have ha : ∀ i, antipodalPoint (x i) ∉ Set.Ioo s e := fun i ↦
      notMem_Ioo_of_mem_adjacentPairs hl_lt hp_mem ((hmem _).2 (by simp))
    let c := intervalCritical s e x
    have htstar_le :=
      integral_dist_sq_empiricalCircle_clampCandidate_le hs01.1 he01.2 hbounds.1 x hx ha ht_Icc
    have htstar_mem : (clampCandidate s e c : UnitAddCircle) ∈ empiricalCircleCandidates x := by
      have hpart_mem (u : ℝ) (hu : u ∈ antipodalPartitionSet x) :
          (u : UnitAddCircle) ∈ empiricalCircleBoundary x := by
        simp only [mem_antipodalPartitionSet_iff, mem_antipodeSet_iff] at hu
        rcases hu with rfl | rfl | ⟨i, rfl⟩
        · simp
        · rw [mem_empiricalCircleBoundary_iff]; left; simp [AddCircle.coe_period]
        · simp
      rw [empiricalCircleCandidates_def]
      rcases clampCandidate_mem_or_endpoint c (s := s) (e := e) with hcs | hce | ⟨hs, he, hceq⟩
      · rw [hcs]; exact Finset.mem_union_left _ (hpart_mem s ((hmem s).1 hbounds.2.1))
      · rw [hce]; exact Finset.mem_union_left _ (hpart_mem e ((hmem e).1 hbounds.2.2))
      · rw [hceq]
        refine Finset.mem_union_right _ ?_
        rw [List.mem_toFinset, List.mem_map]
        exact ⟨(s, e), List.mem_filter.2 ⟨hp_mem, decide_eq_true ⟨hs, he⟩⟩, rfl⟩
    exact ⟨(clampCandidate s e c : UnitAddCircle), htstar_mem, htstar_le⟩
  let f : UnitAddCircle → ℝ :=
    fun α ↦ ∫ z, dist z α ^ 2 ∂(empiricalCircleMeasure x : Measure UnitAddCircle)
  obtain ⟨α₀, hα₀_mem, hα₀_min⟩ :=
    Finset.exists_mem_eq_inf' (empiricalCircleCandidates_nonempty x) f
  refine ⟨α₀, hα₀_mem, ?_⟩
  rw [isFrechetBarycenter_two_iff]
  refine le_antisymm (frechetVariance_le_integral _ α₀) (by
    rw [frechetVariance_def]
    refine le_ciInf fun α ↦ ?_
    obtain ⟨β, hβ_mem, hβ_le⟩ := hle_any α
    exact (hα₀_min ▸ Finset.inf'_le f hβ_mem).trans hβ_le)

/-- **Proposition 8**: The Fréchet variance of
`empiricalCircleMeasure x` equals the minimum of `W_2^2(empiricalCircleMeasure x, δ_α)` over
`empiricalCircleCandidates x`. -/
theorem frechetVariance_empiricalCircle_eq_inf' {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico 0 1) :
    frechetVariance (empiricalCircleMeasure x : Measure UnitAddCircle) =
      (empiricalCircleCandidates x).inf' (empiricalCircleCandidates_nonempty x) fun α ↦
        (TauCeti.wassersteinEDist 2 (empiricalCircleMeasure x : Measure UnitAddCircle)
          (Measure.dirac α)).toReal ^ 2 := by
  let w2 : UnitAddCircle → ℝ := fun α ↦
    (TauCeti.wassersteinEDist 2 (empiricalCircleMeasure x : Measure UnitAddCircle)
      (Measure.dirac α)).toReal ^ 2
  have hw2_eq (α : UnitAddCircle) :
      w2 α = ∫ z, dist z α ^ 2 ∂(empiricalCircleMeasure x : Measure UnitAddCircle) :=
    wassersteinEDist_sq_empiricalCircle_eq_integral x α
  obtain ⟨α₀, hα₀_mem, hα₀_bary⟩ := exists_mem_empiricalCircleCandidates_isFrechetBarycenter x hx
  refine le_antisymm
    (Finset.le_inf' (empiricalCircleCandidates_nonempty x) w2 fun α _ ↦
      (hw2_eq α).symm ▸ frechetVariance_le_integral _ α)
    ?_
  rw [show frechetVariance (empiricalCircleMeasure x : Measure UnitAddCircle) = w2 α₀ by
    rw [hw2_eq, ← isFrechetBarycenter_two_iff]; exact hα₀_bary]
  exact Finset.inf'_le w2 hα₀_mem

private lemma sqrt_finset_inf'_sq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℝ) (hw : ∀ a, 0 ≤ w a) :
    Real.sqrt (s.inf' hs fun a ↦ w a ^ 2) = s.inf' hs w := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp [Real.sqrt_sq (hw a)]
  | cons a s ha hs ih =>
    rw [Finset.inf'_cons hs (fun a ↦ w a ^ 2), Finset.inf'_cons hs w]
    have hnn_inf : 0 ≤ s.inf' hs w := Finset.le_inf' hs w fun b _ ↦ hw b
    have hsq_inf : Real.sqrt (s.inf' hs fun b ↦ w b ^ 2) ^ 2 = s.inf' hs fun b ↦ w b ^ 2 :=
      Real.sq_sqrt (Finset.le_inf' hs _ fun b _ ↦ sq_nonneg _)
    rcases le_total (w a) (s.inf' hs w) with h1 | h2
    · have hsq : w a ^ 2 ≤ s.inf' hs (fun b ↦ w b ^ 2) := by
        rw [← hsq_inf, ih]; exact pow_le_pow_left₀ (hw a) h1 2
      rw [min_eq_left hsq, min_eq_left h1, Real.sqrt_sq (hw a)]
    · have hsq : s.inf' hs (fun b ↦ w b ^ 2) ≤ w a ^ 2 := by
        rw [← hsq_inf, ih]; exact pow_le_pow_left₀ hnn_inf h2 2
      rw [min_eq_right hsq, min_eq_right h2, ih]

/-- **Proposition 8**: Exact population synchrony of
`empiricalCircleMeasure x` computed from at most `2 * n + 1` evaluations of `W_2^2`. -/
theorem populationSynchrony_empiricalCircle_eq {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico 0 1) :
    populationSynchrony (empiricalCircleMeasure x : Measure UnitAddCircle) =
      1 - Real.sqrt ((empiricalCircleCandidates x).inf'
        (empiricalCircleCandidates_nonempty x) fun α ↦
          (TauCeti.wassersteinEDist 2 (empiricalCircleMeasure x : Measure UnitAddCircle)
            (Measure.dirac α)).toReal ^ 2) / (Real.sqrt 3 / 6) := by
  rw [populationSynchrony_eq_one_sub, syncNormConst_unitAddCircle,
    frechetVariance_empiricalCircle_eq_inf' x hx]

/-- **Proposition 8**: Equivalent `W_2` minimum
representation of `populationSynchrony (empiricalCircleMeasure x)`. -/
theorem populationSynchrony_empiricalCircle_eq_inf'_toReal {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico 0 1) :
    populationSynchrony (empiricalCircleMeasure x : Measure UnitAddCircle) =
      1 - ((empiricalCircleCandidates x).inf'
        (empiricalCircleCandidates_nonempty x) fun α ↦
          (TauCeti.wassersteinEDist 2 (empiricalCircleMeasure x : Measure UnitAddCircle)
            (Measure.dirac α)).toReal) / (Real.sqrt 3 / 6) := by
  rw [populationSynchrony_empiricalCircle_eq x hx,
    sqrt_finset_inf'_sq (empiricalCircleCandidates x) (empiricalCircleCandidates_nonempty x) _
      (fun _ ↦ ENNReal.toReal_nonneg)]

/-- Combined **Proposition 8**: for any empirical
distribution supported on `{x_i}_{i=1}^n ⊂ [0, 1)`, `empiricalCircleCandidates x` is nonempty of
cardinality at most `2 * n + 1`, minimizes `W_2^2(π, δ_α)`, and determines exact
`frechetVariance` and `populationSynchrony`. -/
theorem prop_complexity_empiricalCircle {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ico 0 1) :
    (empiricalCircleCandidates x).Nonempty ∧
      (empiricalCircleCandidates x).card ≤ 2 * n + 1 ∧
      frechetVariance (empiricalCircleMeasure x : Measure UnitAddCircle) =
        (empiricalCircleCandidates x).inf' (empiricalCircleCandidates_nonempty x) (fun α ↦
          (TauCeti.wassersteinEDist 2 (empiricalCircleMeasure x : Measure UnitAddCircle)
            (Measure.dirac α)).toReal ^ 2) ∧
      populationSynchrony (empiricalCircleMeasure x : Measure UnitAddCircle) =
        1 - Real.sqrt ((empiricalCircleCandidates x).inf'
          (empiricalCircleCandidates_nonempty x) fun α ↦
            (TauCeti.wassersteinEDist 2 (empiricalCircleMeasure x : Measure UnitAddCircle)
              (Measure.dirac α)).toReal ^ 2) / (Real.sqrt 3 / 6) :=
  ⟨empiricalCircleCandidates_nonempty x, empiricalCircleCandidates_card_le x hx,
    frechetVariance_empiricalCircle_eq_inf' x hx, populationSynchrony_empiricalCircle_eq x hx⟩

end CandidateAlgorithmAndComplexity

section ConcreteWitness

/-- Nontrivial three-point sample `{1 / 8, 3 / 4, 7 / 8} ⊂ [0, 1)` on `UnitAddCircle`.
Its unique Fréchet barycenter `11 / 12` lies in the final antipodal subinterval `[5 / 8, 1]`. -/
def sampleThreePoints : Fin 3 → ℝ :=
  ![1 / 8, 3 / 4, 7 / 8]

/-- Definitional unfolding of `sampleThreePoints`. -/
theorem sampleThreePoints_def : sampleThreePoints = ![1 / 8, 3 / 4, 7 / 8] := by
  rfl

private lemma sampleThreePoints_mem_Ico (i : Fin 3) : sampleThreePoints i ∈ Set.Ico 0 1 := by
  fin_cases i <;> simp [sampleThreePoints] <;> norm_num

private lemma intervalCritical_sampleThree_last :
    intervalCritical (5 / 8 : ℝ) 1 sampleThreePoints = 11 / 12 := by
  classical
  rw [intervalCritical_def, Fin.sum_univ_three]
  have h1 : (Finset.univ.filter fun i : Fin 3 ↦
      1 / 2 < |sampleThreePoints i - (5 / 8 + 1) / 2| ∧
        sampleThreePoints i ≤ 5 / 8) = {0} := by
    ext i; fin_cases i <;> simp [sampleThreePoints] <;> norm_num [abs_of_neg, abs_of_pos]
  have h2 : (Finset.univ.filter fun i : Fin 3 ↦
      1 / 2 < |sampleThreePoints i - (5 / 8 + 1) / 2| ∧
        (5 / 8 : ℝ) < sampleThreePoints i) = ∅ := by
    ext i; fin_cases i <;> simp [sampleThreePoints] <;> norm_num [abs_of_neg, abs_of_pos]
  rw [h1, h2]
  simp [sampleThreePoints]
  norm_num

private lemma integral_dist_sq_sampleThree_eq_on_last {α : ℝ} (hα : α ∈ Set.Icc (5 / 8 : ℝ) 1) :
    ∫ z, dist z (α : UnitAddCircle) ^ 2
        ∂(empiricalCircleMeasure sampleThreePoints : Measure UnitAddCircle) =
      (α - 11 / 12) ^ 2 + 7 / 288 := by
  have ha : ∀ i : Fin 3, antipodalPoint (sampleThreePoints i) ∉ Set.Ioo (5 / 8 : ℝ) 1 := by
    intro i
    fin_cases i <;> simp [sampleThreePoints, antipodalPoint_def] <;> norm_num
  have heq := integral_dist_sq_empiricalCircle_eq_on_Icc (by norm_num) le_rfl (by norm_num)
    sampleThreePoints sampleThreePoints_mem_Ico ha hα
  have hsh0 : shiftedPoint (5 / 8 : ℝ) ((5 / 8 + 1) / 2) (sampleThreePoints 0) = 9 / 8 := by
    rw [shiftedPoint_def]; simp [sampleThreePoints]; norm_num [abs_of_neg]
  have hsh1 : shiftedPoint (5 / 8 : ℝ) ((5 / 8 + 1) / 2) (sampleThreePoints 1) = 3 / 4 := by
    rw [shiftedPoint_def]; simp [sampleThreePoints]; norm_num [abs_of_neg]
  have hsh2 : shiftedPoint (5 / 8 : ℝ) ((5 / 8 + 1) / 2) (sampleThreePoints 2) = 7 / 8 := by
    rw [shiftedPoint_def]; simp [sampleThreePoints]; norm_num [abs_of_pos]
  rw [heq, intervalCritical_sampleThree_last, Fin.sum_univ_three, hsh0, hsh1, hsh2]
  norm_num

/-- Concrete three-point witness for Proposition 8 (`sampleThreePoints = ![1 / 8, 3 / 4, 7 / 8]`):
1. `empiricalCircleCandidates sampleThreePoints` has at most `2 * 3 + 1 = 7` elements and
   contains `((11 / 12 : ℝ) : UnitAddCircle)`;
2. `frechetVariance` equals `7 / 288`, attained at `((11 / 12 : ℝ) : UnitAddCircle)` in
   `[5 / 8, 1]`;
3. `populationSynchrony` equals `1 - Real.sqrt (7 / 288) / (Real.sqrt 3 / 6)`. -/
theorem sampleThreePoints_barycenter_witness :
    (empiricalCircleCandidates sampleThreePoints).card ≤ 7 ∧
      ((11 / 12 : ℝ) : UnitAddCircle) ∈ empiricalCircleCandidates sampleThreePoints ∧
      TauCeti.IsFrechetBarycenter 2
        (empiricalCircleMeasure sampleThreePoints : Measure UnitAddCircle)
        ((11 / 12 : ℝ) : UnitAddCircle) ∧
      frechetVariance (empiricalCircleMeasure sampleThreePoints : Measure UnitAddCircle) =
        7 / 288 ∧
      populationSynchrony (empiricalCircleMeasure sampleThreePoints : Measure UnitAddCircle) =
        1 - Real.sqrt (7 / 288) / (Real.sqrt 3 / 6) := by
  classical
  have hcard : (empiricalCircleCandidates sampleThreePoints).card ≤ 7 := by
    simpa using empiricalCircleCandidates_card_le sampleThreePoints sampleThreePoints_mem_Ico
  have hmem11 :
      ((11 / 12 : ℝ) : UnitAddCircle) ∈ empiricalCircleCandidates sampleThreePoints := by
    obtain ⟨hl_lt, hlen, _, hlast, hmem⟩ := antipodalPartition_props sampleThreePoints_mem_Ico
    obtain ⟨s₁, hs₁_mem, hs₁_max⟩ := last_adjacentPairs_mem hl_lt hlen hlast
    have hs₁_ge : (5 / 8 : ℝ) ≤ s₁ := by
      refine hs₁_max (5 / 8) ((hmem _).2 ?_) (by norm_num)
      rw [mem_antipodalPartitionSet_iff, mem_antipodeSet_iff]
      right; right; refine ⟨0, ?_⟩
      simp [sampleThreePoints, antipodalPoint_def]; norm_num
    have hs₁_le : s₁ ≤ 5 / 8 := by
      have hs₁_lt : s₁ < 1 := (mem_adjacentPairs_bounds hl_lt hs₁_mem).1
      have hs₁_P := (hmem s₁).1 (mem_adjacentPairs_bounds hl_lt hs₁_mem).2.1
      simp only [mem_antipodalPartitionSet_iff, mem_antipodeSet_iff] at hs₁_P
      rcases hs₁_P with rfl | rfl | ⟨i, rfl⟩
      · norm_num
      · linarith
      · fin_cases i <;> simp [sampleThreePoints, antipodalPoint_def] <;> norm_num
    have hs₁_eq : s₁ = 5 / 8 := le_antisymm hs₁_le hs₁_ge
    rw [empiricalCircleCandidates_def]
    refine Finset.mem_union_right _ ?_
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨(5 / 8, 1), List.mem_filter.2 ⟨hs₁_eq ▸ hs₁_mem, decide_eq_true ?_⟩, ?_⟩
    · rw [intervalCritical_sampleThree_last]; norm_num
    · rw [intervalCritical_sampleThree_last]
  have hmin : ∀ α : UnitAddCircle,
      7 / 288 ≤ ∫ z, dist z α ^ 2
        ∂(empiricalCircleMeasure sampleThreePoints : Measure UnitAddCircle) := by
    intro α
    have h_univ : ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 1 = Set.univ := by
      simpa using AddCircle.coe_image_Icc_eq (1 : ℝ) 0
    have hα_mem : α ∈ ((↑) : ℝ → UnitAddCircle) '' Set.Icc 0 1 := h_univ ▸ Set.mem_univ α
    rcases hα_mem with ⟨t, ht, rfl⟩
    by_cases h58 : (5 / 8 : ℝ) ≤ t
    · rw [integral_dist_sq_sampleThree_eq_on_last ⟨h58, ht.2⟩]
      linarith [sq_nonneg (t - 11 / 12)]
    · have ht_lt : t < 5 / 8 := lt_of_not_ge h58
      rw [integral_dist_sq_empiricalCircle, Fin.sum_univ_three]
      rw [dist_unitAddCircle_coe_Icc (Ico_subset_Icc_self (sampleThreePoints_mem_Ico 0)) ht,
        dist_unitAddCircle_coe_Icc (Ico_subset_Icc_self (sampleThreePoints_mem_Ico 1)) ht,
        dist_unitAddCircle_coe_Icc (Ico_subset_Icc_self (sampleThreePoints_mem_Ico 2)) ht]
      simp only [sampleThreePoints, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have habs0 : |(1 / 8 : ℝ) - t| ≤ 1 / 2 :=
        abs_le.2 ⟨by linarith [ht_lt], by linarith [ht.1]⟩
      have h0 : min |(1 / 8 : ℝ) - t| (1 - |(1 / 8 : ℝ) - t|) = |(1 / 8 : ℝ) - t| :=
        min_eq_left (by linarith)
      rw [h0, sq_abs]
      by_cases h14 : t ≤ 1 / 4
      · have h1 : min |(3 / 4 : ℝ) - t| (1 - |(3 / 4 : ℝ) - t|) = t + 1 / 4 := by
          rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]; ring
        have h2 : min |(7 / 8 : ℝ) - t| (1 - |(7 / 8 : ℝ) - t|) = t + 1 / 8 := by
          rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]; ring
        rw [h1, h2]
        nlinarith [sq_nonneg (t + 1 / 12)]
      · have ht14 : 1 / 4 < t := lt_of_not_ge h14
        have habs1 : |(3 / 4 : ℝ) - t| ≤ 1 / 2 :=
          abs_le.2 ⟨by linarith [ht_lt], by linarith [ht14]⟩
        have h1 : min |(3 / 4 : ℝ) - t| (1 - |(3 / 4 : ℝ) - t|) = |(3 / 4 : ℝ) - t| :=
          min_eq_left (by linarith)
        rw [h1, sq_abs]
        by_cases h38 : t ≤ 3 / 8
        · have h2 : min |(7 / 8 : ℝ) - t| (1 - |(7 / 8 : ℝ) - t|) = t + 1 / 8 := by
            rw [abs_of_nonneg (by linarith), min_eq_right (by linarith)]; ring
          rw [h2]
          nlinarith [sq_nonneg (t - 1 / 4)]
        · have ht38 : 3 / 8 < t := lt_of_not_ge h38
          have habs2 : |(7 / 8 : ℝ) - t| ≤ 1 / 2 :=
            abs_le.2 ⟨by linarith [ht_lt], by linarith [ht38]⟩
          have h2 : min |(7 / 8 : ℝ) - t| (1 - |(7 / 8 : ℝ) - t|) = |(7 / 8 : ℝ) - t| :=
            min_eq_left (by linarith)
          rw [h2, sq_abs]
          nlinarith [sq_nonneg (t - 7 / 12)]
  have hval11 :
      ∫ z, dist z ((11 / 12 : ℝ) : UnitAddCircle) ^ 2
          ∂(empiricalCircleMeasure sampleThreePoints : Measure UnitAddCircle) = 7 / 288 := by
    have h := integral_dist_sq_sampleThree_eq_on_last (α := 11 / 12) ⟨by norm_num, by norm_num⟩
    linarith
  have hvar :
      frechetVariance (empiricalCircleMeasure sampleThreePoints : Measure UnitAddCircle) =
        7 / 288 := by
    refine le_antisymm ?_ (by rw [frechetVariance_def]; exact le_ciInf hmin)
    exact (frechetVariance_le_integral _ ((11 / 12 : ℝ) : UnitAddCircle)).trans_eq hval11
  have hbary :
      TauCeti.IsFrechetBarycenter 2
        (empiricalCircleMeasure sampleThreePoints : Measure UnitAddCircle)
        ((11 / 12 : ℝ) : UnitAddCircle) := by
    rw [isFrechetBarycenter_two_iff, hvar, hval11]
  have hsync :
      populationSynchrony (empiricalCircleMeasure sampleThreePoints : Measure UnitAddCircle) =
        1 - Real.sqrt (7 / 288) / (Real.sqrt 3 / 6) := by
    rw [populationSynchrony_eq_one_sub, hvar, syncNormConst_unitAddCircle]
  exact ⟨hcard, hmem11, hbary, hvar, hsync⟩

end ConcreteWitness

end Papers.arxiv_2406_15987

end
