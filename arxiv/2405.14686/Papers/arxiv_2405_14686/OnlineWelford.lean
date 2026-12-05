module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Harary, "Efficient algorithms for the
   sensitivities of the Pearson correlation coefficient and its statistical significance to
   online data", arXiv:2405.14686 (v1), https://arxiv.org/abs/2405.14686. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14686.StudentTPValue
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Online Welford Summation, Constant-Time Moment Updates, and Linear-Time Complexity

Formalizes Welford's single-pass online algorithm (`\Call{Welford}{D}`), the constant-time
primary sensitivity procedure (`sensitivitiesFromMoments`) from precomputed bivariate sample
moments, the end-to-end linear-time procedure `computePrimarySensitivities`, and the exact
elementary-operation runtime bounds (`\label{thm:linear}` and its constant-time corollary).

## Main declarations

* `Papers.«arxiv-2405.14686».WelfordAccumulator`, `Papers.«arxiv-2405.14686».BivariateMoments`,
  `Papers.«arxiv-2405.14686».welfordOnline`, `Papers.«arxiv-2405.14686».welfordOnline_correct`:
  single-pass Welford summation and exact agreement with `sampleMean`, `sampleStdDev`, and
  `sampleCovariance` on `(listX D, listY D)`.
* `Papers.«arxiv-2405.14686».sensitivitiesFromMoments`,
  `Papers.«arxiv-2405.14686».computePrimarySensitivities`: constant-time 8-candidate sensitivity
  evaluator from `BivariateMoments` and single-pass `ComputePrimarySensitivities` algorithm.
* `Papers.«arxiv-2405.14686».welfordOnlineTimed`,
  `Papers.«arxiv-2405.14686».sensitivitiesFromMomentsTimed`,
  `Papers.«arxiv-2405.14686».computePrimarySensitivitiesTimed`,
  `Papers.«arxiv-2405.14686».worstCaseSensitivitySteps_isBigO_linear`,
  `Papers.«arxiv-2405.14686».computePrimarySensitivities_time_isBigO`,
  `Papers.«arxiv-2405.14686».worstCaseFromMomentsSteps_isBigO_one`,
  `Papers.«arxiv-2405.14686».sensitivitiesFromMoments_time_isBigO_one`: traced elementary-operation
  execution and `O(n)` / `O(1)` runtime bounds.

## Source correspondence

From `main.tex` (`arXiv:2405.14686v1`):
* `\label{thm:welford}`: `welfordStep`, `welfordAccumulate`, `welfordOnline`,
  `welfordOnline_correct`.
* `\label{alg}`: `sensitivitiesFromMoments`, `computePrimarySensitivities`.
* `\label{thm:linear}` (and Corollary 4.3): `worstCaseSensitivitySteps_isBigO_linear`,
  `computePrimarySensitivities_time_isBigO`, `worstCaseFromMomentsSteps_isBigO_one`,
  `sensitivitiesFromMoments_time_isBigO_one`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Asymptotics Filter Set

namespace Papers.arxiv_2405_14686

/-! ### 1. Online Welford Accumulator and Inductive Correctness -/

section OnlineWelford

/-- Single-pass Welford accumulator storing observation count, running sample means, biased sample
variances, and biased sample covariance. -/
@[ext]
structure WelfordAccumulator where
  /-- Number of observations processed so far. -/
  count : ℕ
  /-- Running sample mean of the first coordinate. -/
  meanX : ℝ
  /-- Running sample mean of the second coordinate. -/
  meanY : ℝ
  /-- Running biased sample variance of the first coordinate. -/
  varX : ℝ
  /-- Running biased sample variance of the second coordinate. -/
  varY : ℝ
  /-- Running biased sample covariance between the two coordinates. -/
  covXY : ℝ

/-- Precomputed bivariate summary moments returned by Welford's online summation: sample size,
sample means, biased sample standard deviations, and biased sample covariance. -/
@[ext]
structure BivariateMoments where
  /-- Number of observations in the dataset. -/
  count : ℕ
  /-- Sample mean of the first coordinate. -/
  meanX : ℝ
  /-- Sample mean of the second coordinate. -/
  meanY : ℝ
  /-- Biased sample standard deviation of the first coordinate. -/
  stdX : ℝ
  /-- Biased sample standard deviation of the second coordinate. -/
  stdY : ℝ
  /-- Biased sample covariance between the two coordinates. -/
  covXY : ℝ

/-- Initial empty Welford accumulator prior to observing any data points. -/
def welfordInit : WelfordAccumulator := ⟨0, 0, 0, 0, 0, 0⟩
lemma welfordInit_def : welfordInit = ⟨0, 0, 0, 0, 0, 0⟩ := by rfl

@[simp, grind =] lemma welfordInit_count : welfordInit.count = 0 := by rfl
@[simp, grind =] lemma welfordInit_meanX : welfordInit.meanX = 0 := by rfl
@[simp, grind =] lemma welfordInit_meanY : welfordInit.meanY = 0 := by rfl
@[simp, grind =] lemma welfordInit_varX : welfordInit.varX = 0 := by rfl
@[simp, grind =] lemma welfordInit_varY : welfordInit.varY = 0 := by rfl
@[simp, grind =] lemma welfordInit_covXY : welfordInit.covXY = 0 := by rfl

/-- Single-observation Welford update incorporating `p = (x, y)` into `acc`. -/
def welfordStep (acc : WelfordAccumulator) (p : ℝ × ℝ) : WelfordAccumulator :=
  let m : ℝ := acc.count
  let n : ℝ := m + 1
  let meanX' := (m * acc.meanX + p.1) / n
  let meanY' := (m * acc.meanY + p.2) / n
  let varX' := (m * acc.varX + (p.1 - acc.meanX) * (p.1 - meanX')) / n
  let varY' := (m * acc.varY + (p.2 - acc.meanY) * (p.2 - meanY')) / n
  let covXY' := (m / n) * (acc.covXY + (p.1 - acc.meanX) * (p.2 - acc.meanY) / n)
  { count := acc.count + 1, meanX := meanX', meanY := meanY',
    varX := varX', varY := varY', covXY := covXY' }

lemma welfordStep_def (acc : WelfordAccumulator) (p : ℝ × ℝ) :
    welfordStep acc p =
      let m : ℝ := acc.count; let n : ℝ := m + 1
      let meanX' := (m * acc.meanX + p.1) / n; let meanY' := (m * acc.meanY + p.2) / n
      let varX' := (m * acc.varX + (p.1 - acc.meanX) * (p.1 - meanX')) / n
      let varY' := (m * acc.varY + (p.2 - acc.meanY) * (p.2 - meanY')) / n
      let covXY' := (m / n) * (acc.covXY + (p.1 - acc.meanX) * (p.2 - acc.meanY) / n)
      { count := acc.count + 1, meanX := meanX', meanY := meanY',
        varX := varX', varY := varY', covXY := covXY' } := by rfl

@[simp, grind =]
lemma welfordStep_count (acc : WelfordAccumulator) (p : ℝ × ℝ) :
    (welfordStep acc p).count = acc.count + 1 := by rfl

/-- Single-pass left fold of `welfordStep` across a list of bivariate observations `D`. -/
def welfordAccumulate (D : List (ℝ × ℝ)) : WelfordAccumulator := D.foldl welfordStep welfordInit
lemma welfordAccumulate_def (D : List (ℝ × ℝ)) :
    welfordAccumulate D = D.foldl welfordStep welfordInit := by rfl
@[simp, grind =] lemma welfordAccumulate_nil : welfordAccumulate [] = welfordInit := by rfl

@[simp, grind =]
lemma welfordAccumulate_append_singleton (D : List (ℝ × ℝ)) (q : ℝ × ℝ) :
    welfordAccumulate (D ++ [q]) = welfordStep (welfordAccumulate D) q := by
  rw [welfordAccumulate_def, welfordAccumulate_def, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- Online Welford procedure returning `BivariateMoments` via a single pass followed by two square
roots for the sample standard deviations. -/
def welfordOnline (D : List (ℝ × ℝ)) : BivariateMoments :=
  let acc := welfordAccumulate D
  { count := acc.count, meanX := acc.meanX, meanY := acc.meanY,
    stdX := Real.sqrt acc.varX, stdY := Real.sqrt acc.varY, covXY := acc.covXY }

lemma welfordOnline_def (D : List (ℝ × ℝ)) :
    welfordOnline D =
      let acc := welfordAccumulate D
      { count := acc.count, meanX := acc.meanX, meanY := acc.meanY,
        stdX := Real.sqrt acc.varX, stdY := Real.sqrt acc.varY, covXY := acc.covXY } := by rfl

/-- Canonical first-coordinate sample vector `Fin D.length → ℝ` of `D : List (ℝ × ℝ)`. -/
def listX (D : List (ℝ × ℝ)) : Fin D.length → ℝ := fun i ↦ (D.get i).1
lemma listX_def (D : List (ℝ × ℝ)) : listX D = fun i ↦ (D.get i).1 := by rfl
@[simp, grind =]
lemma listX_apply (D : List (ℝ × ℝ)) (i : Fin D.length) : listX D i = (D.get i).1 := by rfl

/-- Canonical second-coordinate sample vector `Fin D.length → ℝ` of `D : List (ℝ × ℝ)`. -/
def listY (D : List (ℝ × ℝ)) : Fin D.length → ℝ := fun i ↦ (D.get i).2
lemma listY_def (D : List (ℝ × ℝ)) : listY D = fun i ↦ (D.get i).2 := by rfl
@[simp, grind =]
lemma listY_apply (D : List (ℝ × ℝ)) (i : Fin D.length) : listY D i = (D.get i).2 := by rfl

private def optionFinAppendEquiv (D : List (ℝ × ℝ)) (q : ℝ × ℝ) :
    Option (Fin D.length) ≃ Fin (D ++ [q]).length where
  toFun
    | some i => ⟨i.1, by simp [Nat.lt_succ_of_lt i.isLt]⟩
    | none => ⟨D.length, by simp⟩
  invFun j := if h : j.1 < D.length then some ⟨j.1, h⟩ else none
  left_inv o := by cases o <;> simp
  right_inv j := by
    by_cases h : j.1 < D.length
    · simp [h]
    · simp only [h, ↓reduceDIte]; ext; dsimp only
      have hj : j.1 < D.length + 1 := by simpa using j.isLt
      omega

private lemma listX_comp_optionFinAppendEquiv (D : List (ℝ × ℝ)) (q : ℝ × ℝ) :
    listX (D ++ [q]) ∘ optionFinAppendEquiv D q = appendOne (listX D) q.1 := by
  ext o; cases o with
  | none => simp [optionFinAppendEquiv, listX_apply, appendOne_none]
  | some i =>
    simp [optionFinAppendEquiv, listX_apply, appendOne_some, List.getElem_append_left i.isLt]

private lemma listY_comp_optionFinAppendEquiv (D : List (ℝ × ℝ)) (q : ℝ × ℝ) :
    listY (D ++ [q]) ∘ optionFinAppendEquiv D q = appendOne (listY D) q.2 := by
  ext o; cases o with
  | none => simp [optionFinAppendEquiv, listY_apply, appendOne_none]
  | some i =>
    simp [optionFinAppendEquiv, listY_apply, appendOne_some, List.getElem_append_left i.isLt]

/-- Observation count of `welfordAccumulate D` equals `D.length`. -/
@[simp, grind =]
theorem welfordAccumulate_count (D : List (ℝ × ℝ)) :
    (welfordAccumulate D).count = D.length := by
  induction D using List.reverseRecOn <;> simp [*]

/-- Observation count of `welfordOnline D` equals `D.length`. -/
@[simp, grind =]
theorem welfordOnline_count (D : List (ℝ × ℝ)) : (welfordOnline D).count = D.length := by
  rw [welfordOnline_def]; exact welfordAccumulate_count D

/-- Inductive correctness of `welfordAccumulate` on every nonempty list `D`: the single-pass fold
computes exact observation count, sample means, biased sample variances, and biased sample
covariance. -/
theorem welfordAccumulate_correct {D : List (ℝ × ℝ)} (hD : D ≠ []) :
    welfordAccumulate D =
      { count := D.length, meanX := sampleMean (listX D), meanY := sampleMean (listY D),
        varX := sampleVariance (listX D), varY := sampleVariance (listY D),
        covXY := sampleCovariance (listX D) (listY D) } := by
  induction D using List.reverseRecOn with
  | nil => exact absurd rfl hD
  | append_singleton D q ih =>
    by_cases hne : D = []
    · subst hne
      have hacc : welfordAccumulate [q] = welfordStep welfordInit q := by
        simpa using welfordAccumulate_append_singleton [] q
      simp only [List.nil_append, hacc, welfordStep_def, welfordInit_def]
      have : Subsingleton (Fin ([q].length)) := by dsimp; infer_instance
      have hvx : sampleVariance (listX [q]) = 0 := (sampleVariance_eq_zero_iff _).mpr fun i j ↦
        congrArg (listX [q]) (Subsingleton.elim i j)
      have hvy : sampleVariance (listY [q]) = 0 := (sampleVariance_eq_zero_iff _).mpr fun i j ↦
        congrArg (listY [q]) (Subsingleton.elim i j)
      ext <;> simp [sampleMean_apply, sampleCovariance_def, hvx, hvy]
    · have ih' := ih hne
      have : Nonempty (Fin D.length) := ⟨⟨0, List.length_pos_of_ne_nil hne⟩⟩
      let e := optionFinAppendEquiv D q
      have hx_eq := listX_comp_optionFinAppendEquiv D q
      have hy_eq := listY_comp_optionFinAppendEquiv D q
      have hmx : sampleMean (listX (D ++ [q])) =
          ((D.length : ℝ) * sampleMean (listX D) + q.1) / ((D.length : ℝ) + 1) := by
        rw [← sampleMean_comp_equiv e, hx_eq, welford_mean, Fintype.card_fin]
      have hmy : sampleMean (listY (D ++ [q])) =
          ((D.length : ℝ) * sampleMean (listY D) + q.2) / ((D.length : ℝ) + 1) := by
        rw [← sampleMean_comp_equiv e, hy_eq, welford_mean, Fintype.card_fin]
      have hvx : sampleVariance (listX (D ++ [q])) =
          ((D.length : ℝ) * sampleVariance (listX D) +
            (q.1 - sampleMean (listX D)) * (q.1 - sampleMean (listX (D ++ [q])))) /
            ((D.length : ℝ) + 1) := by
        rw [← sampleVariance_comp_equiv e, hx_eq, welford_variance, Fintype.card_fin,
          ← hx_eq, sampleMean_comp_equiv]
      have hvy : sampleVariance (listY (D ++ [q])) =
          ((D.length : ℝ) * sampleVariance (listY D) +
            (q.2 - sampleMean (listY D)) * (q.2 - sampleMean (listY (D ++ [q])))) /
            ((D.length : ℝ) + 1) := by
        rw [← sampleVariance_comp_equiv e, hy_eq, welford_variance, Fintype.card_fin,
          ← hy_eq, sampleMean_comp_equiv]
      have hcov : sampleCovariance (listX (D ++ [q])) (listY (D ++ [q])) =
          ((D.length : ℝ) / ((D.length : ℝ) + 1)) *
            (sampleCovariance (listX D) (listY D) +
              (q.1 - sampleMean (listX D)) * (q.2 - sampleMean (listY D)) /
                ((D.length : ℝ) + 1)) := by
        rw [← sampleCovariance_comp_equiv e, hx_eq, hy_eq, welford_covariance, Fintype.card_fin]
      rw [welfordAccumulate_append_singleton, ih', welfordStep_def]
      ext <;> dsimp only <;> simp only [List.length_append, List.length_singleton, hmx, hmy, hvx,
        hvy, hcov]

/-- Inductive correctness of `welfordOnline`: for every nonempty list `D : List (ℝ × ℝ)`,
`welfordOnline D` equals the exact sample count, sample means, biased sample standard deviations,
and biased sample covariance of `(listX D, listY D)`. -/
theorem welfordOnline_correct {D : List (ℝ × ℝ)} (hD : D ≠ []) :
    welfordOnline D =
      { count := D.length, meanX := sampleMean (listX D), meanY := sampleMean (listY D),
        stdX := sampleStdDev (listX D), stdY := sampleStdDev (listY D),
        covXY := sampleCovariance (listX D) (listY D) } := by
  rw [welfordOnline_def, welfordAccumulate_correct hD, sampleStdDev_def, sampleStdDev_def]

/-- First-coordinate sample mean computed by `welfordOnline D` on a nonempty list `D`. -/
theorem welfordOnline_meanX {D : List (ℝ × ℝ)} (hD : D ≠ []) :
    (welfordOnline D).meanX = sampleMean (listX D) := by rw [welfordOnline_correct hD]
/-- Second-coordinate sample mean computed by `welfordOnline D` on a nonempty list `D`. -/
theorem welfordOnline_meanY {D : List (ℝ × ℝ)} (hD : D ≠ []) :
    (welfordOnline D).meanY = sampleMean (listY D) := by rw [welfordOnline_correct hD]
/-- First-coordinate biased sample standard deviation computed by `welfordOnline D`. -/
theorem welfordOnline_stdX {D : List (ℝ × ℝ)} (hD : D ≠ []) :
    (welfordOnline D).stdX = sampleStdDev (listX D) := by rw [welfordOnline_correct hD]
/-- Second-coordinate biased sample standard deviation computed by `welfordOnline D`. -/
theorem welfordOnline_stdY {D : List (ℝ × ℝ)} (hD : D ≠ []) :
    (welfordOnline D).stdY = sampleStdDev (listY D) := by rw [welfordOnline_correct hD]
/-- Biased sample covariance computed by `welfordOnline D` on a nonempty list `D`. -/
theorem welfordOnline_covXY {D : List (ℝ × ℝ)} (hD : D ≠ []) :
    (welfordOnline D).covXY = sampleCovariance (listX D) (listY D) := by
  rw [welfordOnline_correct hD]

end OnlineWelford

/-! ### 2. Constant-Time Sensitivity Computation from Precomputed Moments -/

section MomentsSensitivity

/-- OLS slope `s_{xy,n} / s_{x,n}^2` computed from `BivariateMoments`. -/
def momentsBetaX (m : BivariateMoments) : ℝ := m.covXY / m.stdX ^ 2
lemma momentsBetaX_def (m : BivariateMoments) : momentsBetaX m = m.covXY / m.stdX ^ 2 := by rfl

/-- Reverse OLS slope `s_{xy,n} / s_{y,n}^2` computed from `BivariateMoments`. -/
def momentsBetaY (m : BivariateMoments) : ℝ := m.covXY / m.stdY ^ 2
lemma momentsBetaY_def (m : BivariateMoments) : momentsBetaY m = m.covXY / m.stdY ^ 2 := by rfl

/-- OLS intercept `\bar{y}_n - \hat{\beta}_{x,n} \bar{x}_n` computed from `BivariateMoments`. -/
def momentsAlphaX (m : BivariateMoments) : ℝ := m.meanY - momentsBetaX m * m.meanX
lemma momentsAlphaX_def (m : BivariateMoments) :
    momentsAlphaX m = m.meanY - momentsBetaX m * m.meanX := by rfl

/-- Reverse OLS intercept `\bar{x}_n - \hat{\beta}_{y,n} \bar{y}_n` from `BivariateMoments`. -/
def momentsAlphaY (m : BivariateMoments) : ℝ := m.meanX - momentsBetaY m * m.meanY
lemma momentsAlphaY_def (m : BivariateMoments) :
    momentsAlphaY m = m.meanX - momentsBetaY m * m.meanY := by rfl

/-- Unfiltered BLUE boundary-line intersection candidates computed from `BivariateMoments`. -/
def momentsIntersections (m : BivariateMoments) (lx ux ly uy : ℝ) : Finset (ℝ × ℝ) :=
  (if momentsBetaX m = 0 then ∅ else
    {((momentsBetaX m)⁻¹ * (ly - momentsAlphaX m), ly),
      ((momentsBetaX m)⁻¹ * (uy - momentsAlphaX m), uy)}) ∪
  (if momentsBetaY m = 0 then ∅ else
    {(lx, (momentsBetaY m)⁻¹ * (lx - momentsAlphaY m)),
      (ux, (momentsBetaY m)⁻¹ * (ux - momentsAlphaY m))})

lemma momentsIntersections_def (m : BivariateMoments) (lx ux ly uy : ℝ) :
    momentsIntersections m lx ux ly uy =
      (if momentsBetaX m = 0 then ∅ else
        {((momentsBetaX m)⁻¹ * (ly - momentsAlphaX m), ly),
          ((momentsBetaX m)⁻¹ * (uy - momentsAlphaX m), uy)}) ∪
      (if momentsBetaY m = 0 then ∅ else
        {(lx, (momentsBetaY m)⁻¹ * (lx - momentsAlphaY m)),
          (ux, (momentsBetaY m)⁻¹ * (ux - momentsAlphaY m))}) := by rfl

/-- Feasible BLUE boundary-intersection candidates inside `[\ell_x, u_x] × [\ell_y, u_y]`. -/
def momentsFeasibleIntersections (m : BivariateMoments) (lx ux ly uy : ℝ) : Finset (ℝ × ℝ) :=
  (momentsIntersections m lx ux ly uy).filter fun q ↦
    (lx ≤ q.1 ∧ q.1 ≤ ux) ∧ (ly ≤ q.2 ∧ q.2 ≤ uy)

lemma momentsFeasibleIntersections_def (m : BivariateMoments) (lx ux ly uy : ℝ) :
    momentsFeasibleIntersections m lx ux ly uy =
      (momentsIntersections m lx ux ly uy).filter fun q ↦
        (lx ≤ q.1 ∧ q.1 ≤ ux) ∧ (ly ≤ q.2 ∧ q.2 ≤ uy) := by rfl

/-- Combined candidate set of corners and feasible BLUE boundary intersections (at most 8). -/
def momentsCandidates (m : BivariateMoments) (lx ux ly uy : ℝ) : Finset (ℝ × ℝ) :=
  cornerPoints lx ux ly uy ∪ momentsFeasibleIntersections m lx ux ly uy
lemma momentsCandidates_def (m : BivariateMoments) (lx ux ly uy : ℝ) :
    momentsCandidates m lx ux ly uy =
      cornerPoints lx ux ly uy ∪ momentsFeasibleIntersections m lx ux ly uy := by rfl

/-- `momentsCandidates` is always nonempty since `(lx, ly)` is a corner point. -/
theorem momentsCandidates_nonempty (m : BivariateMoments) (lx ux ly uy : ℝ) :
    (momentsCandidates m lx ux ly uy).Nonempty := by
  refine ⟨(lx, ly), ?_⟩
  rw [momentsCandidates_def, Finset.mem_union, cornerPoints_def]; simp

private lemma card_momentsIntersections_le (m : BivariateMoments) (lx ux ly uy : ℝ) :
    (momentsIntersections m lx ux ly uy).card ≤ 4 := by
  rw [momentsIntersections_def]
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (if momentsBetaX m = 0 then (∅ : Finset (ℝ × ℝ)) else
      {((momentsBetaX m)⁻¹ * (ly - momentsAlphaX m), ly),
        ((momentsBetaX m)⁻¹ * (uy - momentsAlphaX m), uy)}).card ≤ 2 := by
    split_ifs <;> simp [Finset.card_le_two]
  have h2 : (if momentsBetaY m = 0 then (∅ : Finset (ℝ × ℝ)) else
      {(lx, (momentsBetaY m)⁻¹ * (lx - momentsAlphaY m)),
        (ux, (momentsBetaY m)⁻¹ * (ux - momentsAlphaY m))}).card ≤ 2 := by
    split_ifs <;> simp [Finset.card_le_two]
  omega

/-- The candidate set `momentsCandidates m lx ux ly uy` has cardinality at most `8`. -/
theorem card_momentsCandidates_le (m : BivariateMoments) (lx ux ly uy : ℝ) :
    (momentsCandidates m lx ux ly uy).card ≤ 8 := by
  rw [momentsCandidates_def, momentsFeasibleIntersections_def]
  calc (cornerPoints lx ux ly uy ∪ _).card
      ≤ (cornerPoints lx ux ly uy).card +
          ((momentsIntersections m lx ux ly uy).filter _).card := Finset.card_union_le _ _
    _ ≤ 4 + (momentsIntersections m lx ux ly uy).card :=
        Nat.add_le_add (card_cornerPoints_le lx ux ly uy) (Finset.card_filter_le _ _)
    _ ≤ 4 + 4 := Nat.add_le_add_left (card_momentsIntersections_le m lx ux ly uy) 4
    _ = 8 := rfl

/-- Pearson correlation `s_{xy,n} / (s_{x,n} s_{y,n})` computed from `BivariateMoments`. -/
def momentsCorr (m : BivariateMoments) : ℝ := m.covXY / (m.stdX * m.stdY)
lemma momentsCorr_def (m : BivariateMoments) : momentsCorr m = m.covXY / (m.stdX * m.stdY) := by rfl

/-- Current Student's t p-value with `df = n - 2` computed from `BivariateMoments`. -/
def momentsPValue (m : BivariateMoments) : ℝ := corrPValue ((m.count : ℝ) - 2) (momentsCorr m)
lemma momentsPValue_def (m : BivariateMoments) :
    momentsPValue m = corrPValue ((m.count : ℝ) - 2) (momentsCorr m) := by rfl

/-- Constant-time Welford update formula for the updated correlation at candidate `q`. -/
def momentsRNext (m : BivariateMoments) (q : ℝ × ℝ) : ℝ :=
  let n1 : ℝ := (m.count : ℝ) + 1; let dx := q.1 - m.meanX; let dy := q.2 - m.meanY
  (n1 * momentsCorr m * m.stdX * m.stdY + dx * dy) /
    Real.sqrt ((n1 * m.stdX ^ 2 + dx ^ 2) * (n1 * m.stdY ^ 2 + dy ^ 2))

lemma momentsRNext_def (m : BivariateMoments) (q : ℝ × ℝ) :
    momentsRNext m q =
      let n1 : ℝ := (m.count : ℝ) + 1; let dx := q.1 - m.meanX; let dy := q.2 - m.meanY
      (n1 * momentsCorr m * m.stdX * m.stdY + dx * dy) /
        Real.sqrt ((n1 * m.stdX ^ 2 + dx ^ 2) * (n1 * m.stdY ^ 2 + dy ^ 2)) := by rfl

/-- Updated Student's t p-value with `df = n - 1` at candidate `q` from `BivariateMoments`. -/
def momentsPNext (m : BivariateMoments) (q : ℝ × ℝ) : ℝ :=
  corrPValue ((m.count : ℝ) - 1) (momentsRNext m q)
lemma momentsPNext_def (m : BivariateMoments) (q : ℝ × ℝ) :
    momentsPNext m q = corrPValue ((m.count : ℝ) - 1) (momentsRNext m q) := by rfl

/-- Constant-time evaluator computing `(\Delta_1 r, \Delta_1 p)` from precomputed
`BivariateMoments` over `[\ell_x, u_x] × [\ell_y, u_y]`. -/
def sensitivitiesFromMoments (m : BivariateMoments) (lx ux ly uy : ℝ) : ℝ × ℝ :=
  let cands := momentsCandidates m lx ux ly uy
  let hne := momentsCandidates_nonempty m lx ux ly uy
  let rCur := momentsCorr m; let pCur := momentsPValue m
  let deltaR := cands.sup' hne (fun q ↦ |rCur - momentsRNext m q|)
  let rawDeltaP := cands.sup' hne (fun q ↦ |pCur - momentsPNext m q|)
  let minR := cands.inf' hne (momentsRNext m); let maxR := cands.sup' hne (momentsRNext m)
  let deltaP := if minR ≤ 0 ∧ 0 ≤ maxR then max rawDeltaP (1 - pCur) else rawDeltaP
  (deltaR, deltaP)

lemma sensitivitiesFromMoments_def (m : BivariateMoments) (lx ux ly uy : ℝ) :
    sensitivitiesFromMoments m lx ux ly uy =
      let cands := momentsCandidates m lx ux ly uy
      let hne := momentsCandidates_nonempty m lx ux ly uy
      let rCur := momentsCorr m; let pCur := momentsPValue m
      let deltaR := cands.sup' hne (fun q ↦ |rCur - momentsRNext m q|)
      let rawDeltaP := cands.sup' hne (fun q ↦ |pCur - momentsPNext m q|)
      let minR := cands.inf' hne (momentsRNext m); let maxR := cands.sup' hne (momentsRNext m)
      let deltaP := if minR ≤ 0 ∧ 0 ≤ maxR then max rawDeltaP (1 - pCur) else rawDeltaP
      (deltaR, deltaP) := by rfl

/-- Full `ComputePrimarySensitivities` procedure: single-pass online Welford summation followed by
constant-time 8-point candidate evaluation. -/
def computePrimarySensitivities (D : List (ℝ × ℝ)) (lx ux ly uy : ℝ) : ℝ × ℝ :=
  sensitivitiesFromMoments (welfordOnline D) lx ux ly uy
lemma computePrimarySensitivities_def (D : List (ℝ × ℝ)) (lx ux ly uy : ℝ) :
    computePrimarySensitivities D lx ux ly uy =
      sensitivitiesFromMoments (welfordOnline D) lx ux ly uy := by rfl

/-! ### 3. Bridge Lemmas from `BivariateMoments` to Finite-Sample Estimators -/

section MomentBridges

variable {ι : Type*} [Fintype ι]

/-- Canonical `BivariateMoments` of a finite-indexed dataset `(x, y : ι → ℝ)`. -/
def datasetMoments (x y : ι → ℝ) : BivariateMoments :=
  { count := Fintype.card ι, meanX := sampleMean x, meanY := sampleMean y,
    stdX := sampleStdDev x, stdY := sampleStdDev y, covXY := sampleCovariance x y }

lemma datasetMoments_def (x y : ι → ℝ) :
    datasetMoments x y =
      { count := Fintype.card ι, meanX := sampleMean x, meanY := sampleMean y,
        stdX := sampleStdDev x, stdY := sampleStdDev y, covXY := sampleCovariance x y } := by rfl

@[simp] lemma datasetMoments_count (x y : ι → ℝ) :
    (datasetMoments x y).count = Fintype.card ι := by rfl
@[simp] lemma datasetMoments_meanX (x y : ι → ℝ) :
    (datasetMoments x y).meanX = sampleMean x := by rfl
@[simp] lemma datasetMoments_meanY (x y : ι → ℝ) :
    (datasetMoments x y).meanY = sampleMean y := by rfl
@[simp] lemma datasetMoments_stdX (x y : ι → ℝ) :
    (datasetMoments x y).stdX = sampleStdDev x := by rfl
@[simp] lemma datasetMoments_stdY (x y : ι → ℝ) :
    (datasetMoments x y).stdY = sampleStdDev y := by rfl
@[simp] lemma datasetMoments_covXY (x y : ι → ℝ) :
    (datasetMoments x y).covXY = sampleCovariance x y := by rfl

/-- On a nonempty list `D`, `welfordOnline D` equals `datasetMoments (listX D) (listY D)`. -/
theorem welfordOnline_eq_datasetMoments {D : List (ℝ × ℝ)} (hD : D ≠ []) :
    welfordOnline D = datasetMoments (listX D) (listY D) := by
  rw [welfordOnline_correct hD, datasetMoments_def, Fintype.card_fin]

/-- `momentsBetaX` agrees with `olsSlope x y` when `m = datasetMoments x y`. -/
theorem momentsBetaX_eq_olsSlope {m : BivariateMoments} {x y : ι → ℝ}
    (hm : m = datasetMoments x y) : momentsBetaX m = olsSlope x y := by
  subst hm; rw [momentsBetaX_def, datasetMoments_def, olsSlope_def, sampleStdDev_sq]

/-- `momentsBetaY` agrees with `olsSlope y x` when `m = datasetMoments x y`. -/
theorem momentsBetaY_eq_olsSlope_swap {m : BivariateMoments} {x y : ι → ℝ}
    (hm : m = datasetMoments x y) : momentsBetaY m = olsSlope y x := by
  subst hm
  rw [momentsBetaY_def, datasetMoments_def, olsSlope_def, sampleStdDev_sq, sampleCovariance_comm]

/-- `momentsAlphaX` agrees with `olsIntercept x y` when `m = datasetMoments x y`. -/
theorem momentsAlphaX_eq_olsIntercept {m : BivariateMoments} {x y : ι → ℝ}
    (hm : m = datasetMoments x y) : momentsAlphaX m = olsIntercept x y := by
  rw [momentsAlphaX_def, momentsBetaX_eq_olsSlope hm, hm, datasetMoments_def, olsIntercept_def]

/-- `momentsAlphaY` agrees with `olsIntercept y x` when `m = datasetMoments x y`. -/
theorem momentsAlphaY_eq_olsIntercept_swap {m : BivariateMoments} {x y : ι → ℝ}
    (hm : m = datasetMoments x y) : momentsAlphaY m = olsIntercept y x := by
  rw [momentsAlphaY_def, momentsBetaY_eq_olsSlope_swap hm, hm, datasetMoments_def, olsIntercept_def]

/-- `momentsIntersections` agrees with `intersectionPoints x y` when `m = datasetMoments x y`. -/
theorem momentsIntersections_eq_intersectionPoints {m : BivariateMoments} {x y : ι → ℝ}
    (hm : m = datasetMoments x y) (lx ux ly uy : ℝ) :
    momentsIntersections m lx ux ly uy = intersectionPoints x y lx ux ly uy := by
  rw [momentsIntersections_def, intersectionPoints_def, momentsBetaX_eq_olsSlope hm,
    momentsBetaY_eq_olsSlope_swap hm, momentsAlphaX_eq_olsIntercept hm,
    momentsAlphaY_eq_olsIntercept_swap hm, interXLower_def, interXUpper_def, interYLower_def,
    interYUpper_def]

/-- `momentsCorr` agrees with `empiricalCorrelation x y` when `m = datasetMoments x y`. -/
theorem momentsCorr_eq_empiricalCorrelation {m : BivariateMoments} {x y : ι → ℝ}
    (hm : m = datasetMoments x y) : momentsCorr m = empiricalCorrelation x y := by
  subst hm; rw [momentsCorr_def, datasetMoments_def, empiricalCorrelation_def]

/-- `momentsPValue` agrees with `datasetPValue x y` when `m = datasetMoments x y`. -/
theorem momentsPValue_eq_datasetPValue {m : BivariateMoments} {x y : ι → ℝ}
    (hm : m = datasetMoments x y) : momentsPValue m = datasetPValue x y := by
  rw [momentsPValue_def, momentsCorr_eq_empiricalCorrelation hm, hm, datasetMoments_def,
    datasetPValue_def]

/-- `momentsRNext` agrees with `rNext x y` when `m = datasetMoments x y` and variances are
positive. -/
theorem momentsRNext_eq_rNext {m : BivariateMoments} {x y : ι → ℝ}
    (hm : m = datasetMoments x y) (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    (q : ℝ × ℝ) : momentsRNext m q = rNext x y q := by
  rw [momentsRNext_def, momentsCorr_eq_empiricalCorrelation hm, hm, datasetMoments_def,
    rNext_eq_welford_formula hx hy q]
  dsimp only; rw [sampleStdDev_sq, sampleStdDev_sq]

/-- `momentsPNext` agrees with `pNext x y` when `m = datasetMoments x y` and variances are
positive. -/
theorem momentsPNext_eq_pNext {m : BivariateMoments} {x y : ι → ℝ}
    (hm : m = datasetMoments x y) (hx : 0 < sampleVariance x) (hy : 0 < sampleVariance y)
    (q : ℝ × ℝ) : momentsPNext m q = pNext x y q := by
  rw [momentsPNext_def, momentsRNext_eq_rNext hm hx hy q, hm, datasetMoments_def, pNext_def]

end MomentBridges

end MomentsSensitivity

/-! ### 4. Traced Step-Count Execution and Asymptotic Runtime Bounds -/

section ComplexityAnalysis

/-- Elementary arithmetic operations in one `welfordStep` update. -/
def welfordStepOps : ℕ := 20
lemma welfordStepOps_def : welfordStepOps = 20 := by rfl

/-- Elementary operations in `welfordInit` plus the two final `Real.sqrt` evaluations. -/
def welfordFinalizeOps : ℕ := 2
lemma welfordFinalizeOps_def : welfordFinalizeOps = 2 := by rfl

/-- Fixed overhead operations in `sensitivitiesFromMoments` outside the candidate loop. -/
def momentsSetupOps : ℕ := 24
lemma momentsSetupOps_def : momentsSetupOps = 24 := by rfl

/-- Elementary operations per candidate `q ∈ momentsCandidates` inside the candidate loop. -/
def candidateIterOps : ℕ := 18
lemma candidateIterOps_def : candidateIterOps = 18 := by rfl

/-- Traced single-step Welford update accumulating `welfordStepOps` elementary operations. -/
def welfordStepTimed (st : WelfordAccumulator × ℕ) (p : ℝ × ℝ) : WelfordAccumulator × ℕ :=
  (welfordStep st.1 p, st.2 + welfordStepOps)
lemma welfordStepTimed_def (st : WelfordAccumulator × ℕ) (p : ℝ × ℝ) :
    welfordStepTimed st p = (welfordStep st.1 p, st.2 + welfordStepOps) := by rfl

/-- Traced execution of `welfordOnline` pairing the exact `BivariateMoments` output with the
accumulated count of elementary operations across the fold and post-fold square roots. -/
def welfordOnlineTimed (D : List (ℝ × ℝ)) : BivariateMoments × ℕ :=
  let (acc, steps) := D.foldl welfordStepTimed (welfordInit, 0)
  ({ count := acc.count, meanX := acc.meanX, meanY := acc.meanY,
     stdX := Real.sqrt acc.varX, stdY := Real.sqrt acc.varY, covXY := acc.covXY },
   steps + welfordFinalizeOps)

lemma welfordOnlineTimed_def (D : List (ℝ × ℝ)) :
    welfordOnlineTimed D =
      let (acc, steps) := D.foldl welfordStepTimed (welfordInit, 0)
      ({ count := acc.count, meanX := acc.meanX, meanY := acc.meanY,
         stdX := Real.sqrt acc.varX, stdY := Real.sqrt acc.varY, covXY := acc.covXY },
       steps + welfordFinalizeOps) := by rfl

private lemma foldl_welfordStepTimed (D : List (ℝ × ℝ)) (acc : WelfordAccumulator) (k : ℕ) :
    D.foldl welfordStepTimed (acc, k) =
      (D.foldl welfordStep acc, k + welfordStepOps * D.length) := by
  induction D generalizing acc k with
  | nil => simp
  | cons p tl ih =>
    simp only [List.foldl_cons, welfordStepTimed_def, ih, List.length_cons]
    exact Prod.ext rfl (by ring)

/-- First projection of `welfordOnlineTimed D` equals `welfordOnline D`. -/
@[simp, grind =]
theorem welfordOnlineTimed_fst (D : List (ℝ × ℝ)) : (welfordOnlineTimed D).1 = welfordOnline D := by
  rw [welfordOnlineTimed_def, foldl_welfordStepTimed, welfordOnline_def, welfordAccumulate_def]

/-- Exact elementary-operation count of `welfordOnlineTimed D`. -/
@[simp, grind =]
theorem welfordOnlineTimed_steps (D : List (ℝ × ℝ)) :
    (welfordOnlineTimed D).2 = welfordStepOps * D.length + welfordFinalizeOps := by
  rw [welfordOnlineTimed_def, foldl_welfordStepTimed, zero_add]

/-- Traced execution of `sensitivitiesFromMoments` pairing `(\Delta_1 r, \Delta_1 p)` with its
exact elementary operation count `momentsSetupOps + candidateIterOps * cands.card`. -/
def sensitivitiesFromMomentsTimed (m : BivariateMoments) (lx ux ly uy : ℝ) : (ℝ × ℝ) × ℕ :=
  (sensitivitiesFromMoments m lx ux ly uy,
   momentsSetupOps + candidateIterOps * (momentsCandidates m lx ux ly uy).card)

lemma sensitivitiesFromMomentsTimed_def (m : BivariateMoments) (lx ux ly uy : ℝ) :
    sensitivitiesFromMomentsTimed m lx ux ly uy =
      (sensitivitiesFromMoments m lx ux ly uy,
       momentsSetupOps + candidateIterOps * (momentsCandidates m lx ux ly uy).card) := by rfl

/-- First projection of `sensitivitiesFromMomentsTimed` equals `sensitivitiesFromMoments`. -/
@[simp, grind =]
theorem sensitivitiesFromMomentsTimed_fst (m : BivariateMoments) (lx ux ly uy : ℝ) :
    (sensitivitiesFromMomentsTimed m lx ux ly uy).1 = sensitivitiesFromMoments m lx ux ly uy := by
  rfl

/-- Exact elementary-operation count of `sensitivitiesFromMomentsTimed`. -/
@[simp, grind =]
theorem sensitivitiesFromMomentsTimed_snd (m : BivariateMoments) (lx ux ly uy : ℝ) :
    (sensitivitiesFromMomentsTimed m lx ux ly uy).2 =
      momentsSetupOps + candidateIterOps * (momentsCandidates m lx ux ly uy).card := by rfl

/-- Traced execution of `computePrimarySensitivities` summing the step counts of
`welfordOnlineTimed` and `sensitivitiesFromMomentsTimed`. -/
def computePrimarySensitivitiesTimed (D : List (ℝ × ℝ)) (lx ux ly uy : ℝ) : (ℝ × ℝ) × ℕ :=
  let (m, s₁) := welfordOnlineTimed D
  let (res, s₂) := sensitivitiesFromMomentsTimed m lx ux ly uy
  (res, s₁ + s₂)

lemma computePrimarySensitivitiesTimed_def (D : List (ℝ × ℝ)) (lx ux ly uy : ℝ) :
    computePrimarySensitivitiesTimed D lx ux ly uy =
      let (m, s₁) := welfordOnlineTimed D
      let (res, s₂) := sensitivitiesFromMomentsTimed m lx ux ly uy
      (res, s₁ + s₂) := by rfl

/-- First projection of `computePrimarySensitivitiesTimed` equals `computePrimarySensitivities`. -/
@[simp, grind =]
theorem computePrimarySensitivitiesTimed_fst (D : List (ℝ × ℝ)) (lx ux ly uy : ℝ) :
    (computePrimarySensitivitiesTimed D lx ux ly uy).1 =
      computePrimarySensitivities D lx ux ly uy := by
  rw [computePrimarySensitivitiesTimed_def, computePrimarySensitivities_def]; simp

/-- Step count of `computePrimarySensitivitiesTimed` equals the sum of Welford and moment-evaluator
step counts. -/
theorem computePrimarySensitivitiesTimed_snd (D : List (ℝ × ℝ)) (lx ux ly uy : ℝ) :
    (computePrimarySensitivitiesTimed D lx ux ly uy).2 =
      (welfordOnlineTimed D).2 +
        (sensitivitiesFromMomentsTimed (welfordOnline D) lx ux ly uy).2 := by
  rw [computePrimarySensitivitiesTimed_def]; simp

/-- Explicit uniform upper bound `168` (`24 + 18 * 8`) on the elementary operation count of
`sensitivitiesFromMomentsTimed`, proved via `card_momentsCandidates_le ≤ 8`. -/
theorem sensitivitiesFromMomentsTimed_steps_le_const (m : BivariateMoments) (lx ux ly uy : ℝ) :
    (sensitivitiesFromMomentsTimed m lx ux ly uy).2 ≤ 168 := by
  have hcard := card_momentsCandidates_le m lx ux ly uy
  rw [sensitivitiesFromMomentsTimed_snd, momentsSetupOps_def, candidateIterOps_def]; omega

/-- Uniform constant step bound on `sensitivitiesFromMomentsTimed` across all moments and boxes. -/
theorem sensitivitiesFromMomentsTimed_steps_le :
    ∃ C : ℕ, ∀ (m : BivariateMoments) (lx ux ly uy : ℝ),
      (sensitivitiesFromMomentsTimed m lx ux ly uy).2 ≤ C :=
  ⟨168, sensitivitiesFromMomentsTimed_steps_le_const⟩

/-- Positive lower bound `42` (`24 + 18 * 1`) on `sensitivitiesFromMomentsTimed` steps. -/
theorem sensitivitiesFromMomentsTimed_steps_ge (m : BivariateMoments) (lx ux ly uy : ℝ) :
    42 ≤ (sensitivitiesFromMomentsTimed m lx ux ly uy).2 := by
  have hpos := (momentsCandidates_nonempty m lx ux ly uy).card_pos
  rw [sensitivitiesFromMomentsTimed_snd, momentsSetupOps_def, candidateIterOps_def]; omega

/-- Explicit two-sided linear step bounds `20 * |D| + 44 ≤ steps ≤ 20 * |D| + 170` for
`computePrimarySensitivitiesTimed`, establishing genuine linear dependence on `D.length` and
bounded 8-candidate overhead. -/
theorem computePrimarySensitivitiesTimed_steps_bounds (D : List (ℝ × ℝ)) (lx ux ly uy : ℝ) :
    welfordStepOps * D.length + 44 ≤ (computePrimarySensitivitiesTimed D lx ux ly uy).2 ∧
      (computePrimarySensitivitiesTimed D lx ux ly uy).2 ≤
        welfordStepOps * D.length + 170 := by
  rw [computePrimarySensitivitiesTimed_snd, welfordOnlineTimed_steps, welfordFinalizeOps_def]
  have hlo := sensitivitiesFromMomentsTimed_steps_ge (welfordOnline D) lx ux ly uy
  have hhi := sensitivitiesFromMomentsTimed_steps_le_const (welfordOnline D) lx ux ly uy
  omega

/-- Worst-case elementary operation count of `computePrimarySensitivitiesTimed` over all datasets
`D` of length `n` and all rectangular feasible regions `[\ell_x, u_x] × [\ell_y, u_y]`. -/
def worstCaseSensitivitySteps (n : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ (D : List (ℝ × ℝ)) (lx ux ly uy : ℝ),
    D.length = n ∧ s = ((computePrimarySensitivitiesTimed D lx ux ly uy).2 : ℝ)}

lemma worstCaseSensitivitySteps_def (n : ℕ) :
    worstCaseSensitivitySteps n =
      sSup {s : ℝ | ∃ (D : List (ℝ × ℝ)) (lx ux ly uy : ℝ),
        D.length = n ∧ s = ((computePrimarySensitivitiesTimed D lx ux ly uy).2 : ℝ)} := by rfl

private lemma nonempty_sensitivityStepsSet (n : ℕ) :
    {s : ℝ | ∃ (D : List (ℝ × ℝ)) (lx ux ly uy : ℝ),
      D.length = n ∧ s = ((computePrimarySensitivitiesTimed D lx ux ly uy).2 : ℝ)}.Nonempty :=
  ⟨((computePrimarySensitivitiesTimed (List.replicate n (0, 0)) 0 1 0 1).2 : ℝ),
    List.replicate n (0, 0), 0, 1, 0, 1, List.length_replicate, rfl⟩

private lemma bddAbove_sensitivityStepsSet (n : ℕ) :
    BddAbove {s : ℝ | ∃ (D : List (ℝ × ℝ)) (lx ux ly uy : ℝ),
      D.length = n ∧ s = ((computePrimarySensitivitiesTimed D lx ux ly uy).2 : ℝ)} := by
  refine ⟨((welfordStepOps * n + 170 : ℕ) : ℝ), ?_⟩
  rintro s ⟨D, lx, ux, ly, uy, rfl, rfl⟩
  exact_mod_cast (computePrimarySensitivitiesTimed_steps_bounds D lx ux ly uy).2

/-- Two-sided linear bounds `20 n + 44 ≤ worstCaseSensitivitySteps n ≤ 20 n + 170`. -/
theorem worstCaseSensitivitySteps_bounds (n : ℕ) :
    (welfordStepOps : ℝ) * (n : ℝ) + 44 ≤ worstCaseSensitivitySteps n ∧
      worstCaseSensitivitySteps n ≤ (welfordStepOps : ℝ) * (n : ℝ) + 170 := by
  rw [worstCaseSensitivitySteps_def]
  constructor
  · let D₀ := List.replicate n ((0 : ℝ), (0 : ℝ))
    have hle := le_csSup (bddAbove_sensitivityStepsSet n)
      ⟨D₀, 0, 1, 0, 1, List.length_replicate, rfl⟩
    have hlo : ((welfordStepOps * n + 44 : ℕ) : ℝ) ≤
        ((computePrimarySensitivitiesTimed D₀ 0 1 0 1).2 : ℝ) := by
      have h := (computePrimarySensitivitiesTimed_steps_bounds D₀ 0 1 0 1).1
      rw [List.length_replicate] at h; exact_mod_cast h
    push_cast at hlo; exact hlo.trans hle
  · refine csSup_le (nonempty_sensitivityStepsSet n) ?_
    rintro s ⟨D, lx, ux, ly, uy, rfl, rfl⟩
    exact_mod_cast (computePrimarySensitivitiesTimed_steps_bounds D lx ux ly uy).2

/-- Worst-case runtime of `ComputePrimarySensitivities` over all inputs of length `n` is `O(n)`. -/
theorem worstCaseSensitivitySteps_isBigO_linear :
    worstCaseSensitivitySteps =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨(welfordStepOps : ℝ) + 170, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hb := worstCaseSensitivitySteps_bounds n
  have hpos : 0 ≤ worstCaseSensitivitySteps n := (by positivity : (0 : ℝ) ≤
    (welfordStepOps : ℝ) * (n : ℝ) + 44).trans hb.1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (Nat.cast_nonneg n)]; linarith [hb.2]

/-- For any sequence of datasets `D n` of size `n` and feasible boxes `[lx n, ux n] × [ly n, uy n]`,
the step count of `ComputePrimarySensitivities` is `O(n)`. -/
theorem computePrimarySensitivities_time_isBigO
    (D : ℕ → List (ℝ × ℝ)) (lx ux ly uy : ℕ → ℝ) (hlen : ∀ n, (D n).length = n) :
    (fun n ↦ ((computePrimarySensitivitiesTimed (D n) (lx n) (ux n) (ly n) (uy n)).2 : ℝ))
      =O[atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨(welfordStepOps : ℝ) + 170, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hhi := (computePrimarySensitivitiesTimed_steps_bounds (D n) (lx n) (ux n) (ly n) (uy n)).2
  rw [hlen n] at hhi
  have hhi' : ((computePrimarySensitivitiesTimed (D n) (lx n) (ux n) (ly n) (uy n)).2 : ℝ) ≤
      (welfordStepOps : ℝ) * (n : ℝ) + 170 := by exact_mod_cast hhi
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg n)]; linarith

/-- Worst-case elementary operation count of `sensitivitiesFromMomentsTimed` over all precomputed
moment records with `m.count = n` and all rectangular boxes. -/
def worstCaseFromMomentsSteps (n : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ (m : BivariateMoments) (lx ux ly uy : ℝ),
    m.count = n ∧ s = ((sensitivitiesFromMomentsTimed m lx ux ly uy).2 : ℝ)}

lemma worstCaseFromMomentsSteps_def (n : ℕ) :
    worstCaseFromMomentsSteps n =
      sSup {s : ℝ | ∃ (m : BivariateMoments) (lx ux ly uy : ℝ),
        m.count = n ∧ s = ((sensitivitiesFromMomentsTimed m lx ux ly uy).2 : ℝ)} := by rfl

private lemma nonempty_fromMomentsStepsSet (n : ℕ) :
    {s : ℝ | ∃ (m : BivariateMoments) (lx ux ly uy : ℝ),
      m.count = n ∧ s = ((sensitivitiesFromMomentsTimed m lx ux ly uy).2 : ℝ)}.Nonempty :=
  ⟨((sensitivitiesFromMomentsTimed ⟨n, 0, 0, 1, 1, 0⟩ 0 1 0 1).2 : ℝ),
    ⟨n, 0, 0, 1, 1, 0⟩, 0, 1, 0, 1, rfl, rfl⟩

private lemma bddAbove_fromMomentsStepsSet (n : ℕ) :
    BddAbove {s : ℝ | ∃ (m : BivariateMoments) (lx ux ly uy : ℝ),
      m.count = n ∧ s = ((sensitivitiesFromMomentsTimed m lx ux ly uy).2 : ℝ)} := by
  refine ⟨168, ?_⟩
  rintro s ⟨m, lx, ux, ly, uy, _, rfl⟩
  exact_mod_cast sensitivitiesFromMomentsTimed_steps_le_const m lx ux ly uy

/-- Two-sided constant bounds `42 ≤ worstCaseFromMomentsSteps n ≤ 168` for all `n`. -/
theorem worstCaseFromMomentsSteps_bounds (n : ℕ) :
    42 ≤ worstCaseFromMomentsSteps n ∧ worstCaseFromMomentsSteps n ≤ 168 := by
  rw [worstCaseFromMomentsSteps_def]
  constructor
  · let m₀ : BivariateMoments := ⟨n, 0, 0, 1, 1, 0⟩
    have hle := le_csSup (bddAbove_fromMomentsStepsSet n) ⟨m₀, 0, 1, 0, 1, rfl, rfl⟩
    have hlo : (42 : ℝ) ≤ ((sensitivitiesFromMomentsTimed m₀ 0 1 0 1).2 : ℝ) := by
      exact_mod_cast sensitivitiesFromMomentsTimed_steps_ge m₀ 0 1 0 1
    exact hlo.trans hle
  · refine csSup_le (nonempty_fromMomentsStepsSet n) ?_
    rintro s ⟨m, lx, ux, ly, uy, _, rfl⟩
    exact_mod_cast sensitivitiesFromMomentsTimed_steps_le_const m lx ux ly uy

/-- When the Welford parameters of `D` are computed in advance, the worst-case step count of
computing `(\Delta_1 r, \Delta_1 p)` is `O(1)`. -/
theorem worstCaseFromMomentsSteps_isBigO_one :
    worstCaseFromMomentsSteps =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨168, Filter.Eventually.of_forall fun n ↦ ?_⟩
  have hb := worstCaseFromMomentsSteps_bounds n
  rw [Real.norm_of_nonneg (by linarith [hb.1]), norm_one, mul_one]; exact hb.2

/-- For any sequence of precomputed `BivariateMoments` and rectangular feasible boxes,
`sensitivitiesFromMomentsTimed` executes in `O(1)` steps. -/
theorem sensitivitiesFromMoments_time_isBigO_one
    (m : ℕ → BivariateMoments) (lx ux ly uy : ℕ → ℝ) :
    (fun k ↦ ((sensitivitiesFromMomentsTimed (m k) (lx k) (ux k) (ly k) (uy k)).2 : ℝ))
      =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨168, Filter.Eventually.of_forall fun k ↦ ?_⟩
  have hle : ((sensitivitiesFromMomentsTimed (m k) (lx k) (ux k) (ly k) (uy k)).2 : ℝ) ≤ 168 := by
    exact_mod_cast sensitivitiesFromMomentsTimed_steps_le_const (m k) (lx k) (ux k) (ly k) (uy k)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), norm_one, mul_one]; exact hle

end ComplexityAnalysis

end Papers.arxiv_2405_14686
