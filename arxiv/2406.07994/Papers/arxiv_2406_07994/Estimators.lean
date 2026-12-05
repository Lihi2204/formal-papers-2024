module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Rodenkirchen, A. Hoyer, "An Extension of
   Greenwood's Formula to Variances", arXiv:2406.07994, https://arxiv.org/abs/2406.07994.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.KaplanMeier.Uncensored
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Quantile

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kaplan–Meier, Greenwood, and Higher-Order Greenwood Variance Estimators

Finite-sample survival estimators and confidence intervals for right-censored data `(t_i, δ_i)`
over any finite index type `ι`, built directly on `ProbabilityTheory.atRiskCount`,
`ProbabilityTheory.eventCountAt`, `ProbabilityTheory.eventTimeFinset`,
`ProbabilityTheory.kaplanMeier`, and `ProbabilityTheory.greenwoodVar`.

## Main declarations

- `Papers.arxiv_2406_07994.hazardEst`: empirical discrete hazard jump `d(u) / Y(u)`.
- `Papers.arxiv_2406_07994.greenwoodInnerSum`,
  `Papers.arxiv_2406_07994.greenwoodCubeInnerSum`: inner Greenwood sum
  `∑ d(u) / (Y(u)(Y(u) - d(u)))` and cubic inner sum `∑ d(u) / (Y(u)(Y(u) - d(u))^3)`.
- `Papers.arxiv_2406_07994.paperGreenwoodVarEst`: the candidate variance estimator
  `\hat{R}(t)` of the source paper.
- `Papers.arxiv_2406_07994.trueGreenwoodVarInfluence`,
  `Papers.arxiv_2406_07994.trueGreenwoodVarEst`: empirical influence values and exact
  multivariate-delta plug-in variance estimator for `greenwoodVar`.
- `Papers.arxiv_2406_07994.trueGreenwoodVarEst_true_eq`: exact uncensored telescoping reduction
  of `trueGreenwoodVarEst` to `S * (1 - S) * (1 - 2 * S)^2 / N^3`.
- `Papers.arxiv_2406_07994.paperWaldCI`, `Papers.arxiv_2406_07994.waldConfidenceInterval`,
  `Papers.arxiv_2406_07994.repairedGreenwoodWaldCI`: pointwise Wald confidence intervals.

## Source correspondence

- `KM_Var.tex` (`arXiv:2406.07994`):
  - `\label{def:def1}`, `\label{eq:hazard}` (`hazardEst`,
    `kaplanMeier_eq_grid_prod`).
  - `\label{eq:Greenwood}` (`greenwoodInnerSum`, `greenwoodVar_eq_kaplanMeier_sq_mul`,
    `greenwoodVar_eq_grid_sum`).
  - `\label{eq:hatR}` (`paperGreenwoodVarEst`, `paperGreenwoodVarEst_eq`), together with the
    repaired multivariate-delta estimator `trueGreenwoodVarEst`.
  - `\label{eq:ci}` (`paperWaldCI`, `repairedGreenwoodWaldCI`).

## Formalization Notes

- The candidate formula `paperGreenwoodVarEst` omits cross-covariance terms
  and treats random at-risk counts as fixed constants; `trueGreenwoodVarEst` supplies the exact
  influence-function plug-in variance estimator (proven in `MainResults.lean`, with counterexamples
  to `paperGreenwoodVarEst` in `ErrataCounterexamples.lean`).
- The confidence interval `\label{eq:ci}` uses the one-sided quantile `1 - α` rather than
  `1 - α / 2` for a two-sided `1 - α` interval; `repairedGreenwoodWaldCI` uses `1 - α / 2`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2406_07994

section CoreEstimators

/-- Empirical discrete hazard rate `d(u) / Y(u)` at threshold `u : ℝ`. -/
noncomputable def hazardEst {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) : ℝ :=
  (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ)

/-- Definitional expansion of `hazardEst`. -/
theorem hazardEst_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    hazardEst t δ u = (eventCountAt t δ u : ℝ) / (atRiskCount t u : ℝ) := by rfl

/-- On an empty index type, `hazardEst` vanishes. -/
@[simp, grind =]
theorem hazardEst_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) : hazardEst t δ u = 0 := by
  simp [hazardEst_def]

/-- Under all-censored observations, `hazardEst` vanishes. -/
@[simp, grind =]
theorem hazardEst_false {ι : Type*} [Fintype ι] (t : ι → ℝ) (u : ℝ) :
    hazardEst t (fun _ ↦ false) u = 0 := by
  simp [hazardEst_def]

/-- `hazardEst` is everywhere nonnegative. -/
theorem hazardEst_nonneg {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    0 ≤ hazardEst t δ u :=
  eventCountAt_div_atRiskCount_nonneg t δ u

/-- `hazardEst` is everywhere bounded above by `1`. -/
theorem hazardEst_le_one {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    hazardEst t δ u ≤ 1 :=
  eventCountAt_div_atRiskCount_le_one t δ u

/-- Reindexing invariance of `hazardEst`. -/
@[simp]
theorem hazardEst_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    hazardEst (t ∘ e) (δ ∘ e) u = hazardEst t δ u := by
  simp [hazardEst_def]

/-- Inner Greenwood sum `∑ u ∈ D(t, δ) ∩ (-∞, x], d(u) / (Y(u) * (Y(u) - d(u)))`. -/
noncomputable def greenwoodInnerSum {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℝ :=
  ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
    (eventCountAt t δ u : ℝ) /
      ((atRiskCount t u : ℝ) * ((atRiskCount t u : ℝ) - (eventCountAt t δ u : ℝ)))

/-- Definitional expansion of `greenwoodInnerSum`. -/
theorem greenwoodInnerSum_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    greenwoodInnerSum t δ x =
      ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
        (eventCountAt t δ u : ℝ) /
          ((atRiskCount t u : ℝ) * ((atRiskCount t u : ℝ) - (eventCountAt t δ u : ℝ))) := by
  rfl

/-- On an empty index type, `greenwoodInnerSum` vanishes. -/
@[simp, grind =]
theorem greenwoodInnerSum_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : greenwoodInnerSum t δ x = 0 := by
  simp [greenwoodInnerSum_def]

/-- Under all-censored observations, `greenwoodInnerSum` vanishes. -/
@[simp, grind =]
theorem greenwoodInnerSum_false {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) :
    greenwoodInnerSum t (fun _ ↦ false) x = 0 := by
  simp [greenwoodInnerSum_def]

/-- `greenwoodInnerSum` is everywhere nonnegative. -/
theorem greenwoodInnerSum_nonneg {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : 0 ≤ greenwoodInnerSum t δ x := by
  rw [greenwoodInnerSum_def]
  refine Finset.sum_nonneg fun u _ ↦ ?_
  have hle : (eventCountAt t δ u : ℝ) ≤ (atRiskCount t u : ℝ) :=
    Nat.cast_le.mpr (eventCountAt_le_atRiskCount t δ u)
  have hsub : 0 ≤ (atRiskCount t u : ℝ) - (eventCountAt t δ u : ℝ) := sub_nonneg.mpr hle
  positivity

/-- Reindexing invariance of `greenwoodInnerSum`. -/
@[simp]
theorem greenwoodInnerSum_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    greenwoodInnerSum (t ∘ e) (δ ∘ e) x = greenwoodInnerSum t δ x := by
  simp [greenwoodInnerSum_def]

/-- Expresses `greenwoodVar` as `kaplanMeier ^ 2 * greenwoodInnerSum`. -/
theorem greenwoodVar_eq_kaplanMeier_sq_mul {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    greenwoodVar t δ x = kaplanMeier t δ x ^ 2 * greenwoodInnerSum t δ x := by
  rw [greenwoodVar_def, greenwoodInnerSum_def]

/-- Cubic inner Greenwood sum `∑ u ∈ D(t, δ) ∩ (-∞, x], d(u) / (Y(u) * (Y(u) - d(u))^3)`. -/
noncomputable def greenwoodCubeInnerSum {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℝ :=
  ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
    (eventCountAt t δ u : ℝ) /
      ((atRiskCount t u : ℝ) * ((atRiskCount t u : ℝ) - (eventCountAt t δ u : ℝ)) ^ 3)

/-- Definitional expansion of `greenwoodCubeInnerSum`. -/
theorem greenwoodCubeInnerSum_def {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    greenwoodCubeInnerSum t δ x =
      ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
        (eventCountAt t δ u : ℝ) /
          ((atRiskCount t u : ℝ) *
            ((atRiskCount t u : ℝ) - (eventCountAt t δ u : ℝ)) ^ 3) := by
  rfl

/-- On an empty index type, `greenwoodCubeInnerSum` vanishes. -/
@[simp, grind =]
theorem greenwoodCubeInnerSum_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : greenwoodCubeInnerSum t δ x = 0 := by
  simp [greenwoodCubeInnerSum_def]

/-- Under all-censored observations, `greenwoodCubeInnerSum` vanishes. -/
@[simp, grind =]
theorem greenwoodCubeInnerSum_false {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) :
    greenwoodCubeInnerSum t (fun _ ↦ false) x = 0 := by
  simp [greenwoodCubeInnerSum_def]

/-- `greenwoodCubeInnerSum` is everywhere nonnegative. -/
theorem greenwoodCubeInnerSum_nonneg {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : 0 ≤ greenwoodCubeInnerSum t δ x := by
  rw [greenwoodCubeInnerSum_def]
  refine Finset.sum_nonneg fun u _ ↦ ?_
  have hle : (eventCountAt t δ u : ℝ) ≤ (atRiskCount t u : ℝ) :=
    Nat.cast_le.mpr (eventCountAt_le_atRiskCount t δ u)
  have hsub : 0 ≤ (atRiskCount t u : ℝ) - (eventCountAt t δ u : ℝ) := sub_nonneg.mpr hle
  positivity

/-- Reindexing invariance of `greenwoodCubeInnerSum`. -/
@[simp]
theorem greenwoodCubeInnerSum_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    greenwoodCubeInnerSum (t ∘ e) (δ ∘ e) x = greenwoodCubeInnerSum t δ x := by
  simp [greenwoodCubeInnerSum_def]

/-- Candidate Greenwood variance-of-variance estimator `\hat{R}(t)` proposed in the source paper. -/
noncomputable def paperGreenwoodVarEst {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℝ :=
  kaplanMeier t δ x ^ 4 *
    (((4 : ℝ) ^ ((1 : ℝ) / 3) * greenwoodInnerSum t δ x) ^ 3 + greenwoodCubeInnerSum t δ x)

/-- Definitional expansion of `paperGreenwoodVarEst`. -/
theorem paperGreenwoodVarEst_def {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    paperGreenwoodVarEst t δ x =
      kaplanMeier t δ x ^ 4 *
        (((4 : ℝ) ^ ((1 : ℝ) / 3) * greenwoodInnerSum t δ x) ^ 3 +
          greenwoodCubeInnerSum t δ x) := by
  rfl

/-- Algebraic simplification of `paperGreenwoodVarEst`, resolving `(4 ^ (1 / 3))^3 = 4`. -/
theorem paperGreenwoodVarEst_eq {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    paperGreenwoodVarEst t δ x =
      kaplanMeier t δ x ^ 4 *
        (4 * greenwoodInnerSum t δ x ^ 3 + greenwoodCubeInnerSum t δ x) := by
  rw [paperGreenwoodVarEst_def, mul_pow]
  have h4 : ((4 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h4]

/-- On an empty index type, `paperGreenwoodVarEst` vanishes. -/
@[simp, grind =]
theorem paperGreenwoodVarEst_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : paperGreenwoodVarEst t δ x = 0 := by
  simp [paperGreenwoodVarEst_eq]

/-- Under all-censored observations, `paperGreenwoodVarEst` vanishes. -/
@[simp, grind =]
theorem paperGreenwoodVarEst_false {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) :
    paperGreenwoodVarEst t (fun _ ↦ false) x = 0 := by
  simp [paperGreenwoodVarEst_eq]

/-- `paperGreenwoodVarEst` is everywhere nonnegative. -/
theorem paperGreenwoodVarEst_nonneg {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : 0 ≤ paperGreenwoodVarEst t δ x := by
  rw [paperGreenwoodVarEst_eq]
  have h1 := greenwoodInnerSum_nonneg t δ x
  have h2 := greenwoodCubeInnerSum_nonneg t δ x
  positivity

/-- Reindexing invariance of `paperGreenwoodVarEst`. -/
@[simp]
theorem paperGreenwoodVarEst_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    paperGreenwoodVarEst (t ∘ e) (δ ∘ e) x = paperGreenwoodVarEst t δ x := by
  simp [paperGreenwoodVarEst_eq]

end CoreEstimators

section TrueVarianceEstimator

/-- Empirical at-risk proportion `Y(u) / card ι` at threshold `u`. -/
noncomputable def yHatAt {ι : Type*} [Fintype ι] (t : ι → ℝ) (u : ℝ) : ℝ :=
  (atRiskCount t u : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `yHatAt`. -/
theorem yHatAt_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (u : ℝ) :
    yHatAt t u = (atRiskCount t u : ℝ) / (Fintype.card ι : ℝ) := by rfl

/-- Empirical event proportion `d(u) / card ι` at threshold `u`. -/
noncomputable def piHatAt {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) : ℝ :=
  (eventCountAt t δ u : ℝ) / (Fintype.card ι : ℝ)

/-- Definitional expansion of `piHatAt`. -/
theorem piHatAt_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    piHatAt t δ u = (eventCountAt t δ u : ℝ) / (Fintype.card ι : ℝ) := by rfl

/-- Partial derivative weight of `N * greenwoodVar` with respect to the at-risk proportion
`yHatAt u` at time `u`. -/
noncomputable def greenwoodGradY {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x u : ℝ) : ℝ :=
  2 * ((Fintype.card ι : ℝ) * greenwoodVar t δ x) * piHatAt t δ u /
      (yHatAt t u * (yHatAt t u - piHatAt t δ u)) +
    kaplanMeier t δ x ^ 2 * (1 / yHatAt t u ^ 2 - 1 / (yHatAt t u - piHatAt t δ u) ^ 2)

/-- Definitional expansion of `greenwoodGradY`. -/
theorem greenwoodGradY_def {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x u : ℝ) :
    greenwoodGradY t δ x u =
      2 * ((Fintype.card ι : ℝ) * greenwoodVar t δ x) * piHatAt t δ u /
          (yHatAt t u * (yHatAt t u - piHatAt t δ u)) +
        kaplanMeier t δ x ^ 2 *
          (1 / yHatAt t u ^ 2 - 1 / (yHatAt t u - piHatAt t δ u) ^ 2) := by rfl

/-- Partial derivative weight of `N * greenwoodVar` with respect to the event proportion
`piHatAt u` at time `u`. -/
noncomputable def greenwoodGradPi {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x u : ℝ) : ℝ :=
  -2 * ((Fintype.card ι : ℝ) * greenwoodVar t δ x) / (yHatAt t u - piHatAt t δ u) +
    kaplanMeier t δ x ^ 2 / (yHatAt t u - piHatAt t δ u) ^ 2

/-- Definitional expansion of `greenwoodGradPi`. -/
theorem greenwoodGradPi_def {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x u : ℝ) :
    greenwoodGradPi t δ x u =
      -2 * ((Fintype.card ι : ℝ) * greenwoodVar t δ x) / (yHatAt t u - piHatAt t δ u) +
        kaplanMeier t δ x ^ 2 / (yHatAt t u - piHatAt t δ u) ^ 2 := by rfl

/-- Empirical influence value of observation `i` for the scaled Greenwood variance functional
`N * greenwoodVar t δ x`. -/
noncomputable def trueGreenwoodVarInfluence {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) (i : ι) : ℝ :=
  ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
    (greenwoodGradY t δ x u * ((if u ≤ t i then (1 : ℝ) else 0) - yHatAt t u) +
      greenwoodGradPi t δ x u * ((if t i = u ∧ δ i = true then (1 : ℝ) else 0) - piHatAt t δ u))

/-- Exact multivariate-delta / influence-function variance estimator for `greenwoodVar t δ x`:
`trueGreenwoodVarEst t δ x = (∑ i, ψ_i^2) / N^4`. -/
noncomputable def trueGreenwoodVarEst {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : ℝ :=
  (∑ i : ι, trueGreenwoodVarInfluence t δ x i ^ 2) / (Fintype.card ι : ℝ) ^ 4

/-- Definitional expansion of `trueGreenwoodVarEst`. -/
theorem trueGreenwoodVarEst_def {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    trueGreenwoodVarEst t δ x =
      (∑ i : ι, trueGreenwoodVarInfluence t δ x i ^ 2) / (Fintype.card ι : ℝ) ^ 4 := by
  rfl

/-- Definitional expansion of `trueGreenwoodVarInfluence`. -/
theorem trueGreenwoodVarInfluence_def {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) (i : ι) :
    trueGreenwoodVarInfluence t δ x i =
      ∑ u ∈ (eventTimeFinset t δ).filter (· ≤ x),
        (greenwoodGradY t δ x u * ((if u ≤ t i then (1 : ℝ) else 0) - yHatAt t u) +
          greenwoodGradPi t δ x u *
            ((if t i = u ∧ δ i = true then (1 : ℝ) else 0) - piHatAt t δ u)) := by
  rfl

@[simp]
theorem yHatAt_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (u : ℝ) :
    yHatAt (t ∘ e) u = yHatAt t u := by
  simp [yHatAt, Fintype.card_congr e]

@[simp]
theorem piHatAt_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    piHatAt (t ∘ e) (δ ∘ e) u = piHatAt t δ u := by
  simp [piHatAt, Fintype.card_congr e]

@[simp]
theorem greenwoodGradY_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (x u : ℝ) :
    greenwoodGradY (t ∘ e) (δ ∘ e) x u = greenwoodGradY t δ x u := by
  simp [greenwoodGradY, Fintype.card_congr e]

@[simp]
theorem greenwoodGradPi_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (x u : ℝ) :
    greenwoodGradPi (t ∘ e) (δ ∘ e) x u = greenwoodGradPi t δ x u := by
  simp [greenwoodGradPi, Fintype.card_congr e]

/-- Reindexing invariance of `trueGreenwoodVarInfluence`. -/
@[simp]
theorem trueGreenwoodVarInfluence_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) (i : ι') :
    trueGreenwoodVarInfluence (t ∘ e) (δ ∘ e) x i = trueGreenwoodVarInfluence t δ x (e i) := by
  simp [trueGreenwoodVarInfluence_def]

/-- On an empty index type, `trueGreenwoodVarEst` vanishes. -/
@[simp, grind =]
theorem trueGreenwoodVarEst_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : trueGreenwoodVarEst t δ x = 0 := by
  simp [trueGreenwoodVarEst_def]

/-- Under all-censored observations, `trueGreenwoodVarEst` vanishes. -/
@[simp, grind =]
theorem trueGreenwoodVarEst_false {ι : Type*} [Fintype ι] (t : ι → ℝ) (x : ℝ) :
    trueGreenwoodVarEst t (fun _ ↦ false) x = 0 := by
  simp [trueGreenwoodVarEst_def, trueGreenwoodVarInfluence_def]

/-- `trueGreenwoodVarEst` is everywhere nonnegative. -/
theorem trueGreenwoodVarEst_nonneg {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) : 0 ≤ trueGreenwoodVarEst t δ x := by
  rw [trueGreenwoodVarEst_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)

/-- Reindexing invariance of `trueGreenwoodVarEst`. -/
@[simp]
theorem trueGreenwoodVarEst_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    trueGreenwoodVarEst (t ∘ e) (δ ∘ e) x = trueGreenwoodVarEst t δ x := by
  rw [trueGreenwoodVarEst_def, trueGreenwoodVarEst_def, Fintype.card_congr e]
  congr 1
  simp_rw [trueGreenwoodVarInfluence_comp_equiv]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma sum_indicator_atRisk_eq {ι : Type*} [Fintype ι] (t : ι → ℝ) (u : ℝ) :
    ∑ i : ι, (if u ≤ t i then (1 : ℝ) else 0) = (atRiskCount t u : ℝ) := by
  rw [atRiskCount_def, Finset.card_filter]
  push_cast
  rfl

private lemma sum_indicator_event_eq {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    ∑ i : ι, (if t i = u ∧ δ i = true then (1 : ℝ) else 0) = (eventCountAt t δ u : ℝ) := by
  rw [eventCountAt_def, Finset.card_filter]
  push_cast
  rfl

/-- The empirical influence values `trueGreenwoodVarInfluence` are centered (`∑ i, ψ_i = 0`). -/
theorem sum_trueGreenwoodVarInfluence_eq_zero {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x : ℝ) :
    ∑ i : ι, trueGreenwoodVarInfluence t δ x i = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [trueGreenwoodVarInfluence_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_indicator_atRisk_eq, sum_indicator_event_eq, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, yHatAt, piHatAt, mul_div_cancel₀ _ hN, sub_self, mul_zero, add_zero]

end TrueVarianceEstimator

section GridRepresentations

private lemma eventTimeFinset_filter_subset_image_grid {ι : Type*} [Fintype ι] {k : ℕ}
    (grid : Fin k → ℝ) {x : ℝ} (t : ι → ℝ) (δ : ι → Bool)
    (hcov : ∀ i, δ i = true → t i ≤ x → t i ∈ Set.range grid) :
    (eventTimeFinset t δ).filter (· ≤ x) ⊆ Finset.univ.image grid := by
  intro u hu
  obtain ⟨huD, hux⟩ := Finset.mem_filter.mp hu
  obtain ⟨i, hδ, rfl⟩ := mem_eventTimeFinset_iff.mp huD
  obtain ⟨j, hj⟩ := hcov i hδ hux
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩

private lemma notMem_eventTimeFinset_of_mem_image_notMem_filter {ι : Type*} [Fintype ι] {k : ℕ}
    (grid : Fin k → ℝ) {x : ℝ} (hx : ∀ j, grid j ≤ x) (t : ι → ℝ) (δ : ι → Bool) {u : ℝ}
    (hu_img : u ∈ Finset.univ.image grid)
    (hu_not : u ∉ (eventTimeFinset t δ).filter (· ≤ x)) :
    u ∉ eventTimeFinset t δ := by
  intro hmem
  have hux : u ≤ x := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu_img
    exact hx j
  exact hu_not (Finset.mem_filter.mpr ⟨hmem, hux⟩)

/-- Grid product representation of `kaplanMeier` when all observed uncensored event times up to
`x` lie in the image of a strictly monotone finite grid `grid : Fin k → ℝ` with `grid j ≤ x`. -/
theorem kaplanMeier_eq_grid_prod {ι : Type*} [Fintype ι] {k : ℕ}
    (grid : Fin k → ℝ) (hmono : StrictMono grid) {x : ℝ} (hx : ∀ j, grid j ≤ x)
    (t : ι → ℝ) (δ : ι → Bool)
    (hcov : ∀ i, δ i = true → t i ≤ x → t i ∈ Set.range grid) :
    kaplanMeier t δ x =
      ∏ j : Fin k, (1 - (eventCountAt t δ (grid j) : ℝ) / (atRiskCount t (grid j) : ℝ)) := by
  rw [kaplanMeier_def]
  have hsub := eventTimeFinset_filter_subset_image_grid grid t δ hcov
  rw [Finset.prod_subset hsub (fun u hu_img hu_not ↦ by
    have huD := notMem_eventTimeFinset_of_mem_image_notMem_filter grid hx t δ hu_img hu_not
    simp [eventCountAt_eq_zero_of_notMem_eventTimeFinset huD])]
  exact Finset.prod_image fun a _ b _ hab ↦ hmono.injective hab

/-- Grid sum representation of `greenwoodInnerSum`. -/
theorem greenwoodInnerSum_eq_grid_sum {ι : Type*} [Fintype ι] {k : ℕ}
    (grid : Fin k → ℝ) (hmono : StrictMono grid) {x : ℝ} (hx : ∀ j, grid j ≤ x)
    (t : ι → ℝ) (δ : ι → Bool)
    (hcov : ∀ i, δ i = true → t i ≤ x → t i ∈ Set.range grid) :
    greenwoodInnerSum t δ x =
      ∑ j : Fin k,
        (eventCountAt t δ (grid j) : ℝ) /
          ((atRiskCount t (grid j) : ℝ) *
            ((atRiskCount t (grid j) : ℝ) - (eventCountAt t δ (grid j) : ℝ))) := by
  rw [greenwoodInnerSum_def]
  have hsub := eventTimeFinset_filter_subset_image_grid grid t δ hcov
  rw [Finset.sum_subset hsub (fun u hu_img hu_not ↦ by
    have huD := notMem_eventTimeFinset_of_mem_image_notMem_filter grid hx t δ hu_img hu_not
    simp [eventCountAt_eq_zero_of_notMem_eventTimeFinset huD])]
  exact Finset.sum_image fun a _ b _ hab ↦ hmono.injective hab

/-- Grid sum representation of `greenwoodCubeInnerSum`. -/
theorem greenwoodCubeInnerSum_eq_grid_sum {ι : Type*} [Fintype ι] {k : ℕ}
    (grid : Fin k → ℝ) (hmono : StrictMono grid) {x : ℝ} (hx : ∀ j, grid j ≤ x)
    (t : ι → ℝ) (δ : ι → Bool)
    (hcov : ∀ i, δ i = true → t i ≤ x → t i ∈ Set.range grid) :
    greenwoodCubeInnerSum t δ x =
      ∑ j : Fin k,
        (eventCountAt t δ (grid j) : ℝ) /
          ((atRiskCount t (grid j) : ℝ) *
            ((atRiskCount t (grid j) : ℝ) - (eventCountAt t δ (grid j) : ℝ)) ^ 3) := by
  rw [greenwoodCubeInnerSum_def]
  have hsub := eventTimeFinset_filter_subset_image_grid grid t δ hcov
  rw [Finset.sum_subset hsub (fun u hu_img hu_not ↦ by
    have huD := notMem_eventTimeFinset_of_mem_image_notMem_filter grid hx t δ hu_img hu_not
    simp [eventCountAt_eq_zero_of_notMem_eventTimeFinset huD])]
  exact Finset.sum_image fun a _ b _ hab ↦ hmono.injective hab

/-- Grid sum representation of `greenwoodVar`. -/
theorem greenwoodVar_eq_grid_sum {ι : Type*} [Fintype ι] {k : ℕ}
    (grid : Fin k → ℝ) (hmono : StrictMono grid) {x : ℝ} (hx : ∀ j, grid j ≤ x)
    (t : ι → ℝ) (δ : ι → Bool)
    (hcov : ∀ i, δ i = true → t i ≤ x → t i ∈ Set.range grid) :
    greenwoodVar t δ x =
      (∏ j : Fin k, (1 - (eventCountAt t δ (grid j) : ℝ) / (atRiskCount t (grid j) : ℝ))) ^ 2 *
        ∑ j : Fin k,
          (eventCountAt t δ (grid j) : ℝ) /
            ((atRiskCount t (grid j) : ℝ) *
              ((atRiskCount t (grid j) : ℝ) - (eventCountAt t δ (grid j) : ℝ))) := by
  rw [greenwoodVar_eq_kaplanMeier_sq_mul, kaplanMeier_eq_grid_prod grid hmono hx t δ hcov,
    greenwoodInnerSum_eq_grid_sum grid hmono hx t δ hcov]

/-- Grid sum representation of `paperGreenwoodVarEst`. -/
theorem paperGreenwoodVarEst_eq_grid {ι : Type*} [Fintype ι] {k : ℕ}
    (grid : Fin k → ℝ) (hmono : StrictMono grid) {x : ℝ} (hx : ∀ j, grid j ≤ x)
    (t : ι → ℝ) (δ : ι → Bool)
    (hcov : ∀ i, δ i = true → t i ≤ x → t i ∈ Set.range grid) :
    paperGreenwoodVarEst t δ x =
      (∏ j : Fin k,
          (1 - (eventCountAt t δ (grid j) : ℝ) / (atRiskCount t (grid j) : ℝ))) ^ 4 *
        (4 * (∑ j : Fin k, (eventCountAt t δ (grid j) : ℝ) /
            ((atRiskCount t (grid j) : ℝ) *
              ((atRiskCount t (grid j) : ℝ) - (eventCountAt t δ (grid j) : ℝ)))) ^ 3 +
          ∑ j : Fin k, (eventCountAt t δ (grid j) : ℝ) /
            ((atRiskCount t (grid j) : ℝ) *
              ((atRiskCount t (grid j) : ℝ) - (eventCountAt t δ (grid j) : ℝ)) ^ 3)) := by
  rw [paperGreenwoodVarEst_eq, kaplanMeier_eq_grid_prod grid hmono hx t δ hcov,
    greenwoodInnerSum_eq_grid_sum grid hmono hx t δ hcov,
    greenwoodCubeInnerSum_eq_grid_sum grid hmono hx t δ hcov]

/-- Grid sum representation of `trueGreenwoodVarInfluence`: grid points with `d(grid j) = 0`
contribute identically zero even if `atRiskCount t (grid j) = 0`. -/
theorem trueGreenwoodVarInfluence_eq_grid {ι : Type*} [Fintype ι] {k : ℕ}
    (grid : Fin k → ℝ) (hmono : StrictMono grid) {x : ℝ} (hx : ∀ j, grid j ≤ x)
    (t : ι → ℝ) (δ : ι → Bool)
    (hcov : ∀ i, δ i = true → t i ≤ x → t i ∈ Set.range grid) (i : ι) :
    trueGreenwoodVarInfluence t δ x i =
      ∑ j : Fin k,
        (greenwoodGradY t δ x (grid j) *
            ((if grid j ≤ t i then (1 : ℝ) else 0) - yHatAt t (grid j)) +
          greenwoodGradPi t δ x (grid j) *
            ((if t i = grid j ∧ δ i = true then (1 : ℝ) else 0) - piHatAt t δ (grid j))) := by
  rw [trueGreenwoodVarInfluence_def]
  have hsub := eventTimeFinset_filter_subset_image_grid grid t δ hcov
  rw [Finset.sum_subset hsub (fun u hu_img hu_not ↦ by
    have huD := notMem_eventTimeFinset_of_mem_image_notMem_filter grid hx t δ hu_img hu_not
    have hd0 : eventCountAt t δ u = 0 := eventCountAt_eq_zero_of_notMem_eventTimeFinset huD
    have hpi0 : piHatAt t δ u = 0 := by simp [piHatAt, hd0]
    have hgy0 : greenwoodGradY t δ x u = 0 := by
      simp [greenwoodGradY, hpi0]
    have hind0 : ¬ (t i = u ∧ δ i = true) := by
      rintro ⟨rfl, hδ⟩
      exact huD (mem_eventTimeFinset_iff.mpr ⟨i, hδ, rfl⟩)
    simp [hgy0, hpi0, hind0])]
  exact Finset.sum_image fun a _ b _ hab ↦ hmono.injective hab

end GridRepresentations

section UncensoredTelescoping

private lemma two_valued_centered_sum_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → Prop) [DecidablePred P] (f : ι → ℝ) (a b Δ : ℝ)
    (ha : ∀ i, P i → f i = a) (hb : ∀ i, ¬ P i → f i = b)
    (hsum : ∑ i : ι, f i = 0) (hdiff : a - b = Δ) :
    let p : ℝ := ((Finset.univ.filter P).card : ℝ) / (Fintype.card ι : ℝ)
    ∑ i : ι, f i ^ 2 = (Fintype.card ι : ℝ) * p * (1 - p) * Δ ^ 2 := by
  intro p
  set c₁ : ℕ := (Finset.univ.filter P).card
  set c₂ : ℕ := (Finset.univ.filter fun i ↦ ¬ P i).card
  have hcard_add : c₁ + c₂ = Fintype.card ι := by
    rw [← Finset.card_univ]
    convert Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  have hNpos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNne : (Fintype.card ι : ℝ) ≠ 0 := hNpos.ne'
  have hc₂ : (c₂ : ℝ) = (Fintype.card ι : ℝ) - (c₁ : ℝ) := by
    have h : (c₁ : ℝ) + (c₂ : ℝ) = (Fintype.card ι : ℝ) := by exact_mod_cast hcard_add
    linarith
  have hsum_eq : (c₁ : ℝ) * a + (c₂ : ℝ) * b = 0 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) P f
    rw [hsum] at hsplit
    have h1 : ∑ i ∈ Finset.univ.filter P, f i = (c₁ : ℝ) * a := by
      rw [Finset.sum_congr rfl fun i hi ↦ ha i (Finset.mem_filter.mp hi).2,
        Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ P i), f i = (c₂ : ℝ) * b := by
      rw [Finset.sum_congr rfl fun i hi ↦ hb i (Finset.mem_filter.mp hi).2,
        Finset.sum_const, nsmul_eq_mul]
    linarith
  have hsq_eq : ∑ i : ι, f i ^ 2 = (c₁ : ℝ) * a ^ 2 + (c₂ : ℝ) * b ^ 2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) P (fun i ↦ f i ^ 2)
    have h1 : ∑ i ∈ Finset.univ.filter P, f i ^ 2 = (c₁ : ℝ) * a ^ 2 := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [ha i (Finset.mem_filter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ P i), f i ^ 2 = (c₂ : ℝ) * b ^ 2 := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hb i (Finset.mem_filter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]
    linarith
  have ha_val : a = (1 - p) * Δ := by
    dsimp [p]
    have h : (c₁ : ℝ) * a + ((Fintype.card ι : ℝ) - (c₁ : ℝ)) * (a - Δ) = 0 := by
      rw [← hc₂, show a - Δ = b by linarith]; exact hsum_eq
    field_simp [hNne]
    linarith
  have hb_val : b = -p * Δ := by
    calc b = a - Δ := by linarith
      _ = -p * Δ := by rw [ha_val]; ring
  rw [hsq_eq, ha_val, hb_val, hc₂]
  dsimp [p]
  field_simp [hNne]
  ring

private lemma atRiskCount_sub_eventCountAt_eq_of_next {ι : Type*} [Fintype ι]
    (t : ι → ℝ) {x v w : ℝ} (hv : v ∈ (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x))
    (hvw : v < w) (hwx : w ≤ x)
    (hno : ∀ u ∈ (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x), ¬ (v < u ∧ u < w)) :
    atRiskCount t w = atRiskCount t v - eventCountAt t (fun _ ↦ true) v := by
  classical
  have h1 : atRiskCount t v =
      eventCountAt t (fun _ ↦ true) v + (Finset.univ.filter fun i ↦ v < t i).card := by
    rw [atRiskCount_def, eventCountAt_true, ← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun h ↦ h.eq_or_lt.imp Eq.symm id,
        by rintro (rfl | hlt) <;> [exact le_rfl; exact hlt.le]⟩
    · rw [Finset.disjoint_left]; intro i hi₁ hi₂
      exact (Finset.mem_filter.mp hi₂).2.ne' (Finset.mem_filter.mp hi₁).2
  have h2 : Finset.univ.filter (fun i ↦ v < t i) = Finset.univ.filter (fun i ↦ w ≤ t i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hvi ↦ le_of_not_gt fun hiw ↦ hno (t i) ?_ ⟨hvi, hiw⟩, fun hwi ↦ hvw.trans_le hwi⟩
    exact Finset.mem_filter.mpr ⟨mem_eventTimeFinset_iff.mpr ⟨i, rfl, rfl⟩, hiw.le.trans hwx⟩
  rw [h1, h2, ← atRiskCount_def]
  omega

private lemma prefix_sum_grad_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    (t : ι → ℝ) {x : ℝ} (hpos : 0 < kaplanMeier t (fun _ ↦ true) x) :
    let E := (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)
    ∀ (hE : E.Nonempty),
    let umax := E.max' hE
    ∀ u ∈ E,
      (∑ v ∈ E.filter (· ≤ u), greenwoodGradY t (fun _ ↦ true) x v) +
          greenwoodGradPi t (fun _ ↦ true) x u =
        (∑ v ∈ E, greenwoodGradY t (fun _ ↦ true) x v) +
          greenwoodGradPi t (fun _ ↦ true) x umax := by
  intro E hE umax u hu
  have hNpos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNne : (Fintype.card ι : ℝ) ≠ 0 := hNpos.ne'
  have hy_sub_pos : ∀ w ∈ E, 0 < yHatAt t w - piHatAt t (fun _ ↦ true) w := by
    intro w hw
    obtain ⟨hwD, hwx⟩ := Finset.mem_filter.mp hw
    have hlt := (kaplanMeier_pos_iff.mp hpos) w hwD hwx
    have hsub : 0 < (atRiskCount t w : ℝ) - (eventCountAt t (fun _ ↦ true) w : ℝ) := by
      have : (eventCountAt t (fun _ ↦ true) w : ℝ) < (atRiskCount t w : ℝ) := by
        exact_mod_cast hlt
      linarith
    have hdiff : yHatAt t w - piHatAt t (fun _ ↦ true) w =
        ((atRiskCount t w : ℝ) - (eventCountAt t (fun _ ↦ true) w : ℝ)) /
          (Fintype.card ι : ℝ) := by
      simp [yHatAt, piHatAt, sub_div]
    rw [hdiff]
    exact div_pos hsub hNpos
  have hy_pos : ∀ w ∈ E, 0 < yHatAt t w := fun w hw ↦ by
    have hpi : 0 ≤ piHatAt t (fun _ ↦ true) w := by
      simp only [piHatAt]
      positivity
    linarith [hy_sub_pos w hw]
  have hsum_gp : ∀ w ∈ E,
      greenwoodGradY t (fun _ ↦ true) x w + greenwoodGradPi t (fun _ ↦ true) x w =
        -2 * ((Fintype.card ι : ℝ) * greenwoodVar t (fun _ ↦ true) x) / yHatAt t w +
          kaplanMeier t (fun _ ↦ true) x ^ 2 / yHatAt t w ^ 2 := by
    intro w hw
    have hy0 := (hy_pos w hw).ne'
    have hysub0 := (hy_sub_pos w hw).ne'
    simp only [greenwoodGradY, greenwoodGradPi]
    field_simp [hy0, hysub0]
    ring
  have hstep : ∀ v w, v ∈ E → w ∈ E → v < w → (∀ z ∈ E, ¬ (v < z ∧ z < w)) →
      greenwoodGradY t (fun _ ↦ true) x w + greenwoodGradPi t (fun _ ↦ true) x w =
        greenwoodGradPi t (fun _ ↦ true) x v := by
    intro v w hv hw hvw hno
    have hwx : w ≤ x := (Finset.mem_filter.mp hw).2
    have hcard_eq := atRiskCount_sub_eventCountAt_eq_of_next t hv hvw hwx hno
    have hy_eq : yHatAt t w = yHatAt t v - piHatAt t (fun _ ↦ true) v := by
      have hle := eventCountAt_le_atRiskCount t (fun _ ↦ true) v
      have hcast : (atRiskCount t w : ℝ) =
          (atRiskCount t v : ℝ) - (eventCountAt t (fun _ ↦ true) v : ℝ) := by
        rw [hcard_eq, Nat.cast_sub hle]
      simp only [yHatAt, piHatAt, hcast, sub_div]
    rw [hsum_gp w hw, hy_eq]
    rfl
  -- Induction on number of elements of `E` strictly above `u`
  have hind : ∀ m : ℕ, ∀ u ∈ E, (E.filter (u < ·)).card = m →
      (∑ v ∈ E.filter (· ≤ u), greenwoodGradY t (fun _ ↦ true) x v) +
          greenwoodGradPi t (fun _ ↦ true) x u =
        (∑ v ∈ E, greenwoodGradY t (fun _ ↦ true) x v) +
          greenwoodGradPi t (fun _ ↦ true) x umax := by
    intro m
    induction m with
    | zero =>
      intro u hu hm
      have hgt_empty : E.filter (u < ·) = ∅ := Finset.card_eq_zero.mp hm
      have humax : u = umax := by
        apply le_antisymm (E.le_max' u hu)
        by_contra! hlt
        have hmem : umax ∈ E.filter (u < ·) := Finset.mem_filter.mpr ⟨E.max'_mem hE, hlt⟩
        simp [hgt_empty] at hmem
      have hfilt : E.filter (· ≤ u) = E := by
        ext z; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hz; exact humax ▸ E.le_max' z hz
      rw [hfilt, humax]
    | succ k ih =>
      intro u hu hm
      set G := E.filter (u < ·) with hG_def
      have hGne : G.Nonempty := Finset.card_pos.mp (by omega)
      set w := G.min' hGne with hw_def
      have hwG : w ∈ G := G.min'_mem hGne
      have hwE : w ∈ E := (Finset.mem_filter.mp hwG).1
      have huw : u < w := (Finset.mem_filter.mp hwG).2
      have hno : ∀ z ∈ E, ¬ (u < z ∧ z < w) := by
        intro z hz ⟨huz, hzw⟩
        have hzG : z ∈ G := Finset.mem_filter.mpr ⟨hz, huz⟩
        exact hzw.not_ge (G.min'_le z hzG)
      have hG_w : E.filter (w < ·) = G.erase w := by
        ext z; simp only [Finset.mem_filter, Finset.mem_erase, G]
        refine ⟨fun ⟨hzE, hwz⟩ ↦ ⟨hwz.ne', hzE, huw.trans hwz⟩, fun ⟨hnw, hzE, huz⟩ ↦ ?_⟩
        refine ⟨hzE, lt_of_le_of_ne ?_ hnw.symm⟩
        exact G.min'_le z (Finset.mem_filter.mpr ⟨hzE, huz⟩)
      have hcard_w : (E.filter (w < ·)).card = k := by
        rw [hG_w, Finset.card_erase_of_mem hwG, hm]; rfl
      have hfilt_w : E.filter (· ≤ w) = insert w (E.filter (· ≤ u)) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert]
        refine ⟨fun ⟨hzE, hzw⟩ ↦ ?_, ?_⟩
        · rcases eq_or_lt_of_le hzw with rfl | hlt
          · exact Or.inl rfl
          · refine Or.inr ⟨hzE, le_of_not_gt fun huz ↦ hno z hzE ⟨huz, hlt⟩⟩
        · rintro (rfl | ⟨hzE, hzu⟩)
          · exact ⟨hwE, le_rfl⟩
          · exact ⟨hzE, hzu.trans huw.le⟩
      have hw_not_mem : w ∉ E.filter (· ≤ u) := fun hmem ↦
        huw.not_ge (Finset.mem_filter.mp hmem).2
      have ih_w := ih w hwE hcard_w
      rw [hfilt_w, Finset.sum_insert hw_not_mem] at ih_w
      have hst := hstep u w hu hwE huw hno
      linarith
  exact hind _ u hu rfl

/-- Under complete observation (`δ = fun _ ↦ true`, allowing arbitrary ties), wherever
`0 < kaplanMeier t (fun _ ↦ true) x`, the influence-function estimator `trueGreenwoodVarEst`
reduces identically to `S * (1 - S) * (1 - 2 * S)^2 / N^3`. -/
theorem trueGreenwoodVarEst_true_eq {ι : Type*} [Fintype ι] [Nonempty ι] (t : ι → ℝ) {x : ℝ}
    (hpos : 0 < kaplanMeier t (fun _ ↦ true) x) :
    trueGreenwoodVarEst t (fun _ ↦ true) x =
      kaplanMeier t (fun _ ↦ true) x * (1 - kaplanMeier t (fun _ ↦ true) x) *
          (1 - 2 * kaplanMeier t (fun _ ↦ true) x) ^ 2 /
        (Fintype.card ι : ℝ) ^ 3 := by
  classical
  set S : ℝ := kaplanMeier t (fun _ ↦ true) x
  set E := (eventTimeFinset t (fun _ ↦ true)).filter (· ≤ x)
  have hNpos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNne : (Fintype.card ι : ℝ) ≠ 0 := hNpos.ne'
  rcases E.eq_empty_or_nonempty with hEe | hEne
  · have hS1 : S = 1 := kaplanMeier_eq_one_of_filter_eq_empty hEe
    rw [trueGreenwoodVarEst_def]
    simp only [trueGreenwoodVarInfluence_def, E] at *
    rw [hEe]
    simp [hS1]
  · set umax := E.max' hEne
    have humaxE : umax ∈ E := E.max'_mem hEne
    have humax_x : umax ≤ x := (Finset.mem_filter.mp humaxE).2
    have hsum_all_zero : ∑ i : ι, trueGreenwoodVarInfluence t (fun _ ↦ true) x i = 0 :=
      sum_trueGreenwoodVarInfluence_eq_zero t (fun _ ↦ true) x
    set cmean : ℝ := ∑ v ∈ E, (greenwoodGradY t (fun _ ↦ true) x v * yHatAt t v +
      greenwoodGradPi t (fun _ ↦ true) x v * piHatAt t (fun _ ↦ true) v)
    set sum_gy : ℝ := ∑ v ∈ E, greenwoodGradY t (fun _ ↦ true) x v
    have hpsi_gt : ∀ i : ι, x < t i → trueGreenwoodVarInfluence t (fun _ ↦ true) x i =
        sum_gy - cmean := fun i hi ↦ by
      rw [trueGreenwoodVarInfluence_def]
      calc ∑ v ∈ E, (greenwoodGradY t (fun _ ↦ true) x v *
              ((if v ≤ t i then (1 : ℝ) else 0) - yHatAt t v) +
            greenwoodGradPi t (fun _ ↦ true) x v *
              ((if t i = v ∧ (true : Bool) = true then (1 : ℝ) else 0) -
                piHatAt t (fun _ ↦ true) v))
          = ∑ v ∈ E, ((greenwoodGradY t (fun _ ↦ true) x v -
                greenwoodGradY t (fun _ ↦ true) x v * yHatAt t v) -
              greenwoodGradPi t (fun _ ↦ true) x v * piHatAt t (fun _ ↦ true) v) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hvx : v ≤ x := (Finset.mem_filter.mp hv).2
            have hvti : v ≤ t i := hvx.trans hi.le
            have hne : t i ≠ v := (hvx.trans_lt hi).ne'
            simp only [hvti, ↓reduceIte, hne, false_and]
            ring
        _ = sum_gy - cmean := by
            simp only [sum_gy, cmean, sub_sub, Finset.sum_sub_distrib]
    have hpsi_le : ∀ i : ι, ¬ (x < t i) → trueGreenwoodVarInfluence t (fun _ ↦ true) x i =
        (sum_gy + greenwoodGradPi t (fun _ ↦ true) x umax) - cmean := fun i hi ↦ by
      have hti_le : t i ≤ x := not_lt.mp hi
      have htiE : t i ∈ E :=
        Finset.mem_filter.mpr ⟨mem_eventTimeFinset_iff.mpr ⟨i, rfl, rfl⟩, hti_le⟩
      have hsplit : ∑ v ∈ E, greenwoodGradY t (fun _ ↦ true) x v *
            (if v ≤ t i then (1 : ℝ) else 0) =
          ∑ v ∈ E.filter (· ≤ t i), greenwoodGradY t (fun _ ↦ true) x v := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ by by_cases h : v ≤ t i <;> simp [h]
      have hsplit_pi : ∑ v ∈ E, greenwoodGradPi t (fun _ ↦ true) x v *
            (if t i = v ∧ (true : Bool) = true then (1 : ℝ) else 0) =
          greenwoodGradPi t (fun _ ↦ true) x (t i) := by
        refine (Finset.sum_eq_single (t i) ?_ ?_).trans (by simp)
        · intro v _ hne
          simp [hne.symm]
        · intro hnot; exact absurd htiE hnot
      have hpref := prefix_sum_grad_eq t hpos hEne (t i) htiE
      rw [trueGreenwoodVarInfluence_def]
      calc ∑ v ∈ E, (greenwoodGradY t (fun _ ↦ true) x v *
              ((if v ≤ t i then (1 : ℝ) else 0) - yHatAt t v) +
            greenwoodGradPi t (fun _ ↦ true) x v *
              ((if t i = v ∧ (true : Bool) = true then (1 : ℝ) else 0) -
                piHatAt t (fun _ ↦ true) v))
          = (∑ v ∈ E, greenwoodGradY t (fun _ ↦ true) x v * (if v ≤ t i then (1 : ℝ) else 0) +
              ∑ v ∈ E, greenwoodGradPi t (fun _ ↦ true) x v *
                (if t i = v ∧ (true : Bool) = true then (1 : ℝ) else 0)) - cmean := by
            simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, cmean]
            ring
        _ = (∑ v ∈ E.filter (· ≤ t i), greenwoodGradY t (fun _ ↦ true) x v +
              greenwoodGradPi t (fun _ ↦ true) x (t i)) - cmean := by
            rw [hsplit, hsplit_pi]
        _ = (sum_gy + greenwoodGradPi t (fun _ ↦ true) x umax) - cmean := by
            rw [hpref]
    -- Compute `- greenwoodGradPi t true x umax = 1 - 2 * S`
    have hgt_eq : (Finset.univ.filter fun i ↦ x < t i) = Finset.univ.filter fun i ↦ umax < t i := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hxi ↦ humax_x.trans_lt hxi, fun hum ↦ lt_of_not_ge fun hle ↦ ?_⟩
      have hmem : t i ∈ E := Finset.mem_filter.mpr ⟨mem_eventTimeFinset_iff.mpr ⟨i, rfl, rfl⟩, hle⟩
      exact hum.not_ge (E.le_max' (t i) hmem)
    have hS_eq : S = ((Finset.univ.filter fun i ↦ x < t i).card : ℝ) / (Fintype.card ι : ℝ) :=
      kaplanMeier_true_eq_card_div t x
    have h_sub_eq : yHatAt t umax - piHatAt t (fun _ ↦ true) umax = S := by
      have h1 : atRiskCount t umax =
          eventCountAt t (fun _ ↦ true) umax + (Finset.univ.filter fun i ↦ umax < t i).card := by
        rw [atRiskCount_def, eventCountAt_true, ← Finset.card_union_of_disjoint]
        · congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ⟨fun h ↦ h.eq_or_lt.imp Eq.symm id,
            by rintro (h | hlt) <;> [exact h.symm.le; exact hlt.le]⟩
        · rw [Finset.disjoint_left]; intro i hi₁ hi₂
          exact (Finset.mem_filter.mp hi₂).2.ne' (Finset.mem_filter.mp hi₁).2
      have hcast : (atRiskCount t umax : ℝ) - (eventCountAt t (fun _ ↦ true) umax : ℝ) =
          ((Finset.univ.filter fun i ↦ umax < t i).card : ℝ) := by
        have : (atRiskCount t umax : ℝ) = (eventCountAt t (fun _ ↦ true) umax : ℝ) +
            ((Finset.univ.filter fun i ↦ umax < t i).card : ℝ) := by exact_mod_cast h1
        linarith
      rw [yHatAt, piHatAt, ← sub_div, hcast, ← hgt_eq, hS_eq]
    have hNG_eq : (Fintype.card ι : ℝ) * greenwoodVar t (fun _ ↦ true) x = S * (1 - S) := by
      rw [greenwoodVar_true_eq t hpos]
      change (Fintype.card ι : ℝ) * (S * (1 - S) / (Fintype.card ι : ℝ)) = S * (1 - S)
      exact mul_div_cancel₀ _ hNne
    have hgp_umax : -greenwoodGradPi t (fun _ ↦ true) x umax = 1 - 2 * S := by
      rw [greenwoodGradPi, h_sub_eq, hNG_eq]
      have hSne : S ≠ 0 := hpos.ne'
      field_simp [hSne]
      ring
    have hdiff : (sum_gy - cmean) - ((sum_gy + greenwoodGradPi t (fun _ ↦ true) x umax) - cmean) =
        1 - 2 * S := by
      rw [show (sum_gy - cmean) - ((sum_gy + greenwoodGradPi t (fun _ ↦ true) x umax) - cmean) =
        -greenwoodGradPi t (fun _ ↦ true) x umax by ring, hgp_umax]
    have hsq := two_valued_centered_sum_sq (fun i ↦ x < t i)
      (trueGreenwoodVarInfluence t (fun _ ↦ true) x)
      (sum_gy - cmean) ((sum_gy + greenwoodGradPi t (fun _ ↦ true) x umax) - cmean) (1 - 2 * S)
      hpsi_gt hpsi_le hsum_all_zero hdiff
    dsimp only at hsq
    rw [← hS_eq] at hsq
    rw [trueGreenwoodVarEst_def, hsq]
    field_simp [hNne]

end UncensoredTelescoping

section ConfidenceIntervals

/-- Pointwise two-sided Wald confidence interval `est ± z_{1 - α/2} * se`. -/
noncomputable def waldConfidenceInterval (est se α : ℝ) : Set ℝ :=
  Set.Icc (est - (gaussianReal 0 1).quantile (1 - α / 2) * se)
    (est + (gaussianReal 0 1).quantile (1 - α / 2) * se)

/-- Definitional expansion of `waldConfidenceInterval`. -/
theorem waldConfidenceInterval_def (est se α : ℝ) :
    waldConfidenceInterval est se α =
      Set.Icc (est - (gaussianReal 0 1).quantile (1 - α / 2) * se)
        (est + (gaussianReal 0 1).quantile (1 - α / 2) * se) := by
  rfl

/-- Characterization of membership in `waldConfidenceInterval` via `|est - θ| ≤ q * se`. -/
theorem mem_waldConfidenceInterval_iff {est se α θ : ℝ} :
    θ ∈ waldConfidenceInterval est se α ↔
      |est - θ| ≤ (gaussianReal 0 1).quantile (1 - α / 2) * se := by
  rw [waldConfidenceInterval_def, Set.mem_Icc, abs_sub_comm, abs_le]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- Source-paper Wald confidence interval using `paperGreenwoodVarEst` and the one-sided quantile
`Φ⁻¹(1 - α)`. -/
noncomputable def paperWaldCI {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x α : ℝ) : Set ℝ :=
  Set.Icc
    (greenwoodVar t δ x - (gaussianReal 0 1).quantile (1 - α) * √(paperGreenwoodVarEst t δ x))
    (greenwoodVar t δ x + (gaussianReal 0 1).quantile (1 - α) * √(paperGreenwoodVarEst t δ x))

/-- Definitional expansion of `paperWaldCI`. -/
theorem paperWaldCI_def {ι : Type*} [Fintype ι] (t : ι → ℝ) (δ : ι → Bool) (x α : ℝ) :
    paperWaldCI t δ x α =
      Set.Icc
        (greenwoodVar t δ x -
          (gaussianReal 0 1).quantile (1 - α) * √(paperGreenwoodVarEst t δ x))
        (greenwoodVar t δ x +
          (gaussianReal 0 1).quantile (1 - α) * √(paperGreenwoodVarEst t δ x)) := by rfl

/-- Repaired two-sided Wald confidence interval for Greenwood's variance estimator using
`trueGreenwoodVarEst` and two-sided quantile `Φ⁻¹(1 - α / 2)`. -/
noncomputable def repairedGreenwoodWaldCI {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x α : ℝ) : Set ℝ :=
  waldConfidenceInterval (greenwoodVar t δ x) √(trueGreenwoodVarEst t δ x) α

/-- Definitional expansion of `repairedGreenwoodWaldCI`. -/
theorem repairedGreenwoodWaldCI_def {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (x α : ℝ) :
    repairedGreenwoodWaldCI t δ x α =
      waldConfidenceInterval (greenwoodVar t δ x) √(trueGreenwoodVarEst t δ x) α := by rfl

/-- Characterization of membership in `repairedGreenwoodWaldCI`. -/
theorem mem_repairedGreenwoodWaldCI_iff {ι : Type*} [Fintype ι]
    {t : ι → ℝ} {δ : ι → Bool} {x α θ : ℝ} :
    θ ∈ repairedGreenwoodWaldCI t δ x α ↔
      |greenwoodVar t δ x - θ| ≤
        (gaussianReal 0 1).quantile (1 - α / 2) * √(trueGreenwoodVarEst t δ x) :=
  mem_waldConfidenceInterval_iff

end ConfidenceIntervals

end Papers.arxiv_2406_07994
