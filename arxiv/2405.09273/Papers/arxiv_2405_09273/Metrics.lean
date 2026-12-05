module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Pablo Burgard, João Vitor Pamplona,
   "Fair Generalized Linear Mixed Models", arXiv:2405.09273 (v1),
   https://arxiv.org/abs/2405.09273. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09273.CRLR
public import Papers.arxiv_2405_09273.Defs
public import Papers.arxiv_2405_09273.Objectives

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Fair GLMM Algorithm State, Evaluation Metrics, Simulation Scenarios, and Witnesses

Algorithm iteration state, threshold classification, confusion-matrix accuracy, raw and
symmetrized disparate impact, synthetic simulation study configurations, and concrete
non-degenerate intended-domain witnesses for Jan Pablo Burgard and João Vitor Pamplona,
*Fair Generalized Linear Mixed Models* (`arXiv:2405.09273v1`).

## Main declarations

1. **Algorithm state and classification evaluation metrics**:
   - `Papers.arxiv_2405_09273.BoostingState`,
     `Papers.arxiv_2405_09273.initialBoostingState`.
   - `Papers.arxiv_2405_09273.thresholdPredict`,
     `Papers.arxiv_2405_09273.thresholdPredict_eq_one_iff`,
     `Papers.arxiv_2405_09273.thresholdPredict_eq_zero_iff`,
     `Papers.arxiv_2405_09273.ConfusionCounts`,
     `Papers.arxiv_2405_09273.ConfusionCounts.total`,
     `Papers.arxiv_2405_09273.ConfusionCounts.accuracy`,
     `Papers.arxiv_2405_09273.ConfusionCounts.accuracy_nonneg`,
     `Papers.arxiv_2405_09273.ConfusionCounts.accuracy_le_one`,
     `Papers.arxiv_2405_09273.groupSelectionRate`,
     `Papers.arxiv_2405_09273.rawDisparateImpact`,
     `Papers.arxiv_2405_09273.disparateImpact`,
     `Papers.arxiv_2405_09273.disparateImpact_comm`,
     `Papers.arxiv_2405_09273.disparateImpact_nonneg`,
     `Papers.arxiv_2405_09273.disparateImpact_le_one`,
     `Papers.arxiv_2405_09273.disparateImpact_eq_one_iff`.
2. **Simulation study scenarios**:
   - `Papers.arxiv_2405_09273.SimulationScenario`,
     `Papers.arxiv_2405_09273.scenario31`,
     `Papers.arxiv_2405_09273.scenario32`,
     `Papers.arxiv_2405_09273.scenario33`,
     `Papers.arxiv_2405_09273.scenario34`.
3. **Concrete non-degenerate two-stratum witness**:
   - `Papers.arxiv_2405_09273.sampleTwoStrata`,
     `Papers.arxiv_2405_09273.sampleBoostingState`,
     `Papers.arxiv_2405_09273.sampleConfusionCounts`,
     `Papers.arxiv_2405_09273.sampleTwoStrata_totalSize`,
     `Papers.arxiv_2405_09273.sampleTwoStrata_sensitiveMean`,
     `Papers.arxiv_2405_09273.sampleTwoStrata_fairLogitConstraintVec_ne_zero`,
     `Papers.arxiv_2405_09273.sampleTwoStrata_fairCRLRConstraintVec_ne_zero`.

## Source correspondence

Anchored to `arXiv:2405.09273v1`:
- `chapter1.tex` (Section 2.4, Algorithm 1 initialization & `\label{ALGO1}`): `BoostingState`,
  `initialBoostingState`.
- `chapter4.tex` (Sections 3 & 3.1–3.4, `\label{m1}`–`\label{ssUw2}`): `thresholdPredict`,
  `ConfusionCounts`, `groupSelectionRate`, `rawDisparateImpact`, `disparateImpact`,
  `SimulationScenario`, `scenario31`, `scenario32`, `scenario33`, `scenario34`.

## Formalization Notes

- Empirical selection rates and `ConfusionCounts.accuracy` are totalized cleanly via real
  division by `0` (`0 / 0 = 0`) when the conditioning group or `ConfusionCounts.total` is empty.
- In `SimulationScenario` for the two scenarios without random effects (`scenario33` and
  `scenario34`), where the source lists only fixed effects and regularization hyperparameters,
  `numStrata` and `randomEffectVar` are set to `0` and `hasRandomEffects` is set to `false`.
-/

@[expose] public section

namespace Papers.arxiv_2405_09273

/-! ### 1. Algorithm State and Classification Evaluation Metrics -/

section AlgorithmStateAndMetrics

/-- Iteration state of the Fair GLMM componentwise boosting algorithm (`n` strata, `p` fixed
effects, `N` total observations), storing `(\beta_0, \beta, b, \mu, \eta, Q)`. -/
@[ext]
structure BoostingState (n p N : ℕ) where
  /-- Current intercept estimate `\beta_0`. -/
  β₀ : ℝ
  /-- Current fixed-effects vector `\beta \in \mathbb{R}^p`. -/
  β : EuclideanSpace ℝ (Fin p)
  /-- Current random-effects vector `b \in \mathbb{R}^n`. -/
  b : EuclideanSpace ℝ (Fin n)
  /-- Current fitted mean vector `\mu \in \mathbb{R}^N`. -/
  μ : Fin N → ℝ
  /-- Current linear predictor vector `\eta \in \mathbb{R}^N`. -/
  η : Fin N → ℝ
  /-- Current scalar random-effect variance component `Q`. -/
  Q : ℝ

@[simp]
theorem BoostingState.β₀_mk {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) (μ η : Fin N → ℝ) (Q : ℝ) :
    (BoostingState.mk β₀ β b μ η Q).β₀ = β₀ := rfl

@[simp]
theorem BoostingState.β_mk {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) (μ η : Fin N → ℝ) (Q : ℝ) :
    (BoostingState.mk β₀ β b μ η Q).β = β := rfl

@[simp]
theorem BoostingState.b_mk {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) (μ η : Fin N → ℝ) (Q : ℝ) :
    (BoostingState.mk β₀ β b μ η Q).b = b := rfl

@[simp]
theorem BoostingState.μ_mk {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) (μ η : Fin N → ℝ) (Q : ℝ) :
    (BoostingState.mk β₀ β b μ η Q).μ = μ := rfl

@[simp]
theorem BoostingState.η_mk {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) (μ η : Fin N → ℝ) (Q : ℝ) :
    (BoostingState.mk β₀ β b μ η Q).η = η := rfl

@[simp]
theorem BoostingState.Q_mk {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) (μ η : Fin N → ℝ) (Q : ℝ) :
    (BoostingState.mk β₀ β b μ η Q).Q = Q := rfl

/-- Initial Fair GLMM boosting state `(\beta_0^{(0)}, \beta^{(0)}, b^{(0)}, 0, 0, 2)` warm-started
from Fair CRLR parameter estimates `(\beta_0, \beta, b)`. -/
def initialBoostingState {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) : BoostingState n p N :=
  ⟨β₀, β, b, 0, 0, 2⟩

/-- Definitional expansion of `initialBoostingState`. -/
theorem initialBoostingState_def {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) :
    initialBoostingState (N := N) β₀ β b = ⟨β₀, β, b, 0, 0, 2⟩ := rfl

@[simp, grind =]
theorem initialBoostingState_β₀ {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) :
    (initialBoostingState (N := N) β₀ β b).β₀ = β₀ := rfl

@[simp, grind =]
theorem initialBoostingState_β {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) :
    (initialBoostingState (N := N) β₀ β b).β = β := rfl

@[simp, grind =]
theorem initialBoostingState_b {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) :
    (initialBoostingState (N := N) β₀ β b).b = b := rfl

@[simp, grind =]
theorem initialBoostingState_μ {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) :
    (initialBoostingState (N := N) β₀ β b).μ = 0 := rfl

@[simp, grind =]
theorem initialBoostingState_η {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) :
    (initialBoostingState (N := N) β₀ β b).η = 0 := rfl

@[simp, grind =]
theorem initialBoostingState_Q {n p N : ℕ} (β₀ : ℝ) (β : EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin n)) :
    (initialBoostingState (N := N) β₀ β b).Q = 2 := rfl

/-- Binary threshold classifier `\hat{y} = 1` if `1 / 2 ≤ m` and `\hat{y} = 0` otherwise. -/
noncomputable def thresholdPredict (m : ℝ) : ℝ :=
  if (1 / 2 : ℝ) ≤ m then 1 else 0

/-- Definitional expansion of `thresholdPredict`. -/
theorem thresholdPredict_def (m : ℝ) :
    thresholdPredict m = if (1 / 2 : ℝ) ≤ m then 1 else 0 := rfl

@[simp, grind =]
theorem thresholdPredict_apply (m : ℝ) :
    thresholdPredict m = if (1 / 2 : ℝ) ≤ m then 1 else 0 := rfl

/-- `thresholdPredict m = 1` if and only if `1 / 2 ≤ m`. -/
theorem thresholdPredict_eq_one_iff (m : ℝ) :
    thresholdPredict m = 1 ↔ (1 / 2 : ℝ) ≤ m := by
  rw [thresholdPredict_apply]
  split_ifs with h <;> norm_num [h]

/-- `thresholdPredict m = 0` if and only if `m < 1 / 2`. -/
theorem thresholdPredict_eq_zero_iff (m : ℝ) :
    thresholdPredict m = 0 ↔ m < (1 / 2 : ℝ) := by
  rw [thresholdPredict_apply]
  split_ifs with h
  · constructor
    · intro h0
      norm_num at h0
    · intro hlt
      linarith
  · exact iff_of_true rfl (lt_of_not_ge h)

/-- Confusion-matrix counts `(TP, TN, FP, FN)` for binary classification evaluation. -/
@[ext]
structure ConfusionCounts where
  /-- True positives (`TP`). -/
  tp : ℕ
  /-- True negatives (`TN`). -/
  tn : ℕ
  /-- False positives (`FP`). -/
  fp : ℕ
  /-- False negatives (`FN`). -/
  fn : ℕ

@[simp]
theorem ConfusionCounts.tp_mk (tp tn fp fn : ℕ) : (ConfusionCounts.mk tp tn fp fn).tp = tp := rfl

@[simp]
theorem ConfusionCounts.tn_mk (tp tn fp fn : ℕ) : (ConfusionCounts.mk tp tn fp fn).tn = tn := rfl

@[simp]
theorem ConfusionCounts.fp_mk (tp tn fp fn : ℕ) : (ConfusionCounts.mk tp tn fp fn).fp = fp := rfl

@[simp]
theorem ConfusionCounts.fn_mk (tp tn fp fn : ℕ) : (ConfusionCounts.mk tp tn fp fn).fn = fn := rfl

/-- Total number of classified instances `TP + TN + FP + FN`. -/
def ConfusionCounts.total (c : ConfusionCounts) : ℕ :=
  c.tp + c.tn + c.fp + c.fn

/-- Definitional expansion of `ConfusionCounts.total`. -/
theorem ConfusionCounts.total_def (c : ConfusionCounts) :
    c.total = c.tp + c.tn + c.fp + c.fn := rfl

@[simp, grind =]
theorem ConfusionCounts.total_apply (c : ConfusionCounts) :
    c.total = c.tp + c.tn + c.fp + c.fn := rfl

/-- Empirical classification accuracy `(TP + TN) / (TP + TN + FP + FN)`, totalized to `0` when
`total = 0`. -/
noncomputable def ConfusionCounts.accuracy (c : ConfusionCounts) : ℝ :=
  ((c.tp + c.tn : ℕ) : ℝ) / (c.total : ℝ)

/-- Definitional expansion of `ConfusionCounts.accuracy`. -/
theorem ConfusionCounts.accuracy_def (c : ConfusionCounts) :
    c.accuracy = ((c.tp + c.tn : ℕ) : ℝ) / (c.total : ℝ) := rfl

@[simp, grind =]
theorem ConfusionCounts.accuracy_apply (c : ConfusionCounts) :
    c.accuracy = ((c.tp + c.tn : ℕ) : ℝ) / (c.total : ℝ) := rfl

/-- Classification accuracy is always nonnegative. -/
theorem ConfusionCounts.accuracy_nonneg (c : ConfusionCounts) : 0 ≤ c.accuracy := by
  rw [accuracy_apply]
  positivity

/-- Classification accuracy is always at most `1`. -/
theorem ConfusionCounts.accuracy_le_one (c : ConfusionCounts) : c.accuracy ≤ 1 := by
  rw [accuracy_apply]
  rcases Nat.eq_zero_or_pos c.total with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    norm_num
  · rw [div_le_one (Nat.cast_pos.mpr hpos)]
    have hle : c.tp + c.tn ≤ c.total := by
      rw [total_apply]
      omega
    exact_mod_cast hle

/-- Empirical positive selection rate `p(\hat{y} = 1 | s = sVal)` on a flat sample `D` for
binary predictions `pred : Fin N → ℝ`, totalized to `0` when the sensitive group is empty. -/
noncomputable def groupSelectionRate {N p : ℕ} (D : FlatSample N p) (pred : Fin N → ℝ)
    (sVal : ℝ) : ℝ := by
  classical
  exact (((Finset.univ.filter fun l : Fin N ↦ D.sensitive l = sVal ∧ pred l = 1).card : ℕ) : ℝ) /
    (((Finset.univ.filter fun l : Fin N ↦ D.sensitive l = sVal).card : ℕ) : ℝ)

/-- Definitional expansion of `groupSelectionRate`. -/
theorem groupSelectionRate_def {N p : ℕ} (D : FlatSample N p) (pred : Fin N → ℝ) (sVal : ℝ) :
    groupSelectionRate D pred sVal = by
      classical
      exact
        (((Finset.univ.filter fun l : Fin N ↦ D.sensitive l = sVal ∧ pred l = 1).card : ℕ) : ℝ) /
          (((Finset.univ.filter fun l : Fin N ↦ D.sensitive l = sVal).card : ℕ) : ℝ) := rfl

/-- Empirical `groupSelectionRate` always lies in `[0, 1]`. -/
theorem groupSelectionRate_mem_Icc {N p : ℕ} (D : FlatSample N p) (pred : Fin N → ℝ) (sVal : ℝ) :
    groupSelectionRate D pred sVal ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [groupSelectionRate_def]
  refine ⟨by positivity, ?_⟩
  set denom := (Finset.univ.filter fun l : Fin N ↦ D.sensitive l = sVal).card
  rcases Nat.eq_zero_or_pos denom with hd0 | hdpos
  · simp [hd0]
  · rw [div_le_one (Nat.cast_pos.mpr hdpos)]
    have hsub : (Finset.univ.filter fun l : Fin N ↦ D.sensitive l = sVal ∧ pred l = 1) ⊆
        (Finset.univ.filter fun l : Fin N ↦ D.sensitive l = sVal) := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact hl.1
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)

/-- Unsymmetrized disparate impact ratio `p(\hat{y} = 1 | s = 1) / p(\hat{y} = 1 | s = 0)`. -/
noncomputable def rawDisparateImpact (p₁ p₀ : ℝ) : ℝ :=
  p₁ / p₀

/-- Definitional expansion of `rawDisparateImpact`. -/
theorem rawDisparateImpact_def (p₁ p₀ : ℝ) : rawDisparateImpact p₁ p₀ = p₁ / p₀ := rfl

@[simp, grind =]
theorem rawDisparateImpact_apply (p₁ p₀ : ℝ) : rawDisparateImpact p₁ p₀ = p₁ / p₀ := rfl

/-- Symmetrized disparate impact `min (p₁ / p₀) (p₀ / p₁) ∈ [0, 1]` for positive selection rates
`p₁` and `p₀`. -/
noncomputable def disparateImpact (p₁ p₀ : ℝ) : ℝ :=
  min (p₁ / p₀) (p₀ / p₁)

/-- Definitional expansion of `disparateImpact`. -/
theorem disparateImpact_def (p₁ p₀ : ℝ) :
    disparateImpact p₁ p₀ = min (p₁ / p₀) (p₀ / p₁) := rfl

@[simp, grind =]
theorem disparateImpact_apply (p₁ p₀ : ℝ) :
    disparateImpact p₁ p₀ = min (p₁ / p₀) (p₀ / p₁) := rfl

/-- `disparateImpact` is symmetric in the two sensitive-group selection rates. -/
theorem disparateImpact_comm (p₁ p₀ : ℝ) :
    disparateImpact p₁ p₀ = disparateImpact p₀ p₁ :=
  min_comm (p₁ / p₀) (p₀ / p₁)

/-- For any nonnegative selection rates `p₁, p₀`, `0 ≤ disparateImpact p₁ p₀`. -/
theorem disparateImpact_nonneg {p₁ p₀ : ℝ} (h₁ : 0 ≤ p₁) (h₀ : 0 ≤ p₀) :
    0 ≤ disparateImpact p₁ p₀ := by
  rw [disparateImpact_apply]
  exact le_min (div_nonneg h₁ h₀) (div_nonneg h₀ h₁)

/-- For any positive selection rates `p₁, p₀`, `disparateImpact p₁ p₀ ≤ 1`. -/
theorem disparateImpact_le_one {p₁ p₀ : ℝ} (h₁ : 0 < p₁) (h₀ : 0 < p₀) :
    disparateImpact p₁ p₀ ≤ 1 := by
  rw [disparateImpact_apply]
  rcases le_total p₁ p₀ with hle | hle
  · exact min_le_of_left_le ((div_le_one h₀).mpr hle)
  · exact min_le_of_right_le ((div_le_one h₁).mpr hle)

/-- For positive selection rates `p₁, p₀`, `disparateImpact p₁ p₀ = 1` if and only if `p₁ = p₀`. -/
theorem disparateImpact_eq_one_iff {p₁ p₀ : ℝ} (h₁ : 0 < p₁) (h₀ : 0 < p₀) :
    disparateImpact p₁ p₀ = 1 ↔ p₁ = p₀ := by
  constructor
  · intro heq
    have hle1 : p₁ / p₀ ≤ 1 := by
      have hm := disparateImpact_le_one h₁ h₀
      rcases le_total (p₁ / p₀) (p₀ / p₁) with hmin | hmin
      · rw [disparateImpact_apply, min_eq_left hmin] at heq
        linarith
      · have hmul : (p₁ / p₀) * (p₀ / p₁) = 1 := by field_simp [h₁.ne', h₀.ne']
        rw [disparateImpact_apply, min_eq_right hmin] at heq
        rw [heq, mul_one] at hmul
        linarith
    have hle2 : p₀ / p₁ ≤ 1 := by
      rcases le_total (p₁ / p₀) (p₀ / p₁) with hmin | hmin
      · have hmul : (p₁ / p₀) * (p₀ / p₁) = 1 := by field_simp [h₁.ne', h₀.ne']
        rw [disparateImpact_apply, min_eq_left hmin] at heq
        rw [heq, one_mul] at hmul
        linarith
      · rw [disparateImpact_apply, min_eq_right hmin] at heq
        linarith
    have hp1 : p₁ ≤ p₀ := (div_le_one h₀).mp hle1
    have hp2 : p₀ ≤ p₁ := (div_le_one h₁).mp hle2
    linarith
  · rintro rfl
    rw [disparateImpact_apply, div_self h₁.ne', min_self]

end AlgorithmStateAndMetrics

/-! ### 2. Simulation Study Scenarios -/

section SimulationScenarios

/-- Data-generating and hyperparameter configuration for the synthetic simulation study. -/
@[ext]
structure SimulationScenario where
  /-- Number of strata `n` in the synthetic population. -/
  numStrata : ℕ
  /-- Number of fixed-effect parameters (including intercept). -/
  numFeatures : ℕ
  /-- True fixed-effect parameter vector `\beta`. -/
  fixedEffects : Fin numFeatures → ℝ
  /-- Whether random effects are present in the data-generating process. -/
  hasRandomEffects : Bool
  /-- Variance `Q` of the zero-mean Gaussian random effects when present. -/
  randomEffectVar : ℝ
  /-- Fairness covariance threshold `c`. -/
  cThreshold : ℝ
  /-- Fairness penalty parameter `\rho`. -/
  rhoPenalty : ℝ
  /-- Random-effect `L^2` regularization parameter `\lambda`. -/
  lambdaReg : ℝ

/-- Scenario 3.1: unfair population with strata effect (`\beta = [-2.0, 0.4, 0.8, 0.5, 3.0]`,
`100` strata with `b_i \sim N(0, 3.0)`, `c = 0.1`, `\rho = 0.8`, `\lambda = 1`). -/
noncomputable def scenario31 : SimulationScenario where
  numStrata := 100
  numFeatures := 5
  fixedEffects := ![-2.0, 0.4, 0.8, 0.5, 3.0]
  hasRandomEffects := true
  randomEffectVar := 3.0
  cThreshold := 0.1
  rhoPenalty := 0.8
  lambdaReg := 1

/-- Definitional expansion of `scenario31`. -/
theorem scenario31_def :
    scenario31 = ⟨100, 5, ![-2.0, 0.4, 0.8, 0.5, 3.0], true, 3.0, 0.1, 0.8, 1⟩ := rfl

@[simp, grind =]
theorem scenario31_numStrata : scenario31.numStrata = 100 := rfl

@[simp, grind =]
theorem scenario31_numFeatures : scenario31.numFeatures = 5 := rfl

@[simp, grind =]
theorem scenario31_fixedEffects (i : Fin 5) :
    scenario31.fixedEffects i = (![-2.0, 0.4, 0.8, 0.5, 3.0] : Fin 5 → ℝ) i := rfl

@[simp, grind =]
theorem scenario31_hasRandomEffects : scenario31.hasRandomEffects = true := rfl

@[simp, grind =]
theorem scenario31_randomEffectVar : scenario31.randomEffectVar = 3.0 := rfl

@[simp, grind =]
theorem scenario31_cThreshold : scenario31.cThreshold = 0.1 := rfl

@[simp, grind =]
theorem scenario31_rhoPenalty : scenario31.rhoPenalty = 0.8 := rfl

@[simp, grind =]
theorem scenario31_lambdaReg : scenario31.lambdaReg = 1 := rfl

/-- Scenario 3.2: fair population with strata effect (`\beta = [-0.1, 1, 1, 1, 0.1]`,
`100` strata with `b_i \sim N(0, 3.0)`, `c = 0.1`, `\rho = 0.8`, `\lambda = 1`). -/
noncomputable def scenario32 : SimulationScenario where
  numStrata := 100
  numFeatures := 5
  fixedEffects := ![-0.1, 1, 1, 1, 0.1]
  hasRandomEffects := true
  randomEffectVar := 3.0
  cThreshold := 0.1
  rhoPenalty := 0.8
  lambdaReg := 1

/-- Definitional expansion of `scenario32`. -/
theorem scenario32_def :
    scenario32 = ⟨100, 5, ![-0.1, 1, 1, 1, 0.1], true, 3.0, 0.1, 0.8, 1⟩ := rfl

@[simp, grind =]
theorem scenario32_numStrata : scenario32.numStrata = 100 := rfl

@[simp, grind =]
theorem scenario32_numFeatures : scenario32.numFeatures = 5 := rfl

@[simp, grind =]
theorem scenario32_fixedEffects (i : Fin 5) :
    scenario32.fixedEffects i = (![-0.1, 1, 1, 1, 0.1] : Fin 5 → ℝ) i := rfl

@[simp, grind =]
theorem scenario32_hasRandomEffects : scenario32.hasRandomEffects = true := rfl

@[simp, grind =]
theorem scenario32_randomEffectVar : scenario32.randomEffectVar = 3.0 := rfl

@[simp, grind =]
theorem scenario32_cThreshold : scenario32.cThreshold = 0.1 := rfl

@[simp, grind =]
theorem scenario32_rhoPenalty : scenario32.rhoPenalty = 0.8 := rfl

@[simp, grind =]
theorem scenario32_lambdaReg : scenario32.lambdaReg = 1 := rfl

/-- Scenario 3.3: unfair population without strata effect (`\beta = [-2.0, 0.4, 0.8, 0.5, 3.0]`,
no random effects, `c = 0.1`, `\rho = 0.8`, `\lambda = 1`). -/
noncomputable def scenario33 : SimulationScenario where
  numStrata := 0
  numFeatures := 5
  fixedEffects := ![-2.0, 0.4, 0.8, 0.5, 3.0]
  hasRandomEffects := false
  randomEffectVar := 0
  cThreshold := 0.1
  rhoPenalty := 0.8
  lambdaReg := 1

/-- Definitional expansion of `scenario33`. -/
theorem scenario33_def :
    scenario33 = ⟨0, 5, ![-2.0, 0.4, 0.8, 0.5, 3.0], false, 0, 0.1, 0.8, 1⟩ := rfl

@[simp, grind =]
theorem scenario33_numStrata : scenario33.numStrata = 0 := rfl

@[simp, grind =]
theorem scenario33_numFeatures : scenario33.numFeatures = 5 := rfl

@[simp, grind =]
theorem scenario33_fixedEffects (i : Fin 5) :
    scenario33.fixedEffects i = (![-2.0, 0.4, 0.8, 0.5, 3.0] : Fin 5 → ℝ) i := rfl

@[simp, grind =]
theorem scenario33_hasRandomEffects : scenario33.hasRandomEffects = false := rfl

@[simp, grind =]
theorem scenario33_randomEffectVar : scenario33.randomEffectVar = 0 := rfl

@[simp, grind =]
theorem scenario33_cThreshold : scenario33.cThreshold = 0.1 := rfl

@[simp, grind =]
theorem scenario33_rhoPenalty : scenario33.rhoPenalty = 0.8 := rfl

@[simp, grind =]
theorem scenario33_lambdaReg : scenario33.lambdaReg = 1 := rfl

/-- Scenario 3.4: fair population without strata effect (`\beta = [-0.1, 1, 1, 1, 0.1]`,
no random effects, `c = 0.1`, `\rho = 0.8`, `\lambda = 1`). -/
noncomputable def scenario34 : SimulationScenario where
  numStrata := 0
  numFeatures := 5
  fixedEffects := ![-0.1, 1, 1, 1, 0.1]
  hasRandomEffects := false
  randomEffectVar := 0
  cThreshold := 0.1
  rhoPenalty := 0.8
  lambdaReg := 1

/-- Definitional expansion of `scenario34`. -/
theorem scenario34_def :
    scenario34 = ⟨0, 5, ![-0.1, 1, 1, 1, 0.1], false, 0, 0.1, 0.8, 1⟩ := rfl

@[simp, grind =]
theorem scenario34_numStrata : scenario34.numStrata = 0 := rfl

@[simp, grind =]
theorem scenario34_numFeatures : scenario34.numFeatures = 5 := rfl

@[simp, grind =]
theorem scenario34_fixedEffects (i : Fin 5) :
    scenario34.fixedEffects i = (![-0.1, 1, 1, 1, 0.1] : Fin 5 → ℝ) i := rfl

@[simp, grind =]
theorem scenario34_hasRandomEffects : scenario34.hasRandomEffects = false := rfl

@[simp, grind =]
theorem scenario34_randomEffectVar : scenario34.randomEffectVar = 0 := rfl

@[simp, grind =]
theorem scenario34_cThreshold : scenario34.cThreshold = 0.1 := rfl

@[simp, grind =]
theorem scenario34_rhoPenalty : scenario34.rhoPenalty = 0.8 := rfl

@[simp, grind =]
theorem scenario34_lambdaReg : scenario34.lambdaReg = 1 := rfl

end SimulationScenarios

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witness -/

section Witness

/-- Concrete non-degenerate stratified sample with `2` strata of size `2` (`N = 4`), linearly
independent fixed-effect covariates in both strata, alternating binary sensitive attribute
`[1, 0, 1, 0]`, and alternating binary responses `[1, 0, 1, 0]`. -/
noncomputable def sampleTwoStrata : StratifiedSample 2 2 where
  clusterSize := fun _ ↦ 2
  fixedCovariates := fun i j ↦
    WithLp.toLp 2 (if i = 0 then (if j = 0 then ![1, 0] else ![0, 1])
      else (if j = 0 then ![2, 1] else ![0, 1]))
  sensitive := fun _ j ↦ if j = 0 then 1 else 0
  response := fun _ j ↦ if j = 0 then 1 else 0

/-- Definitional expansion of `sampleTwoStrata`. -/
theorem sampleTwoStrata_def :
    sampleTwoStrata =
      ⟨fun _ ↦ 2,
        fun i j ↦ WithLp.toLp 2 (if i = 0 then (if j = 0 then ![1, 0] else ![0, 1])
          else (if j = 0 then ![2, 1] else ![0, 1])),
        fun _ j ↦ if j = 0 then 1 else 0,
        fun _ j ↦ if j = 0 then 1 else 0⟩ := rfl

@[simp, grind =]
theorem sampleTwoStrata_clusterSize (i : Fin 2) : sampleTwoStrata.clusterSize i = 2 := rfl

@[simp, grind =]
theorem sampleTwoStrata_fixedCovariates (i : Fin 2)
    (j : Fin (sampleTwoStrata.clusterSize i)) :
    sampleTwoStrata.fixedCovariates i j =
      WithLp.toLp 2 (if i = 0 then (if j.val = 0 then ![1, 0] else ![0, 1])
        else (if j.val = 0 then ![2, 1] else ![0, 1])) := by
  fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =]
theorem sampleTwoStrata_sensitive (i : Fin 2) (j : Fin (sampleTwoStrata.clusterSize i)) :
    sampleTwoStrata.sensitive i j = if j.val = 0 then 1 else 0 := by
  fin_cases j <;> rfl

@[simp, grind =]
theorem sampleTwoStrata_response (i : Fin 2) (j : Fin (sampleTwoStrata.clusterSize i)) :
    sampleTwoStrata.response i j = if j.val = 0 then 1 else 0 := by
  fin_cases j <;> rfl

private lemma sampleTwoStrata_sum_cluster (i : Fin 2)
    (f : Fin (sampleTwoStrata.clusterSize i) → ℝ) :
    ∑ j : Fin (sampleTwoStrata.clusterSize i), f j =
      f ⟨0, by rw [sampleTwoStrata_clusterSize]; decide⟩ +
        f ⟨1, by rw [sampleTwoStrata_clusterSize]; decide⟩ := by
  have h : (∑ j : Fin (sampleTwoStrata.clusterSize i), f j) =
      ∑ j : Fin 2, f (Fin.cast (sampleTwoStrata_clusterSize i).symm j) :=
    Fintype.sum_equiv (Fin.castOrderIso (sampleTwoStrata_clusterSize i)).toEquiv _ _
      fun j ↦ by congr 1
  rw [h, Fin.sum_univ_two]
  rfl

/-- Total size of `sampleTwoStrata` is `4`. -/
theorem sampleTwoStrata_totalSize : sampleTwoStrata.totalSize = 4 := by
  rw [StratifiedSample.totalSize_def]
  simp

/-- Empirical sensitive mean of `sampleTwoStrata` is `1 / 2`. -/
@[simp, grind =]
theorem sampleTwoStrata_sensitiveMean : sampleTwoStrata.sensitiveMean = 1 / 2 := by
  rw [StratifiedSample.sensitiveMean_def, sampleTwoStrata_totalSize, Fin.sum_univ_two]
  simp only [sampleTwoStrata_sum_cluster, sampleTwoStrata_sensitive]
  norm_num

/-- Non-degeneracy witness: the Fair CRLR constraint vector of `sampleTwoStrata` is nonzero. -/
theorem sampleTwoStrata_fairCRLRConstraintVec_ne_zero :
    fairCRLRConstraintVec sampleTwoStrata ≠ 0 := by
  intro hzero
  have h0 : (fairCRLRConstraintVec sampleTwoStrata).1 0 = 0 := by
    rw [hzero]
    simp
  rw [fairCRLRConstraintVec_fst_apply, sampleTwoStrata_totalSize, Fin.sum_univ_two] at h0
  simp only [sampleTwoStrata_sum_cluster, StratifiedSample.centeredSensitive_apply,
    sampleTwoStrata_sensitive, sampleTwoStrata_sensitiveMean, sampleTwoStrata_fixedCovariates,
    PiLp.toLp_apply] at h0
  norm_num at h0

/-- Non-degeneracy witness: the Fair Logistic Regression constraint vector of
`sampleTwoStrata.toFlatSample` is nonzero. -/
theorem sampleTwoStrata_fairLogitConstraintVec_ne_zero :
    fairLogitConstraintVec sampleTwoStrata.toFlatSample ≠ 0 := by
  rw [fairLogitConstraintVec_toFlatSample]
  intro hzero
  apply sampleTwoStrata_fairCRLRConstraintVec_ne_zero
  ext i
  · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hzero
  · rw [Prod.snd_zero, PiLp.zero_apply, fairCRLRConstraintVec_snd_apply, sampleTwoStrata_totalSize,
      sampleTwoStrata_sum_cluster]
    simp only [StratifiedSample.centeredSensitive_apply, sampleTwoStrata_sensitive,
      sampleTwoStrata_sensitiveMean]
    norm_num

/-- Concrete initial Fair GLMM boosting state on `sampleTwoStrata` (`n = 2`, `p = 2`, `N = 4`). -/
noncomputable def sampleBoostingState : BoostingState 2 2 4 :=
  initialBoostingState 0 (WithLp.toLp 2 ![1, -1]) (WithLp.toLp 2 ![1 / 2, -1 / 2])

/-- Definitional expansion of `sampleBoostingState`. -/
theorem sampleBoostingState_def :
    sampleBoostingState =
      initialBoostingState 0 (WithLp.toLp 2 ![1, -1]) (WithLp.toLp 2 ![1 / 2, -1 / 2]) := rfl

@[simp, grind =]
theorem sampleBoostingState_β₀ : sampleBoostingState.β₀ = 0 := rfl

@[simp, grind =]
theorem sampleBoostingState_β : sampleBoostingState.β = WithLp.toLp 2 ![1, -1] := rfl

@[simp, grind =]
theorem sampleBoostingState_b : sampleBoostingState.b = WithLp.toLp 2 ![1 / 2, -1 / 2] := rfl

@[simp, grind =]
theorem sampleBoostingState_μ : sampleBoostingState.μ = 0 := rfl

@[simp, grind =]
theorem sampleBoostingState_η : sampleBoostingState.η = 0 := rfl

@[simp, grind =]
theorem sampleBoostingState_Q : sampleBoostingState.Q = 2 := rfl

/-- Concrete non-degenerate confusion counts `(TP = 3, TN = 4, FP = 1, FN = 2)` with total `10`
and accuracy `7 / 10`. -/
def sampleConfusionCounts : ConfusionCounts :=
  ⟨3, 4, 1, 2⟩

/-- Definitional expansion of `sampleConfusionCounts`. -/
theorem sampleConfusionCounts_def : sampleConfusionCounts = ⟨3, 4, 1, 2⟩ := rfl

@[simp, grind =]
theorem sampleConfusionCounts_tp : sampleConfusionCounts.tp = 3 := rfl

@[simp, grind =]
theorem sampleConfusionCounts_tn : sampleConfusionCounts.tn = 4 := rfl

@[simp, grind =]
theorem sampleConfusionCounts_fp : sampleConfusionCounts.fp = 1 := rfl

@[simp, grind =]
theorem sampleConfusionCounts_fn : sampleConfusionCounts.fn = 2 := rfl

theorem sampleConfusionCounts_total : sampleConfusionCounts.total = 10 := by
  simp [ConfusionCounts.total_apply]

theorem sampleConfusionCounts_accuracy : sampleConfusionCounts.accuracy = 7 / 10 := by
  simp [ConfusionCounts.accuracy_apply, ConfusionCounts.total_apply]

end Witness

end Papers.arxiv_2405_09273
