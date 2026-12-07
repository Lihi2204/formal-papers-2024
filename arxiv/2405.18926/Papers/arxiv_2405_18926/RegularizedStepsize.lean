module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slavomír Hanzely, Farshed Abdukhakimov,
   Martin Takáč, "Newton Method Revisited: Global Convergence Rates up to $\mathcal
   {O}\left(k^{-3} \right)$ for Stepsize Schedules and Linesearch Procedures", arXiv:2405.18926
   (v2), https://arxiv.org/abs/2405.18926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18926.LocalNorms

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Higher-Order Local-Norm Regularization and Stepsize Duality

Regularized second-order Taylor models in local Hessian norms, the auxiliary stepsize polynomial
and its unique positive root on `(0, 1]`, the `θ`-reparametrization, exact equivalence between
minimizing the higher-order local-norm regularized Taylor model and damped Newton steps (Root
Newton), closed-form cubic specialization (Affine-Invariant Cubic Newton), and the simplified
unbounded-stepsize majorization (`UN.tex`).

## Main declarations

- **Higher-order local-norm regularized Taylor model**:
  - `Papers.arxiv_2405_18926.regTaylorModel`,
    `Papers.arxiv_2405_18926.regTaylorModel_def`,
    `Papers.arxiv_2405_18926.regTaylorModel_self`,
    `Papers.arxiv_2405_18926.regTaylorModel_zero_sigma`.
- **Stepsize polynomial and unique positive root**:
  - `Papers.arxiv_2405_18926.stepsizePoly`, `Papers.arxiv_2405_18926.stepsizePoly_def`,
    `Papers.arxiv_2405_18926.stepsizePoly_zero`,
    `Papers.arxiv_2405_18926.stepsizePoly_one_nonpos`,
    `Papers.arxiv_2405_18926.continuous_stepsizePoly`,
    `Papers.arxiv_2405_18926.continuousOn_stepsizePoly`,
    `Papers.arxiv_2405_18926.strictAntiOn_stepsizePoly`,
    `Papers.arxiv_2405_18926.existsUnique_pos_root_stepsizePoly`.
  - `Papers.arxiv_2405_18926.rootStepsize`, `Papers.arxiv_2405_18926.rootStepsize_def`,
    `Papers.arxiv_2405_18926.rootStepsize_pos`,
    `Papers.arxiv_2405_18926.rootStepsize_le_one`,
    `Papers.arxiv_2405_18926.rootStepsize_mem_Ioc`,
    `Papers.arxiv_2405_18926.stepsizePoly_rootStepsize`,
    `Papers.arxiv_2405_18926.eq_rootStepsize_of_pos_of_stepsizePoly_eq_zero`,
    `Papers.arxiv_2405_18926.rootStepsize_zero_sigma`,
    `Papers.arxiv_2405_18926.rootStepsize_of_localDualNorm_eq_zero`,
    `Papers.arxiv_2405_18926.rootStepsize_of_gradient_eq_zero`.
- **Stepsize reparametrization**:
  - `Papers.arxiv_2405_18926.regTheta`, `Papers.arxiv_2405_18926.regTheta_def`,
    `Papers.arxiv_2405_18926.regTheta_nonneg`,
    `Papers.arxiv_2405_18926.one_sub_rootStepsize_eq`,
    `Papers.arxiv_2405_18926.rootStepsize_eq_one_div_one_add_regTheta`,
    `Papers.arxiv_2405_18926.rootStepsize_mul_regTheta_lt_one`,
    `Papers.arxiv_2405_18926.regTheta_eq_mul_localNorm_rpow`.
- **Equivalence between local-norm regularization and damped Newton**:
  - `Papers.arxiv_2405_18926.regTaylorStep`, `Papers.arxiv_2405_18926.regTaylorStep_def`,
    `Papers.arxiv_2405_18926.localNorm_regTaylorStep_sub`,
    `Papers.arxiv_2405_18926.isMinOn_regTaylorModel_regTaylorStep`,
    `Papers.arxiv_2405_18926.regTaylorModel_regTaylorStep_le_self`,
    `Papers.arxiv_2405_18926.regTaylorModel_lt_of_ne_regTaylorStep`,
    `Papers.arxiv_2405_18926.eq_regTaylorStep_iff_isMinOn_regTaylorModel`,
    `Papers.arxiv_2405_18926.forall_isMinOn_regTaylorModel_iff`.
- **Cubic specialization and AICN closed-form stepsize**:
  - `Papers.arxiv_2405_18926.aicnStepsize`, `Papers.arxiv_2405_18926.aicnStepsize_def`,
    `Papers.arxiv_2405_18926.aicnStepsize_pos`,
    `Papers.arxiv_2405_18926.aicnStepsize_le_one`,
    `Papers.arxiv_2405_18926.aicnStepsize_zero_sigma`,
    `Papers.arxiv_2405_18926.aicnStepsize_eq_rationalized`,
    `Papers.arxiv_2405_18926.stepsizePoly_half_sigma_one_aicnStepsize`,
    `Papers.arxiv_2405_18926.stepsizePoly_one_aicnStepsize_two_mul`,
    `Papers.arxiv_2405_18926.rootStepsize_half_sigma_one_eq_aicnStepsize`,
    `Papers.arxiv_2405_18926.rootStepsize_one_eq_aicnStepsize_two_mul`,
    `Papers.arxiv_2405_18926.isMinOn_regTaylorModel_half_sigma_one_aicn`,
    `Papers.arxiv_2405_18926.rootStepsize_one_lt_aicnStepsize_of_pos`,
    `Papers.arxiv_2405_18926.aicnStepsize_gt_unscaled_rationalized`,
    `Papers.arxiv_2405_18926.exists_hasPosDefHessian_rootStepsize_one_ne_aicnStepsize`.
- **Simplified unbounded-stepsize regularization**:
  - `Papers.arxiv_2405_18926.simplifiedRegModel`,
    `Papers.arxiv_2405_18926.simplifiedRegModel_def`,
    `Papers.arxiv_2405_18926.simplifiedRegModel_self`,
    `Papers.arxiv_2405_18926.regTaylorModel_le_simplifiedRegModel`.
  - `Papers.arxiv_2405_18926.unboundedStepsize`,
    `Papers.arxiv_2405_18926.unboundedStepsize_def`,
    `Papers.arxiv_2405_18926.unboundedStepsize_pos`,
    `Papers.arxiv_2405_18926.unboundedStepsize_rpow_mul_eq_one`,
    `Papers.arxiv_2405_18926.existsUnique_pos_root_unboundedStepsize`.
  - `Papers.arxiv_2405_18926.unboundedStep`, `Papers.arxiv_2405_18926.unboundedStep_def`,
    `Papers.arxiv_2405_18926.localNorm_unboundedStep_sub`,
    `Papers.arxiv_2405_18926.isMinOn_simplifiedRegModel_unboundedStep`,
    `Papers.arxiv_2405_18926.simplifiedRegModel_lt_of_ne_unboundedStep`,
    `Papers.arxiv_2405_18926.eq_unboundedStep_iff_isMinOn_simplifiedRegModel`,
    `Papers.arxiv_2405_18926.simplifiedRegModel_unboundedStep_le`,
    `Papers.arxiv_2405_18926.regTaylorModel_unboundedStep_le`.

## Source correspondence

- `UN.tex`:
  - Section 1.3 (`\label{eq:newton_stepsize}`, Footnote 2, lines 115–129):
    `aicnStepsize`, `aicnStepsize_eq_rationalized`,
    `rootStepsize_half_sigma_one_eq_aicnStepsize`,
    `rootStepsize_one_eq_aicnStepsize_two_mul`,
    `isMinOn_regTaylorModel_half_sigma_one_aicn`.
  - Section 1.4 (`\label{eq:intro_reg_un}`, lines 169–180):
    `regTaylorModel`, `stepsizePoly`, `rootStepsize`, `regTaylorStep`.
  - Section 1.4 & Appendix E (`\label{sec:simplified_reg}`,
    lines 221–226 and 1121–1135): `simplifiedRegModel`, `unboundedStepsize`, `unboundedStep`,
    `regTaylorModel_le_simplifiedRegModel`, `existsUnique_pos_root_unboundedStepsize`,
    `isMinOn_simplifiedRegModel_unboundedStep`, `regTaylorModel_unboundedStep_le`.
  - Section 3 (Theorem 1) &
    Appendix C (`\label{sec:stepsize_is_regularization}`, lines 282–303 and 1021–1055):
    `existsUnique_pos_root_stepsizePoly`, `regTheta`,
    `rootStepsize_eq_one_div_one_add_regTheta`, `one_sub_rootStepsize_eq`,
    `rootStepsize_mul_regTheta_lt_one`, `isMinOn_regTaylorModel_regTaylorStep`,
    `eq_regTaylorStep_iff_isMinOn_regTaylorModel`, `forall_isMinOn_regTaylorModel_iff`.

## Formalization notes

- **Normalization factor of `2` in the Section 1.3 cubic stepsize display (`UN.tex`, Section 1.3,
  lines 117–129, and Section 3 Table 1 note (2), line 350,
  `arXiv:2405.18926v2`)**:
  Section 1.3 writes the cubically regularized model with coefficient `σ / 3`
  (`Φ_x(y) + (σ / 3) ‖y - x‖_x^3`, matching `regTaylorModel f σ 1 x`) while quoting the AICN
  stepsize formula `2 / (1 + √(1 + 2 σ ‖∇f(x)‖_x^*))` (`\label{eq:aicn}`, matching the `(L / 6)`
  cubic Taylor normalization of Hanzely et al., 2022). Minimizing `Φ_x(y) + (σ / 3) ‖y - x‖_x^3`
  yields the quadratic root equation `1 - α - α^2 σ ‖∇f(x)‖_x^* = 0`, whose unique positive root
  is `2 / (1 + √(1 + 4 σ ‖∇f(x)‖_x^*)) = aicnStepsize f (2 * σ) x`
  (`rootStepsize_one_eq_aicnStepsize_two_mul`), whereas `aicnStepsize f σ x` minimizes
  `Φ_x(y) + (σ / 6) ‖y - x‖_x^3 = regTaylorModel f (σ / 2) 1 x`
  (`rootStepsize_half_sigma_one_eq_aicnStepsize`, `isMinOn_regTaylorModel_half_sigma_one_aicn`).
  Whenever `0 < σ` and `0 < ‖∇f(x)‖_x^*`, `rootStepsize f σ 1 x < aicnStepsize f σ x`
  (`rootStepsize_one_lt_aicnStepsize_of_pos`, with concrete `HasPosDefHessian` witness
  `exists_hasPosDefHessian_rootStepsize_one_ne_aicnStepsize`). Similarly, Footnote 2 (line 123)
  gives the exact rationalized form `(-1 + √(1 + 2 σ g_x)) / (σ g_x)`
  (`aicnStepsize_eq_rationalized`), whereas Table 1 note (2) (line 350) omits the factor `2`
  under the radical (`aicnStepsize_gt_unscaled_rationalized`).
-/

public section

open Optimization Set
open scoped ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_2405_18926

/-! ### Higher-order local-norm regularized Taylor model -/

section RegTaylorModel

variable {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Higher-order local-norm regularized second-order Taylor model
`Φ_x(y) + (σ / (2 + β)) * ‖y - x‖_x ^ (2 + β)` centered at `x`. -/
noncomputable def regTaylorModel (σ β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  secondOrderTaylor f x y + (σ / (2 + β)) * localNorm f x (y - x) ^ (2 + β)

lemma regTaylorModel_def (σ β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    regTaylorModel f σ β x y =
      secondOrderTaylor f x y + (σ / (2 + β)) * localNorm f x (y - x) ^ (2 + β) := by
  unfold regTaylorModel; rfl

@[simp, grind =]
lemma regTaylorModel_self (σ β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regTaylorModel f σ β x x = f x := by
  rw [regTaylorModel_def, secondOrderTaylor_self, sub_self, localNorm_zero]
  by_cases h : 2 + β = 0
  · simp [h]
  · rw [Real.zero_rpow h, mul_zero, add_zero]

@[simp]
lemma regTaylorModel_zero_sigma (β : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    regTaylorModel f 0 β x y = secondOrderTaylor f x y := by
  simp [regTaylorModel_def]

end RegTaylorModel

/-! ### Stepsize polynomial and unique positive root -/

section StepsizePoly

variable {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Auxiliary stepsize polynomial `P(α) = 1 - α - α ^ (1 + β) * σ * ‖gradient f x‖_x^* ^ β`
whose unique positive root defines the Root Newton stepsize. -/
noncomputable def stepsizePoly (σ β : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : ℝ) : ℝ :=
  1 - α - α ^ (1 + β) * σ * localDualNorm f x (gradient f x) ^ β

lemma stepsizePoly_def (σ β : ℝ) (x : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    stepsizePoly f σ β x α =
      1 - α - α ^ (1 + β) * σ * localDualNorm f x (gradient f x) ^ β := by
  unfold stepsizePoly; rfl

@[simp]
lemma stepsizePoly_zero {σ β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    stepsizePoly f σ β x 0 = 1 := by
  have h1β : 1 + β ≠ 0 := by linarith
  rw [stepsizePoly_def, sub_zero, Real.zero_rpow h1β, zero_mul, zero_mul, sub_zero]

/-- At `α = 1`, `stepsizePoly f σ β x 1 ≤ 0` whenever `0 ≤ σ`. -/
theorem stepsizePoly_one_nonpos {σ : ℝ} (hσ : 0 ≤ σ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    stepsizePoly f σ β x 1 ≤ 0 := by
  rw [stepsizePoly_def, sub_self, Real.one_rpow, one_mul, zero_sub, neg_nonpos]
  exact mul_nonneg hσ (Real.rpow_nonneg (localDualNorm_nonneg f x (gradient f x)) β)

/-- Global continuity of `α ↦ stepsizePoly f σ β x α` for `0 ≤ β`. -/
theorem continuous_stepsizePoly (σ : ℝ) {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (stepsizePoly f σ β x) := by
  have h1β : 0 ≤ 1 + β := by linarith
  unfold stepsizePoly
  exact (continuous_const.sub continuous_id).sub
    (((Real.continuous_rpow_const h1β).mul continuous_const).mul continuous_const)

/-- Continuity of `stepsizePoly f σ β x` on `Set.Ici 0` for `0 ≤ β`. -/
theorem continuousOn_stepsizePoly (σ : ℝ) {β : ℝ} (hβ : 0 ≤ β) (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (stepsizePoly f σ β x) (Ici 0) :=
  (continuous_stepsizePoly f σ hβ x).continuousOn

/-- Strict antitonicity of `stepsizePoly f σ β x` on `Set.Ici 0` for `0 ≤ σ` and `0 ≤ β`. -/
theorem strictAntiOn_stepsizePoly {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    StrictAntiOn (stepsizePoly f σ β x) (Ici 0) := by
  intro α₁ hα₁ α₂ _ hlt
  rw [stepsizePoly_def, stepsizePoly_def]
  have h1β : 0 < 1 + β := by linarith
  have hpow : α₁ ^ (1 + β) ≤ α₂ ^ (1 + β) :=
    (Real.rpow_lt_rpow hα₁ hlt h1β).le
  have hcoef : 0 ≤ σ * localDualNorm f x (gradient f x) ^ β :=
    mul_nonneg hσ (Real.rpow_nonneg (localDualNorm_nonneg f x (gradient f x)) β)
  have hmul : α₁ ^ (1 + β) * (σ * localDualNorm f x (gradient f x) ^ β) ≤
      α₂ ^ (1 + β) * (σ * localDualNorm f x (gradient f x) ^ β) :=
    mul_le_mul_of_nonneg_right hpow hcoef
  linarith

/-- For `0 ≤ σ` and `0 ≤ β`, `stepsizePoly f σ β x` has a unique positive root `α > 0`. -/
theorem existsUnique_pos_root_stepsizePoly {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃! α : ℝ, 0 < α ∧ stepsizePoly f σ β x α = 0 := by
  have hcont : ContinuousOn (stepsizePoly f σ β x) (Icc 0 1) :=
    (continuousOn_stepsizePoly f σ hβ x).mono Icc_subset_Ici_self
  have h0 : stepsizePoly f σ β x 0 = 1 := stepsizePoly_zero f hβ x
  have h1 : stepsizePoly f σ β x 1 ≤ 0 := stepsizePoly_one_nonpos f hσ β x
  have hmem : (0 : ℝ) ∈ Icc (stepsizePoly f σ β x 1) (stepsizePoly f σ β x 0) :=
    ⟨h1, by linarith⟩
  obtain ⟨α, hα_mem, hα_root⟩ := intermediate_value_Icc' zero_le_one hcont hmem
  have hα_ne : α ≠ 0 := by
    intro hzero
    rw [hzero, h0] at hα_root
    exact one_ne_zero hα_root
  have hα_pos : 0 < α := lt_of_le_of_ne hα_mem.1 hα_ne.symm
  refine ⟨α, ⟨hα_pos, hα_root⟩, fun α' ⟨hα'_pos, hα'_root⟩ ↦ ?_⟩
  exact (strictAntiOn_stepsizePoly f hσ hβ x).injOn hα'_pos.le hα_pos.le
    (hα'_root.trans hα_root.symm)

/-- Unique positive root `α ∈ (0, 1]` of `stepsizePoly f σ β x` when `0 ≤ σ` and `0 ≤ β`,
defaulting to `1` outside that parameter domain. -/
noncomputable def rootStepsize (σ β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : 0 ≤ σ ∧ 0 ≤ β then (existsUnique_pos_root_stepsizePoly f h.1 h.2 x).choose else 1

lemma rootStepsize_def (σ β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rootStepsize f σ β x =
      if h : 0 ≤ σ ∧ 0 ≤ β then (existsUnique_pos_root_stepsizePoly f h.1 h.2 x).choose else 1 := by
  unfold rootStepsize; rfl

/-- `rootStepsize f σ β x` is strictly positive. -/
theorem rootStepsize_pos (σ β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 < rootStepsize f σ β x := by
  rw [rootStepsize_def]
  split_ifs with h
  · exact (existsUnique_pos_root_stepsizePoly f h.1 h.2 x).choose_spec.1.1
  · exact zero_lt_one

/-- `rootStepsize f σ β x` is bounded above by `1`. -/
theorem rootStepsize_le_one (σ β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rootStepsize f σ β x ≤ 1 := by
  rw [rootStepsize_def]
  split_ifs with h
  · obtain ⟨hpos, hroot⟩ := (existsUnique_pos_root_stepsizePoly f h.1 h.2 x).choose_spec.1
    by_contra! hgt
    have hlt : stepsizePoly f σ β x ((existsUnique_pos_root_stepsizePoly f h.1 h.2 x).choose) <
        stepsizePoly f σ β x 1 :=
      strictAntiOn_stepsizePoly f h.1 h.2 x zero_le_one hpos.le hgt
    linarith [stepsizePoly_one_nonpos f h.1 β x]
  · exact le_rfl

/-- `rootStepsize f σ β x` lies in `Set.Ioc 0 1`. -/
theorem rootStepsize_mem_Ioc (σ β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rootStepsize f σ β x ∈ Ioc 0 1 :=
  ⟨rootStepsize_pos f σ β x, rootStepsize_le_one f σ β x⟩

/-- For `0 ≤ σ` and `0 ≤ β`, `rootStepsize f σ β x` is a root of `stepsizePoly f σ β x`. -/
theorem stepsizePoly_rootStepsize {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    stepsizePoly f σ β x (rootStepsize f σ β x) = 0 := by
  rw [rootStepsize_def]
  split_ifs with h
  · exact (existsUnique_pos_root_stepsizePoly f h.1 h.2 x).choose_spec.1.2
  · exfalso
    exact h ⟨hσ, hβ⟩

/-- Uniqueness characterization: any `0 < α` satisfying `stepsizePoly f σ β x α = 0` equals
`rootStepsize f σ β x` when `0 ≤ σ` and `0 ≤ β`. -/
theorem eq_rootStepsize_of_pos_of_stepsizePoly_eq_zero {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    {x : EuclideanSpace ℝ (Fin d)} {α : ℝ} (hα : 0 < α)
    (hroot : stepsizePoly f σ β x α = 0) :
    α = rootStepsize f σ β x := by
  rw [rootStepsize_def]
  split_ifs with h
  · exact (existsUnique_pos_root_stepsizePoly f h.1 h.2 x).choose_spec.2 α ⟨hα, hroot⟩
  · exfalso
    exact h ⟨hσ, hβ⟩

@[simp]
theorem rootStepsize_zero_sigma (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rootStepsize f 0 β x = 1 := by
  by_cases hβ : 0 ≤ β
  · refine (eq_rootStepsize_of_pos_of_stepsizePoly_eq_zero f le_rfl hβ zero_lt_one ?_).symm
    simp [stepsizePoly_def]
  · rw [rootStepsize_def]
    split_ifs with h
    · exact absurd h.2 hβ
    · rfl

/-- When `0 ≤ σ`, `0 < β`, and `localDualNorm f x (gradient f x) = 0`, the Root Newton stepsize
equals `1`. -/
theorem rootStepsize_of_localDualNorm_eq_zero {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin d)} (hG : localDualNorm f x (gradient f x) = 0) :
    rootStepsize f σ β x = 1 := by
  refine (eq_rootStepsize_of_pos_of_stepsizePoly_eq_zero f hσ hβ.le zero_lt_one ?_).symm
  rw [stepsizePoly_def, hG, Real.zero_rpow hβ.ne']
  ring

/-- When `0 ≤ σ`, `0 < β`, and `gradient f x = 0`, the Root Newton stepsize equals `1`. -/
theorem rootStepsize_of_gradient_eq_zero {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 < β)
    {x : EuclideanSpace ℝ (Fin d)} (hg : gradient f x = 0) :
    rootStepsize f σ β x = 1 :=
  rootStepsize_of_localDualNorm_eq_zero f hσ hβ (by rw [hg, localDualNorm_zero])

end StepsizePoly

/-! ### Stepsize reparametrization -/

section Reparametrization

variable {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)

/-- Dimensionless regularization parameter
`θ = rootStepsize f σ β x ^ β * σ * ‖gradient f x‖_x^* ^ β` reparametrizing the Root Newton
stepsize as `α = 1 / (1 + θ)`. -/
noncomputable def regTheta (σ β : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  rootStepsize f σ β x ^ β * σ * localDualNorm f x (gradient f x) ^ β

lemma regTheta_def (σ β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regTheta f σ β x =
      rootStepsize f σ β x ^ β * σ * localDualNorm f x (gradient f x) ^ β := by
  unfold regTheta; rfl

/-- `regTheta f σ β x` is nonnegative whenever `0 ≤ σ`. -/
theorem regTheta_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ regTheta f σ β x := by
  rw [regTheta_def]
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg (rootStepsize_pos f σ β x).le β) hσ)
    (Real.rpow_nonneg (localDualNorm_nonneg f x (gradient f x)) β)

/-- Exact identity `1 - rootStepsize f σ β x = rootStepsize f σ β x * regTheta f σ β x` for
`0 ≤ σ` and `0 ≤ β`. -/
theorem one_sub_rootStepsize_eq {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    1 - rootStepsize f σ β x = rootStepsize f σ β x * regTheta f σ β x := by
  have hroot := stepsizePoly_rootStepsize f hσ hβ x
  have hpos : 0 < rootStepsize f σ β x := rootStepsize_pos f σ β x
  rw [stepsizePoly_def, Real.rpow_add hpos 1 β, Real.rpow_one] at hroot
  rw [regTheta_def]
  linarith

/-- Reparametrized stepsize identity `rootStepsize f σ β x = 1 / (1 + regTheta f σ β x)` for
`0 ≤ σ` and `0 ≤ β`. -/
theorem rootStepsize_eq_one_div_one_add_regTheta {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    rootStepsize f σ β x = 1 / (1 + regTheta f σ β x) := by
  have hθ : 0 ≤ regTheta f σ β x := regTheta_nonneg f hσ β x
  have h1θ : 0 < 1 + regTheta f σ β x := by linarith
  have hmul : rootStepsize f σ β x * (1 + regTheta f σ β x) = 1 := by
    have h := one_sub_rootStepsize_eq f hσ hβ x
    linarith
  exact (eq_div_iff h1θ.ne').mpr hmul

/-- Strict upper bound `rootStepsize f σ β x * regTheta f σ β x < 1` for `0 ≤ σ` and `0 ≤ β`. -/
theorem rootStepsize_mul_regTheta_lt_one {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    rootStepsize f σ β x * regTheta f σ β x < 1 := by
  rw [← one_sub_rootStepsize_eq f hσ hβ x]
  linarith [rootStepsize_pos f σ β x]

end Reparametrization

/-! ### Equivalence between higher-order local-norm regularization and damped Newton -/

section Equivalence

variable {d : ℕ}

/-- Single Root Newton update `x - rootStepsize f σ β x • newtonDir f x`. -/
noncomputable def regTaylorStep (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - rootStepsize f σ β x • newtonDir f x

lemma regTaylorStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    regTaylorStep f σ β x = x - rootStepsize f σ β x • newtonDir f x := by
  unfold regTaylorStep; rfl

/-- Local-norm displacement identity for `regTaylorStep`:
`‖regTaylorStep f σ β x - x‖_x = rootStepsize f σ β x * ‖gradient f x‖_x^*`. -/
theorem localNorm_regTaylorStep_sub {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    (σ β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    localNorm f x (regTaylorStep f σ β x - x) =
      rootStepsize f σ β x * localDualNorm f x (gradient f x) := by
  rw [regTaylorStep_def]
  exact localNorm_dampedNewton_sub hf x (rootStepsize_pos f σ β x).le

/-- Expressing `regTheta` directly via the step displacement norm
`σ * ‖regTaylorStep f σ β x - x‖_x ^ β` under `HasPosDefHessian f`. -/
theorem regTheta_eq_mul_localNorm_rpow {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    (σ β : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regTheta f σ β x = σ * localNorm f x (regTaylorStep f σ β x - x) ^ β := by
  rw [localNorm_regTaylorStep_sub hf σ β x,
    Real.mul_rpow (rootStepsize_pos f σ β x).le (localDualNorm_nonneg f x (gradient f x)),
    regTheta_def]
  ring

private lemma mul_rpow_eq_rpow_one_add {u β : ℝ} (hu : 0 ≤ u) (h1β : 0 < 1 + β) :
    u * u ^ β = u ^ (1 + β) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [zero_mul, Real.zero_rpow h1β.ne']
  · rw [Real.rpow_add hu_pos 1 β, Real.rpow_one]

private lemma rpow_one_add_mul_self_eq {u β : ℝ} (hu : 0 ≤ u) (h2β : 0 < 2 + β) :
    u ^ (1 + β) * u = u ^ (2 + β) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [mul_zero, Real.zero_rpow h2β.ne']
  · rw [show (2 + β : ℝ) = (1 + β) + 1 by ring, Real.rpow_add hu_pos (1 + β) 1, Real.rpow_one]

private lemma rpow_young_nonneg {r r_star β : ℝ} (hr : 0 ≤ r) (hr_star : 0 ≤ r_star)
    (hβ : 0 ≤ β) :
    r * r_star ^ (1 + β) ≤
      (1 / (2 + β)) * r ^ (2 + β) + ((1 + β) / (2 + β)) * r_star ^ (2 + β) := by
  have h2β : 0 < 2 + β := by linarith
  have hw1 : 0 ≤ 1 / (2 + β) := div_nonneg zero_le_one h2β.le
  have hw2 : 0 ≤ (1 + β) / (2 + β) := div_nonneg (by linarith) h2β.le
  have hw_sum : 1 / (2 + β) + (1 + β) / (2 + β) = 1 := by
    field_simp [h2β.ne']
    ring
  have hag := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg hr (2 + β)) (Real.rpow_nonneg hr_star (2 + β)) hw_sum
  have hlhs1 : (r ^ (2 + β)) ^ (1 / (2 + β)) = r := by
    rw [← Real.rpow_mul hr, mul_one_div_cancel h2β.ne', Real.rpow_one]
  have hmul2 : (2 + β) * ((1 + β) / (2 + β)) = 1 + β := by
    field_simp [h2β.ne']
  have hlhs2 : (r_star ^ (2 + β)) ^ ((1 + β) / (2 + β)) = r_star ^ (1 + β) := by
    rw [← Real.rpow_mul hr_star, hmul2]
  rwa [hlhs1, hlhs2] at hag

private lemma rpow_young_lt_of_ne {r r_star β : ℝ} (hr : 0 ≤ r) (hr_star : 0 ≤ r_star)
    (hβ : 0 ≤ β) (hne : r ≠ r_star) :
    r * r_star ^ (1 + β) <
      (1 / (2 + β)) * r ^ (2 + β) + ((1 + β) / (2 + β)) * r_star ^ (2 + β) := by
  have h2β : 0 < 2 + β := by linarith
  have hw1 : 0 < 1 / (2 + β) := div_pos zero_lt_one h2β
  have hw2 : 0 < (1 + β) / (2 + β) := div_pos (by linarith) h2β
  have hw_sum : 1 / (2 + β) + (1 + β) / (2 + β) = 1 := by
    field_simp [h2β.ne']
    ring
  have hlhs1 : (r ^ (2 + β)) ^ (1 / (2 + β)) = r := by
    rw [← Real.rpow_mul hr, mul_one_div_cancel h2β.ne', Real.rpow_one]
  have hmul2 : (2 + β) * ((1 + β) / (2 + β)) = 1 + β := by
    field_simp [h2β.ne']
  have hlhs2 : (r_star ^ (2 + β)) ^ ((1 + β) / (2 + β)) = r_star ^ (1 + β) := by
    rw [← Real.rpow_mul hr_star, hmul2]
  have hp_ne : r ^ (2 + β) ≠ r_star ^ (2 + β) := by
    intro heq
    apply hne
    rw [← hlhs1, heq]
    rw [← Real.rpow_mul hr_star, mul_one_div_cancel h2β.ne', Real.rpow_one]
  have hlt := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hw1 hw2
    (Real.rpow_nonneg hr (2 + β)) (Real.rpow_nonneg hr_star (2 + β)) hw_sum).mpr hp_ne
  rwa [hlhs1, hlhs2] at hlt

private lemma localNorm_add_smul_newtonDir_sq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x h : EuclideanSpace ℝ (Fin d)) (α : ℝ) :
    localNorm f x (h + α • newtonDir f x) ^ 2 =
      localNorm f x h ^ 2 + 2 * α * ⟪gradient f x, h⟫_ℝ +
        (α * localDualNorm f x (gradient f x)) ^ 2 := by
  rw [hf.localNorm_sq, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  have hHn : gradHessian f x (newtonDir f x) = gradient f x := hf.gradHessian_newtonDir x
  have hsym : ⟪gradHessian f x h, newtonDir f x⟫_ℝ = ⟪gradient f x, h⟫_ℝ := by
    rw [(hf.isPosDefCLM x).isSymmetric.apply_clm h (newtonDir f x), hHn, real_inner_comm]
  rw [← hf.localNorm_sq x h, hsym, hHn, hf.inner_gradient_newtonDir x]
  ring

private lemma inner_gradient_add_dual_mul_nonneg {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪gradient f x, y - x⟫_ℝ +
      localDualNorm f x (gradient f x) * localNorm f x (y - x) := by
  have h := hf.inner_le_localDualNorm_mul_localNorm x (-gradient f x) (y - x)
  rw [inner_neg_left, localDualNorm_neg] at h
  linarith

private lemma inner_gradient_add_dual_mul_pos_of_ne_damped {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {x y : EuclideanSpace ℝ (Fin d)} {α : ℝ} (hα : 0 < α)
    (hy : y ≠ x - α • newtonDir f x)
    (hr : localNorm f x (y - x) = α * localDualNorm f x (gradient f x)) :
    0 < ⟪gradient f x, y - x⟫_ℝ +
      localDualNorm f x (gradient f x) * localNorm f x (y - x) := by
  have hdisp_ne : (y - x) + α • newtonDir f x ≠ 0 := fun h0 ↦ hy <| by
    calc y = x + (y - x) := (add_sub_cancel x y).symm
      _ = x - α • newtonDir f x := by rw [eq_neg_of_add_eq_zero_left h0, sub_eq_add_neg]
  have hpos_sq : 0 < localNorm f x ((y - x) + α • newtonDir f x) ^ 2 :=
    sq_pos_of_pos ((hf.localNorm_pos_iff x).mpr hdisp_ne)
  rw [localNorm_add_smul_newtonDir_sq hf x (y - x) α, hr] at hpos_sq
  rw [hr]
  nlinarith

private lemma regTaylorModel_sub_regTaylorStep_ge {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (⟪gradient f x, y - x⟫_ℝ +
        localDualNorm f x (gradient f x) * localNorm f x (y - x)) +
      (1 / 2 : ℝ) * (localNorm f x (y - x) -
        rootStepsize f σ β x * localDualNorm f x (gradient f x)) ^ 2 ≤
      regTaylorModel f σ β x y - regTaylorModel f σ β x (regTaylorStep f σ β x) := by
  let α : ℝ := rootStepsize f σ β x
  let g : EuclideanSpace ℝ (Fin d) := gradient f x
  let G : ℝ := localDualNorm f x g
  let r : ℝ := localNorm f x (y - x)
  let r_star : ℝ := α * G
  have hα_pos : 0 < α := rootStepsize_pos f σ β x
  have hG_nonneg : 0 ≤ G := localDualNorm_nonneg f x g
  have hr_nonneg : 0 ≤ r := localNorm_nonneg f x (y - x)
  have hr_star_nonneg : 0 ≤ r_star := mul_nonneg hα_pos.le hG_nonneg
  have h1β : 0 < 1 + β := by linarith
  have h2β : 0 < 2 + β := by linarith
  have hroot : 1 - α - α ^ (1 + β) * σ * G ^ β = 0 := by
    simpa [stepsizePoly_def, α, g, G] using stepsizePoly_rootStepsize f hσ hβ x
  have hG_eq : G = r_star + σ * r_star ^ (1 + β) := by
    have hmulG : (1 - α - α ^ (1 + β) * σ * G ^ β) * G = 0 := by rw [hroot, zero_mul]
    have hG_pow : G ^ β * G = G ^ (1 + β) := by
      rw [mul_comm, mul_rpow_eq_rpow_one_add hG_nonneg h1β]
    have hr_pow : r_star ^ (1 + β) = α ^ (1 + β) * G ^ (1 + β) :=
      Real.mul_rpow hα_pos.le hG_nonneg
    calc G = α * G + σ * (α ^ (1 + β) * (G ^ β * G)) := by linarith
      _ = r_star + σ * r_star ^ (1 + β) := by rw [hG_pow, ← hr_pow]
  have hy_star_norm : localNorm f x (regTaylorStep f σ β x - x) = r_star :=
    localNorm_regTaylorStep_sub hf σ β x
  have hy_star_inner : ⟪g, regTaylorStep f σ β x - x⟫_ℝ = -G * r_star := by
    rw [regTaylorStep_def, sub_sub_cancel_left, inner_neg_right, inner_smul_right,
      hf.inner_gradient_newtonDir x]
    dsimp only [g, G, r_star]
    ring
  have hyoung : 0 ≤ σ * ((1 / (2 + β)) * r ^ (2 + β) +
      ((1 + β) / (2 + β)) * r_star ^ (2 + β) - r * r_star ^ (1 + β)) :=
    mul_nonneg hσ (sub_nonneg.mpr (rpow_young_nonneg hr_nonneg hr_star_nonneg hβ))
  have hr_self : r_star ^ (1 + β) * r_star = r_star ^ (2 + β) :=
    rpow_one_add_mul_self_eq hr_star_nonneg h2β
  rw [regTaylorModel_def, regTaylorModel_def, secondOrderTaylor_def, secondOrderTaylor_def,
    hy_star_norm]
  change (⟪g, y - x⟫_ℝ + G * r) + (1 / 2 : ℝ) * (r - r_star) ^ 2 ≤
    (f x + ⟪g, y - x⟫_ℝ + (1 / 2 : ℝ) * r ^ 2 + (σ / (2 + β)) * r ^ (2 + β)) -
      (f x + ⟪g, regTaylorStep f σ β x - x⟫_ℝ + (1 / 2 : ℝ) * r_star ^ 2 +
        (σ / (2 + β)) * r_star ^ (2 + β))
  rw [hy_star_inner, hG_eq]
  have hid :
      (f x + ⟪g, y - x⟫_ℝ + (1 / 2 : ℝ) * r ^ 2 + (σ / (2 + β)) * r ^ (2 + β)) -
        (f x + -(r_star + σ * r_star ^ (1 + β)) * r_star + (1 / 2 : ℝ) * r_star ^ 2 +
          (σ / (2 + β)) * r_star ^ (2 + β)) =
      (⟪g, y - x⟫_ℝ + (r_star + σ * r_star ^ (1 + β)) * r) +
        (1 / 2 : ℝ) * (r - r_star) ^ 2 +
        σ * ((1 / (2 + β)) * r ^ (2 + β) +
          ((1 + β) / (2 + β)) * r_star ^ (2 + β) - r * r_star ^ (1 + β)) := by
    have hsplit : (1 : ℝ) - 1 / (2 + β) = (1 + β) / (2 + β) := by
      field_simp [h2β.ne']
      ring
    have hexp : -(r_star + σ * r_star ^ (1 + β)) * r_star =
        -r_star ^ 2 - σ * (r_star ^ (1 + β) * r_star) := by ring
    rw [hexp, hr_self, ← hsplit]
    ring
  rw [hid]
  linarith

/-- Theorem 1: under `HasPosDefHessian f`, `0 ≤ σ`, and `0 ≤ β`,
`regTaylorStep f σ β x` globally minimizes `regTaylorModel f σ β x` on `Set.univ`. -/
theorem isMinOn_regTaylorModel_regTaylorStep {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (regTaylorModel f σ β x) Set.univ (regTaylorStep f σ β x) := by
  rw [isMinOn_iff]
  intro y _
  have hcs := inner_gradient_add_dual_mul_nonneg hf x y
  have hsq : 0 ≤ (1 / 2 : ℝ) * (localNorm f x (y - x) -
      rootStepsize f σ β x * localDualNorm f x (gradient f x)) ^ 2 := by positivity
  have hge := regTaylorModel_sub_regTaylorStep_ge hf hσ hβ x y
  linarith

/-- Evaluating `regTaylorModel f σ β x` at `regTaylorStep f σ β x` never exceeds `f x`. -/
theorem regTaylorModel_regTaylorStep_le_self {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    regTaylorModel f σ β x (regTaylorStep f σ β x) ≤ f x := by
  simpa using isMinOn_iff.mp (isMinOn_regTaylorModel_regTaylorStep hf hσ hβ x) x (mem_univ x)

/-- Strict global optimality of `regTaylorStep f σ β x` for `regTaylorModel f σ β x`: every
`y ≠ regTaylorStep f σ β x` has strictly larger regularized model value. -/
theorem regTaylorModel_lt_of_ne_regTaylorStep {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    {x y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ regTaylorStep f σ β x) :
    regTaylorModel f σ β x (regTaylorStep f σ β x) < regTaylorModel f σ β x y := by
  have hcs := inner_gradient_add_dual_mul_nonneg hf x y
  have hge := regTaylorModel_sub_regTaylorStep_ge hf hσ hβ x y
  by_cases hr : localNorm f x (y - x) =
      rootStepsize f σ β x * localDualNorm f x (gradient f x)
  · have hcs_pos := inner_gradient_add_dual_mul_pos_of_ne_damped hf
      (rootStepsize_pos f σ β x) (by rwa [← regTaylorStep_def]) hr
    have hsq0 : (localNorm f x (y - x) -
        rootStepsize f σ β x * localDualNorm f x (gradient f x)) ^ 2 = 0 := by
      rw [hr, sub_self]; ring
    linarith
  · have hsq_pos : 0 < (1 / 2 : ℝ) * (localNorm f x (y - x) -
        rootStepsize f σ β x * localDualNorm f x (gradient f x)) ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hr))
    linarith

/-- Unique global minimizer characterization (Theorem 1): `z` globally
minimizes `regTaylorModel f σ β x` on `Set.univ` if and only if `z = regTaylorStep f σ β x`. -/
theorem eq_regTaylorStep_iff_isMinOn_regTaylorModel {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (x z : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (regTaylorModel f σ β x) Set.univ z ↔ z = regTaylorStep f σ β x := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · by_contra hne
    have hlt := regTaylorModel_lt_of_ne_regTaylorStep hf hσ hβ hne
    have hle : regTaylorModel f σ β x z ≤ regTaylorModel f σ β x (regTaylorStep f σ β x) :=
      hz (mem_univ _)
    linarith
  · rintro rfl
    exact isMinOn_regTaylorModel_regTaylorStep hf hσ hβ x

/-- Trajectory-level equivalence (Theorem 1) between higher-order
local-norm regularized Taylor minimization and the Root Newton damped Newton recursion
`x (k + 1) = x k - α_k • newtonDir f (x k)`. -/
theorem forall_isMinOn_regTaylorModel_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    (∀ k, IsMinOn (regTaylorModel f σ β (x k)) Set.univ (x (k + 1))) ↔
      ∀ k, x (k + 1) = x k - rootStepsize f σ β (x k) • newtonDir f (x k) :=
  forall_congr' fun k ↦ eq_regTaylorStep_iff_isMinOn_regTaylorModel hf hσ hβ (x k) (x (k + 1))

end Equivalence

/-! ### Cubic specialization and AICN closed-form stepsize -/

section AICN

variable {d : ℕ}

/-- Closed-form Affine-Invariant Cubic Newton (AICN) stepsize
`2 / (1 + √(1 + 2 * σ * ‖gradient f x‖_x^*))`. -/
noncomputable def aicnStepsize (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 / (1 + Real.sqrt (1 + 2 * σ * localDualNorm f x (gradient f x)))

lemma aicnStepsize_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    aicnStepsize f σ x =
      2 / (1 + Real.sqrt (1 + 2 * σ * localDualNorm f x (gradient f x))) := by
  unfold aicnStepsize; rfl

/-- `aicnStepsize f σ x` is strictly positive whenever `0 ≤ σ`. -/
theorem aicnStepsize_pos (f : EuclideanSpace ℝ (Fin d) → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < aicnStepsize f σ x := by
  rw [aicnStepsize_def]
  have hrad : 0 < 1 + 2 * σ * localDualNorm f x (gradient f x) := by
    linarith [mul_nonneg hσ (localDualNorm_nonneg f x (gradient f x))]
  have hden : 0 < 1 + Real.sqrt (1 + 2 * σ * localDualNorm f x (gradient f x)) := by
    linarith [Real.sqrt_pos.mpr hrad]
  exact div_pos two_pos hden

/-- For `0 ≤ σ`, `aicnStepsize f σ x ≤ 1`. -/
theorem aicnStepsize_le_one (f : EuclideanSpace ℝ (Fin d) → ℝ) {σ : ℝ} (hσ : 0 ≤ σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    aicnStepsize f σ x ≤ 1 := by
  rw [aicnStepsize_def]
  have hrad : 1 ≤ 1 + 2 * σ * localDualNorm f x (gradient f x) := by
    linarith [mul_nonneg hσ (localDualNorm_nonneg f x (gradient f x))]
  have hsqrt : 1 ≤ Real.sqrt (1 + 2 * σ * localDualNorm f x (gradient f x)) := by
    simpa using Real.sqrt_le_sqrt hrad
  exact (div_le_one (by linarith)).mpr (by linarith)

@[simp]
theorem aicnStepsize_zero_sigma (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    aicnStepsize f 0 x = 1 := by
  simp [aicnStepsize_def]
  norm_num

/-- Equivalence between the rationalized AICN stepsize `2 / (1 + √(1 + 2 σ G))` and the
standard quadratic-formula expression `(-1 + √(1 + 2 σ G)) / (σ G)` when `0 < σ` and
`0 < localDualNorm f x (gradient f x)`. -/
theorem aicnStepsize_eq_rationalized (f : EuclideanSpace ℝ (Fin d) → ℝ) {σ : ℝ} (hσ : 0 < σ)
    {x : EuclideanSpace ℝ (Fin d)} (hG : 0 < localDualNorm f x (gradient f x)) :
    aicnStepsize f σ x =
      (-1 + Real.sqrt (1 + 2 * σ * localDualNorm f x (gradient f x))) /
        (σ * localDualNorm f x (gradient f x)) := by
  let G : ℝ := localDualNorm f x (gradient f x)
  let s : ℝ := Real.sqrt (1 + 2 * σ * G)
  have hc : 0 < σ * G := mul_pos hσ hG
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have h1s : 1 + s ≠ 0 := by linarith
  have hs_sq : s ^ 2 = 1 + 2 * σ * G := Real.sq_sqrt (by linarith)
  rw [aicnStepsize_def]
  change 2 / (1 + s) = (-1 + s) / (σ * G)
  rw [div_eq_div_iff h1s hc.ne']
  nlinarith

/-- `aicnStepsize f σ x` solves `stepsizePoly f (σ / 2) 1 x (aicnStepsize f σ x) = 0` for
`0 ≤ σ`, corresponding to the `(σ / 6) * ‖y - x‖_x ^ 3` cubic Taylor model. -/
theorem stepsizePoly_half_sigma_one_aicnStepsize (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) (x : EuclideanSpace ℝ (Fin d)) :
    stepsizePoly f (σ / 2) 1 x (aicnStepsize f σ x) = 0 := by
  let G : ℝ := localDualNorm f x (gradient f x)
  let s : ℝ := Real.sqrt (1 + 2 * σ * G)
  have hG : 0 ≤ G := localDualNorm_nonneg f x (gradient f x)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have h1s : 1 + s ≠ 0 := by linarith
  have hs_sq : s ^ 2 = 1 + 2 * σ * G := Real.sq_sqrt (by nlinarith)
  rw [stepsizePoly_def, aicnStepsize_def, show (1 + 1 : ℝ) = 2 by norm_num,
    Real.rpow_two, Real.rpow_one]
  change 1 - 2 / (1 + s) - (2 / (1 + s)) ^ 2 * (σ / 2) * G = 0
  field_simp [h1s]
  nlinarith

/-- `aicnStepsize f (2 * σ) x` solves `stepsizePoly f σ 1 x (aicnStepsize f (2 * σ) x) = 0` for
`0 ≤ σ`, corresponding to `regTaylorModel f σ 1 x` (`(σ / 3) * ‖y - x‖_x ^ 3`). -/
theorem stepsizePoly_one_aicnStepsize_two_mul (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) (x : EuclideanSpace ℝ (Fin d)) :
    stepsizePoly f σ 1 x (aicnStepsize f (2 * σ) x) = 0 := by
  have h := stepsizePoly_half_sigma_one_aicnStepsize f (mul_nonneg zero_le_two hσ) x
  rwa [show 2 * σ / 2 = σ by ring] at h

/-- Closed-form identity `rootStepsize f (σ / 2) 1 x = aicnStepsize f σ x` for `0 ≤ σ`, matching
the `(σ / 6) * ‖y - x‖_x ^ 3` cubic regularization of Hanzely et al. (2022). -/
theorem rootStepsize_half_sigma_one_eq_aicnStepsize (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) (x : EuclideanSpace ℝ (Fin d)) :
    rootStepsize f (σ / 2) 1 x = aicnStepsize f σ x :=
  (eq_rootStepsize_of_pos_of_stepsizePoly_eq_zero f (div_nonneg hσ zero_le_two) zero_le_one
    (aicnStepsize_pos f hσ x) (stepsizePoly_half_sigma_one_aicnStepsize f hσ x)).symm

/-- Closed-form identity `rootStepsize f σ 1 x = aicnStepsize f (2 * σ) x` for `0 ≤ σ`, giving
`rootStepsize f σ 1 x = 2 / (1 + √(1 + 4 * σ * ‖gradient f x‖_x^*))` for the `(σ / 3)` cubic
model `regTaylorModel f σ 1 x`. -/
theorem rootStepsize_one_eq_aicnStepsize_two_mul (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) (x : EuclideanSpace ℝ (Fin d)) :
    rootStepsize f σ 1 x = aicnStepsize f (2 * σ) x :=
  (eq_rootStepsize_of_pos_of_stepsizePoly_eq_zero f hσ zero_le_one
    (aicnStepsize_pos f (mul_nonneg zero_le_two hσ) x)
    (stepsizePoly_one_aicnStepsize_two_mul f hσ x)).symm

/-- Under `HasPosDefHessian f` and `0 ≤ σ`, the AICN step `x - aicnStepsize f σ x • newtonDir f x`
globally minimizes `regTaylorModel f (σ / 2) 1 x` (`Φ_x(y) + (σ / 6) * ‖y - x‖_x ^ 3`) on
`Set.univ`. -/
theorem isMinOn_regTaylorModel_half_sigma_one_aicn {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {σ : ℝ} (hσ : 0 ≤ σ) (x : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (regTaylorModel f (σ / 2) 1 x) Set.univ
      (x - aicnStepsize f σ x • newtonDir f x) := by
  rw [← rootStepsize_half_sigma_one_eq_aicnStepsize f hσ x, ← regTaylorStep_def]
  exact isMinOn_regTaylorModel_regTaylorStep hf (div_nonneg hσ zero_le_two) zero_le_one x

/-- Sharpness of the factor-of-`2` scaling: whenever `0 < σ` and
`0 < localDualNorm f x (gradient f x)`, `rootStepsize f σ 1 x < aicnStepsize f σ x`. -/
theorem rootStepsize_one_lt_aicnStepsize_of_pos (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {σ : ℝ} (hσ : 0 < σ) {x : EuclideanSpace ℝ (Fin d)}
    (hG : 0 < localDualNorm f x (gradient f x)) :
    rootStepsize f σ 1 x < aicnStepsize f σ x := by
  rw [rootStepsize_one_eq_aicnStepsize_two_mul f hσ.le x, aicnStepsize_def, aicnStepsize_def]
  have hc : 0 < σ * localDualNorm f x (gradient f x) := mul_pos hσ hG
  have hsqrt_lt : Real.sqrt (1 + 2 * σ * localDualNorm f x (gradient f x)) <
      Real.sqrt (1 + 2 * (2 * σ) * localDualNorm f x (gradient f x)) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hden_pos : 0 < 1 + Real.sqrt (1 + 2 * σ * localDualNorm f x (gradient f x)) := by
    linarith [Real.sqrt_nonneg (1 + 2 * σ * localDualNorm f x (gradient f x))]
  exact div_lt_div_of_pos_left two_pos hden_pos (by linarith)

/-- Sharpness of the radical coefficient `2` in `aicnStepsize_eq_rationalized`: whenever
`0 < σ` and `0 < localDualNorm f x (gradient f x)`, omitting the factor `2` inside the square
root strictly underestimates `aicnStepsize f σ x`. -/
theorem aicnStepsize_gt_unscaled_rationalized (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {σ : ℝ} (hσ : 0 < σ) {x : EuclideanSpace ℝ (Fin d)}
    (hG : 0 < localDualNorm f x (gradient f x)) :
    (-1 + Real.sqrt (1 + σ * localDualNorm f x (gradient f x))) /
        (σ * localDualNorm f x (gradient f x)) <
      aicnStepsize f σ x := by
  rw [aicnStepsize_eq_rationalized f hσ hG]
  have hc : 0 < σ * localDualNorm f x (gradient f x) := mul_pos hσ hG
  have hsqrt_lt : Real.sqrt (1 + σ * localDualNorm f x (gradient f x)) <
      Real.sqrt (1 + 2 * σ * localDualNorm f x (gradient f x)) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  exact div_lt_div_of_pos_right (by linarith) hc

/-- Concrete witness on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`) satisfying `HasPosDefHessian f`
and `gradient f x ≠ 0` for which `rootStepsize f 1 1 x < aicnStepsize f 1 x` and the unrescaled
step `x - aicnStepsize f 1 x • newtonDir f x` does not minimize `regTaylorModel f 1 1 x`. -/
theorem exists_hasPosDefHessian_rootStepsize_one_ne_aicnStepsize [NeZero d] :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      HasPosDefHessian f ∧
      gradient f x ≠ 0 ∧
      rootStepsize f 1 1 x < aicnStepsize f 1 x ∧
      ¬ IsMinOn (regTaylorModel f 1 1 x) Set.univ
          (x - aicnStepsize f 1 x • newtonDir f x) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  have hf : HasPosDefHessian f := hasPosDefHessian_half_norm_sq
  have hx_ne : x ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) i₀
    simp [x] at h0
  have hg : gradient f x = x := (gradHessian_half_norm_sq x).1
  have hg_ne : gradient f x ≠ 0 := by rwa [hg]
  have hG_pos : 0 < localDualNorm f x (gradient f x) :=
    (hf.localDualNorm_pos_iff x).mpr hg_ne
  have hlt : rootStepsize f 1 1 x < aicnStepsize f 1 x :=
    rootStepsize_one_lt_aicnStepsize_of_pos f zero_lt_one hG_pos
  refine ⟨f, x, hf, hg_ne, hlt, fun hmin ↦ ?_⟩
  have heq : x - aicnStepsize f 1 x • newtonDir f x = regTaylorStep f 1 1 x :=
    (eq_regTaylorStep_iff_isMinOn_regTaylorModel hf zero_le_one zero_le_one x _).mp hmin
  rw [regTaylorStep_def, sub_right_inj] at heq
  have hnd_ne : newtonDir f x ≠ 0 := by
    intro h0
    apply hg_ne
    rw [← hf.gradHessian_newtonDir x, h0, map_zero]
  have hα_eq : aicnStepsize f 1 x = rootStepsize f 1 1 x :=
    smul_left_injective ℝ hnd_ne heq
  exact hlt.ne' hα_eq

end AICN

/-! ### Simplified unbounded-stepsize regularization -/

section SimplifiedReg

variable {d : ℕ}

/-- Simplified higher-order regularized model obtained by majorizing the quadratic term
`(1 / 2) * ‖y - x‖_x ^ 2` via `β / (2 * (β + 2)) + (1 / (2 + β)) * ‖y - x‖_x ^ (2 + β)`. -/
noncomputable def simplifiedRegModel (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  f x + ⟪gradient f x, y - x⟫_ℝ + β / (2 * (β + 2)) +
    ((σ + 1) / (2 + β)) * localNorm f x (y - x) ^ (2 + β)

lemma simplifiedRegModel_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ β : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    simplifiedRegModel f σ β x y =
      f x + ⟪gradient f x, y - x⟫_ℝ + β / (2 * (β + 2)) +
        ((σ + 1) / (2 + β)) * localNorm f x (y - x) ^ (2 + β) := by
  unfold simplifiedRegModel; rfl

@[simp, grind =]
lemma simplifiedRegModel_self (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    simplifiedRegModel f σ β x x = f x + β / (2 * (β + 2)) := by
  rw [simplifiedRegModel_def, sub_self, inner_zero_right, add_zero, localNorm_zero]
  by_cases h : 2 + β = 0
  · simp [h]
  · rw [Real.zero_rpow h, mul_zero, add_zero]

/-- Pointwise majorization `regTaylorModel f σ β x y ≤ simplifiedRegModel f σ β x y` for `0 ≤ β`. -/
theorem regTaylorModel_le_simplifiedRegModel (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (x y : EuclideanSpace ℝ (Fin d)) :
    regTaylorModel f σ β x y ≤ simplifiedRegModel f σ β x y := by
  let r : ℝ := localNorm f x (y - x)
  have hr : 0 ≤ r := localNorm_nonneg f x (y - x)
  have hp : 0 < 2 + β := by linarith
  have hpoly := sum_rpow_le_const_add_rpow (d_P := 0)
    (a := fun _ ↦ (1 / 2 : ℝ)) (b := fun _ ↦ (2 : ℝ)) (p := 2 + β) (x := r) hp hr
    (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ ⟨by norm_num, by linarith⟩)
  simp only [zero_add, Finset.range_one, Finset.sum_singleton, Real.rpow_two] at hpoly
  have hquad : (1 / 2 : ℝ) * r ^ 2 ≤ β / (2 * (β + 2)) + (1 / (2 + β)) * r ^ (2 + β) := by
    calc (1 / 2 : ℝ) * r ^ 2
        ≤ (1 / (2 + β)) * ((1 / 2) * (2 + β - 2)) +
            ((1 / (2 + β)) * ((1 / 2) * 2)) * r ^ (2 + β) := hpoly
      _ = β / (2 * (β + 2)) + (1 / (2 + β)) * r ^ (2 + β) := by
          have h2β : β + 2 ≠ 0 := by linarith
          have h2β' : 2 + β ≠ 0 := by linarith
          field_simp [h2β, h2β']
          ring
  rw [regTaylorModel_def, secondOrderTaylor_def, simplifiedRegModel_def]
  have hcoef : ((σ + 1) / (2 + β)) * r ^ (2 + β) =
      (1 / (2 + β)) * r ^ (2 + β) + (σ / (2 + β)) * r ^ (2 + β) := by ring
  change f x + ⟪gradient f x, y - x⟫_ℝ + (1 / 2 : ℝ) * r ^ 2 +
      (σ / (2 + β)) * r ^ (2 + β) ≤
    f x + ⟪gradient f x, y - x⟫_ℝ + β / (2 * (β + 2)) +
      ((σ + 1) / (2 + β)) * r ^ (2 + β)
  rw [hcoef]
  linarith

/-- Unbounded closed-form Newton stepsize
`(1 / ((σ + 1) * ‖gradient f x‖_x^* ^ β)) ^ (1 / (1 + β))` minimizing `simplifiedRegModel`. -/
noncomputable def unboundedStepsize (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / ((σ + 1) * localDualNorm f x (gradient f x) ^ β)) ^ (1 / (1 + β))

lemma unboundedStepsize_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    unboundedStepsize f σ β x =
      (1 / ((σ + 1) * localDualNorm f x (gradient f x) ^ β)) ^ (1 / (1 + β)) := by
  unfold unboundedStepsize; rfl

/-- Single Newton update `x - unboundedStepsize f σ β x • newtonDir f x` associated with
`simplifiedRegModel`. -/
noncomputable def unboundedStep (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - unboundedStepsize f σ β x • newtonDir f x

lemma unboundedStep_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (σ β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    unboundedStep f σ β x = x - unboundedStepsize f σ β x • newtonDir f x := by
  unfold unboundedStep; rfl

/-- Strict positivity of `unboundedStepsize f σ β x` when `0 ≤ σ`, `0 ≤ β`, and
`0 < localDualNorm f x (gradient f x)`. -/
theorem unboundedStepsize_pos (f : EuclideanSpace ℝ (Fin d) → ℝ) {σ β : ℝ} (hσ : 0 ≤ σ)
    (hβ : 0 ≤ β) {x : EuclideanSpace ℝ (Fin d)} (hG : 0 < localDualNorm f x (gradient f x)) :
    0 < unboundedStepsize f σ β x := by
  rw [unboundedStepsize_def]
  have hden : 0 < (σ + 1) * localDualNorm f x (gradient f x) ^ β :=
    mul_pos (by linarith) (Real.rpow_pos_of_pos hG β)
  let b : ℝ := 1 / ((σ + 1) * localDualNorm f x (gradient f x) ^ β)
  have hb : 0 < b := one_div_pos.mpr hden
  have he : 0 ≤ 1 / (1 + β) := div_nonneg zero_le_one (by linarith)
  change 0 < b ^ (1 / (1 + β))
  rcases le_or_gt 1 b with hb1 | hb1
  · exact lt_of_lt_of_le zero_lt_one (Real.one_le_rpow hb1 he)
  · have hb_inv : 1 ≤ b⁻¹ := (one_le_inv₀ hb).mpr hb1.le
    have hpos_inv : 0 < (b⁻¹) ^ (1 / (1 + β)) :=
      lt_of_lt_of_le zero_lt_one (Real.one_le_rpow hb_inv he)
    rw [← inv_inv b, Real.inv_rpow (inv_nonneg.mpr hb.le)]
    exact inv_pos.mpr hpos_inv

/-- Exact power identity
`unboundedStepsize f σ β x ^ (1 + β) * (σ + 1) * ‖gradient f x‖_x^* ^ β = 1`
for `0 ≤ σ`, `0 ≤ β`, and `0 < localDualNorm f x (gradient f x)`. -/
theorem unboundedStepsize_rpow_mul_eq_one (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β) {x : EuclideanSpace ℝ (Fin d)}
    (hG : 0 < localDualNorm f x (gradient f x)) :
    unboundedStepsize f σ β x ^ (1 + β) * (σ + 1) *
        localDualNorm f x (gradient f x) ^ β = 1 := by
  let D : ℝ := (σ + 1) * localDualNorm f x (gradient f x) ^ β
  have hD : 0 < D := mul_pos (by linarith) (Real.rpow_pos_of_pos hG β)
  have h1β : 1 + β ≠ 0 := by linarith
  rw [unboundedStepsize_def]
  change ((1 / D) ^ (1 / (1 + β))) ^ (1 + β) * (σ + 1) *
    localDualNorm f x (gradient f x) ^ β = 1
  rw [← Real.rpow_mul (one_div_nonneg.mpr hD.le), one_div_mul_cancel h1β, Real.rpow_one,
    mul_assoc]
  exact one_div_mul_cancel hD.ne'

/-- For `0 ≤ σ`, `0 ≤ β`, and `0 < localDualNorm f x (gradient f x)`, `unboundedStepsize f σ β x`
is the unique positive root of `1 - α ^ (1 + β) * (σ + 1) * ‖gradient f x‖_x^* ^ β = 0`. -/
theorem existsUnique_pos_root_unboundedStepsize (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β) {x : EuclideanSpace ℝ (Fin d)}
    (hG : 0 < localDualNorm f x (gradient f x)) :
    (0 < unboundedStepsize f σ β x ∧
        1 - unboundedStepsize f σ β x ^ (1 + β) * (σ + 1) *
          localDualNorm f x (gradient f x) ^ β = 0) ∧
      ∀ α : ℝ, 0 < α →
        1 - α ^ (1 + β) * (σ + 1) * localDualNorm f x (gradient f x) ^ β = 0 →
        α = unboundedStepsize f σ β x := by
  refine ⟨⟨unboundedStepsize_pos f hσ hβ hG, ?_⟩, fun α hα hroot ↦ ?_⟩
  · rw [unboundedStepsize_rpow_mul_eq_one f hσ hβ hG, sub_self]
  · let D : ℝ := (σ + 1) * localDualNorm f x (gradient f x) ^ β
    have hD : 0 < D := mul_pos (by linarith) (Real.rpow_pos_of_pos hG β)
    have h1β : 1 + β ≠ 0 := by linarith
    have hmul : α ^ (1 + β) * D = 1 := by
      dsimp only [D]
      linarith
    have hpow_eq : α ^ (1 + β) = 1 / D := (eq_div_iff hD.ne').mpr hmul
    calc α = (α ^ (1 + β)) ^ (1 / (1 + β)) := by
          rw [← Real.rpow_mul hα.le, mul_one_div_cancel h1β, Real.rpow_one]
      _ = (1 / D) ^ (1 / (1 + β)) := by rw [hpow_eq]
      _ = unboundedStepsize f σ β x := rfl

/-- Local-norm displacement identity for `unboundedStep` when `0 ≤ σ`, `0 ≤ β`, and
`0 < localDualNorm f x (gradient f x)`. -/
theorem localNorm_unboundedStep_sub {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasPosDefHessian f)
    {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β) {x : EuclideanSpace ℝ (Fin d)}
    (hG : 0 < localDualNorm f x (gradient f x)) :
    localNorm f x (unboundedStep f σ β x - x) =
      unboundedStepsize f σ β x * localDualNorm f x (gradient f x) := by
  rw [unboundedStep_def]
  exact localNorm_dampedNewton_sub hf x (unboundedStepsize_pos f hσ hβ hG).le

private lemma simplifiedRegModel_sub_unboundedStep_eq {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    {x : EuclideanSpace ℝ (Fin d)} (hG : 0 < localDualNorm f x (gradient f x))
    (y : EuclideanSpace ℝ (Fin d)) :
    simplifiedRegModel f σ β x y - simplifiedRegModel f σ β x (unboundedStep f σ β x) =
      (⟪gradient f x, y - x⟫_ℝ +
          localDualNorm f x (gradient f x) * localNorm f x (y - x)) +
        (σ + 1) * ((1 / (2 + β)) * localNorm f x (y - x) ^ (2 + β) +
          ((1 + β) / (2 + β)) *
            (unboundedStepsize f σ β x * localDualNorm f x (gradient f x)) ^ (2 + β) -
          localNorm f x (y - x) *
            (unboundedStepsize f σ β x * localDualNorm f x (gradient f x)) ^ (1 + β)) := by
  let α : ℝ := unboundedStepsize f σ β x
  let g : EuclideanSpace ℝ (Fin d) := gradient f x
  let G : ℝ := localDualNorm f x g
  let r : ℝ := localNorm f x (y - x)
  let r_star : ℝ := α * G
  have hα_pos : 0 < α := unboundedStepsize_pos f hσ hβ hG
  have hr_star_pos : 0 < r_star := mul_pos hα_pos hG
  have h1β : 0 < 1 + β := by linarith
  have h2β : 0 < 2 + β := by linarith
  have hroot : α ^ (1 + β) * (σ + 1) * G ^ β = 1 :=
    unboundedStepsize_rpow_mul_eq_one f hσ hβ hG
  have hG_eq : G = (σ + 1) * r_star ^ (1 + β) := by
    have hr_pow : r_star ^ (1 + β) = α ^ (1 + β) * G ^ (1 + β) :=
      Real.mul_rpow hα_pos.le hG.le
    have hG_pow : G ^ (1 + β) = G ^ β * G := by
      rw [mul_comm, mul_rpow_eq_rpow_one_add hG.le h1β]
    calc G = (α ^ (1 + β) * (σ + 1) * G ^ β) * G := by rw [hroot, one_mul]
      _ = (σ + 1) * (α ^ (1 + β) * (G ^ β * G)) := by ring
      _ = (σ + 1) * r_star ^ (1 + β) := by rw [← hG_pow, hr_pow]
  have hy_star_norm : localNorm f x (unboundedStep f σ β x - x) = r_star :=
    localNorm_unboundedStep_sub hf hσ hβ hG
  have hy_star_inner : ⟪g, unboundedStep f σ β x - x⟫_ℝ = -G * r_star := by
    rw [unboundedStep_def, sub_sub_cancel_left, inner_neg_right, inner_smul_right,
      hf.inner_gradient_newtonDir x]
    dsimp only [g, G, r_star]
    ring
  have hr_self : r_star ^ (1 + β) * r_star = r_star ^ (2 + β) :=
    rpow_one_add_mul_self_eq hr_star_pos.le h2β
  have hsplit : (1 : ℝ) - 1 / (2 + β) = (1 + β) / (2 + β) := by
    field_simp [h2β.ne']
    ring
  rw [simplifiedRegModel_def, simplifiedRegModel_def, hy_star_norm]
  change (f x + ⟪g, y - x⟫_ℝ + β / (2 * (β + 2)) + ((σ + 1) / (2 + β)) * r ^ (2 + β)) -
      (f x + ⟪g, unboundedStep f σ β x - x⟫_ℝ + β / (2 * (β + 2)) +
        ((σ + 1) / (2 + β)) * r_star ^ (2 + β)) =
    (⟪g, y - x⟫_ℝ + G * r) +
      (σ + 1) * ((1 / (2 + β)) * r ^ (2 + β) +
        ((1 + β) / (2 + β)) * r_star ^ (2 + β) - r * r_star ^ (1 + β))
  rw [hy_star_inner, hG_eq, ← hsplit]
  have hexp : -((σ + 1) * r_star ^ (1 + β)) * r_star =
      -(σ + 1) * (r_star ^ (1 + β) * r_star) := by ring
  rw [hexp, hr_self]
  ring

/-- Under `HasPosDefHessian f`, `0 ≤ σ`, `0 ≤ β`, and `0 < localDualNorm f x (gradient f x)`,
`unboundedStep f σ β x` globally minimizes `simplifiedRegModel f σ β x` on `Set.univ`. -/
theorem isMinOn_simplifiedRegModel_unboundedStep {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    {x : EuclideanSpace ℝ (Fin d)} (hG : 0 < localDualNorm f x (gradient f x)) :
    IsMinOn (simplifiedRegModel f σ β x) Set.univ (unboundedStep f σ β x) := by
  rw [isMinOn_iff]
  intro y _
  have hcs := inner_gradient_add_dual_mul_nonneg hf x y
  have hr : 0 ≤ localNorm f x (y - x) := localNorm_nonneg f x (y - x)
  have hr_star : 0 ≤ unboundedStepsize f σ β x * localDualNorm f x (gradient f x) :=
    mul_nonneg (unboundedStepsize_pos f hσ hβ hG).le hG.le
  have hyoung : 0 ≤ (σ + 1) * ((1 / (2 + β)) * localNorm f x (y - x) ^ (2 + β) +
      ((1 + β) / (2 + β)) *
        (unboundedStepsize f σ β x * localDualNorm f x (gradient f x)) ^ (2 + β) -
      localNorm f x (y - x) *
        (unboundedStepsize f σ β x * localDualNorm f x (gradient f x)) ^ (1 + β)) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr (rpow_young_nonneg hr hr_star hβ))
  have hid := simplifiedRegModel_sub_unboundedStep_eq hf hσ hβ hG y
  linarith

/-- Strict global optimality of `unboundedStep f σ β x` for `simplifiedRegModel f σ β x`: every
`y ≠ unboundedStep f σ β x` has strictly larger simplified model value. -/
theorem simplifiedRegModel_lt_of_ne_unboundedStep {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    {x y : EuclideanSpace ℝ (Fin d)} (hG : 0 < localDualNorm f x (gradient f x))
    (hy : y ≠ unboundedStep f σ β x) :
    simplifiedRegModel f σ β x (unboundedStep f σ β x) < simplifiedRegModel f σ β x y := by
  have hcs := inner_gradient_add_dual_mul_nonneg hf x y
  have hid := simplifiedRegModel_sub_unboundedStep_eq hf hσ hβ hG y
  have hr : 0 ≤ localNorm f x (y - x) := localNorm_nonneg f x (y - x)
  have hα : 0 < unboundedStepsize f σ β x := unboundedStepsize_pos f hσ hβ hG
  have hr_star : 0 ≤ unboundedStepsize f σ β x * localDualNorm f x (gradient f x) :=
    mul_nonneg hα.le hG.le
  by_cases hreq : localNorm f x (y - x) =
      unboundedStepsize f σ β x * localDualNorm f x (gradient f x)
  · have hcs_pos := inner_gradient_add_dual_mul_pos_of_ne_damped hf hα
      (by rwa [← unboundedStep_def]) hreq
    have hyoung : 0 ≤ (σ + 1) * ((1 / (2 + β)) * localNorm f x (y - x) ^ (2 + β) +
        ((1 + β) / (2 + β)) *
          (unboundedStepsize f σ β x * localDualNorm f x (gradient f x)) ^ (2 + β) -
        localNorm f x (y - x) *
          (unboundedStepsize f σ β x * localDualNorm f x (gradient f x)) ^ (1 + β)) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr (rpow_young_nonneg hr hr_star hβ))
    linarith
  · have hyoung_pos : 0 < (σ + 1) * ((1 / (2 + β)) * localNorm f x (y - x) ^ (2 + β) +
        ((1 + β) / (2 + β)) *
          (unboundedStepsize f σ β x * localDualNorm f x (gradient f x)) ^ (2 + β) -
        localNorm f x (y - x) *
          (unboundedStepsize f σ β x * localDualNorm f x (gradient f x)) ^ (1 + β)) :=
      mul_pos (by linarith) (sub_pos.mpr (rpow_young_lt_of_ne hr hr_star hβ hreq))
    linarith

/-- Unique global minimizer characterization for `simplifiedRegModel`: `z` globally minimizes
`simplifiedRegModel f σ β x` on `Set.univ` if and only if `z = unboundedStep f σ β x`. -/
theorem eq_unboundedStep_iff_isMinOn_simplifiedRegModel {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    {x : EuclideanSpace ℝ (Fin d)} (hG : 0 < localDualNorm f x (gradient f x))
    (z : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (simplifiedRegModel f σ β x) Set.univ z ↔ z = unboundedStep f σ β x := by
  refine ⟨fun hz ↦ ?_, ?_⟩
  · by_contra hne
    have hlt := simplifiedRegModel_lt_of_ne_unboundedStep hf hσ hβ hG hne
    have hle : simplifiedRegModel f σ β x z ≤
        simplifiedRegModel f σ β x (unboundedStep f σ β x) :=
      hz (mem_univ _)
    linarith
  · rintro rfl
    exact isMinOn_simplifiedRegModel_unboundedStep hf hσ hβ hG

/-- Constant-deterioration upper bound at `unboundedStep`:
`simplifiedRegModel f σ β x (unboundedStep f σ β x) ≤ f x + β / (2 * (β + 2))`. -/
theorem simplifiedRegModel_unboundedStep_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    {x : EuclideanSpace ℝ (Fin d)} (hG : 0 < localDualNorm f x (gradient f x)) :
    simplifiedRegModel f σ β x (unboundedStep f σ β x) ≤ f x + β / (2 * (β + 2)) := by
  simpa using isMinOn_iff.mp (isMinOn_simplifiedRegModel_unboundedStep hf hσ hβ hG) x
    (mem_univ x)

/-- Combined majorization and constant-deterioration bound at `unboundedStep`:
`regTaylorModel f σ β x (unboundedStep f σ β x) ≤ f x + β / (2 * (β + 2))` via
`simplifiedRegModel`. -/
theorem regTaylorModel_unboundedStep_le {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : HasPosDefHessian f) {σ β : ℝ} (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    {x : EuclideanSpace ℝ (Fin d)} (hG : 0 < localDualNorm f x (gradient f x)) :
    regTaylorModel f σ β x (unboundedStep f σ β x) ≤ f x + β / (2 * (β + 2)) :=
  (regTaylorModel_le_simplifiedRegModel f σ hβ x (unboundedStep f σ β x)).trans
    (simplifiedRegModel_unboundedStep_le hf hσ hβ hG)

end SimplifiedReg

end Papers.arxiv_2405_18926
