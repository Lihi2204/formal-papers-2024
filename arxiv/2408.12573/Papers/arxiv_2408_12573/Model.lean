/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Hugo Pereira Rodrigues, Maria
   Fantinatti, Tiago Roux Oliveira, Wilton dos Santos Freitas, "Population Control of Giardia
   lamblia", arXiv:2408.12573 (v1), https://arxiv.org/abs/2408.12573v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Population and Mutation Model of *Giardia lamblia*

This module formalizes the nonlinear uncertain dynamical model, first-order norm observer,
and output-feedback metronidazole dosage control law from Sections 2–4 of
`arXiv:2408.12573v1` (*Population Control of Giardia lamblia*).

## Main declarations

* `Papers.arxiv_2408_12573.PlantParams`: biological parameters `(r₀, K, βₘ, wₘ, σ, βd)` of the
  *G. lamblia* growth and drug-resistance mutation ODEs (`eq:dotX1`–`eq:r`).
* `Papers.arxiv_2408_12573.stateVec`: canonical 2-dimensional state vector
  `x(t) = [x₁(t), x₂(t)]ᵀ ∈ EuclideanSpace ℝ (Fin 2)`.
* `Papers.arxiv_2408_12573.growthRate`, `plantDrift₁`, `plantDrift₂`, `IsPlantSolution`:
  time-varying growth rate `r(t)` (`eq:r`) and two-state ODE system (`eq:dotX1`–`eq:y`).
* `Papers.arxiv_2408_12573.ObserverParams`, `ObserverParams.ValidFor`, `IsNormObserver`,
  `observerTransient`: first-order approximation filter / norm observer (`eq:hatX2_1`–`eq:hatX2_2`)
  and transient decay envelope `π(t)` (`eq:dotAbsX4`).
* `Papers.arxiv_2408_12573.ControlParams`, `ControlParams.ValidFor`, `controlLaw`,
  `ControlParams.decayRate`, `IsClosedLoop`: robust output-feedback metronidazole dosage law
  (`eq:increaseDosage`) satisfying the nonnegativity requirement `(A3)`.

## Source correspondence

* `IFAC2023_giardia_arxiv.tex:80-93` (`eq:dotX1`–`eq:r`): `PlantParams`, `growthRate`,
  `plantDrift₁`, `plantDrift₂`, `IsPlantSolution`, `stateVec`.
* `IFAC2023_giardia_arxiv.tex:96-109` (`(A1)`–`(A3)`): `ObserverParams.ValidFor`,
  `ControlParams.ValidFor`, `controlLaw_nonneg`.
* `IFAC2023_giardia_arxiv.tex:118-127, 168` (`eq:hatX2_1`–`eq:hatX2_2`, `eq:dotAbsX4`):
  `ObserverParams`, `IsNormObserver`, `observerTransient`.
* `IFAC2023_giardia_arxiv.tex:183-191, 217` (`eq:increaseDosage`): `ControlParams`,
  `controlLaw`, `ControlParams.decayRate`, `IsClosedLoop`.

## Formalization Notes

* In `IFAC2023_giardia_arxiv.tex:186` (`eq:increaseDosage`), the lower bound parameter
  `\underline{\beta}_d` is stated only as `\underline{\beta}_d < \beta_d`; `0 < \underline{\beta}_d`
  is recorded explicitly in `ControlParams.hbetaUnderd_pos` so that `(A3)` (`u(t) ≥ 0`) and
  `\beta_d u(t) ≥ \underline{\beta}_d u(t)` hold unconditionally.
-/

public section

open Set

namespace Papers.arxiv_2408_12573

/-- Positive biological parameters of the *Giardia lamblia* population and drug-resistance
mutation model (`eq:dotX1`–`eq:r`). -/
@[ext]
structure PlantParams where
  /-- Natural growth rate `r₀ > 0` in the absence of mutation and metronidazole. -/
  r₀ : ℝ
  /-- Environmental carrying capacity `K > 0` (`Cells/ml`). -/
  K : ℝ
  /-- Mutation-induced drug resistance rate `βₘ > 0`. -/
  βₘ : ℝ
  /-- Mutation Gaussian width parameter `wₘ > 0`. -/
  wₘ : ℝ
  /-- Mutation sensitivity parameter `σ ≠ 0`. -/
  σ : ℝ
  /-- Metronidazole drug efficiency constant `βd > 0`. -/
  βd : ℝ
  /-- Positivity of the natural growth rate. -/
  hr₀ : 0 < r₀
  /-- Positivity of the carrying capacity. -/
  hK : 0 < K
  /-- Positivity of the resistance rate. -/
  hβₘ : 0 < βₘ
  /-- Positivity of the mutation width parameter. -/
  hwₘ : 0 < wₘ
  /-- Non-vanishing of the mutation sensitivity parameter. -/
  hσ : σ ≠ 0
  /-- Positivity of the drug efficiency constant. -/
  hβd : 0 < βd

/-- Positivity of `σ²` for `PlantParams`. -/
theorem PlantParams.hσ_sq_pos (p : PlantParams) : 0 < p.σ ^ 2 :=
  sq_pos_of_ne_zero p.hσ

/-- Positivity of `σ² * βₘ` for `PlantParams`. -/
theorem PlantParams.hσ_sq_βₘ_pos (p : PlantParams) : 0 < p.σ ^ 2 * p.βₘ :=
  mul_pos p.hσ_sq_pos p.hβₘ

/-- Positivity of `√wₘ` for `PlantParams`. -/
theorem PlantParams.hsqrt_wₘ_pos (p : PlantParams) : 0 < Real.sqrt p.wₘ :=
  Real.sqrt_pos.mpr p.hwₘ

/-- Canonical two-dimensional state vector
`x = [x₁, x₂]ᵀ ∈ EuclideanSpace ℝ (Fin 2)` (`eq:dotX1`). -/
@[expose]
noncomputable def stateVec (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₁, x₂]

theorem stateVec_def (x₁ x₂ : ℝ) :
    stateVec x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := rfl

@[simp]
theorem stateVec_apply_zero (x₁ x₂ : ℝ) : stateVec x₁ x₂ 0 = x₁ := rfl

@[simp]
theorem stateVec_apply_one (x₁ x₂ : ℝ) : stateVec x₁ x₂ 1 = x₂ := rfl

/-- The Euclidean norm of `stateVec x₁ x₂` is bounded by `|x₁| + |x₂|`. -/
theorem norm_stateVec_le_add (x₁ x₂ : ℝ) : ‖stateVec x₁ x₂‖ ≤ |x₁| + |x₂| := by
  have h1 : ‖stateVec x₁ x₂‖ = ‖WithLp.toLp 2 (![x₁, x₂] : Fin 2 → ℝ)‖ := rfl
  rw [h1, PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs]
  have hsq : |x₁| ^ 2 + |x₂| ^ 2 ≤ (|x₁| + |x₂|) ^ 2 := by
    have : 0 ≤ 2 * |x₁| * |x₂| := by positivity
    nlinarith
  calc
    Real.sqrt (|x₁| ^ 2 + |x₂| ^ 2) ≤ Real.sqrt ((|x₁| + |x₂|) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = |x₁| + |x₂| := Real.sqrt_sq (by positivity)

/-- Componentwise bound `|x₁| ≤ ‖stateVec x₁ x₂‖`. -/
theorem abs_fst_le_norm_stateVec (x₁ x₂ : ℝ) : |x₁| ≤ ‖stateVec x₁ x₂‖ := by
  simpa only [stateVec_apply_zero, Real.norm_eq_abs] using
    PiLp.norm_apply_le (stateVec x₁ x₂) 0

/-- Componentwise bound `|x₂| ≤ ‖stateVec x₁ x₂‖`. -/
theorem abs_snd_le_norm_stateVec (x₁ x₂ : ℝ) : |x₂| ≤ ‖stateVec x₁ x₂‖ := by
  simpa only [stateVec_apply_one, Real.norm_eq_abs] using
    PiLp.norm_apply_le (stateVec x₁ x₂) 1

/-- Time-varying growth rate `r(t)` of the *Giardia lamblia* population (`eq:r`). -/
@[expose]
noncomputable def growthRate (p : PlantParams) (x₁ x₂ u : ℝ) : ℝ :=
  p.r₀ * (x₁ / p.K) + p.βₘ * x₂ * Real.exp (-(x₂ ^ 2 / p.wₘ)) - p.βd * u

theorem growthRate_def (p : PlantParams) (x₁ x₂ u : ℝ) :
    growthRate p x₁ x₂ u =
      p.r₀ * (x₁ / p.K) + p.βₘ * x₂ * Real.exp (-(x₂ ^ 2 / p.wₘ)) - p.βd * u := rfl

@[simp]
theorem growthRate_apply (p : PlantParams) (x₁ x₂ u : ℝ) :
    growthRate p x₁ x₂ u =
      p.r₀ * (x₁ / p.K) + p.βₘ * x₂ * Real.exp (-(x₂ ^ 2 / p.wₘ)) - p.βd * u := rfl

/-- Vector field component for the trophozoite population `x₁` (`eq:dotX1`). -/
@[expose]
noncomputable def plantDrift₁ (p : PlantParams) (x₁ x₂ u : ℝ) : ℝ :=
  growthRate p x₁ x₂ u * x₁ * (1 - x₁ / p.K)

theorem plantDrift₁_def (p : PlantParams) (x₁ x₂ u : ℝ) :
    plantDrift₁ p x₁ x₂ u = growthRate p x₁ x₂ u * x₁ * (1 - x₁ / p.K) := rfl

@[simp]
theorem plantDrift₁_apply (p : PlantParams) (x₁ x₂ u : ℝ) :
    plantDrift₁ p x₁ x₂ u = growthRate p x₁ x₂ u * x₁ * (1 - x₁ / p.K) := rfl

/-- Vector field component for the drug-resistance mutation state `x₂` (`eq:dotX2`). -/
@[expose]
noncomputable def plantDrift₂ (p : PlantParams) (x₁ x₂ : ℝ) : ℝ :=
  -(p.σ ^ 2 * p.βₘ) * x₂ +
    p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / Real.sqrt 2 *
      Real.exp (-(x₂ ^ 2 / p.wₘ)) * (x₁ / p.K)

theorem plantDrift₂_def (p : PlantParams) (x₁ x₂ : ℝ) :
    plantDrift₂ p x₁ x₂ =
      -(p.σ ^ 2 * p.βₘ) * x₂ +
        p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / Real.sqrt 2 *
          Real.exp (-(x₂ ^ 2 / p.wₘ)) * (x₁ / p.K) := rfl

@[simp]
theorem plantDrift₂_apply (p : PlantParams) (x₁ x₂ : ℝ) :
    plantDrift₂ p x₁ x₂ =
      -(p.σ ^ 2 * p.βₘ) * x₂ +
        p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / Real.sqrt 2 *
          Real.exp (-(x₂ ^ 2 / p.wₘ)) * (x₁ / p.K) := rfl

/-- A trajectory `(x₁, x₂)` driven by a continuous drug dosage input `u` on `[0, ∞)`
satisfies the *Giardia lamblia* population and mutation dynamics (`eq:dotX1`–`eq:r`), with
measured output `y(t) = x₁(t)` (`eq:y`). -/
def IsPlantSolution (p : PlantParams) (x₁ x₂ u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Ici 0) ∧
  (∀ t ∈ Ici (0 : ℝ), HasDerivAt x₁ (plantDrift₁ p (x₁ t) (x₂ t) (u t)) t) ∧
  (∀ t ∈ Ici (0 : ℝ), HasDerivAt x₂ (plantDrift₂ p (x₁ t) (x₂ t)) t)

theorem isPlantSolution_iff (p : PlantParams) (x₁ x₂ u : ℝ → ℝ) :
    IsPlantSolution p x₁ x₂ u ↔
      ContinuousOn u (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt x₁ (plantDrift₁ p (x₁ t) (x₂ t) (u t)) t) ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt x₂ (plantDrift₂ p (x₁ t) (x₂ t)) t) := Iff.rfl

theorem IsPlantSolution.continuousOn_u {p : PlantParams} {x₁ x₂ u : ℝ → ℝ}
    (h : IsPlantSolution p x₁ x₂ u) : ContinuousOn u (Ici 0) := h.1

theorem IsPlantSolution.hasDerivAt_x₁ {p : PlantParams} {x₁ x₂ u : ℝ → ℝ}
    (h : IsPlantSolution p x₁ x₂ u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivAt x₁ (plantDrift₁ p (x₁ t) (x₂ t) (u t)) t := h.2.1 t ht

theorem IsPlantSolution.hasDerivAt_x₂ {p : PlantParams} {x₁ x₂ u : ℝ → ℝ}
    (h : IsPlantSolution p x₁ x₂ u) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivAt x₂ (plantDrift₂ p (x₁ t) (x₂ t)) t := h.2.2 t ht

/-- Parameters `(λ, γ)` of the first-order approximation filter / norm observer (`eq:hatX2_1`). -/
@[ext]
structure ObserverParams where
  /-- Observer exponential decay rate `λ > 0`. -/
  lam : ℝ
  /-- Observer input gain `γ > 0`. -/
  gamma : ℝ
  /-- Positivity of `λ`. -/
  hlam_pos : 0 < lam
  /-- Positivity of `γ`. -/
  hgamma_pos : 0 < gamma

/-- Parametric uncertainty admissibility conditions (`(A1)`, line 121) for the norm observer:
`0 < λ < σ² βₘ` and `σ² βₘ √wₘ / (K √2) < γ`. -/
def ObserverParams.ValidFor (obs : ObserverParams) (p : PlantParams) : Prop :=
  obs.lam < p.σ ^ 2 * p.βₘ ∧
  p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / (p.K * Real.sqrt 2) < obs.gamma

@[simp]
theorem ObserverParams.validFor_iff (obs : ObserverParams) (p : PlantParams) :
    obs.ValidFor p ↔
      obs.lam < p.σ ^ 2 * p.βₘ ∧
      p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / (p.K * Real.sqrt 2) < obs.gamma := Iff.rfl

theorem ObserverParams.ValidFor.lam_lt {obs : ObserverParams} {p : PlantParams}
    (h : obs.ValidFor p) : obs.lam < p.σ ^ 2 * p.βₘ := h.1

theorem ObserverParams.ValidFor.gamma_gt {obs : ObserverParams} {p : PlantParams}
    (h : obs.ValidFor p) :
    p.σ ^ 2 * p.βₘ * Real.sqrt p.wₘ / (p.K * Real.sqrt 2) < obs.gamma := h.2

/-- First-order norm observer ODE `d/dt x̂₂(t) = -λ x̂₂(t) + γ |y(t)|` on `[0, ∞)`
(`eq:hatX2_1`). -/
def IsNormObserver (obs : ObserverParams) (y xhat₂ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ), HasDerivAt xhat₂ (-obs.lam * xhat₂ t + obs.gamma * |y t|) t

@[simp]
theorem isNormObserver_iff (obs : ObserverParams) (y xhat₂ : ℝ → ℝ) :
    IsNormObserver obs y xhat₂ ↔
      ∀ t ∈ Ici (0 : ℝ), HasDerivAt xhat₂ (-obs.lam * xhat₂ t + obs.gamma * |y t|) t := Iff.rfl

theorem IsNormObserver.hasDerivAt {obs : ObserverParams} {y xhat₂ : ℝ → ℝ}
    (h : IsNormObserver obs y xhat₂) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivAt xhat₂ (-obs.lam * xhat₂ t + obs.gamma * |y t|) t := h t ht

/-- Exponentially decaying initial-condition transient `π(t) = e^{-λ t}(|x₂(0)| + |x̂₂(0)|)`
appearing in the norm observer bound (`eq:hatX2_2`, `eq:dotAbsX4`). -/
@[expose]
noncomputable def observerTransient (lam x₂₀ xhat₂₀ t : ℝ) : ℝ :=
  Real.exp (-lam * t) * (|x₂₀| + |xhat₂₀|)

theorem observerTransient_def (lam x₂₀ xhat₂₀ t : ℝ) :
    observerTransient lam x₂₀ xhat₂₀ t = Real.exp (-lam * t) * (|x₂₀| + |xhat₂₀|) := rfl

@[simp]
theorem observerTransient_apply (lam x₂₀ xhat₂₀ t : ℝ) :
    observerTransient lam x₂₀ xhat₂₀ t = Real.exp (-lam * t) * (|x₂₀| + |xhat₂₀|) := rfl

/-- Nonnegativity of the observer transient `π(t)`. -/
theorem observerTransient_nonneg (lam x₂₀ xhat₂₀ t : ℝ) :
    0 ≤ observerTransient lam x₂₀ xhat₂₀ t := by
  rw [observerTransient_apply]
  positivity

/-- For `λ > 0` and `t ≥ 0`, `π(t) ≤ |x₂(0)| + |x̂₂(0)|`. -/
theorem observerTransient_le_init {lam : ℝ} (hlam : 0 < lam) (x₂₀ xhat₂₀ : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    observerTransient lam x₂₀ xhat₂₀ t ≤ |x₂₀| + |xhat₂₀| := by
  rw [observerTransient_apply]
  have hexp : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  nlinarith [abs_nonneg x₂₀, abs_nonneg xhat₂₀]

/-- Gain parameters `(\bar{r}_0, \bar{\beta}_m, \underline{\beta}_d, η)` of the output-feedback
metronidazole dosage control law (`eq:increaseDosage`). -/
@[ext]
structure ControlParams where
  /-- Upper bound gain `\bar{r}_0 > 0` on `r₀ / K`. -/
  rBar₀ : ℝ
  /-- Upper bound gain `\bar{\beta}_m > 0` on `βₘ`. -/
  betaBarₘ : ℝ
  /-- Positive lower bound gain `\underline{\beta}_d > 0` on `βd`. -/
  betaUnderd : ℝ
  /-- Positive control margin `η > 0`. -/
  eta : ℝ
  /-- Positivity of `\bar{r}_0`. -/
  hrBar₀_pos : 0 < rBar₀
  /-- Positivity of `\bar{\beta}_m`. -/
  hbetaBarₘ_pos : 0 < betaBarₘ
  /-- Positivity of `\underline{\beta}_d` (required for `(A3)` nonnegativity). -/
  hbetaUnderd_pos : 0 < betaUnderd
  /-- Positivity of `η`. -/
  heta_pos : 0 < eta

/-- Parametric uncertainty and initial-transient admissibility conditions (`(A1)`, line 186)
for the control law (`eq:increaseDosage`): `\bar{r}_0 > r₀ / K`, `\bar{\beta}_m > βₘ`,
`0 < \underline{\beta}_d < βd`, and `η > \bar{\beta}_m (|x₂(0)| + |x̂₂(0)|)`. -/
def ControlParams.ValidFor (ctrl : ControlParams) (p : PlantParams) (x₂₀ xhat₂₀ : ℝ) : Prop :=
  p.r₀ / p.K < ctrl.rBar₀ ∧
  p.βₘ < ctrl.betaBarₘ ∧
  ctrl.betaUnderd < p.βd ∧
  ctrl.betaBarₘ * (|x₂₀| + |xhat₂₀|) < ctrl.eta

@[simp]
theorem ControlParams.validFor_iff (ctrl : ControlParams) (p : PlantParams) (x₂₀ xhat₂₀ : ℝ) :
    ctrl.ValidFor p x₂₀ xhat₂₀ ↔
      p.r₀ / p.K < ctrl.rBar₀ ∧
      p.βₘ < ctrl.betaBarₘ ∧
      ctrl.betaUnderd < p.βd ∧
      ctrl.betaBarₘ * (|x₂₀| + |xhat₂₀|) < ctrl.eta := Iff.rfl

theorem ControlParams.ValidFor.rBar₀_gt {ctrl : ControlParams} {p : PlantParams}
    {x₂₀ xhat₂₀ : ℝ} (h : ctrl.ValidFor p x₂₀ xhat₂₀) : p.r₀ / p.K < ctrl.rBar₀ := h.1

theorem ControlParams.ValidFor.betaBarₘ_gt {ctrl : ControlParams} {p : PlantParams}
    {x₂₀ xhat₂₀ : ℝ} (h : ctrl.ValidFor p x₂₀ xhat₂₀) : p.βₘ < ctrl.betaBarₘ := h.2.1

theorem ControlParams.ValidFor.betaUnderd_lt {ctrl : ControlParams} {p : PlantParams}
    {x₂₀ xhat₂₀ : ℝ} (h : ctrl.ValidFor p x₂₀ xhat₂₀) : ctrl.betaUnderd < p.βd := h.2.2.1

theorem ControlParams.ValidFor.eta_gt {ctrl : ControlParams} {p : PlantParams}
    {x₂₀ xhat₂₀ : ℝ} (h : ctrl.ValidFor p x₂₀ xhat₂₀) :
    ctrl.betaBarₘ * (|x₂₀| + |xhat₂₀|) < ctrl.eta := h.2.2.2

/-- Guaranteed exponential decay margin `δ = η - \bar{\beta}_m (|x₂(0)| + |x̂₂(0)|)` (line 217). -/
@[expose]
def ControlParams.decayRate (ctrl : ControlParams) (x₂₀ xhat₂₀ : ℝ) : ℝ :=
  ctrl.eta - ctrl.betaBarₘ * (|x₂₀| + |xhat₂₀|)

theorem ControlParams.decayRate_def (ctrl : ControlParams) (x₂₀ xhat₂₀ : ℝ) :
    ctrl.decayRate x₂₀ xhat₂₀ = ctrl.eta - ctrl.betaBarₘ * (|x₂₀| + |xhat₂₀|) := rfl

@[simp]
theorem ControlParams.decayRate_apply (ctrl : ControlParams) (x₂₀ xhat₂₀ : ℝ) :
    ctrl.decayRate x₂₀ xhat₂₀ = ctrl.eta - ctrl.betaBarₘ * (|x₂₀| + |xhat₂₀|) := rfl

/-- Positivity of the decay rate `δ` under `ControlParams.ValidFor`. -/
theorem ControlParams.decayRate_pos_of_validFor {ctrl : ControlParams} {p : PlantParams}
    {x₂₀ xhat₂₀ : ℝ} (h : ctrl.ValidFor p x₂₀ xhat₂₀) :
    0 < ctrl.decayRate x₂₀ xhat₂₀ := by
  rw [ControlParams.decayRate_apply]
  linarith [h.2.2.2]

/-- Output-feedback metronidazole dosage control law (`eq:increaseDosage`):
`u(t) = (\bar{r}_0 |y(t)| + \bar{\beta}_m |x̂₂(t)| + η) / \underline{\beta}_d`. -/
@[expose]
noncomputable def controlLaw (ctrl : ControlParams) (y xhat₂ : ℝ) : ℝ :=
  (ctrl.rBar₀ * |y| + ctrl.betaBarₘ * |xhat₂| + ctrl.eta) / ctrl.betaUnderd

theorem controlLaw_def (ctrl : ControlParams) (y xhat₂ : ℝ) :
    controlLaw ctrl y xhat₂ =
      (ctrl.rBar₀ * |y| + ctrl.betaBarₘ * |xhat₂| + ctrl.eta) / ctrl.betaUnderd := rfl

@[simp]
theorem controlLaw_apply (ctrl : ControlParams) (y xhat₂ : ℝ) :
    controlLaw ctrl y xhat₂ =
      (ctrl.rBar₀ * |y| + ctrl.betaBarₘ * |xhat₂| + ctrl.eta) / ctrl.betaUnderd := rfl

/-- Strict positivity of the metronidazole dosage `u(t)` (`(A3)`). -/
theorem controlLaw_pos (ctrl : ControlParams) (y xhat₂ : ℝ) :
    0 < controlLaw ctrl y xhat₂ := by
  rw [controlLaw_apply]
  have h1 := ctrl.hrBar₀_pos
  have h2 := ctrl.hbetaBarₘ_pos
  have h3 := ctrl.heta_pos
  exact div_pos (by positivity) ctrl.hbetaUnderd_pos

/-- Nonnegativity of the metronidazole dosage `u(t)` (`(A3)`). -/
theorem controlLaw_nonneg (ctrl : ControlParams) (y xhat₂ : ℝ) :
    0 ≤ controlLaw ctrl y xhat₂ :=
  (controlLaw_pos ctrl y xhat₂).le

/-- Continuity of the feedback control law `t ↦ controlLaw ctrl (y t) (xhat₂ t)` on `Ici 0`. -/
theorem continuousOn_controlLaw (ctrl : ControlParams) {y xhat₂ : ℝ → ℝ}
    (hy : ContinuousOn y (Ici 0)) (hxhat₂ : ContinuousOn xhat₂ (Ici 0)) :
    ContinuousOn (fun t ↦ controlLaw ctrl (y t) (xhat₂ t)) (Ici 0) := by
  have hnum : ContinuousOn
      (fun t ↦ ctrl.rBar₀ * |y t| + ctrl.betaBarₘ * |xhat₂ t| + ctrl.eta) (Ici 0) :=
    ((continuousOn_const.mul hy.abs).add (continuousOn_const.mul hxhat₂.abs)).add
      continuousOn_const
  simpa only [controlLaw_apply] using hnum.div_const ctrl.betaUnderd

/-- Closed-loop system combining the *Giardia lamblia* plant (`eq:dotX1`–`eq:r`), the output
measurement `y(t) = x₁(t)` (`eq:y`), the norm observer (`eq:hatX2_1`), and the output-feedback
dosage control law (`eq:increaseDosage`). -/
def IsClosedLoop (p : PlantParams) (obs : ObserverParams) (ctrl : ControlParams)
    (x₁ x₂ xhat₂ : ℝ → ℝ) : Prop :=
  IsPlantSolution p x₁ x₂ (fun t ↦ controlLaw ctrl (x₁ t) (xhat₂ t)) ∧
  IsNormObserver obs x₁ xhat₂

theorem isClosedLoop_iff (p : PlantParams) (obs : ObserverParams) (ctrl : ControlParams)
    (x₁ x₂ xhat₂ : ℝ → ℝ) :
    IsClosedLoop p obs ctrl x₁ x₂ xhat₂ ↔
      IsPlantSolution p x₁ x₂ (fun t ↦ controlLaw ctrl (x₁ t) (xhat₂ t)) ∧
      IsNormObserver obs x₁ xhat₂ := Iff.rfl

theorem IsClosedLoop.plantSolution {p : PlantParams} {obs : ObserverParams}
    {ctrl : ControlParams} {x₁ x₂ xhat₂ : ℝ → ℝ}
    (h : IsClosedLoop p obs ctrl x₁ x₂ xhat₂) :
    IsPlantSolution p x₁ x₂ (fun t ↦ controlLaw ctrl (x₁ t) (xhat₂ t)) := h.1

theorem IsClosedLoop.normObserver {p : PlantParams} {obs : ObserverParams}
    {ctrl : ControlParams} {x₁ x₂ xhat₂ : ℝ → ℝ}
    (h : IsClosedLoop p obs ctrl x₁ x₂ xhat₂) :
    IsNormObserver obs x₁ xhat₂ := h.2

/-- Constructor for `IsClosedLoop` directly from the pointwise ODE derivatives of `x₁`, `x₂`,
and `xhat₂` on `[0, ∞)`, automatically discharging continuity of the feedback control signal. -/
theorem IsClosedLoop.of_hasDerivAt {p : PlantParams} {obs : ObserverParams} {ctrl : ControlParams}
    {x₁ x₂ xhat₂ : ℝ → ℝ}
    (hx₁ : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt x₁ (plantDrift₁ p (x₁ t) (x₂ t) (controlLaw ctrl (x₁ t) (xhat₂ t))) t)
    (hx₂ : ∀ t ∈ Ici (0 : ℝ), HasDerivAt x₂ (plantDrift₂ p (x₁ t) (x₂ t)) t)
    (hxhat₂ : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt xhat₂ (-obs.lam * xhat₂ t + obs.gamma * |x₁ t|) t) :
    IsClosedLoop p obs ctrl x₁ x₂ xhat₂ := by
  have hx₁_cont : ContinuousOn x₁ (Ici 0) :=
    fun t ht ↦ (hx₁ t ht).continuousAt.continuousWithinAt
  have hxhat₂_cont : ContinuousOn xhat₂ (Ici 0) :=
    fun t ht ↦ (hxhat₂ t ht).continuousAt.continuousWithinAt
  exact ⟨⟨continuousOn_controlLaw ctrl hx₁_cont hxhat₂_cont, hx₁, hx₂⟩, hxhat₂⟩

end Papers.arxiv_2408_12573
