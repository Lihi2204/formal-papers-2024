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

public import Papers.arxiv_2408_12573.Comparison
public import Papers.arxiv_2408_12573.Model

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Source Discrepancy Witnesses and Parameter Admissibility Verification

This module formalizes concrete mathematical witnesses accompanying
`README.md#formalization-notes` for `arXiv:2408.12573v1`
(*Population Control of Giardia lamblia*):
1. `riccati_comparison_sign_discrepancy`: shows that for every `K > 0`, `δ > 0`, `y₀ ∈ (0, K)`,
   and `t > 0`, the exact solution `ȳ(t) = y₀ e^{-δ t} / (1 - (y₀/K)(1 - e^{-δ t}))` of the
   Bernoulli/Riccati comparison ODE (`eq:dotBarY2-0`) strictly exceeds both the denominator-sign
   expression `y₀ e^{-δ t} / (1 - (y₀/K)(e^{-δ t} - 1))` written in `eq:barY2-0` and the
   unscaled exponential bound `y₀ e^{-δ t}` stated in `eq:yUpperBound2` / `theorem:drugDelivery`.
2. `interior_unscaled_exp_bound_violation`: constructs explicit admissible parameters satisfying
   `(A1)`–`(A3)` with interior initial state `x₁(0) = K / 2 ∈ (0, K)`, `x₂(0) = 0`, `x̂₂(0) = 0`
   such that every closed-loop solution violates `y(t) ≤ y(0) e^{-δ t}` on `(0, t₁)` for some
   `t₁ > 0`.
3. `carrying_capacity_equilibrium_witness`: exhibits an explicit global closed-loop solution on
   `[0, ∞)` at the boundary initial state `x₁(0) = K` where `y(t) = K > K e^{-δ t}` for all
   `t > 0`.
4. `simulationParams_admissible`: verifies that the Section 5 numerical simulation parameters
   (`IFAC2023_giardia_arxiv.tex:250`) inhabit `PlantParams`, `ObserverParams.ValidFor`, and
   `ControlParams.ValidFor` whenever `η > \bar{\beta}_m (|x₂(0)| + |x̂₂(0)|)`.
-/

public section

open Set
open scoped Topology

namespace Papers.arxiv_2408_12573

/-- For every `K > 0`, `δ > 0`, `y₀ ∈ (0, K)`, and `t > 0`, the exact Bernoulli comparison
trajectory `bernoulliUpper K δ y₀ t` solving `ȳ' = -δ ȳ (1 - ȳ / K)` strictly exceeds both the
denominator-sign expression `y₀ e^{-δ t} / (1 - (y₀/K)(e^{-δ t} - 1))` in `eq:barY2-0` and the
unscaled exponential `y₀ e^{-δ t}` in `eq:yUpperBound2`. -/
theorem riccati_comparison_sign_discrepancy {K delta y₀ t : ℝ}
    (hK : 0 < K) (hdelta : 0 < delta) (hy₀_pos : 0 < y₀) (hy₀_lt : y₀ < K) (ht : 0 < t) :
    y₀ * Real.exp (-delta * t) / (1 - (y₀ / K) * (Real.exp (-delta * t) - 1)) <
      bernoulliUpper K delta y₀ t ∧
    y₀ * Real.exp (-delta * t) < bernoulliUpper K delta y₀ t := by
  rw [bernoulliUpper_eq hK hdelta hy₀_pos.le hy₀_lt ht.le]
  have hexp_pos : 0 < Real.exp (-delta * t) := Real.exp_pos _
  have hexp_lt : Real.exp (-delta * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hnum_pos : 0 < y₀ * Real.exp (-delta * t) := mul_pos hy₀_pos hexp_pos
  have hy₀K_pos : 0 < y₀ / K := div_pos hy₀_pos hK
  have hy₀K_lt : y₀ / K < 1 := (div_lt_one hK).mpr hy₀_lt
  have hden_true_pos : 0 < 1 - (y₀ / K) * (1 - Real.exp (-delta * t)) := by nlinarith
  have hden_true_lt_one : 1 - (y₀ / K) * (1 - Real.exp (-delta * t)) < 1 := by nlinarith
  have hden_paper_gt_one : 1 < 1 - (y₀ / K) * (Real.exp (-delta * t) - 1) := by nlinarith
  refine ⟨?_, ?_⟩
  · exact div_lt_div_of_pos_left hnum_pos hden_true_pos (hden_true_lt_one.trans hden_paper_gt_one)
  · rw [lt_div_iff₀ hden_true_pos]
    nlinarith

/-- Concrete admissible plant parameters `(r₀, K, βₘ, wₘ, σ, βd) = (1, 1, 1, 1, 1, 1)`. -/
def unitPlantParams : PlantParams where
  r₀ := 1
  K := 1
  βₘ := 1
  wₘ := 1
  σ := 1
  βd := 1
  hr₀ := zero_lt_one
  hK := zero_lt_one
  hβₘ := zero_lt_one
  hwₘ := zero_lt_one
  hσ := one_ne_zero
  hβd := zero_lt_one

/-- Concrete admissible observer parameters `(λ, γ) = (1/2, 1)` for `unitPlantParams`. -/
noncomputable def unitObserverParams : ObserverParams where
  lam := 1 / 2
  gamma := 1
  hlam_pos := by norm_num
  hgamma_pos := zero_lt_one

theorem unitObserverParams_validFor : unitObserverParams.ValidFor unitPlantParams := by
  rw [ObserverParams.validFor_iff]
  dsimp only [unitObserverParams, unitPlantParams]
  refine ⟨by norm_num, ?_⟩
  have hsqrt2 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  rw [Real.sqrt_one, div_lt_one (by positivity)]
  nlinarith

/-- Concrete admissible controller parameters `(\bar{r}_0, \bar{\beta}_m, \underline{\beta}_d, η)`
for `unitPlantParams` at `(x₂(0), x̂₂(0)) = (0, 0)`. -/
noncomputable def unitControlParams : ControlParams where
  rBar₀ := 11 / 10
  betaBarₘ := 2
  betaUnderd := 99 / 100
  eta := 1
  hrBar₀_pos := by norm_num
  hbetaBarₘ_pos := by norm_num
  hbetaUnderd_pos := by norm_num
  heta_pos := zero_lt_one

theorem unitControlParams_validFor_zero : unitControlParams.ValidFor unitPlantParams 0 0 := by
  rw [ControlParams.validFor_iff]
  dsimp only [unitControlParams, unitPlantParams]
  norm_num

/-- Global closed-loop equilibrium witness at `x₁(0) = K`: there exists a steady-state mutation
level `x₂* ∈ [0, √(wₘ / 2)]` such that `x₁(t) = K`, `x₂(t) = x₂*`, and
`x̂₂(t) = (γ K / λ)(1 - e^{-λ t})` solves the closed-loop system on `[0, ∞)` and satisfies
`y(t) = K > K e^{-δ t}` for every `t > 0`. -/
theorem carrying_capacity_equilibrium_witness (p : PlantParams) (obs : ObserverParams)
    (ctrl : ControlParams) :
    ∃ x₂_eq : ℝ, 0 ≤ x₂_eq ∧ x₂_eq ≤ Real.sqrt (p.wₘ / 2) ∧
      (ctrl.ValidFor p x₂_eq 0 →
        let x₁ : ℝ → ℝ := fun _ ↦ p.K
        let x₂ : ℝ → ℝ := fun _ ↦ x₂_eq
        let xhat₂ : ℝ → ℝ := fun t ↦ (obs.gamma * p.K / obs.lam) * (1 - Real.exp (-obs.lam * t))
        let δ := ctrl.decayRate (x₂ 0) (xhat₂ 0)
        IsClosedLoop p obs ctrl x₁ x₂ xhat₂ ∧
        0 < δ ∧
        ∀ t : ℝ, 0 < t → x₁ 0 * Real.exp (-δ * t) < x₁ t) := by
  let b : ℝ := Real.sqrt (p.wₘ / 2)
  let phi : ℝ → ℝ := fun z ↦ z - b * Real.exp (-(z ^ 2 / p.wₘ))
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
  have hphi_cont : ContinuousOn phi (Icc 0 b) := by
    refine continuousOn_id.sub (continuousOn_const.mul ?_)
    exact Real.continuous_exp.comp_continuousOn (((continuousOn_id.pow 2).div_const p.wₘ).neg)
  have hphi0 : phi 0 ≤ 0 := by
    dsimp only [phi]
    have : 0 ≤ b * Real.exp (-(0 ^ 2 / p.wₘ)) := by positivity
    linarith
  have hphib : 0 ≤ phi b := by
    dsimp only [phi, b]
    have hsq : Real.sqrt (p.wₘ / 2) ^ 2 / p.wₘ = 1 / 2 := by
      rw [Real.sq_sqrt (by linarith [p.hwₘ])]
      field_simp [p.hwₘ.ne']
    rw [hsq]
    have hexp_le : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    nlinarith [Real.sqrt_nonneg (p.wₘ / 2)]
  rcases intermediate_value_Icc hb_nonneg hphi_cont ⟨hphi0, hphib⟩ with
    ⟨x₂_eq, hx₂_mem, hx₂_zero⟩
  have hx₂_eq : x₂_eq = Real.sqrt (p.wₘ / 2) * Real.exp (-(x₂_eq ^ 2 / p.wₘ)) := by
    dsimp only [phi, b] at hx₂_zero
    linarith
  refine ⟨x₂_eq, hx₂_mem.1, hx₂_mem.2, fun hctrl_valid ↦ ?_⟩
  intro x₁ x₂ xhat₂ δ
  have hcl : IsClosedLoop p obs ctrl x₁ x₂ xhat₂ := by
    refine IsClosedLoop.of_hasDerivAt ?_ ?_ ?_
    · intro t _
      refine (hasDerivAt_const t p.K).congr_deriv ?_
      simp [x₁, plantDrift₁_apply, div_self p.hK.ne']
    · intro t _
      refine (hasDerivAt_const t x₂_eq).congr_deriv ?_
      dsimp only [x₂, x₁]
      rw [plantDrift₂_apply, div_self p.hK.ne', mul_one]
      have hsqrt_div : Real.sqrt p.wₘ / Real.sqrt 2 = Real.sqrt (p.wₘ / 2) :=
        (Real.sqrt_div p.hwₘ.le 2).symm
      rw [mul_div_assoc, hsqrt_div, mul_assoc, ← hx₂_eq]
      ring
    · intro t _
      have hexp : HasDerivAt (fun s ↦ 1 - Real.exp (-obs.lam * s))
          (0 - Real.exp (-obs.lam * t) * (-obs.lam)) t := by
        simpa using (((hasDerivAt_id t).const_mul (-obs.lam)).exp).const_sub (1 : ℝ)
      refine (hexp.const_mul (obs.gamma * p.K / obs.lam)).congr_deriv ?_
      dsimp only [x₁, xhat₂]
      rw [abs_of_pos p.hK]
      field_simp [obs.hlam_pos.ne']
      ring
  have hxhat₂0 : xhat₂ 0 = 0 := by simp [xhat₂]
  have hctrl_valid' : ctrl.ValidFor p (x₂ 0) (xhat₂ 0) := by
    dsimp only [x₂]
    rw [hxhat₂0]
    exact hctrl_valid
  have hδ : 0 < δ := ctrl.decayRate_pos_of_validFor hctrl_valid'
  refine ⟨hcl, hδ, fun t ht ↦ ?_⟩
  dsimp only [x₁]
  have hexp_lt : Real.exp (-δ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  nlinarith [p.hK]

/-- Interior counterexample (`x₁(0) = 1/2 ∈ (0, 1)`, `x₂(0) = 0`, `x̂₂(0) = 0`): for the admissible
parameters `unitPlantParams`, `unitObserverParams`, `unitControlParams` (`δ = 1`), any
closed-loop trajectory satisfies `x₁'(0) = -211/792 > -1/2`, so there exists `t₁ > 0` such that
`y(t) > y(0) e^{-δ t}` for all `t ∈ (0, t₁)`. -/
theorem interior_unscaled_exp_bound_violation {x₁ x₂ xhat₂ : ℝ → ℝ}
    (hcl : IsClosedLoop unitPlantParams unitObserverParams unitControlParams x₁ x₂ xhat₂)
    (hx₁₀ : x₁ 0 = 1 / 2) (hx₂₀ : x₂ 0 = 0) (hxhat₂₀ : xhat₂ 0 = 0) :
    let δ := unitControlParams.decayRate (x₂ 0) (xhat₂ 0)
    δ = 1 ∧ ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t ∈ Ioo (0 : ℝ) t₁, x₁ 0 * Real.exp (-δ * t) < x₁ t := by
  intro δ
  have hδ : δ = 1 := by
    dsimp only [δ]
    rw [hx₂₀, hxhat₂₀, ControlParams.decayRate_apply]
    dsimp only [unitControlParams]
    norm_num
  refine ⟨hδ, ?_⟩
  let g : ℝ → ℝ := fun t ↦ x₁ t - x₁ 0 * Real.exp (-δ * t)
  have hg₀ : g 0 = 0 := by simp [g]
  have hx₁_deriv0 : HasDerivAt x₁ (-211 / 792) 0 := by
    have h0 := hcl.plantSolution.hasDerivAt_x₁ (show (0 : ℝ) ∈ Ici 0 from le_rfl)
    refine h0.congr_deriv ?_
    rw [plantDrift₁_apply, growthRate_apply, controlLaw_apply, hx₁₀, hx₂₀, hxhat₂₀]
    dsimp only [unitPlantParams, unitControlParams]
    norm_num
  have hg_deriv0 : HasDerivAt g (185 / 792) 0 := by
    have hexp : HasDerivAt (fun t ↦ x₁ 0 * Real.exp (-δ * t)) (-1 / 2) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).const_mul (-δ)).exp).const_mul (x₁ 0)).congr_deriv ?_
      rw [hx₁₀, hδ]
      norm_num
    refine (hx₁_deriv0.sub hexp).congr_deriv ?_
    norm_num
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv0
  simp only [zero_add, hg₀, sub_zero] at hslope
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ • g t :=
    hslope.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 185 / 792))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨t₁, ht₁_pos, ht₁⟩
  refine ⟨t₁, ht₁_pos, fun t ht ↦ ?_⟩
  have hdist : dist t 0 < t₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  have hpos := ht₁ hdist ht.1.ne'
  rw [smul_eq_mul] at hpos
  have hgt : 0 < g t := (mul_pos_iff.mp hpos).resolve_right (fun h ↦ by
    have : 0 < t⁻¹ := inv_pos.mpr ht.1
    linarith [h.1]) |>.2
  dsimp only [g] at hgt
  linarith

/-- Numerical simulation parameters from Section 5 (`IFAC2023_giardia_arxiv.tex:250`):
`r₀ = 0.179527`, `K = 6.596 × 10⁷`, `βd = 0.00874109`, `βₘ = 0.04162605`, `wₘ = 45.8677`,
`σ = 0.52947229225`, `λ = 1.14 × 10⁻²`, `γ = 1.70 × 10⁻⁹`, `\bar{r}_0 = 3 × 10⁻⁹`,
`\bar{\beta}_m = 0.05`, `\underline{\beta}_d = 0.007`. -/
def simulationPlantParams : PlantParams where
  r₀ := 0.179527
  K := 6.596e7
  βₘ := 0.04162605
  wₘ := 45.8677
  σ := 0.52947229225
  βd := 0.00874109
  hr₀ := by norm_num
  hK := by norm_num
  hβₘ := by norm_num
  hwₘ := by norm_num
  hσ := by norm_num
  hβd := by norm_num

/-- Numerical observer parameters from Section 5 (`λ = 1.14 × 10⁻²`, `γ = 1.70 × 10⁻⁹`). -/
def simulationObserverParams : ObserverParams where
  lam := 1.14e-2
  gamma := 1.70e-9
  hlam_pos := by norm_num
  hgamma_pos := by norm_num

/-- Verification that `simulationObserverParams` satisfies `ObserverParams.ValidFor` on
`simulationPlantParams`. -/
theorem simulationObserverParams_validFor :
    simulationObserverParams.ValidFor simulationPlantParams := by
  rw [ObserverParams.validFor_iff]
  dsimp only [simulationObserverParams, simulationPlantParams]
  refine ⟨by norm_num, ?_⟩
  have hsqrt_w : Real.sqrt 45.8677 < 7 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt2 : 1.4 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hnum : (0.52947229225 : ℝ) ^ 2 * 0.04162605 * Real.sqrt 45.8677 <
      0.52947229225 ^ 2 * 0.04162605 * 7 := by
    nlinarith [Real.sqrt_nonneg 45.8677]
  have hden : (6.596e7 : ℝ) * 1.4 < 6.596e7 * Real.sqrt 2 := by nlinarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- Verification that the Section 5 controller gains
`(\bar{r}_0, \bar{\beta}_m, \underline{\beta}_d)` satisfy `ControlParams.ValidFor` on
`simulationPlantParams` whenever `η > 0.05 (|x₂₀| + |x̂₂₀|)`. -/
theorem simulationControlParams_validFor {eta x₂₀ xhat₂₀ : ℝ}
    (heta_pos : 0 < eta) (heta_gt : 0.05 * (|x₂₀| + |xhat₂₀|) < eta) :
    let ctrl : ControlParams := {
      rBar₀ := 3e-9
      betaBarₘ := 0.05
      betaUnderd := 0.007
      eta := eta
      hrBar₀_pos := by norm_num
      hbetaBarₘ_pos := by norm_num
      hbetaUnderd_pos := by norm_num
      heta_pos := heta_pos
    }
    ctrl.ValidFor simulationPlantParams x₂₀ xhat₂₀ := by
  intro ctrl
  rw [ControlParams.validFor_iff]
  dsimp only [ctrl, simulationPlantParams]
  refine ⟨by norm_num, by norm_num, by norm_num, heta_gt⟩

end Papers.arxiv_2408_12573
