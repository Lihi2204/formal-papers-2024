/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, "A
   stochastic moving ball approximation method for smooth convex constrained minimization",
   arXiv:2402.15016 (v1), https://arxiv.org/abs/2402.15016, DOI:
   https://doi.org/10.1007/s10589-024-00612-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15016.Problem

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The Stochastic Moving Ball Approximation (SMBA) Algorithm

This module formalizes the adaptive step parameter, update map, and sample-path iterate
sequences for the Stochastic Moving Ball Approximation (SMBA) algorithm, together with the
parameter positivity and range bounds, the Appendix A ball-projection equivalence, uniform
iterates-in-`Y` invariance, and Borel measurability.

## Main declarations

- `smbaParam`: adaptive normalization scalar `p_{v, ξ}` from `\eqref{eq:alg2step2SMBA}`.
- `smbaV`, `smbaZ`, `smbaX`, `smbaStep`: one-step objective gradient,
  moving-ball feasibility, and domain-projection updates.
- `smbaSeqX`, `smbaSeqV`, `smbaSeqZ`: iterate sequences along a realization path
  `ξ : ℕ → Ω`.
- `lemma_p_defSMBA`, `lemma_bound_pSMBA`: positivity, vanishing, and sharp sandwich
  bounds on `p_{v_k, ξ_k}`.
- `hilbertProj_quadBall_eq_projClosedBall`, `smbaZ_eq_convComb_hilbertProj`,
  `smbaZ_eq_cases`: Appendix A identification of the nonempty quadratic-ball projection with
  `(1 - β) v_k + β Π_{B_{v_k, ξ_k}}(v_k)` and the empty-ball quadratic minimization step.
- `IsBoundedPath`, `IsBoundedSMBA`, `exists_isBoundedSMBA_of_isCompact`,
  `exists_isBoundedSMBA_of_isCompact_finite`: bounded subgradient and constraint envelope condition
  `\eqref{eq:bound_xksmooth}`, automatic verification on compact domains `Y`, and derived uniform
  pathwise distance bounds.
- `measurable_smbaStep`: joint Borel measurability of the one-step transition `(x, ξ)`.

## Source correspondence

Anchored to `Revision3_Sept24.tex` (`arXiv:2402.15016v1`),
Section 3 and Appendix A:

- Algorithm 1 (`\eqref{eq:alg2step1SMBA}`, `\eqref{eq:alg2step3SMBA}`,
  `\eqref{eq:alg2stepSMBA}`, `\eqref{eq:alg2step2SMBA}`): `smbaParam`, `smbaV`,
  `smbaZ`, `smbaX`, `smbaStep`, `smbaSeqX`, `smbaSeqV`.
- `Lemma \label{lemma_p_defSMBA}` (`\eqref{eq:p_defSMBA}`):
  `smbaParam_eq_zero_of_nonpos`, `smbaParam_pos_of_pos`, `lemma_p_defSMBA`.
- `Lemma \label{lemma_bound_pSMBA}` (`\eqref{eq:bound_p1SMBA}`, `\eqref{eq:bound_p2SMBA}`):
  `mul_le_smbaParam`, `half_norm_sq_le_smbaParam`, `smbaParam_le_norm_sq`,
  `lemma_bound_pSMBA`.
- `\eqref{eq:bound_xksmooth}` and compact-domain remark: `IsBoundedPath`, `IsBoundedSMBA`,
  `exists_isBoundedSMBA_of_isCompact`, `exists_isBoundedSMBA_of_isCompact_finite`.
- Appendix A (`\label{secA1}`): `hilbertProj_quadBall_eq_projClosedBall`,
  `smbaZ_eq_convComb_hilbertProj`, `smbaZ_eq_cases`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2402_15016

/-! ### Adaptive feasibility parameter `p` -/

section Param

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adaptive denominator parameter `p_{x, g}` normalizing the quadratic-ball feasibility step in
SMBA (with Lean's totalized `0 / 0 = 0` matching the convention `0 / 0 = 0`). -/
def smbaParam (g : E → ℝ) (gg : E → E) (L : ℝ) (x : E) : ℝ :=
  max (g x) 0 * L /
    (1 - Real.sqrt (max (quadBallRadius g gg L x) 0) / ‖x - quadBallCenter gg L x‖)

/-- Definitional equality for `smbaParam`. -/
theorem smbaParam_def (g : E → ℝ) (gg : E → E) (L : ℝ) (x : E) :
    smbaParam g gg L x =
      max (g x) 0 * L /
        (1 - Real.sqrt (max (quadBallRadius g gg L x) 0) / ‖x - quadBallCenter gg L x‖) :=
  rfl

/-- When `g x ≤ 0`, `smbaParam g gg L x = 0`. -/
theorem smbaParam_eq_zero_of_nonpos {g : E → ℝ} {gg : E → E} {L : ℝ} {x : E} (hg : g x ≤ 0) :
    smbaParam g gg L x = 0 := by
  rw [smbaParam_def, max_eq_right hg, zero_mul, zero_div]

/-- When `0 < g x` and `quadBallRadius g gg L x ≤ 0`, `smbaParam g gg L x = g x * L`. -/
theorem smbaParam_eq_mul_of_radius_nonpos {g : E → ℝ} {gg : E → E} {L : ℝ} {x : E}
    (hg : 0 < g x) (hR : quadBallRadius g gg L x ≤ 0) :
    smbaParam g gg L x = g x * L := by
  rw [smbaParam_def, max_eq_left hg.le, max_eq_right hR, Real.sqrt_zero, zero_div, sub_zero,
    div_one]

/-- Key strict radius inequality when `0 < L`, `0 < g x`, and `0 < quadBallRadius g gg L x`:
`Real.sqrt (quadBallRadius g gg L x) < ‖x - quadBallCenter gg L x‖`. -/
theorem sqrt_quadBallRadius_lt_norm_sub_center {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L)
    {x : E} (hg : 0 < g x) (hR : 0 < quadBallRadius g gg L x) :
    Real.sqrt (quadBallRadius g gg L x) < ‖x - quadBallCenter gg L x‖ := by
  have hsq : quadBallRadius g gg L x < ‖x - quadBallCenter gg L x‖ ^ 2 := by
    rw [norm_sub_quadBallCenter_sq, quadBallRadius_def]
    have hpos : 0 < 2 * g x / L := div_pos (mul_pos two_pos hg) hL
    linarith
  have hdpos : 0 < ‖x - quadBallCenter gg L x‖ := by
    nlinarith [hR.trans hsq, norm_nonneg (x - quadBallCenter gg L x)]
  exact (Real.sqrt_lt' hdpos).mpr hsq

/-- Squared form of `sqrt_quadBallRadius_lt_norm_sub_center`: when `0 < L` and `0 < g x`,
`quadBallRadius g gg L x < ‖x - quadBallCenter gg L x‖ ^ 2`. -/
theorem quadBallRadius_lt_norm_sub_center_sq {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L)
    {x : E} (hg : 0 < g x) :
    quadBallRadius g gg L x < ‖x - quadBallCenter gg L x‖ ^ 2 := by
  rw [norm_sub_quadBallCenter_sq, quadBallRadius_def]
  have hpos : 0 < 2 * g x / L := div_pos (mul_pos two_pos hg) hL
  linarith

/-- Denominator `1 - √R_+ / ‖x - c‖` lies in `(0, 1]` whenever `0 < L` and `0 < g x`. -/
theorem smbaParam_denom_pos {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) {x : E}
    (hg : 0 < g x) :
    0 < 1 - Real.sqrt (max (quadBallRadius g gg L x) 0) / ‖x - quadBallCenter gg L x‖ := by
  by_cases hR : 0 < quadBallRadius g gg L x
  · have hlt := sqrt_quadBallRadius_lt_norm_sub_center hL hg hR
    have hnpos : 0 < ‖x - quadBallCenter gg L x‖ :=
      (Real.sqrt_pos.mpr hR).trans hlt
    rw [max_eq_left hR.le, sub_pos, div_lt_one hnpos]
    exact hlt
  · rw [max_eq_right (not_lt.mp hR), Real.sqrt_zero, zero_div, sub_zero]
    exact zero_lt_one

/-- Denominator `1 - √R_+ / ‖x - c‖ ≤ 1` always. -/
theorem smbaParam_denom_le_one (g : E → ℝ) (gg : E → E) (L : ℝ) (x : E) :
    1 - Real.sqrt (max (quadBallRadius g gg L x) 0) / ‖x - quadBallCenter gg L x‖ ≤ 1 := by
  have hnonneg :
      0 ≤ Real.sqrt (max (quadBallRadius g gg L x) 0) / ‖x - quadBallCenter gg L x‖ :=
    div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  linarith

/-- Rationalized expression for `smbaParam` in the nonempty positive-violation regime
`0 < g x` and `0 < quadBallRadius g gg L x`:
`smbaParam g gg L x = (‖gg x‖ ^ 2 / 2) * (1 + √R / ‖x - c‖)`. -/
theorem smbaParam_eq_half_norm_sq_mul {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) {x : E}
    (hg : 0 < g x) (hR : 0 < quadBallRadius g gg L x) :
    smbaParam g gg L x =
      (‖gg x‖ ^ 2 / 2) *
        (1 + Real.sqrt (quadBallRadius g gg L x) / ‖x - quadBallCenter gg L x‖) := by
  set R := quadBallRadius g gg L x
  set d := ‖x - quadBallCenter gg L x‖
  have hlt : Real.sqrt R < d := sqrt_quadBallRadius_lt_norm_sub_center hL hg hR
  have hd_pos : 0 < d := (Real.sqrt_pos.mpr hR).trans hlt
  have hsub_pos : 0 < 1 - Real.sqrt R / d := by
    rw [sub_pos, div_lt_one hd_pos]
    exact hlt
  have hgg_ne : ‖gg x‖ ≠ 0 := by
    have hn : 0 < ‖gg x‖ / L := by
      simpa [d, norm_sub_quadBallCenter hL x] using hd_pos
    exact (div_pos_iff_of_pos_right hL |>.mp hn).ne'
  have hd_sq : d ^ 2 = ‖gg x‖ ^ 2 / L ^ 2 := norm_sub_quadBallCenter_sq L x
  have hR_def : R = ‖gg x‖ ^ 2 / L ^ 2 - 2 * g x / L := rfl
  have hdiff : 1 - (Real.sqrt R / d) ^ 2 = 2 * g x * L / ‖gg x‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt hR.le, hd_sq, hR_def]
    field_simp [hL.ne', hgg_ne]
    ring
  rw [smbaParam_def, max_eq_left hg.le, max_eq_left hR.le]
  have hprod : (1 - Real.sqrt R / d) * (1 + Real.sqrt R / d) = 1 - (Real.sqrt R / d) ^ 2 := by
    ring
  rw [div_eq_iff hsub_pos.ne']
  calc
    g x * L = (‖gg x‖ ^ 2 / 2) * (2 * g x * L / ‖gg x‖ ^ 2) := by
      field_simp [hgg_ne]
    _ = (‖gg x‖ ^ 2 / 2) * (1 - (Real.sqrt R / d) ^ 2) := by rw [hdiff]
    _ = (‖gg x‖ ^ 2 / 2) * ((1 - Real.sqrt R / d) * (1 + Real.sqrt R / d)) := by rw [hprod]
    _ = (‖gg x‖ ^ 2 / 2) * (1 + Real.sqrt R / d) * (1 - Real.sqrt R / d) := by ring

/-- Nonnegativity of `smbaParam` whenever `0 < L`. -/
theorem smbaParam_nonneg {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) (x : E) :
    0 ≤ smbaParam g gg L x := by
  by_cases hg : g x ≤ 0
  · rw [smbaParam_eq_zero_of_nonpos hg]
  · have hgpos : 0 < g x := not_le.mp hg
    rw [smbaParam_def, max_eq_left hgpos.le]
    exact div_nonneg (mul_nonneg hgpos.le hL.le) (smbaParam_denom_pos (gg := gg) hL hgpos).le

/-- Strict positivity of `smbaParam` when `0 < L` and `0 < g x`. -/
theorem smbaParam_pos_of_pos {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) {x : E}
    (hg : 0 < g x) : 0 < smbaParam g gg L x := by
  rw [smbaParam_def, max_eq_left hg.le]
  exact div_pos (mul_pos hg hL) (smbaParam_denom_pos (gg := gg) hL hg)

/-- `0 < smbaParam g gg L x` holds if and only if `0 < g x` whenever `0 < L`. -/
@[simp, grind =]
theorem smbaParam_pos_iff {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) {x : E} :
    0 < smbaParam g gg L x ↔ 0 < g x := by
  refine ⟨fun h ↦ ?_, smbaParam_pos_of_pos hL⟩
  by_contra! hle
  rw [smbaParam_eq_zero_of_nonpos hle] at h
  exact lt_irrefl 0 h

/-- General lower bound `max (g x) 0 * L ≤ smbaParam g gg L x` for any `0 < L`. -/
theorem mul_le_smbaParam {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) (x : E) :
    max (g x) 0 * L ≤ smbaParam g gg L x := by
  by_cases hg : g x ≤ 0
  · rw [max_eq_right hg, zero_mul, smbaParam_eq_zero_of_nonpos hg]
  · have hgpos : 0 < g x := not_le.mp hg
    rw [smbaParam_def, max_eq_left hgpos.le]
    have hden_pos := smbaParam_denom_pos (gg := gg) hL hgpos
    have hden_le := smbaParam_denom_le_one g gg L x
    exact (le_div_iff₀ hden_pos).mpr
      (mul_le_of_le_one_right (mul_nonneg hgpos.le hL.le) hden_le)

/-- General tighter lower bound `‖gg x‖ ^ 2 / 2 ≤ smbaParam g gg L x` when `0 < L` and
`0 < g x`. -/
theorem half_norm_sq_le_smbaParam {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) {x : E}
    (hg : 0 < g x) : ‖gg x‖ ^ 2 / 2 ≤ smbaParam g gg L x := by
  by_cases hR : 0 < quadBallRadius g gg L x
  · rw [smbaParam_eq_half_norm_sq_mul hL hg hR]
    have hnonneg :
        0 ≤ Real.sqrt (quadBallRadius g gg L x) / ‖x - quadBallCenter gg L x‖ :=
      div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  · have hRle : quadBallRadius g gg L x ≤ 0 := not_lt.mp hR
    rw [smbaParam_eq_mul_of_radius_nonpos hg hRle]
    rw [quadBallRadius_def] at hRle
    have hmul : ‖gg x‖ ^ 2 / L ^ 2 * L ^ 2 ≤ (2 * g x / L) * L ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)
    field_simp [hL.ne'] at hmul
    linarith

/-- General upper bound `smbaParam g gg L x ≤ ‖gg x‖ ^ 2` when `0 < L`, `0 < g x`, and
`0 < quadBallRadius g gg L x`. -/
theorem smbaParam_le_norm_sq {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) {x : E}
    (hg : 0 < g x) (hR : 0 < quadBallRadius g gg L x) :
    smbaParam g gg L x ≤ ‖gg x‖ ^ 2 := by
  rw [smbaParam_eq_half_norm_sq_mul hL hg hR]
  have hlt := sqrt_quadBallRadius_lt_norm_sub_center hL hg hR
  have hden : Real.sqrt (quadBallRadius g gg L x) / ‖x - quadBallCenter gg L x‖ ≤ 1 := by
    have hnpos : 0 < ‖x - quadBallCenter gg L x‖ :=
      (Real.sqrt_pos.mpr hR).trans hlt
    exact (div_le_one hnpos).mpr hlt.le
  nlinarith [sq_nonneg ‖gg x‖]

end Param

/-! ### Algorithm 1: SMBA one-step operators and iterate sequences -/

section AlgorithmBasic

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Second half-step of SMBA: moving-ball feasibility step
`z_k = v_k - β * ((h(v_k, ξ))_+ / p_{v_k, ξ}) • gh(v_k, ξ)`. -/
def smbaZ (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ) (β : ℝ) (v : E) (ξ : Ω) : E :=
  v - (β * (max (h v ξ) 0 /
    smbaParam (fun z ↦ h z ξ) (fun z ↦ gh z ξ) (L ξ) v)) • gh v ξ

/-- Definitional equality for `smbaZ`. -/
theorem smbaZ_def (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ) (β : ℝ) (v : E) (ξ : Ω) :
    smbaZ h gh L β v ξ =
      v - (β * (max (h v ξ) 0 /
        smbaParam (fun z ↦ h z ξ) (fun z ↦ gh z ξ) (L ξ) v)) • gh v ξ :=
  rfl

end AlgorithmBasic

section Algorithm

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First half-step of SMBA: projected objective gradient step `v_k = Π_Y (x_k - α_k gf(x_k))`. -/
def smbaV (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (α : ℝ) (x : E) : E :=
  hilbertProj Y hne hcl hconv (x - α • gf x)

/-- Definitional equality for `smbaV`. -/
theorem smbaV_def (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (α : ℝ) (x : E) :
    smbaV Y hne hcl hconv gf α x = hilbertProj Y hne hcl hconv (x - α • gf x) :=
  rfl

/-- `smbaV` always returns a point in `Y`. -/
@[simp]
theorem smbaV_mem (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (α : ℝ) (x : E) : smbaV Y hne hcl hconv gf α x ∈ Y :=
  hilbertProj_mem Y hne hcl hconv _

/-- Third step of SMBA: outer domain projection `x_{k+1} = Π_Y(z_k)`. -/
def smbaX (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ) (β : ℝ) (v : E) (ξ : Ω) : E :=
  hilbertProj Y hne hcl hconv (smbaZ h gh L β v ξ)

/-- Definitional equality for `smbaX`. -/
theorem smbaX_def (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ) (β : ℝ) (v : E) (ξ : Ω) :
    smbaX Y hne hcl hconv h gh L β v ξ = hilbertProj Y hne hcl hconv (smbaZ h gh L β v ξ) :=
  rfl

/-- `smbaX` always belongs to `Y`. -/
@[simp]
theorem smbaX_mem (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ) (β : ℝ) (v : E) (ξ : Ω) :
    smbaX Y hne hcl hconv h gh L β v ξ ∈ Y :=
  hilbertProj_mem Y hne hcl hconv _

/-- Full one-step SMBA transition `x ↦ x_{k+1}` for step size `α`, relaxation `β`, and
constraint sample `ξ`. -/
def smbaStep (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α β : ℝ) (ξ : Ω) (x : E) : E :=
  smbaX Y hne hcl hconv h gh L β (smbaV Y hne hcl hconv gf α x) ξ

/-- Definitional equality for `smbaStep`. -/
theorem smbaStep_def (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α β : ℝ) (ξ : Ω) (x : E) :
    smbaStep Y hne hcl hconv gf h gh L α β ξ x =
      smbaX Y hne hcl hconv h gh L β (smbaV Y hne hcl hconv gf α x) ξ :=
  rfl

/-- `smbaStep` always lands in `Y`. -/
@[simp]
theorem smbaStep_mem (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α β : ℝ) (ξ : Ω) (x : E) :
    smbaStep Y hne hcl hconv gf h gh L α β ξ x ∈ Y :=
  smbaX_mem ..

/-- Main iterate sequence `(x_k)_{k ≥ 0}` along a constraint sample sequence `ξ : ℕ → Ω`
starting from `x₀ : E`. -/
def smbaSeqX (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) : ℕ → E
  | 0 => x₀
  | k + 1 => smbaStep Y hne hcl hconv gf h gh L (α k) β (ξ k)
      (smbaSeqX Y hne hcl hconv gf h gh L α β x₀ ξ k)

/-- At `k = 0`, `smbaSeqX` returns `x₀`. -/
@[simp, grind =]
theorem smbaSeqX_zero (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) :
    smbaSeqX Y hne hcl hconv gf h gh L α β x₀ ξ 0 = x₀ :=
  rfl

/-- Recurrence relation for `smbaSeqX` at `k + 1`. -/
@[simp, grind =]
theorem smbaSeqX_succ (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) (k : ℕ) :
    smbaSeqX Y hne hcl hconv gf h gh L α β x₀ ξ (k + 1) =
      smbaStep Y hne hcl hconv gf h gh L (α k) β (ξ k)
        (smbaSeqX Y hne hcl hconv gf h gh L α β x₀ ξ k) :=
  rfl

/-- Intermediate sequence `(v_k)_{k ≥ 0}` along `ξ : ℕ → Ω`. -/
def smbaSeqV (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) (k : ℕ) : E :=
  smbaV Y hne hcl hconv gf (α k) (smbaSeqX Y hne hcl hconv gf h gh L α β x₀ ξ k)

/-- Definitional equality for `smbaSeqV`. -/
theorem smbaSeqV_def (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) (k : ℕ) :
    smbaSeqV Y hne hcl hconv gf h gh L α β x₀ ξ k =
      smbaV Y hne hcl hconv gf (α k) (smbaSeqX Y hne hcl hconv gf h gh L α β x₀ ξ k) :=
  rfl

/-- Pre-projection feasibility sequence `(z_k)_{k ≥ 0}` along `ξ : ℕ → Ω`. -/
def smbaSeqZ (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) (k : ℕ) : E :=
  smbaZ h gh L β (smbaSeqV Y hne hcl hconv gf h gh L α β x₀ ξ k) (ξ k)

/-- Definitional equality for `smbaSeqZ`. -/
theorem smbaSeqZ_def (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) (k : ℕ) :
    smbaSeqZ Y hne hcl hconv gf h gh L α β x₀ ξ k =
      smbaZ h gh L β (smbaSeqV Y hne hcl hconv gf h gh L α β x₀ ξ k) (ξ k) :=
  rfl

/-- Relation `smbaSeqX (k + 1) = hilbertProj Y (smbaSeqZ k)`. -/
theorem smbaSeqX_succ_eq_hilbertProj_smbaSeqZ (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y)
    (hconv : Convex ℝ Y) (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) (k : ℕ) :
    smbaSeqX Y hne hcl hconv gf h gh L α β x₀ ξ (k + 1) =
      hilbertProj Y hne hcl hconv (smbaSeqZ Y hne hcl hconv gf h gh L α β x₀ ξ k) :=
  rfl

/-- Every intermediate iterate `v_k` belongs to `Y`. -/
@[simp]
theorem smbaSeqV_mem (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) (k : ℕ) :
    smbaSeqV Y hne hcl hconv gf h gh L α β x₀ ξ k ∈ Y :=
  smbaV_mem ..

/-- Every iterate `x_k` with `k ≥ 1` belongs unconditionally to `Y`. -/
theorem smbaSeqX_mem_of_pos (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) {k : ℕ} (hk : 1 ≤ k) :
    smbaSeqX Y hne hcl hconv gf h gh L α β x₀ ξ k ∈ Y := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [smbaSeqX_succ]
  exact smbaStep_mem ..

/-- Every iterate `x_k` (`k ≥ 0`) belongs to `Y` whenever the starting point satisfies `x₀ ∈ Y`. -/
theorem smbaSeqX_mem (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) {x₀ : E} (hx₀ : x₀ ∈ Y) (ξ : ℕ → Ω) (k : ℕ) :
    smbaSeqX Y hne hcl hconv gf h gh L α β x₀ ξ k ∈ Y := by
  cases k with
  | zero => exact hx₀
  | succ m => exact smbaSeqX_mem_of_pos Y hne hcl hconv gf h gh L α β x₀ ξ (Nat.succ_pos m)

/-- Well-definedness and sign characterization of `p_{v_k, ξ_k}`: under `IsSmoothConstraint`,
`p_{v_k, ξ_k} = 0` when `h(v_k, ξ_k) ≤ 0` and `p_{v_k, ξ_k} > 0` when `h(v_k, ξ_k) > 0`. -/
theorem lemma_p_defSMBA {Y : Set E} (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L) (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) (k : ℕ) :
    let v := smbaSeqV Y hne hcl hconv gf h gh L α β x₀ ξ k
    let p := smbaParam (fun z ↦ h z (ξ k)) (fun z ↦ gh z (ξ k)) (L (ξ k)) v
    (h v (ξ k) ≤ 0 → p = 0) ∧ (0 < h v (ξ k) → 0 < p) := by
  intro v p
  refine ⟨fun hv ↦ smbaParam_eq_zero_of_nonpos (g := fun z ↦ h z (ξ k))
      (gg := fun z ↦ gh z (ξ k)) (L := L (ξ k)) (x := v) hv,
    fun hv ↦ smbaParam_pos_of_pos (g := fun z ↦ h z (ξ k))
      (gg := fun z ↦ gh z (ξ k)) (hs.pos_L (ξ k)) hv⟩

/-- Lower and upper bounds on `p_{v_k, ξ_k}`:
(i) `(h(v_k, ξ_k))_+ L_{ξ_k} ≤ p_{v_k, ξ_k}` always;
(ii) when `h(v_k, ξ_k) > 0`, `‖∇h(v_k, ξ_k)‖ ^ 2 / 2 ≤ p_{v_k, ξ_k}`, bounded above by
`‖∇h(v_k, ξ_k)‖ ^ 2` when `R_{v_k, ξ_k} > 0` and equal to `h(v_k, ξ_k) L_{ξ_k}` when
`R_{v_k, ξ_k} ≤ 0`. -/
theorem lemma_bound_pSMBA {Y : Set E} (hne : Y.Nonempty) (hcl : IsClosed Y) (hconv : Convex ℝ Y)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L) (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) (k : ℕ) :
    let v := smbaSeqV Y hne hcl hconv gf h gh L α β x₀ ξ k
    let p := smbaParam (fun z ↦ h z (ξ k)) (fun z ↦ gh z (ξ k)) (L (ξ k)) v
    let R := quadBallRadius (fun z ↦ h z (ξ k)) (fun z ↦ gh z (ξ k)) (L (ξ k)) v
    (max (h v (ξ k)) 0 * L (ξ k) ≤ p) ∧
      (0 < h v (ξ k) →
        ‖gh v (ξ k)‖ ^ 2 / 2 ≤ p ∧
          (0 < R → p ≤ ‖gh v (ξ k)‖ ^ 2) ∧
          (R ≤ 0 → p = h v (ξ k) * L (ξ k))) := by
  intro v p R
  refine ⟨mul_le_smbaParam (g := fun z ↦ h z (ξ k)) (gg := fun z ↦ gh z (ξ k))
      (hs.pos_L (ξ k)) v, fun hv ↦ ?_⟩
  refine ⟨half_norm_sq_le_smbaParam (g := fun z ↦ h z (ξ k)) (gg := fun z ↦ gh z (ξ k))
      (hs.pos_L (ξ k)) hv,
    fun hR ↦ smbaParam_le_norm_sq (g := fun z ↦ h z (ξ k)) (gg := fun z ↦ gh z (ξ k))
      (hs.pos_L (ξ k)) hv hR,
    fun hR ↦ smbaParam_eq_mul_of_radius_nonpos (g := fun z ↦ h z (ξ k))
      (gg := fun z ↦ gh z (ξ k)) (L := L (ξ k)) (x := v) hv hR⟩

end Algorithm

/-! ### Appendix A: Moving-ball projection equivalence -/

section AppendixABasic

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- When `0 < L` and `0 ≤ quadBallRadius g gg L x`, the ball center lies in `quadBall g gg L x`,
so `quadBall g gg L x` is nonempty. -/
theorem quadBall_nonempty_of_radius_nonneg {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L) {x : E}
    (hR : 0 ≤ quadBallRadius g gg L x) : (quadBall g gg L x).Nonempty := by
  refine ⟨quadBallCenter gg L x, ?_⟩
  rw [mem_quadBall_iff_norm_sq hL, sub_self, norm_zero, zero_pow two_ne_zero]
  exact hR

/-- Closed-form Euclidean projection onto `quadBall g gg L x`: for `0 ≤ r`,
`Π_{closedBall c r}(v) = c + (r / max ‖v - c‖ r) • (v - c)`. -/
theorem projClosedBall_quadBall_formula (c : E) {r : ℝ} (hr : 0 ≤ r) (v : E) :
    TauCeti.projClosedBall c r v =
      c + (r / max ‖v - c‖ r) • (v - c) := by
  by_cases hv : ‖v - c‖ ≤ r
  · rw [TauCeti.projClosedBall_of_norm_sub_le hv, max_eq_right hv]
    rcases hr.eq_or_lt with rfl | hrpos
    · have hv0 : ‖v - c‖ = 0 := le_antisymm hv (norm_nonneg _)
      have hveq : v = c := sub_eq_zero.mp (norm_eq_zero.mp hv0)
      subst hveq
      simp
    · rw [div_self hrpos.ne', one_smul, add_sub_cancel]
  · rw [TauCeti.projClosedBall_of_lt_norm_sub (not_le.mp hv),
      max_eq_left (not_le.mp hv).le]

/-- Equivalent centered difference form for Euclidean ball projection:
`Π_{closedBall c r}(v) = v - (1 - r / max ‖v - c‖ r) • (v - c)`. -/
theorem projClosedBall_quadBall_sub_formula (c : E) {r : ℝ} (hr : 0 ≤ r) (v : E) :
    TauCeti.projClosedBall c r v =
      v - (1 - r / max ‖v - c‖ r) • (v - c) := by
  rw [projClosedBall_quadBall_formula c hr v, sub_smul, one_smul]
  abel

/-- In the feasible regime `h v ξ ≤ 0`, `smbaZ h gh L β v ξ = v`. -/
theorem smbaZ_eq_self_of_nonpos {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ} (β : ℝ)
    {v : E} {ξ : Ω} (hv : h v ξ ≤ 0) : smbaZ h gh L β v ξ = v := by
  rw [smbaZ_def, max_eq_right hv, zero_div, mul_zero, zero_smul, sub_zero]

/-- In the empty-ball positive-violation regime `0 < h v ξ` and `quadBallRadius ≤ 0`,
`smbaZ h gh L β v ξ = v - (β / L ξ) • gh v ξ` (damped gradient step minimizing the quadratic
upper approximation `q_{h(·, ξ)}(·; v)`). -/
theorem smbaZ_eq_gradStep_of_radius_nonpos {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ} (β : ℝ)
    {v : E} {ξ : Ω} (hv : 0 < h v ξ)
    (hR : quadBallRadius (fun z ↦ h z ξ) (fun z ↦ gh z ξ) (L ξ) v ≤ 0) :
    smbaZ h gh L β v ξ = v - (β / L ξ) • gh v ξ := by
  have hp := smbaParam_eq_mul_of_radius_nonpos (g := fun z ↦ h z ξ)
    (gg := fun z ↦ gh z ξ) (L := L ξ) (x := v) hv hR
  rw [smbaZ_def, max_eq_left hv.le, hp]
  have heq : β * (h v ξ / (h v ξ * L ξ)) = β / L ξ := by
    rw [div_mul_eq_div_div, div_self hv.ne', one_div, ← div_eq_mul_inv]
  rw [heq]

end AppendixABasic

section AppendixA

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Metric projection onto `quadBall g gg L x` coincides with `TauCeti.projClosedBall` onto
`Metric.closedBall c √R` whenever `0 < L` and `0 ≤ quadBallRadius g gg L x`. -/
theorem hilbertProj_quadBall_eq_projClosedBall {g : E → ℝ} {gg : E → E} {L : ℝ} (hL : 0 < L)
    {x : E} (hR : 0 ≤ quadBallRadius g gg L x)
    (hne : (quadBall g gg L x).Nonempty) (y : E) :
    hilbertProj (quadBall g gg L x) hne (isClosed_quadBall hL x) (convex_quadBall hL x) y =
      TauCeti.projClosedBall (quadBallCenter gg L x) (Real.sqrt (quadBallRadius g gg L x)) y := by
  set c := quadBallCenter gg L x
  set r := Real.sqrt (quadBallRadius g gg L x)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hBeq : quadBall g gg L x = Metric.closedBall c r := quadBall_eq_closedBall hL hR
  symm
  rw [eq_hilbertProj_iff]
  refine ⟨?_, ?_⟩
  · rw [hBeq]
    exact TauCeti.mem_closedBall_projClosedBall hr y
  · intro z hz
    rw [hBeq] at hz
    exact TauCeti.inner_sub_projClosedBall_nonpos c r y hz

/-- In the nonempty-ball positive-violation regime (`0 < h v ξ` and `0 < R_{v, ξ}`),
`smbaZ h gh L β v ξ = (1 - β) • v + β • Π_{B_{v, ξ}}(v)`. -/
theorem smbaZ_eq_convComb_hilbertProj {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hL : ∀ ξ, 0 < L ξ) (β : ℝ) {v : E} {ξ : Ω} (hv : 0 < h v ξ)
    (hR : 0 < quadBallRadius (fun z ↦ h z ξ) (fun z ↦ gh z ξ) (L ξ) v)
    (hne : (quadBall (fun z ↦ h z ξ) (fun z ↦ gh z ξ) (L ξ) v).Nonempty) :
    smbaZ h gh L β v ξ =
      (1 - β) • v +
        β • hilbertProj (quadBall (fun z ↦ h z ξ) (fun z ↦ gh z ξ) (L ξ) v) hne
          (isClosed_quadBall (hL ξ) v) (convex_quadBall (hL ξ) v) v := by
  set g : E → ℝ := fun z ↦ h z ξ
  set gg : E → E := fun z ↦ gh z ξ
  set c := quadBallCenter gg (L ξ) v
  set R := quadBallRadius g gg (L ξ) v
  set p := smbaParam g gg (L ξ) v
  have hLpos := hL ξ
  have hlt : Real.sqrt R < ‖v - c‖ := sqrt_quadBallRadius_lt_norm_sub_center hLpos hv hR
  have hden_pos : 0 < 1 - Real.sqrt R / ‖v - c‖ := by
    have hnpos : 0 < ‖v - c‖ := (Real.sqrt_pos.mpr hR).trans hlt
    rw [sub_pos, div_lt_one hnpos]
    exact hlt
  have hcoeff :
      max (g v) 0 / p = (1 - Real.sqrt R / ‖v - c‖) / L ξ := by
    change max (g v) 0 / smbaParam g gg (L ξ) v = (1 - Real.sqrt R / ‖v - c‖) / L ξ
    rw [smbaParam_def, max_eq_left hv.le]
    rw [show quadBallRadius g gg (L ξ) v = R from rfl,
      show quadBallCenter gg (L ξ) v = c from rfl, max_eq_left hR.le]
    field_simp [hv.ne', hLpos.ne', hden_pos.ne']
  have hproj :
      hilbertProj (quadBall g gg (L ξ) v) hne (isClosed_quadBall hLpos v)
          (convex_quadBall hLpos v) v =
        v - (1 - Real.sqrt R / ‖v - c‖) • (v - c) := by
    rw [hilbertProj_quadBall_eq_projClosedBall hLpos hR.le hne v,
      projClosedBall_quadBall_sub_formula c (Real.sqrt_nonneg _) v,
      max_eq_left hlt.le]
  have hvc : v - c = (L ξ)⁻¹ • gg v := by
    simp [c, quadBallCenter_def]
  have hterm :
      (1 - Real.sqrt R / ‖v - c‖) • (v - c) =
        ((1 - Real.sqrt R / ‖v - c‖) * (L ξ)⁻¹) • gg v := by
    rw [hvc, smul_smul]
  rw [hproj, hterm, smbaZ_def]
  change v - (β * (max (g v) 0 / p)) • gg v =
    (1 - β) • v + β • (v - ((1 - Real.sqrt R / ‖v - c‖) * (L ξ)⁻¹) • gg v)
  rw [hcoeff, div_eq_mul_inv, ← mul_assoc, smul_sub, ← mul_smul]
  module

/-- Exact three-branch characterization of `smbaZ h gh L β v ξ` (`h(v, ξ) ≤ 0`, nonempty-ball
`R > 0`, and empty-ball `R ≤ 0`). -/
theorem smbaZ_eq_cases {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hL : ∀ ξ, 0 < L ξ) (β : ℝ) (v : E) (ξ : Ω) :
    (h v ξ ≤ 0 → smbaZ h gh L β v ξ = v) ∧
      (0 < h v ξ →
          ∀ hR : 0 < quadBallRadius (fun z ↦ h z ξ) (fun z ↦ gh z ξ) (L ξ) v,
        smbaZ h gh L β v ξ =
          (1 - β) • v +
            β • hilbertProj (quadBall (fun z ↦ h z ξ) (fun z ↦ gh z ξ) (L ξ) v)
              (quadBall_nonempty_of_radius_nonneg (hL ξ) hR.le)
              (isClosed_quadBall (hL ξ) v) (convex_quadBall (hL ξ) v) v) ∧
      (0 < h v ξ → quadBallRadius (fun z ↦ h z ξ) (fun z ↦ gh z ξ) (L ξ) v ≤ 0 →
        smbaZ h gh L β v ξ = v - (β / L ξ) • gh v ξ) := by
  refine ⟨smbaZ_eq_self_of_nonpos β, fun hv hR ↦ ?_, smbaZ_eq_gradStep_of_radius_nonpos β⟩
  exact smbaZ_eq_convComb_hilbertProj hL β hv hR _

end AppendixA

/-! ### Envelope bounds (`\eqref{eq:bound_xksmooth}`) and pathwise growth -/

section Bounds

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Envelope bounds along a single realization path `ξ : ℕ → Ω`: for all `k : ℕ` and `η : Ω`,
`‖gf(Π_X(x_k))‖ ≤ B_f_bar`, `‖gf(x_k)‖ ≤ B_f`, `‖gh(v_k, η)‖ ≤ B_h`, `|h(v_k, η)| ≤ M_h`. -/
def IsBoundedPath (Y X : Set E) (hneX : X.Nonempty) (hclX : IsClosed X) (hconvX : Convex ℝ X)
    (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω)
    (B_f_bar B_f B_h M_h : ℝ) : Prop :=
  ∀ k : ℕ,
    ‖gf (hilbertProj X hneX hclX hconvX (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k))‖ ≤
      B_f_bar ∧
    ‖gf (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k)‖ ≤ B_f ∧
    (∀ η : Ω, ‖gh (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ ξ k) η‖ ≤ B_h) ∧
    (∀ η : Ω, |h (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ ξ k) η| ≤ M_h)

/-- Definitional equality for `IsBoundedPath`. -/
theorem isBoundedPath_def (Y X : Set E) (hneX : X.Nonempty) (hclX : IsClosed X)
    (hconvX : Convex ℝ X) (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → Ω) (B_f_bar B_f B_h M_h : ℝ) :
    IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
        B_f_bar B_f B_h M_h =
      (∀ k : ℕ,
        ‖gf (hilbertProj X hneX hclX hconvX
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k))‖ ≤ B_f_bar ∧
        ‖gf (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k)‖ ≤ B_f ∧
        (∀ η : Ω, ‖gh (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ ξ k) η‖ ≤ B_h) ∧
        (∀ η : Ω, |h (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ ξ k) η| ≤ M_h)) :=
  rfl

/-- Logical equivalence unfolding `IsBoundedPath`. -/
@[simp, grind =]
theorem isBoundedPath_iff {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y} {hconvY : Convex ℝ Y}
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → Ω} {B_f_bar B_f B_h M_h : ℝ} :
    IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
        B_f_bar B_f B_h M_h ↔
      (∀ k : ℕ,
        ‖gf (hilbertProj X hneX hclX hconvX
          (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k))‖ ≤ B_f_bar ∧
        ‖gf (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k)‖ ≤ B_f ∧
        (∀ η : Ω, ‖gh (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ ξ k) η‖ ≤ B_h) ∧
        (∀ η : Ω, |h (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ ξ k) η| ≤ M_h)) :=
  Iff.rfl

/-- Pathwise bound `0 ≤ B_f_bar`. -/
theorem IsBoundedPath.nonneg_B_f_bar {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y} {hconvY : Convex ℝ Y}
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → Ω} {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) :
    0 ≤ B_f_bar :=
  (norm_nonneg _).trans (hb 0).1

/-- Pathwise bound `0 ≤ B_f`. -/
theorem IsBoundedPath.nonneg_B_f {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y} {hconvY : Convex ℝ Y}
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → Ω} {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) :
    0 ≤ B_f :=
  (norm_nonneg _).trans (hb 0).2.1

/-- Pathwise bound `0 ≤ B_h` whenever `Ω` is nonempty. -/
theorem IsBoundedPath.nonneg_B_h [Nonempty Ω] {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y} {hconvY : Convex ℝ Y}
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → Ω} {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) :
    0 ≤ B_h := by
  obtain ⟨η⟩ := ‹Nonempty Ω›
  exact (norm_nonneg _).trans ((hb 0).2.2.1 η)

/-- Pathwise bound `0 ≤ M_h` whenever `Ω` is nonempty. -/
theorem IsBoundedPath.nonneg_M_h [Nonempty Ω] {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y} {hconvY : Convex ℝ Y}
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → Ω} {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h) :
    0 ≤ M_h := by
  obtain ⟨η⟩ := ‹Nonempty Ω›
  exact (abs_nonneg _).trans ((hb 0).2.2.2 η)

/-- Stochastic envelope bounds holding along every sample path `s ↦ (fun k ↦ ξ k s)`. -/
def IsBoundedSMBA {S : Type*} (Y X : Set E) (hneX : X.Nonempty) (hclX : IsClosed X)
    (hconvX : Convex ℝ X) (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → S → Ω)
    (B_f_bar B_f B_h M_h : ℝ) : Prop :=
  ∀ s : S, IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀
    (fun k ↦ ξ k s) B_f_bar B_f B_h M_h

/-- Definitional equality for `IsBoundedSMBA`. -/
theorem isBoundedSMBA_def {S : Type*} (Y X : Set E) (hneX : X.Nonempty) (hclX : IsClosed X)
    (hconvX : Convex ℝ X) (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    (gf : E → E) (h : E → Ω → ℝ) (gh : E → Ω → E) (L : Ω → ℝ)
    (α : ℕ → ℝ) (β : ℝ) (x₀ : E) (ξ : ℕ → S → Ω) (B_f_bar B_f B_h M_h : ℝ) :
    IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
        B_f_bar B_f B_h M_h =
      (∀ s : S, IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀
        (fun k ↦ ξ k s) B_f_bar B_f B_h M_h) :=
  rfl

/-- Logical equivalence unfolding `IsBoundedSMBA`. -/
@[simp, grind =]
theorem isBoundedSMBA_iff {S : Type*} {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} {hneY : Y.Nonempty} {hclY : IsClosed Y} {hconvY : Convex ℝ Y}
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α : ℕ → ℝ} {β : ℝ} {x₀ : E} {ξ : ℕ → S → Ω} {B_f_bar B_f B_h M_h : ℝ} :
    IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
        B_f_bar B_f B_h M_h ↔
      (∀ s : S, IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀
        (fun k ↦ ξ k s) B_f_bar B_f B_h M_h) :=
  Iff.rfl

/-- Automatic boundedness of SMBA envelopes on a compact domain `Y`: when `Y` is compact,
`X ⊆ Y`, `x₀ ∈ Y`, `gf` is continuous on `Y`, `h` satisfies `IsSmoothConstraint Y h gh L` with
`∀ η, L η ≤ L_max`, and `‖gh x₀ η‖ ≤ B₀`, `|h x₀ η| ≤ M₀` uniformly in `η : Ω`, there exist
envelope constants `B_f_bar, B_f, B_h, M_h` satisfying `IsBoundedSMBA`. -/
theorem exists_isBoundedSMBA_of_isCompact {S : Type*} {Y X : Set E} (hneX : X.Nonempty)
    (hclX : IsClosed X) (hconvX : Convex ℝ X) (hXY : X ⊆ Y) (hneY : Y.Nonempty)
    (hclY : IsClosed Y) (hconvY : Convex ℝ Y) (hY_compact : IsCompact Y)
    {gf : E → E} (hgf : ContinuousOn gf Y) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L) {x₀ : E} (hx₀ : x₀ ∈ Y) {L_max B₀ M₀ : ℝ}
    (hL_max : ∀ η : Ω, L η ≤ L_max) (hgh₀ : ∀ η : Ω, ‖gh x₀ η‖ ≤ B₀)
    (hh₀ : ∀ η : Ω, |h x₀ η| ≤ M₀) (α : ℕ → ℝ) (β : ℝ) (ξ : ℕ → S → Ω) :
    ∃ B_f_bar B_f B_h M_h : ℝ,
      IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
        B_f_bar B_f B_h M_h := by
  obtain ⟨Bf, hBf⟩ := hY_compact.exists_bound_of_continuousOn hgf
  obtain ⟨R, hR⟩ := hY_compact.isBounded.subset_closedBall x₀
  let D : ℝ := max R 0
  let L' : ℝ := max L_max 0
  let B' : ℝ := max B₀ 0
  let M' : ℝ := max M₀ 0
  let B_h : ℝ := B' + L' * D
  let M_h : ℝ := M' + B_h * D + L' / 2 * D ^ 2
  have hD0 : 0 ≤ D := le_max_right R 0
  have hL'0 : 0 ≤ L' := le_max_right L_max 0
  have hB'0 : 0 ≤ B' := le_max_right B₀ 0
  have hBh0 : 0 ≤ B_h := by positivity
  refine ⟨Bf, Bf, B_h, M_h, fun s k ↦ ?_⟩
  have hxk : smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k ∈ Y :=
    smbaSeqX_mem Y hneY hclY hconvY gf h gh L α β hx₀ (fun t ↦ ξ t s) k
  have hproj :
      hilbertProj X hneX hclX hconvX
        (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) ∈ Y :=
    hXY (hilbertProj_mem X hneX hclX hconvX _)
  have hvk : smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k ∈ Y :=
    smbaSeqV_mem Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k
  have hv_dist :
      ‖smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k - x₀‖ ≤ D :=
    (mem_closedBall_iff_norm.mp (hR hvk)).trans (le_max_left R 0)
  have hgh_bd : ∀ η : Ω,
      ‖gh (smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k) η‖ ≤ B_h := by
    intro η
    set v := smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k
    have hlip := hs.lipschitz_grad η hvk hx₀
    have htri : ‖gh v η‖ ≤ ‖gh x₀ η‖ + ‖gh v η - gh x₀ η‖ := by
      simpa only [add_sub_cancel] using norm_add_le (gh x₀ η) (gh v η - gh x₀ η)
    have hLη : L η ≤ L' := (hL_max η).trans (le_max_left L_max 0)
    have hBη : ‖gh x₀ η‖ ≤ B' := (hgh₀ η).trans (le_max_left B₀ 0)
    have hprod : L η * ‖v - x₀‖ ≤ L' * D :=
      mul_le_mul hLη hv_dist (norm_nonneg _) hL'0
    linarith
  refine ⟨hBf _ hproj, hBf _ hxk, hgh_bd, fun η ↦ ?_⟩
  set v := smbaSeqV Y hneY hclY hconvY gf h gh L α β x₀ (fun t ↦ ξ t s) k
  have hLη : L η ≤ L' := (hL_max η).trans (le_max_left L_max 0)
  have hBη : ‖gh x₀ η‖ ≤ B' := (hgh₀ η).trans (le_max_left B₀ 0)
  have hMη : |h x₀ η| ≤ M' := (hh₀ η).trans (le_max_left M₀ 0)
  obtain ⟨hM_lo, hM_hi⟩ := abs_le.mp hMη
  have hsq : ‖v - x₀‖ ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hv_dist 2
  have hquad : L η / 2 * ‖v - x₀‖ ^ 2 ≤ L' / 2 * D ^ 2 := by
    have hL2 : L η / 2 ≤ L' / 2 := by linarith
    exact mul_le_mul hL2 hsq (sq_nonneg _) (by positivity)
  have hup : h v η ≤ M_h := by
    have hdesc := hs.descent hconvY η hx₀ hvk
    have hcs : ⟪gh x₀ η, v - x₀⟫ ≤ B_h * D := by
      have h1 : ⟪gh x₀ η, v - x₀⟫ ≤ ‖gh x₀ η‖ * ‖v - x₀‖ := real_inner_le_norm _ _
      have h2 : ‖gh x₀ η‖ ≤ B_h := hBη.trans (by dsimp [B_h]; linarith [mul_nonneg hL'0 hD0])
      exact h1.trans (mul_le_mul h2 hv_dist (norm_nonneg _) hBh0)
    dsimp [M_h]
    linarith
  have hlo : -M_h ≤ h v η := by
    have hdesc := hs.descent hconvY η hvk hx₀
    have hv_rev : ‖x₀ - v‖ = ‖v - x₀‖ := norm_sub_rev x₀ v
    rw [hv_rev] at hdesc
    have hcs : ⟪gh v η, x₀ - v⟫ ≤ B_h * D := by
      have h1 : ⟪gh v η, x₀ - v⟫ ≤ ‖gh v η‖ * ‖x₀ - v‖ := real_inner_le_norm _ _
      rw [hv_rev] at h1
      exact h1.trans (mul_le_mul (hgh_bd η) hv_dist (norm_nonneg _) hBh0)
    dsimp [M_h]
    linarith
  exact abs_le.mpr ⟨hlo, hup⟩

/-- Automatic boundedness of SMBA envelopes on a compact domain `Y` with finitely many constraints
`[Finite Ω]`: when `Y` is compact, `X ⊆ Y`, `x₀ ∈ Y`, `gf` is continuous on `Y`, and `h` satisfies
`IsSmoothConstraint Y h gh L`, there exist envelope constants satisfying `IsBoundedSMBA`. -/
theorem exists_isBoundedSMBA_of_isCompact_finite [Finite Ω] {S : Type*} {Y X : Set E}
    (hneX : X.Nonempty) (hclX : IsClosed X) (hconvX : Convex ℝ X) (hXY : X ⊆ Y)
    (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y) (hY_compact : IsCompact Y)
    {gf : E → E} (hgf : ContinuousOn gf Y) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L) {x₀ : E} (hx₀ : x₀ ∈ Y)
    (α : ℕ → ℝ) (β : ℝ) (ξ : ℕ → S → Ω) :
    ∃ B_f_bar B_f B_h M_h : ℝ,
      IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
        B_f_bar B_f B_h M_h := by
  by_cases hΩ : Nonempty Ω
  · have := Fintype.ofFinite Ω
    exact exists_isBoundedSMBA_of_isCompact hneX hclX hconvX hXY hneY hclY hconvY hY_compact hgf
      hs hx₀ (L_max := Finset.univ.sup' Finset.univ_nonempty L)
      (B₀ := Finset.univ.sup' Finset.univ_nonempty fun η ↦ ‖gh x₀ η‖)
      (M₀ := Finset.univ.sup' Finset.univ_nonempty fun η ↦ |h x₀ η|)
      (fun η ↦ Finset.le_sup' L (Finset.mem_univ η))
      (fun η ↦ Finset.le_sup' (fun ω ↦ ‖gh x₀ ω‖) (Finset.mem_univ η))
      (fun η ↦ Finset.le_sup' (fun ω ↦ |h x₀ ω|) (Finset.mem_univ η)) α β ξ
  · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    exact exists_isBoundedSMBA_of_isCompact hneX hclX hconvX hXY hneY hclY hconvY hY_compact hgf
      hs hx₀ (L_max := 0) (B₀ := 0) (M₀ := 0) (fun η ↦ isEmptyElim η) (fun η ↦ isEmptyElim η)
      (fun η ↦ isEmptyElim η) α β ξ

/-- Constant `\mathcal{B}_h^2 = max (B_h ^ 2) (M_h * L_max)` appearing in the convergence
analysis of SMBA. -/
def smbaBhSq (B_h M_h L_max : ℝ) : ℝ :=
  max (B_h ^ 2) (M_h * L_max)

/-- Definitional equality for `smbaBhSq`. -/
theorem smbaBhSq_def (B_h M_h L_max : ℝ) : smbaBhSq B_h M_h L_max = max (B_h ^ 2) (M_h * L_max) :=
  rfl

/-- `smbaBhSq B_h M_h L_max` is nonnegative. -/
theorem smbaBhSq_nonneg (B_h M_h L_max : ℝ) : 0 ≤ smbaBhSq B_h M_h L_max :=
  le_max_of_le_left (sq_nonneg B_h)

/-- If `B_h ≠ 0`, then `0 < smbaBhSq B_h M_h L_max`. -/
theorem smbaBhSq_pos_of_ne_zero {B_h : ℝ} (hB : B_h ≠ 0) (M_h L_max : ℝ) :
    0 < smbaBhSq B_h M_h L_max :=
  (sq_pos_of_ne_zero hB).trans_le (le_max_left _ _)

omit [CompleteSpace E] in
/-- Pathwise feasibility contraction for `smbaZ` toward any point `y ∈ X ⊆ Y`: when `h(·, ξ)` is
convex and smooth with constant `L ξ > 0` and `β ∈ [0, 1]`,
`‖smbaZ h gh L β v ξ - y‖ ^ 2 ≤ ‖v - y‖ ^ 2` for any `v ∈ Y`. -/
theorem norm_smbaZ_sub_sq_le_of_mem {Y : Set E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ ξ : Ω, ConvexOn ℝ Y (fun z ↦ h z ξ))
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {v y : E} (hv : v ∈ Y) (hy : y ∈ feasibleSet Y h) (ξ : Ω) :
    ‖smbaZ h gh L β v ξ - y‖ ^ 2 ≤ ‖v - y‖ ^ 2 := by
  set g := fun w ↦ h w ξ
  set gg := fun w ↦ gh w ξ
  set p := smbaParam g gg (L ξ) v
  have hhy : h y ξ ≤ 0 := mem_constraint_nonpos_of_mem_feasibleSet hy ξ
  have hyY : y ∈ Y := feasibleSet_subset_left Y h hy
  have hL : 0 < L ξ := hs.pos_L ξ
  by_cases hvle : h v ξ ≤ 0
  · rw [smbaZ_eq_self_of_nonpos β hvle]
  · have hvpos : 0 < h v ξ := not_le.mp hvle
    have hp_pos : 0 < p := smbaParam_pos_of_pos (g := g) (gg := gg) hL hvpos
    have hsup : h v ξ + ⟪gh v ξ, y - v⟫ ≤ h y ξ :=
      hs.supportingHyperplane hh ξ hv hyY
    have hinn : ⟪gh v ξ, y - v⟫ ≤ -(h v ξ) := by linarith
    have hzsplit : smbaZ h gh L β v ξ - y =
        (v - y) - (β * (h v ξ / p)) • gh v ξ := by
      rw [smbaZ_def, max_eq_left hvpos.le]
      change (v - (β * (h v ξ / p)) • gh v ξ) - y = _
      abel
    rw [hzsplit, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg
      (mul_nonneg hβ0 (div_nonneg hvpos.le hp_pos.le))]
    have hneg_inn : -⟪v - y, gh v ξ⟫ = ⟪gh v ξ, y - v⟫ := by
      rw [real_inner_comm, ← inner_neg_right, neg_sub]
    have hterm1 :
        -2 * (β * (h v ξ / p) * ⟪v - y, gh v ξ⟫) =
          2 * β * (h v ξ / p) * ⟪gh v ξ, y - v⟫ := by
      rw [show -2 * (β * (h v ξ / p) * ⟪v - y, gh v ξ⟫) =
          2 * β * (h v ξ / p) * (-⟪v - y, gh v ξ⟫) by ring, hneg_inn]
    have hstep1 :
        2 * β * (h v ξ / p) * ⟪gh v ξ, y - v⟫ ≤ -2 * β * ((h v ξ) ^ 2 / p) := by
      have hmul : 0 ≤ 2 * β * (h v ξ / p) := by positivity
      calc
        2 * β * (h v ξ / p) * ⟪gh v ξ, y - v⟫
          ≤ (2 * β * (h v ξ / p)) * (-(h v ξ)) :=
            mul_le_mul_of_nonneg_left hinn hmul
        _ = -2 * β * ((h v ξ) ^ 2 / p) := by ring
    have hnorm_gg : ‖gh v ξ‖ ^ 2 ≤ 2 * p := by
      linarith [half_norm_sq_le_smbaParam (g := g) (gg := gg) hL hvpos]
    have hterm2 :
        (β * (h v ξ / p) * ‖gh v ξ‖) ^ 2 ≤ 2 * β ^ 2 * ((h v ξ) ^ 2 / p) := by
      have heq : (β * (h v ξ / p) * ‖gh v ξ‖) ^ 2 =
          (β ^ 2 * (h v ξ) ^ 2 / p ^ 2) * ‖gh v ξ‖ ^ 2 := by ring
      rw [heq]
      have hmul :
          (β ^ 2 * (h v ξ) ^ 2 / p ^ 2) * ‖gh v ξ‖ ^ 2 ≤
            (β ^ 2 * (h v ξ) ^ 2 / p ^ 2) * (2 * p) :=
        mul_le_mul_of_nonneg_left hnorm_gg (by positivity)
      refine hmul.trans_eq ?_
      field_simp [hp_pos.ne']
    have hsum :
        -2 * β * ((h v ξ) ^ 2 / p) + 2 * β ^ 2 * ((h v ξ) ^ 2 / p) ≤ 0 := by
      have hpos_frac : 0 ≤ (h v ξ) ^ 2 / p := by positivity
      have h1mb : 0 ≤ 1 - β := by linarith
      have hprod : 0 ≤ 2 * β * (1 - β) * ((h v ξ) ^ 2 / p) := by positivity
      linarith
    linarith [hterm1]

/-- One-step distance bound to any feasible point `y ∈ feasibleSet Y h`:
`‖smbaStep ... α β ξ x - y‖ ≤ ‖x - y‖ + |α| * ‖gf x‖` when `β ∈ [0, 1]`. -/
theorem norm_smbaStep_sub_le {Y : Set E} (hne : Y.Nonempty) (hcl : IsClosed Y)
    (hconv : Convex ℝ Y) {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ ξ : Ω, ConvexOn ℝ Y (fun z ↦ h z ξ))
    {α β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {y : E} (hy : y ∈ feasibleSet Y h) (ξ : Ω) (x : E) :
    ‖smbaStep Y hne hcl hconv gf h gh L α β ξ x - y‖ ≤ ‖x - y‖ + |α| * ‖gf x‖ := by
  set v := smbaV Y hne hcl hconv gf α x
  set z := smbaZ h gh L β v ξ
  have hyY : y ∈ Y := feasibleSet_subset_left Y h hy
  have hx1 : ‖smbaStep Y hne hcl hconv gf h gh L α β ξ x - y‖ ≤ ‖z - y‖ := by
    rw [smbaStep_def, smbaX_def]
    simpa only [hilbertProj_eq_self hne hcl hconv hyY] using
      norm_hilbertProj_sub_hilbertProj_le Y hne hcl hconv z y
  have hz_sq : ‖z - y‖ ^ 2 ≤ ‖v - y‖ ^ 2 :=
    norm_smbaZ_sub_sq_le_of_mem hs hh hβ0 hβ1 (smbaV_mem ..) hy ξ
  have hzv : ‖z - y‖ ≤ ‖v - y‖ := by
    nlinarith [norm_nonneg (z - y), norm_nonneg (v - y)]
  have hvy : ‖v - y‖ ≤ ‖(x - α • gf x) - y‖ := by
    dsimp only [v, smbaV]
    simpa only [hilbertProj_eq_self hne hcl hconv hyY] using
      norm_hilbertProj_sub_hilbertProj_le Y hne hcl hconv (x - α • gf x) y
  have htri : ‖(x - α • gf x) - y‖ ≤ ‖x - y‖ + |α| * ‖gf x‖ := by
    calc
      ‖(x - α • gf x) - y‖ = ‖(x - y) - α • gf x‖ := by congr 1; abel
      _ ≤ ‖x - y‖ + ‖α • gf x‖ := norm_sub_le _ _
      _ = ‖x - y‖ + |α| * ‖gf x‖ := by rw [norm_smul, Real.norm_eq_abs]
  exact hx1.trans (hzv.trans (hvy.trans htri))

/-- Uniform pathwise norm bound on iterates `smbaSeqX` under bounded objective subgradients
`∀ t, ‖gf (x_t)‖ ≤ B_f`: for every `y ∈ feasibleSet Y h` and every `k : ℕ`,
`‖x_k - y‖ ≤ ‖x₀ - y‖ + (∑ t ∈ Finset.range k, |α t|) * B_f`. -/
theorem norm_smbaSeqX_sub_le {Y X : Set E} {hneX : X.Nonempty} {hclX : IsClosed X}
    {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y) (hconvY : Convex ℝ Y)
    {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hs : IsSmoothConstraint Y h gh L)
    (hh : ∀ ξ : Ω, ConvexOn ℝ Y (fun z ↦ h z ξ))
    {α : ℕ → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (x₀ : E) (ξ : ℕ → Ω)
    {B_f_bar B_f B_h M_h : ℝ}
    (hb : IsBoundedPath Y X hneX hclX hconvX hneY hclY hconvY gf h gh L α β x₀ ξ
      B_f_bar B_f B_h M_h)
    {y : E} (hy : y ∈ feasibleSet Y h) (k : ℕ) :
    ‖smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k - y‖ ≤
      ‖x₀ - y‖ + (∑ t ∈ Finset.range k, |α t|) * B_f := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := norm_smbaStep_sub_le hneY hclY hconvY (gf := gf) hs hh (α := α k) hβ0 hβ1
      hy (ξ k) (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k)
    have hgf : ‖gf (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k)‖ ≤ B_f := (hb k).2.1
    have hmul : |α k| * ‖gf (smbaSeqX Y hneY hclY hconvY gf h gh L α β x₀ ξ k)‖ ≤ |α k| * B_f :=
      mul_le_mul_of_nonneg_left hgf (abs_nonneg _)
    rw [smbaSeqX_succ, Finset.sum_range_succ, add_mul]
    linarith

end Bounds

/-! ### Measurability of SMBA transitions and sample-path sequences -/

section Measurability

private theorem measurable_fn_div {α : Type*} [MeasurableSpace α]
    {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x / g x) :=
  (show (fun x ↦ f x / g x) = f / g from funext fun _ ↦ rfl) ▸ (hf.div hg)

private theorem measurable_fn_sub {α G : Type*} [MeasurableSpace α] [MeasurableSpace G]
    [Sub G] [MeasurableSub₂ G] {f g : α → G} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x ↦ f x - g x) :=
  (show (fun x ↦ f x - g x) = f - g from funext fun _ ↦ rfl) ▸ (hf.sub hg)

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω]

/-- Joint Borel measurability of `(v, ξ) ↦ smbaParam (h · ξ) (gh · ξ) (L ξ) v`. -/
theorem measurable_smbaParam_uncurry {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) :
    Measurable (fun p : E × Ω ↦
      smbaParam (fun z ↦ h z p.2) (fun z ↦ gh z p.2) (L p.2) p.1) := by
  have hm_hp : Measurable (fun p : E × Ω ↦ h p.1 p.2) := hm_h
  have hm_ghp : Measurable (fun p : E × Ω ↦ gh p.1 p.2) := hm_gh
  have hm_Lp : Measurable (fun p : E × Ω ↦ L p.2) := hm_L.comp measurable_snd
  have hm_norm : Measurable (fun p : E × Ω ↦ ‖gh p.1 p.2‖) := hm_ghp.norm
  have hm_R : Measurable (fun p : E × Ω ↦
      quadBallRadius (fun z ↦ h z p.2) (fun z ↦ gh z p.2) (L p.2) p.1) := by
    have hq1 := measurable_fn_div (hm_norm.pow_const 2) (hm_Lp.pow_const 2)
    have hq2 := measurable_fn_div ((measurable_const (a := (2 : ℝ))).mul hm_hp) hm_Lp
    exact measurable_fn_sub hq1 hq2
  have hm_c : Measurable (fun p : E × Ω ↦
      quadBallCenter (fun z ↦ gh z p.2) (L p.2) p.1) :=
    measurable_fn_sub measurable_fst (hm_Lp.inv.smul hm_ghp)
  have hm_sqrt : Measurable (fun p : E × Ω ↦
      Real.sqrt (max (quadBallRadius (fun z ↦ h z p.2) (fun z ↦ gh z p.2) (L p.2) p.1) 0)) :=
    (hm_R.max (measurable_const (a := (0 : ℝ)))).sqrt
  have hm_dist : Measurable (fun p : E × Ω ↦
      ‖p.1 - quadBallCenter (fun z ↦ gh z p.2) (L p.2) p.1‖) :=
    (measurable_fn_sub measurable_fst hm_c).norm
  have hm_num : Measurable (fun p : E × Ω ↦ max (h p.1 p.2) 0 * L p.2) :=
    (hm_hp.max (measurable_const (a := (0 : ℝ)))).mul hm_Lp
  have hm_den : Measurable (fun p : E × Ω ↦
      1 - Real.sqrt (max (quadBallRadius (fun z ↦ h z p.2) (fun z ↦ gh z p.2) (L p.2) p.1) 0) /
        ‖p.1 - quadBallCenter (fun z ↦ gh z p.2) (L p.2) p.1‖) :=
    measurable_fn_sub (measurable_const (a := (1 : ℝ))) (measurable_fn_div hm_sqrt hm_dist)
  exact measurable_fn_div hm_num hm_den

/-- Borel measurability of `smbaV`. -/
theorem measurable_smbaV [CompleteSpace E] (Y : Set E) (hne : Y.Nonempty) (hcl : IsClosed Y)
    (hconv : Convex ℝ Y) {gf : E → E} (hm_gf : Measurable gf) (α : ℝ) :
    Measurable (smbaV Y hne hcl hconv gf α) := by
  refine (measurable_hilbertProj Y hne hcl hconv).comp ?_
  exact measurable_fn_sub measurable_id (measurable_const.smul hm_gf)

/-- Joint Borel measurability of `(v, ξ) ↦ smbaZ h gh L β v ξ`. -/
theorem measurable_smbaZ_uncurry {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh))
    (hm_L : Measurable L) (β : ℝ) :
    Measurable (fun p : E × Ω ↦ smbaZ h gh L β p.1 p.2) := by
  have hm_hp : Measurable (fun p : E × Ω ↦ h p.1 p.2) := hm_h
  have hm_ghp : Measurable (fun p : E × Ω ↦ gh p.1 p.2) := hm_gh
  have hm_p := measurable_smbaParam_uncurry hm_h hm_gh hm_L
  have hm_div := measurable_fn_div (hm_hp.max (measurable_const (a := (0 : ℝ)))) hm_p
  have hm_coeff : Measurable (fun p : E × Ω ↦
      β * (max (h p.1 p.2) 0 /
        smbaParam (fun z ↦ h z p.2) (fun z ↦ gh z p.2) (L p.2) p.1)) :=
    (measurable_const (a := β)).mul hm_div
  exact measurable_fn_sub measurable_fst (hm_coeff.smul hm_ghp)

/-- Joint Borel measurability of `(x, ξ) ↦ smbaStep ... α β ξ x`. -/
theorem measurable_smbaStep_uncurry [CompleteSpace E] (Y : Set E) (hne : Y.Nonempty)
    (hcl : IsClosed Y) (hconv : Convex ℝ Y) {gf : E → E} {h : E → Ω → ℝ} {gh : E → Ω → E}
    {L : Ω → ℝ} (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L) (α β : ℝ) :
    Measurable (fun p : E × Ω ↦ smbaStep Y hne hcl hconv gf h gh L α β p.2 p.1) := by
  have hmV : Measurable (fun p : E × Ω ↦ smbaV Y hne hcl hconv gf α p.1) :=
    (measurable_smbaV Y hne hcl hconv hm_gf α).comp measurable_fst
  have hmZ : Measurable (fun p : E × Ω ↦ smbaZ h gh L β
      (smbaV Y hne hcl hconv gf α p.1) p.2) :=
    (measurable_smbaZ_uncurry hm_h hm_gh hm_L β).comp (hmV.prodMk measurable_snd)
  exact (measurable_hilbertProj Y hne hcl hconv).comp hmZ

end Measurability

end Papers.arxiv_2402_15016

end
