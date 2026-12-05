module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2402_13803.AsymptoticComparisonVel

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Papers.arxiv_2402_13803.TriangularCollapse

/-!
# Asymptotic Comparison in Non-Vanishing and Zhou–Kadanoff Regimes

Formalization of Sections 3.3.2–3.3.4 (`main.tex`, lines 844–965)
of Théophile Dolmaire and Juan J. L. Velázquez, *Collapse of inelastic hard spheres in dimension
$d \geq 2$* (`arXiv:2402.13803v1`), proved under standard Lean axioms.

## Main declarations

- Section 3.3.2: `sep_isBigO_eta₂_sq_of_vel₂_ge`,
  `step_dt_isBigO_neg_eta₂_of_vel₂_ge`, `nextSep_isBigO_step_dt_mul_eta₁_sub_eta₂_of_vel₂_ge`,
  `collisionMap_eta₁_isBigO_of_vel₂_ge`, `collisionMap_ω₁_sub_isBigO_step_dt`,
  `collisionMap_ω₂_sub_isBigO_step_dt`, `collisionMap_tang₁_sub_isBigO_neg_eta₂_of_vel₂_ge`,
  `collisionMap_tang₂_sub_isBigO_step_dt`, `neg_eta₂_le_of_prev_p02`, `eventually_prev_p02`,
  `step_dt_isBigO_eta₁_of_vel₂_ge`, `nextSep_isBigO_eta₁_mul_step_dt_of_vel₂_ge`,
  `asymptotic_comparison_nonvanishing`, `asymptotic_comparison_nonvanishing_consecutive012`.
- Section 3.3.3: `collisionMap_eta₂_approx_isLittleO`,
  `collisionMap_eta₁_approx_cos_isLittleO`, `collisionMap_eta₁_approx_limitAngle_isLittleO`.
- Section 3.3.4: `pairZkParam`, `pairZkParam_def`,
  `pairZkParam_eq_zkParam_of_p02`, `pairZkParam_perm`, `IsZKRegime`, `isZKRegime_def`,
  `step_dt_div_sep_div_neg_eta₂_tendsto_one`, `tendsto_zkParam_zero_iff_sep_div_eta₂_sq_zero`,
  `step_dt_isLittleO_neg_eta₂_of_zkParam_tendsto_zero`, `IsZKRegime.step_dt_isLittleO_neg_eta₂`,
  `sep_div_eta₂_sq_tendsto_zero_of_step_dt_isLittleO`, `zkParam_tendsto_zero_of_step_dt_isLittleO`.

## Source correspondence

Corresponds to `main.tex`, lines 844–965:
`\label{PROPOSS3.3AsympCompa__II_}`, `\label{SSSCT3.3.2ConsqRegimTau<E}`
(`\eqref{SECT6EquatSysteApproxEta_}`), and `\label{SSSCT3.3.5CondiSuffiT<<Et}`
(`\eqref{EQUATSS3.3CompaAsympTauV3}`, Definition of Zhou–Kadanoff regime).

## Formalization Notes

- In `\label{PROPOSS3.3AsympCompa__II_}` (`main.tex:877`, `\eqref{EQUATSS3.3PROPOComp2_d'__}`),
  the bound $d'_n = \mathcal{O}(\eta_{1,n} \tau_n)$ is deduced from
  $d'_n = \mathcal{O}(\tau_n (\eta_{1,n} - \eta_{2,n}))$ without explicitly proving
  $-\eta_{2,n} = \mathcal{O}(\eta_{1,n})$; we supply this step unconditionally using
  `IsInelasticCollapse.not_all_infCollides` (`TriangularCollapse.lean`), `eventually_prev_p02`,
  and `neg_eta₂_le_of_prev_p02`.
-/

public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace
open Asymptotics Filter

/-! ### 1. Non-vanishing relative velocities -/

section NonVanishingRegime

variable {d : ℕ}

namespace IsInelasticCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

private lemma eventually_step_dt_le_of_vel₂_ge (h : IsInelasticCollapse r z τStar t p)
    {φ : ℕ → ℕ} (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hO : (fun n ↦ t (φ n + 1) - t (φ n)) =O[atTop]
      (fun n ↦ -(CollisionState.ofState (z (t (φ n)))).eta₂)) :
    ∃ C ≥ 0, ∀ᶠ n in atTop,
      t (φ n + 1) - t (φ n) ≤ C * (-(CollisionState.ofState (z (t (φ n)))).eta₂) := by
  rcases hO.bound with ⟨C, hC⟩
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC] with n hn
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨_, _, hτ_pos, hη₂_pos⟩
  rw [Real.norm_of_nonneg hτ_pos.le, Real.norm_of_nonneg hη₂_pos.le] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hη₂_pos.le)

/-- Under a uniform eventual positive lower bound on `‖(c n).vel₂‖`, `(c n).sep =O[atTop]
(c n).eta₂ ^ 2`. -/
theorem sep_isBigO_eta₂_sq_of_vel₂_ge (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (φ n)))).vel₂‖) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    (fun n ↦ (c n).sep) =O[atTop] (fun n ↦ (c n).eta₂ ^ 2) := by
  intro c
  rcases h.exists_sep_bound with ⟨B, hB, hsepB⟩
  rcases hw with ⟨wBar, hw_pos, hw_ev⟩
  refine isBigO_of_eventually_nonneg_le ((1 + B) ^ 2 / (2 * wBar ^ 2)) ?_
  filter_upwards [hw_ev] with n hn
  have hc := h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2
  have hη_sq : 0 < (c n).eta₂ ^ 2 := sq_pos_of_neg hc.eta₂_neg
  have hzk := hc.zkParam_lt_one
  rw [CollisionState.zkParam_def,
    div_lt_one (mul_pos (sq_pos_of_pos (by linarith [hc.sep_pos])) hη_sq)] at hzk
  have hnum : 2 * wBar ^ 2 * (c n).sep ≤ (c n).sep * (2 + (c n).sep) * ‖(c n).vel₂‖ ^ 2 := by
    have hmul := mul_le_mul (show 2 ≤ 2 + (c n).sep by linarith [hc.sep_pos])
      (pow_le_pow_left₀ hw_pos.le hn 2) (sq_nonneg wBar) (by linarith [hc.sep_pos])
    nlinarith [hc.sep_pos]
  have hrhs : (1 + (c n).sep) ^ 2 * (c n).eta₂ ^ 2 ≤ (1 + B) ^ 2 * (c n).eta₂ ^ 2 :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [hc.sep_pos]) (by linarith [hsepB (φ n)]) 2) hη_sq.le
  rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < 2 * wBar ^ 2 by positivity)]
  exact ⟨hc.sep_pos.le, by linarith⟩

/-- Under a uniform eventual positive lower bound on `‖(c n).vel₂‖`, the step time satisfies
`τ =O[atTop] (fun n ↦ -(c n).eta₂)`. -/
theorem step_dt_isBigO_neg_eta₂_of_vel₂_ge (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (φ n)))).vel₂‖) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    (fun n ↦ t (φ n + 1) - t (φ n)) =O[atTop] (fun n ↦ -(c n).eta₂) := by
  intro c
  rcases (h.sep_isBigO_eta₂_sq_of_vel₂_ge hpφ hw).bound with ⟨C, hC⟩
  refine isBigO_of_eventually_nonneg_le (2 * |C|) ?_
  filter_upwards [hC] with n hn
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hτ_pos, hη₂_pos⟩
  rw [Real.norm_of_nonneg hc.sep_pos.le, Real.norm_of_nonneg (sq_nonneg _)] at hn
  have hsep_le : (c n).sep ≤ |C| * (c n).eta₂ ^ 2 :=
    hn.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))
  have hdiv_le : 2 * (c n).sep / (-(c n).eta₂) ≤ 2 * |C| * (-(c n).eta₂) := by
    rw [div_le_iff₀ hη₂_pos]
    nlinarith [show (c n).eta₂ ^ 2 = (-(c n).eta₂) * (-(c n).eta₂) by ring]
  exact ⟨hτ_pos.le, (hτ ▸ collisionTime_le_two_sep_div hc).trans hdiv_le⟩

/-- Under a uniform eventual positive lower bound on `‖(c n).vel₂‖`, `nextSep (c n) =O[atTop]
τ n * ((c n).eta₁ + (-(c n).eta₂))`. -/
theorem nextSep_isBigO_step_dt_mul_eta₁_sub_eta₂_of_vel₂_ge
    (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (φ n)))).vel₂‖) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ nextSep (c n)) =O[atTop] (fun n ↦ τ n * ((c n).eta₁ + (-(c n).eta₂))) := by
  intro c τ
  rcases h.eventually_step_dt_le_of_vel₂_ge hpφ
    (h.step_dt_isBigO_neg_eta₂_of_vel₂_ge hpφ hw) with ⟨C, _, hC⟩
  refine (h.nextSep_isBigO_step_dt_mul hpφ).trans (isBigO_of_eventually_nonneg_le (max 1 C) ?_)
  filter_upwards [hC] with n hτ_le
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, _, hτ_pos, hη₂_pos⟩
  have hsum : (c n).eta₁ + τ n ≤ max 1 C * ((c n).eta₁ + (-(c n).eta₂)) := by
    have := le_max_left 1 C; have := le_max_right 1 C; nlinarith [hc.eta₁_pos, hη₂_pos]
  exact ⟨mul_nonneg hτ_pos.le (add_nonneg hc.eta₁_pos.le hτ_pos.le),
    (mul_le_mul_of_nonneg_left hsum hτ_pos.le).trans_eq (by ring)⟩

/-- Under a uniform eventual positive lower bound on `‖(c n).vel₂‖`, `(c' n).eta₁ =O[atTop]
(c n).eta₁ + (-(c n).eta₂)`. -/
theorem collisionMap_eta₁_isBigO_of_vel₂_ge (h : IsInelasticCollapse r z τStar t p)
    {φ : ℕ → ℕ} (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (φ n)))).vel₂‖) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    (fun n ↦ (c' n).eta₁) =O[atTop] (fun n ↦ (c n).eta₁ + (-(c n).eta₂)) := by
  intro c c'
  rcases h.eventually_step_dt_le_of_vel₂_ge hpφ
    (h.step_dt_isBigO_neg_eta₂_of_vel₂_ge hpφ hw) with ⟨C, hC_nn, hC⟩
  let E := totalKineticEnergy (z 0)
  refine (h.collisionMap_eta₁_isBigO hpφ).trans
    (isBigO_of_eventually_nonneg_le (1 + C * (8 * E)) ?_)
  filter_upwards [hC] with n hτ_le
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, _, hτ_pos, hη₂_pos⟩
  have ht₁_sq : ‖(c n).tang₁‖ ^ 2 ≤ 8 * E := by
    have hv := (h.vel_eta_tang_bounds hc).1
    rw [(c n).norm_sq_vel₁ hc.norm_ω₁] at hv; linarith [sq_nonneg (c n).eta₁]
  have hprod : (t (φ n + 1) - t (φ n)) * ‖(c n).tang₁‖ ^ 2 ≤ C * (8 * E) * (-(c n).eta₂) :=
    (mul_le_mul hτ_le ht₁_sq (sq_nonneg _) (mul_nonneg hC_nn hη₂_pos.le)).trans_eq (by ring)
  have hE : 0 ≤ C * (8 * E) :=
    mul_nonneg hC_nn (mul_nonneg (by norm_num) (totalKineticEnergy_nonneg (z 0)))
  exact ⟨by have := hc.eta₁_pos.le; positivity, by nlinarith [hc.eta₁_pos, hη₂_pos]⟩

/-- Energy-bounded simplification `(c' n).ω₁ - (c n).ω₁ =O[atTop] τ`. -/
theorem collisionMap_ω₁_sub_isBigO_step_dt (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ (c' n).ω₁ - (c n).ω₁) =O[atTop] τ := by
  intro c c' τ
  let M := Real.sqrt (8 * totalKineticEnergy (z 0))
  refine (h.collisionMap_ω₁_sub_isBigO hpφ).trans
    (isBigO_of_eventually_nonneg_le (2 * M) (Eventually.of_forall fun n ↦ ?_))
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, _, hτ_pos, _⟩
  have hb := h.vel_eta_tang_bounds hc
  exact ⟨by have := hc.eta₁_pos.le; positivity, by nlinarith [hb.2.2.1, hb.2.2.2.1, hτ_pos]⟩

/-- Energy-bounded simplification `(c' n).ω₂ - (c n).ω₂ =O[atTop] τ`. -/
theorem collisionMap_ω₂_sub_isBigO_step_dt (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ (c' n).ω₂ - (c n).ω₂) =O[atTop] τ := by
  intro c c' τ
  let M := Real.sqrt (8 * totalKineticEnergy (z 0))
  refine (h.collisionMap_ω₂_sub_isBigO hpφ).trans
    (isBigO_of_eventually_nonneg_le (2 * M) (Eventually.of_forall fun n ↦ ?_))
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, _, hτ_pos, _⟩
  have hb := h.vel_eta_tang_bounds hc
  exact ⟨by positivity, by nlinarith [hb.2.2.2.2.1, hb.2.2.2.2.2, hτ_pos]⟩

/-- Under a uniform eventual positive lower bound on `‖(c n).vel₂‖`, `(c' n).tang₁ - (c n).tang₁
=O[atTop] (fun n ↦ -(c n).eta₂)`. -/
theorem collisionMap_tang₁_sub_isBigO_neg_eta₂_of_vel₂_ge
    (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (φ n)))).vel₂‖) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    (fun n ↦ (c' n).tang₁ - (c n).tang₁) =O[atTop] (fun n ↦ -(c n).eta₂) := by
  intro c c'
  rcases h.eventually_step_dt_le_of_vel₂_ge hpφ
    (h.step_dt_isBigO_neg_eta₂_of_vel₂_ge hpφ hw) with ⟨C, hC_nn, hC⟩
  let M := Real.sqrt (8 * totalKineticEnergy (z 0))
  refine (h.collisionMap_tang₁_sub_isBigO hpφ).trans
    (isBigO_of_eventually_nonneg_le (C * M ^ 2 + C * τStar * M ^ 2 + C * M ^ 2 + 1) ?_)
  filter_upwards [hC] with n hτ_le
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, _, hτ_pos, hη₂_pos⟩
  have hb := h.vel_eta_tang_bounds hc
  have hη₁_sq : (c n).eta₁ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hc.eta₁_pos.le hb.2.2.1 2
  have ht₁_sq : ‖(c n).tang₁‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb.2.2.2.1 2
  have hηt : (c n).eta₁ * ‖(c n).tang₁‖ ≤ M ^ 2 :=
    (mul_le_mul hb.2.2.1 hb.2.2.2.1 (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hτ_sq : (t (φ n + 1) - t (φ n)) ^ 2 ≤ τStar * (C * (-(c n).eta₂)) := by
    rw [sq]; exact mul_le_mul (h.step_dt_le_τStar (φ n)) hτ_le hτ_pos.le h.τStar_pos.le
  have h1 : (t (φ n + 1) - t (φ n)) * (c n).eta₁ ^ 2 ≤ C * M ^ 2 * (-(c n).eta₂) :=
    (mul_le_mul hτ_le hη₁_sq (sq_nonneg _) (mul_nonneg hC_nn hη₂_pos.le)).trans_eq (by ring)
  have h2 : (t (φ n + 1) - t (φ n)) ^ 2 * (c n).eta₁ * ‖(c n).tang₁‖ ≤
      C * τStar * M ^ 2 * (-(c n).eta₂) := by
    rw [mul_assoc]
    exact (mul_le_mul hτ_sq hηt (mul_nonneg hc.eta₁_pos.le (norm_nonneg _))
      (mul_nonneg h.τStar_pos.le (mul_nonneg hC_nn hη₂_pos.le))).trans_eq (by ring)
  have h3 : (t (φ n + 1) - t (φ n)) * ‖(c n).tang₁‖ ^ 2 ≤ C * M ^ 2 * (-(c n).eta₂) :=
    (mul_le_mul hτ_le ht₁_sq (sq_nonneg _) (mul_nonneg hC_nn hη₂_pos.le)).trans_eq (by ring)
  exact ⟨by have := hc.eta₁_pos.le; positivity, by linarith⟩

/-- Energy-bounded simplification `(c' n).tang₂ - (c n).tang₂ =O[atTop] τ`. -/
theorem collisionMap_tang₂_sub_isBigO_step_dt (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ (c' n).tang₂ - (c n).tang₂) =O[atTop] τ := by
  intro c c' τ
  let E := totalKineticEnergy (z 0)
  refine (h.collisionMap_tang₂_sub_isBigO hpφ).trans
    (isBigO_of_eventually_nonneg_le (8 * E) (Eventually.of_forall fun n ↦ ?_))
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, _, hτ_pos, _⟩
  have hv₂ := (h.vel_eta_tang_bounds hc).2.1
  rw [(c n).norm_sq_vel₂ hc.norm_ω₂] at hv₂
  exact ⟨by positivity, by
    rw [← mul_add]; exact (mul_le_mul_of_nonneg_left hv₂ hτ_pos.le).trans_eq (by ring)⟩

/-- Predecessor `.p02` normal-velocity comparison: whenever `0 < m`, `p (m - 1) = .p02`, and
`p m = .p01`, `-(c_m).eta₂ ≤ ((1 + r) / (2 * r)) * (c_m).eta₁`. -/
theorem neg_eta₂_le_of_prev_p02 (h : IsInelasticCollapse r z τStar t p) {m : ℕ}
    (hm : 0 < m) (hp_prev : p (m - 1) = .p02) (hp_cur : p m = .p01) :
    -(CollisionState.ofState (z (t m))).eta₂ ≤
      ((1 + r) / (2 * r)) * (CollisionState.ofState (z (t m))).eta₁ := by
  let k := m - 1; have hkm : k + 1 = m := by omega
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let cPrev := CollisionState.ofState ((z (t k)).perm σ)
  have hcPrev : cPrev.IsNextCollision02 := (h.perm σ).isNextCollision02_of_p01_p02
    (by rw [hp_prev]; rfl) (by rw [hkm, hp_cur]; rfl)
  have hcm : CollisionState.ofState (z (t m)) = (collisionMap r cPrev).swap :=
    hkm ▸ flowStep_eq_collisionMap_swap_of_p02 h.flow hp_prev (hkm.symm ▸ hp_cur)
  have hη₁ : (CollisionState.ofState (z (t m))).eta₁ =
      r * (1 + cPrev.sep) * Real.sqrt (1 - cPrev.zkParam) * (-cPrev.eta₂) := by
    rw [hcm, CollisionState.swap_eta₁, collisionMap_eta₂_collSpec r hcPrev]
  have hη₂ : (CollisionState.ofState (z (t m))).eta₂ =
      cPrev.eta₁ / (1 + nextSep cPrev) - (1 + r) / 2 * (1 + cPrev.sep) *
          Real.sqrt (1 - cPrev.zkParam) *
          (-⟪(collisionMap r cPrev).ω₂, (collisionMap r cPrev).ω₁⟫) * (-cPrev.eta₂) +
        collisionTime cPrev * ‖cPrev.vel₁‖ ^ 2 / (1 + nextSep cPrev) := by
    rw [hcm, CollisionState.swap_eta₂, collisionMap_eta₁_collSpec r hcPrev]
  have h1d' : 0 < 1 + nextSep cPrev := by linarith [nextSep_pos hcPrev]
  have hterm1 : 0 ≤ cPrev.eta₁ / (1 + nextSep cPrev) := div_nonneg hcPrev.eta₁_pos.le h1d'.le
  have hterm3 : 0 ≤ collisionTime cPrev * ‖cPrev.vel₁‖ ^ 2 / (1 + nextSep cPrev) :=
    div_nonneg (mul_nonneg (collisionTime_pos hcPrev).le (sq_nonneg _)) h1d'.le
  have hcos : -⟪(collisionMap r cPrev).ω₂, (collisionMap r cPrev).ω₁⟫ ≤ 1 := by
    rw [real_inner_comm]; exact (neg_le_abs _).trans (abs_inner_collisionMap_ω_le (r := r) hcPrev)
  have hcoeff : 0 ≤ (1 + r) / 2 * (1 + cPrev.sep) * Real.sqrt (1 - cPrev.zkParam) *
      (-cPrev.eta₂) := by
    have := h.r_pos.le; have := hcPrev.sep_pos.le; have := (neg_pos.mpr hcPrev.eta₂_neg).le
    positivity
  have hmul : (1 + r) / 2 * (1 + cPrev.sep) * Real.sqrt (1 - cPrev.zkParam) *
      (-⟪(collisionMap r cPrev).ω₂, (collisionMap r cPrev).ω₁⟫) * (-cPrev.eta₂) ≤
      ((1 + r) / (2 * r)) * (CollisionState.ofState (z (t m))).eta₁ := by
    rw [mul_right_comm _ (-⟪_, _⟫) (-cPrev.eta₂)]
    refine (mul_le_of_le_one_right hcoeff hcos).trans_eq ?_
    rw [hη₁]; field_simp [h.r_pos.ne']
  linarith [hη₂]

/-- Every strictly monotone `(0, 1) → (0, 2)` subsequence in a three-particle inelastic collapse
eventually has `0 < φ n` and predecessor `p (φ n - 1) = .p02`. -/
theorem eventually_prev_p02 (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    ∀ᶠ n in atTop, 0 < φ n ∧ p (φ n - 1) = .p02 := by
  have hinf := infCollides_of_subseq hφ hpφ
  have hnot12 : ¬ infCollides p .p12 := fun h12 ↦
    h.not_all_infCollides fun q ↦ by cases q <;> [exact hinf.1; exact hinf.2; exact h12]
  rw [infCollides_def] at hnot12; push Not at hnot12
  rcases hnot12 with ⟨N₀, hN₀⟩
  rw [eventually_atTop]
  refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
  have hφ_ge : N₀ + 1 ≤ φ n := hn.trans (hφ.id_le n)
  have hne12 : p (φ n - 1) ≠ .p12 := hN₀ (φ n - 1) (by omega)
  have hne01 : p (φ n - 1) ≠ .p01 := by
    have hsucc := h.flow.pair_succ_ne h.r_pos (φ n - 1)
    rw [show (φ n - 1) + 1 = φ n by omega, (hpφ n).1] at hsucc; exact hsucc.symm
  refine ⟨by omega, ?_⟩
  cases hp : p (φ n - 1) <;> [exact absurd hp hne01; rfl; exact absurd hp hne12]

/-- Under a uniform eventual positive lower bound on `‖(c n).vel₂‖` along a strictly monotone
`(0, 1) → (0, 2)` subsequence, `τ =O[atTop] (fun n ↦ (c n).eta₁)`. -/
theorem step_dt_isBigO_eta₁_of_vel₂_ge (h : IsInelasticCollapse r z τStar t p)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (φ n)))).vel₂‖) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    (fun n ↦ t (φ n + 1) - t (φ n)) =O[atTop] (fun n ↦ (c n).eta₁) := by
  intro c
  refine (h.step_dt_isBigO_neg_eta₂_of_vel₂_ge hpφ hw).trans
    (isBigO_of_eventually_nonneg_le ((1 + r) / (2 * r)) ?_)
  filter_upwards [h.eventually_prev_p02 hφ hpφ] with n ⟨hn_pos, hn_prev⟩
  exact ⟨(neg_pos.mpr (h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2).eta₂_neg).le,
    h.neg_eta₂_le_of_prev_p02 hn_pos hn_prev (hpφ n).1⟩

/-- Under a uniform eventual positive lower bound on `‖(c n).vel₂‖` along a strictly monotone
`(0, 1) → (0, 2)` subsequence, `nextSep (c n) =O[atTop] (c n).eta₁ * τ n`. -/
theorem nextSep_isBigO_eta₁_mul_step_dt_of_vel₂_ge
    (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (φ n)))).vel₂‖) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ nextSep (c n)) =O[atTop] (fun n ↦ (c n).eta₁ * τ n) := by
  intro c τ
  refine (h.nextSep_isBigO_step_dt_mul_eta₁_sub_eta₂_of_vel₂_ge hpφ hw).trans
    (isBigO_of_eventually_nonneg_le (1 + (1 + r) / (2 * r)) ?_)
  filter_upwards [h.eventually_prev_p02 hφ hpφ] with n ⟨hn_pos, hn_prev⟩
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, _, hτ_pos, hη₂_pos⟩
  have hsum : (c n).eta₁ + -(c n).eta₂ ≤ (1 + (1 + r) / (2 * r)) * (c n).eta₁ := by
    linarith [h.neg_eta₂_le_of_prev_p02 hn_pos hn_prev (hpφ n).1]
  refine ⟨mul_nonneg hτ_pos.le (add_nonneg hc.eta₁_pos.le hη₂_pos.le), ?_⟩
  exact (mul_le_mul_of_nonneg_left hsum hτ_pos.le).trans_eq (by ring)

/-- Bundled asymptotic comparison in the non-vanishing regime
along any strictly monotone `(0, 1) → (0, 2)` collision subsequence. -/
theorem asymptotic_comparison_nonvanishing (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (φ n)))).vel₂‖) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    τ =O[atTop] (fun n ↦ -(c n).eta₂) ∧
    (fun n ↦ (c n).sep) =O[atTop] (fun n ↦ (c n).eta₂ ^ 2) ∧
    (fun n ↦ nextSep (c n)) =O[atTop] (fun n ↦ (c n).eta₁ * τ n) ∧
    (fun n ↦ (c' n).eta₁) =O[atTop] (fun n ↦ (c n).eta₁ + (-(c n).eta₂)) ∧
    (fun n ↦ (c' n).eta₂) =O[atTop] (fun n ↦ -(c n).eta₂) ∧
    (fun n ↦ (c' n).ω₁ - (c n).ω₁) =O[atTop] τ ∧
    (fun n ↦ (c' n).ω₂ - (c n).ω₂) =O[atTop] τ ∧
    (fun n ↦ (c' n).tang₁ - (c n).tang₁) =O[atTop] (fun n ↦ -(c n).eta₂) ∧
    (fun n ↦ (c' n).tang₂ - (c n).tang₂) =O[atTop] τ :=
  ⟨h.step_dt_isBigO_neg_eta₂_of_vel₂_ge hpφ hw, h.sep_isBigO_eta₂_sq_of_vel₂_ge hpφ hw,
   h.nextSep_isBigO_eta₁_mul_step_dt_of_vel₂_ge hφ hpφ hw,
   h.collisionMap_eta₁_isBigO_of_vel₂_ge hpφ hw, h.collisionMap_eta₂_isBigO hpφ,
   h.collisionMap_ω₁_sub_isBigO_step_dt hpφ, h.collisionMap_ω₂_sub_isBigO_step_dt hpφ,
   h.collisionMap_tang₁_sub_isBigO_neg_eta₂_of_vel₂_ge hpφ hw,
   h.collisionMap_tang₂_sub_isBigO_step_dt hpφ⟩

/-- Canonical instantiation of `asymptotic_comparison_nonvanishing` along `consecutive012Index p`.
-/
theorem asymptotic_comparison_nonvanishing_consecutive012 (h : IsInelasticCollapse r z τStar t p)
    (hp : infConsecutive012 p)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (consecutive012Index p n)))).vel₂‖) :
    let φ := consecutive012Index p
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    τ =O[atTop] (fun n ↦ -(c n).eta₂) ∧
    (fun n ↦ (c n).sep) =O[atTop] (fun n ↦ (c n).eta₂ ^ 2) ∧
    (fun n ↦ nextSep (c n)) =O[atTop] (fun n ↦ (c n).eta₁ * τ n) ∧
    (fun n ↦ (c' n).eta₁) =O[atTop] (fun n ↦ (c n).eta₁ + (-(c n).eta₂)) ∧
    (fun n ↦ (c' n).eta₂) =O[atTop] (fun n ↦ -(c n).eta₂) ∧
    (fun n ↦ (c' n).ω₁ - (c n).ω₁) =O[atTop] τ ∧
    (fun n ↦ (c' n).ω₂ - (c n).ω₂) =O[atTop] τ ∧
    (fun n ↦ (c' n).tang₁ - (c n).tang₁) =O[atTop] (fun n ↦ -(c n).eta₂) ∧
    (fun n ↦ (c' n).tang₂ - (c n).tang₂) =O[atTop] τ :=
  h.asymptotic_comparison_nonvanishing (strictMono_consecutive012Index hp)
    (pair_consecutive012Index hp) hw

end IsInelasticCollapse

end NonVanishingRegime

/-! ### 2. Consequences of the regime `τ ≪ η` -/

section FlatSurfaceApproximation

variable {d : ℕ}

namespace IsInelasticCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

private lemma neg_eta₂_isBigO_sum (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    (fun n ↦ -(c n).eta₂) =O[atTop] (fun n ↦ (c n).eta₁ + (-(c n).eta₂)) :=
  isBigO_of_eventually_nonneg_le 1 (Eventually.of_forall fun n ↦ by
    have hc := h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2
    exact ⟨(neg_pos.mpr hc.eta₂_neg).le, by linarith [hc.eta₁_pos]⟩)

private lemma vel_sq_mul_step_dt_isBigO (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ τ n * ‖(c n).vel₁‖ ^ 2) =O[atTop] τ ∧
      (fun n ↦ τ n * ‖(c n).vel₂‖ ^ 2) =O[atTop] τ := by
  let E := totalKineticEnergy (z 0)
  refine ⟨isBigO_of_eventually_nonneg_le (8 * E) (Eventually.of_forall fun n ↦ ?_),
      isBigO_of_eventually_nonneg_le (8 * E) (Eventually.of_forall fun n ↦ ?_)⟩ <;>
    · rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, _, hτ_pos, _⟩
      have hb := h.vel_eta_tang_bounds hc
      refine ⟨mul_nonneg hτ_pos.le (sq_nonneg _), ?_⟩
      rw [mul_comm]
      first | exact mul_le_mul_of_nonneg_right hb.1 hτ_pos.le
            | exact mul_le_mul_of_nonneg_right hb.2.1 hτ_pos.le

private lemma tendsto_step_dt_zero_of_isLittleO (h : IsInelasticCollapse r z τStar t p)
    {φ : ℕ → ℕ} (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hτ : (fun n ↦ t (φ n + 1) - t (φ n)) =o[atTop]
      (fun n ↦ (CollisionState.ofState (z (t (φ n)))).eta₁ +
        (-(CollisionState.ofState (z (t (φ n)))).eta₂))) :
    Tendsto (fun n ↦ t (φ n + 1) - t (φ n)) atTop (nhds 0) := by
  let M := Real.sqrt (8 * totalKineticEnergy (z 0))
  have hO : (fun n ↦ (CollisionState.ofState (z (t (φ n)))).eta₁ +
      (-(CollisionState.ofState (z (t (φ n)))).eta₂)) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    isBigO_of_eventually_nonneg_le (2 * M) (Eventually.of_forall fun n ↦ by
      have hc := h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2
      have hb := h.vel_eta_tang_bounds hc
      exact ⟨add_nonneg hc.eta₁_pos.le (neg_pos.mpr hc.eta₂_neg).le,
        by linarith [hb.2.2.1, hb.2.2.2.2.1]⟩)
  exact (isLittleO_one_iff ℝ).mp (hτ.trans_isBigO hO)

private lemma tendsto_sep_zero_of_step_dt_tendsto_zero (h : IsInelasticCollapse r z τStar t p)
    {φ : ℕ → ℕ} (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hτ0 : Tendsto (fun n ↦ t (φ n + 1) - t (φ n)) atTop (nhds 0)) :
    Tendsto (fun n ↦ (CollisionState.ofState (z (t (φ n)))).sep) atTop (nhds 0) := by
  let M := Real.sqrt (8 * totalKineticEnergy (z 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hτ0.const_mul (2 * M))
    (Eventually.of_forall fun n ↦
      (h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2).sep_pos.le)
    (Eventually.of_forall fun n ↦ ?_)
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, _, hτ_pos, _⟩
  have hη := (h.vel_eta_tang_bounds hc).2.2.2.2.1
  exact (h.sep_le_two_step_dt_mul (hpφ n).1 (hpφ n).2).trans
    (by nlinarith)

private lemma tendsto_nextSep_zero_of_step_dt_tendsto_zero (h : IsInelasticCollapse r z τStar t p)
    {φ : ℕ → ℕ} (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hτ0 : Tendsto (fun n ↦ t (φ n + 1) - t (φ n)) atTop (nhds 0)) :
    Tendsto (fun n ↦ nextSep (CollisionState.ofState (z (t (φ n))))) atTop (nhds 0) := by
  let E := totalKineticEnergy (z 0); let M := Real.sqrt (8 * E)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
      (hτ0.const_mul M).add ((hτ0.pow 2).const_mul (4 * E)))
    (Eventually.of_forall fun n ↦
      (nextSep_pos (h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2)).le)
    (Eventually.of_forall fun n ↦ ?_)
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hτ_pos, _⟩
  have hb := h.vel_eta_tang_bounds hc
  linarith [hτ ▸ nextSep_le_quad hc, mul_le_mul_of_nonneg_right hb.2.2.1 hτ_pos.le,
    mul_le_mul_of_nonneg_right hb.1 (sq_nonneg (t (φ n + 1) - t (φ n)))]

/-- When `τ =o[atTop] (fun n ↦ -(c n).eta₂)`, `(c' n).eta₂ + r * (c n).eta₂ =o[atTop]
(fun n ↦ -(c n).eta₂)`. -/
theorem collisionMap_eta₂_approx_isLittleO (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hτ : (fun n ↦ t (φ n + 1) - t (φ n)) =o[atTop]
      (fun n ↦ -(CollisionState.ofState (z (t (φ n)))).eta₂)) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    (fun n ↦ (c' n).eta₂ + r * (c n).eta₂) =o[atTop] (fun n ↦ -(c n).eta₂) := by
  intro c c'
  have hτ0 := h.tendsto_step_dt_zero_of_isLittleO hpφ (hτ.trans_isBigO (h.neg_eta₂_isBigO_sum hpφ))
  have ht1 : (fun n ↦ (c n).sep * (-(c n).eta₂)) =o[atTop] (fun n ↦ -(c n).eta₂) :=
    isLittleO_of_isBigO_mul_tendsto_zero (isBigO_refl _ _)
      (h.tendsto_sep_zero_of_step_dt_tendsto_zero hpφ hτ0)
  exact (h.collisionMap_eta₂_remainder_isBigO hpφ).trans_isLittleO
    (ht1.add ((h.vel_sq_mul_step_dt_isBigO hpφ).2.trans_isLittleO hτ))

/-- When `τ =o[atTop] (fun n ↦ (c n).eta₁ + (-(c n).eta₂))`, `(c' n).eta₁ - ((c n).eta₁ -
(1 + r) / 2 * ⟪(c' n).ω₁, (c' n).ω₂⟫ * (c n).eta₂) =o[atTop] (fun n ↦ (c n).eta₁ +
(-(c n).eta₂))`. -/
theorem collisionMap_eta₁_approx_cos_isLittleO (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hτ : (fun n ↦ t (φ n + 1) - t (φ n)) =o[atTop]
      (fun n ↦ (CollisionState.ofState (z (t (φ n)))).eta₁ +
        (-(CollisionState.ofState (z (t (φ n)))).eta₂))) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    (fun n ↦ (c' n).eta₁ -
        ((c n).eta₁ - (1 + r) / 2 * ⟪(c' n).ω₁, (c' n).ω₂⟫ * (c n).eta₂)) =o[atTop]
      (fun n ↦ (c n).eta₁ + (-(c n).eta₂)) := by
  intro c c'
  have hτ0 := h.tendsto_step_dt_zero_of_isLittleO hpφ hτ
  have hη₁_O : (fun n ↦ (c n).eta₁) =O[atTop] (fun n ↦ (c n).eta₁ + (-(c n).eta₂)) :=
    isBigO_of_eventually_nonneg_le 1 (Eventually.of_forall fun n ↦ by
      have hc := h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2
      exact ⟨hc.eta₁_pos.le, by linarith [neg_pos.mpr hc.eta₂_neg]⟩)
  have ht1 : (fun n ↦ (c' n).sep * (c n).eta₁) =o[atTop]
      (fun n ↦ (c n).eta₁ + (-(c n).eta₂)) :=
    (isLittleO_of_isBigO_mul_tendsto_zero (by
      simpa only [c', collisionMap_sep] using
        (isBigO_refl (fun n ↦ nextSep (c n) * (c n).eta₁) atTop))
      (h.tendsto_nextSep_zero_of_step_dt_tendsto_zero hpφ hτ0)).trans_isBigO hη₁_O
  have ht3 : (fun n ↦ (c n).sep * (-(c n).eta₂)) =o[atTop]
      (fun n ↦ (c n).eta₁ + (-(c n).eta₂)) :=
    (isLittleO_of_isBigO_mul_tendsto_zero (isBigO_refl _ _)
      (h.tendsto_sep_zero_of_step_dt_tendsto_zero hpφ hτ0)).trans_isBigO
      (h.neg_eta₂_isBigO_sum hpφ)
  have hvel := h.vel_sq_mul_step_dt_isBigO hpφ
  exact ((h.collisionMap_eta₁_remainder_isBigO hpφ).1.trans_isLittleO
    (((ht1.add (hvel.1.trans_isLittleO hτ)).add ht3).add
      (hvel.2.trans_isLittleO hτ))).congr_left fun n ↦ by dsimp only; ring

/-- When `τ =o[atTop] (fun n ↦ (c n).eta₁ + (-(c n).eta₂))` and `⟪(c' n).ω₁, (c' n).ω₂⟫ →
cosTheta`, `(c' n).eta₁ - ((c n).eta₁ - (1 + r) / 2 * cosTheta * (c n).eta₂) =o[atTop]
(fun n ↦ (c n).eta₁ + (-(c n).eta₂))`. -/
theorem collisionMap_eta₁_approx_limitAngle_isLittleO (h : IsInelasticCollapse r z τStar t p)
    {φ : ℕ → ℕ} (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) {cosTheta : ℝ}
    (hcos : Tendsto (fun n ↦ ⟪(collisionMap r (CollisionState.ofState (z (t (φ n))))).ω₁,
      (collisionMap r (CollisionState.ofState (z (t (φ n))))).ω₂⟫) atTop (nhds cosTheta))
    (hτ : (fun n ↦ t (φ n + 1) - t (φ n)) =o[atTop]
      (fun n ↦ (CollisionState.ofState (z (t (φ n)))).eta₁ +
        (-(CollisionState.ofState (z (t (φ n)))).eta₂))) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    (fun n ↦ (c' n).eta₁ - ((c n).eta₁ - (1 + r) / 2 * cosTheta * (c n).eta₂)) =o[atTop]
      (fun n ↦ (c n).eta₁ + (-(c n).eta₂)) := by
  intro c c'
  have ha : Tendsto (fun n ↦ -((1 + r) / 2 * (cosTheta - ⟪(c' n).ω₁, (c' n).ω₂⟫)))
      atTop (nhds 0) := by
    rw [show (0 : ℝ) = -((1 + r) / 2 * (cosTheta - cosTheta)) by ring]
    exact ((tendsto_const_nhds.sub hcos).const_mul ((1 + r) / 2)).neg
  have hdiff : (fun n ↦ (1 + r) / 2 * (cosTheta - ⟪(c' n).ω₁, (c' n).ω₂⟫) * (c n).eta₂) =o[atTop]
      (fun n ↦ (c n).eta₁ + (-(c n).eta₂)) :=
    ((isLittleO_of_isBigO_mul_tendsto_zero (isBigO_refl _ _) ha).congr_left
      fun n ↦ by dsimp only; ring).trans_isBigO (h.neg_eta₂_isBigO_sum hpφ)
  exact ((h.collisionMap_eta₁_approx_cos_isLittleO hpφ hτ).add hdiff).congr_left
    fun n ↦ by dsimp only; ring

end IsInelasticCollapse

end FlatSurfaceApproximation

/-! ### 3. Characterization of `τ ≪ -η₂` and the Zhou–Kadanoff regime -/

section ZhouKadanoffRegime

section PairZkParam

variable {d : ℕ}

/-- Pairwise Zhou–Kadanoff parameter `\zeta_q(z) = d_q (2 + d_q) |W_q|^2 / ((1 + d_q)^2 \eta_q^2)`
associated with a pair `q` at state `z`. -/
noncomputable def pairZkParam (z : ThreeBodyState d) (q : Pair) : ℝ :=
  let sep := ‖z.pos q.snd - z.pos q.fst‖ - 1
  let relVel := z.vel q.snd - z.vel q.fst
  let eta := normalVel z q.fst q.snd
  sep * (2 + sep) * ‖relVel‖ ^ 2 / ((1 + sep) ^ 2 * eta ^ 2)

/-- Definitional formula for `pairZkParam`. -/
theorem pairZkParam_def (z : ThreeBodyState d) (q : Pair) :
    pairZkParam z q =
      let sep := ‖z.pos q.snd - z.pos q.fst‖ - 1
      let relVel := z.vel q.snd - z.vel q.fst
      let eta := normalVel z q.fst q.snd
      sep * (2 + sep) * ‖relVel‖ ^ 2 / ((1 + sep) ^ 2 * eta ^ 2) := by rfl

/-- Nonnegativity of `pairZkParam z q` whenever `1 ≤ ‖z.pos q.snd - z.pos q.fst‖`. -/
theorem pairZkParam_nonneg {z : ThreeBodyState d} {q : Pair}
    (hsep : 1 ≤ ‖z.pos q.snd - z.pos q.fst‖) : 0 ≤ pairZkParam z q := by
  rw [pairZkParam_def]
  have h0 : 0 ≤ ‖z.pos q.snd - z.pos q.fst‖ - 1 := sub_nonneg.mpr hsep
  positivity

/-- For `q = .p02`, `pairZkParam z .p02` equals `(CollisionState.ofState z).zkParam`. -/
@[simp, grind =]
theorem pairZkParam_eq_zkParam_of_p02 (z : ThreeBodyState d) :
    pairZkParam z .p02 = (CollisionState.ofState z).zkParam := by
  rw [pairZkParam_def, CollisionState.zkParam_def]; rfl

/-- Particle-relabeling invariance of `pairZkParam`. -/
@[simp, grind =]
theorem pairZkParam_perm (σ : Equiv.Perm (Fin 3)) (z : ThreeBodyState d) (q : Pair) :
    pairZkParam (z.perm σ) (q.mapPerm σ) = pairZkParam z q := by
  rw [pairZkParam_def, pairZkParam_def, normalVel_perm_pair]
  rcases q.fst_snd_mapPerm σ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · simp [h1, h2, norm_sub_rev]

/-- Predicate expressing that an inelastic collapse `(r, z, τStar, t, p)` lies in the
Zhou–Kadanoff regime (`pairZkParam (z (t n)) (p (n + 1)) → 0`). -/
def IsZKRegime (r : ℝ) (z : ℝ → ThreeBodyState d) (τStar : ℝ)
    (t : ℕ → ℝ) (p : ℕ → Pair) : Prop :=
  IsInelasticCollapse r z τStar t p ∧
    Tendsto (fun n ↦ pairZkParam (z (t n)) (p (n + 1))) atTop (nhds 0)

/-- Characterization of `IsZKRegime`. -/
theorem isZKRegime_def (r : ℝ) (z : ℝ → ThreeBodyState d) (τStar : ℝ)
    (t : ℕ → ℝ) (p : ℕ → Pair) :
    IsZKRegime r z τStar t p ↔
      IsInelasticCollapse r z τStar t p ∧
        Tendsto (fun n ↦ pairZkParam (z (t n)) (p (n + 1))) atTop (nhds 0) :=
  Iff.rfl

namespace IsZKRegime

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Underlying `IsInelasticCollapse` of a trajectory in the Zhou–Kadanoff regime. -/
theorem collapse (h : IsZKRegime r z τStar t p) : IsInelasticCollapse r z τStar t p := h.1

/-- Convergence `pairZkParam (z (t n)) (p (n + 1)) → 0` in the Zhou–Kadanoff regime. -/
theorem tendsto_zkParam (h : IsZKRegime r z τStar t p) :
    Tendsto (fun n ↦ pairZkParam (z (t n)) (p (n + 1))) atTop (nhds 0) := h.2

/-- Particle-relabeling invariance of `IsZKRegime`. -/
theorem perm (h : IsZKRegime r z τStar t p) (σ : Equiv.Perm (Fin 3)) :
    IsZKRegime r (fun s ↦ (z s).perm σ) τStar t (fun n ↦ (p n).mapPerm σ) :=
  ⟨h.collapse.perm σ, by simpa only [pairZkParam_perm] using h.tendsto_zkParam⟩

end IsZKRegime

end PairZkParam

namespace IsInelasticCollapse

variable {d : ℕ} {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

private lemma collisionTime_div_sep_div_neg_eta₂ {c : CollisionState d}
    (hc : c.IsNextCollision02) :
    collisionTime c / (c.sep / (-c.eta₂)) =
      (2 + c.sep) / ((1 + c.sep) * (1 + Real.sqrt (1 - c.zkParam))) := by
  have h1d : 1 + c.sep ≠ 0 := by linarith [hc.sep_pos]
  have hvel : ‖c.vel₂‖ ≠ 0 := norm_ne_zero_iff.mpr hc.vel₂_ne_zero
  have hsqrt_pos : 0 < 1 + Real.sqrt (1 - c.zkParam) := by
    linarith [Real.sqrt_nonneg (1 - c.zkParam)]
  have hsq : (1 - Real.sqrt (1 - c.zkParam)) * (1 + Real.sqrt (1 - c.zkParam)) = c.zkParam := by
    calc (1 - Real.sqrt (1 - c.zkParam)) * (1 + Real.sqrt (1 - c.zkParam))
        = 1 - (Real.sqrt (1 - c.zkParam)) ^ 2 := by ring
      _ = c.zkParam := by rw [Real.sq_sqrt hc.one_sub_zkParam_pos.le]; ring
  have hid : collisionTime c * (1 + Real.sqrt (1 - c.zkParam)) =
      c.sep * (2 + c.sep) / ((1 + c.sep) * (-c.eta₂)) := by
    rw [collisionTime_def, mul_assoc, hsq, CollisionState.zkParam_def]
    field_simp [h1d, hc.eta₂_neg.ne, hvel]
  have hden : (1 + c.sep) * (1 + Real.sqrt (1 - c.zkParam)) ≠ 0 := by positivity
  rw [div_div_eq_mul_div, div_eq_div_iff hc.sep_pos.ne' hden]
  calc collisionTime c * (-c.eta₂) * ((1 + c.sep) * (1 + Real.sqrt (1 - c.zkParam)))
      = (collisionTime c * (1 + Real.sqrt (1 - c.zkParam))) * ((1 + c.sep) * (-c.eta₂)) := by
        ring
    _ = (2 + c.sep) * c.sep := by rw [hid]; field_simp [h1d, hc.eta₂_neg.ne]

private lemma tendsto_zkParam_zero_of_sep_div_eta₂_sq_zero
    (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hratio : Tendsto (fun n ↦ (CollisionState.ofState (z (t (φ n)))).sep /
      (CollisionState.ofState (z (t (φ n)))).eta₂ ^ 2) atTop (nhds 0)) :
    Tendsto (fun n ↦ (CollisionState.ofState (z (t (φ n)))).zkParam) atTop (nhds 0) := by
  let E := totalKineticEnergy (z 0)
  let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
  have hlim : Tendsto (fun n ↦ 16 * E * ((c n).sep / (c n).eta₂ ^ 2)) atTop (nhds 0) := by
    simpa only [mul_zero] using hratio.const_mul (16 * E)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ CollisionState.zkParam_nonneg
      (h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2).sep_pos.le)
    (Eventually.of_forall fun n ↦ ?_)
  have hc := h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2
  have hv : ‖(c n).vel₂‖ ^ 2 ≤ 8 * E := (h.vel_eta_tang_bounds hc).2.1
  have hsep := mul_two_add_div_sq_le hc.sep_pos.le
  have hη_sq : 0 < (c n).eta₂ ^ 2 := sq_pos_of_neg hc.eta₂_neg
  have hhid : (c n).zkParam = ((c n).sep * (2 + (c n).sep) / (1 + (c n).sep) ^ 2) *
      (‖(c n).vel₂‖ ^ 2 / (c n).eta₂ ^ 2) := by
    rw [CollisionState.zkParam_def]
    field_simp [show 1 + (c n).sep ≠ 0 by linarith [hc.sep_pos], hc.eta₂_neg.ne]
  rw [hhid]
  exact (mul_le_mul hsep (div_le_div_of_nonneg_right hv hη_sq.le)
    (div_nonneg (sq_nonneg _) hη_sq.le) (by linarith [hc.sep_pos])).trans_eq (by ring)

/-- Sharp asymptotic equivalence `τ n / ((c n).sep / (-(c n).eta₂)) → 1` whenever
`(c n).zkParam → 0`, without any lower velocity bound. -/
theorem step_dt_div_sep_div_neg_eta₂_tendsto_one (h : IsInelasticCollapse r z τStar t p)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hζ : Tendsto (fun n ↦ (CollisionState.ofState (z (t (φ n)))).zkParam) atTop (nhds 0)) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    Tendsto (fun n ↦ τ n / ((c n).sep / (-(c n).eta₂))) atTop (nhds 1) := by
  intro c τ
  have hsep0 : Tendsto (fun n ↦ (c n).sep) atTop (nhds 0) := by
    change Tendsto (fun n ↦ ‖(z (t (φ n))).pos 2 - (z (t (φ n))).pos 0‖ - 1) atTop (nhds 0)
    exact (h.tendsto_sep_sub_one_of_infCollides (infCollides_of_subseq hφ hpφ).2).comp
      hφ.tendsto_atTop
  have hnum : Tendsto (fun n ↦ 2 + (c n).sep) atTop (nhds 2) := by simpa using hsep0.const_add 2
  have h1d : Tendsto (fun n ↦ 1 + (c n).sep) atTop (nhds 1) := by simpa using hsep0.const_add 1
  have hsqrt : Tendsto (fun n ↦ 1 + Real.sqrt (1 - (c n).zkParam)) atTop (nhds 2) := by
    have h1ζ : Tendsto (fun n ↦ 1 - (c n).zkParam) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hζ
    simpa [Real.sqrt_one, one_add_one_eq_two] using h1ζ.sqrt.const_add 1
  have hdiv := hnum.div (h1d.mul hsqrt) (by norm_num)
  rw [show (2 : ℝ) / (1 * 2) = 1 by norm_num] at hdiv
  refine hdiv.congr fun n ↦ ?_
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, _, _⟩
  change (2 + (c n).sep) / ((1 + (c n).sep) * (1 + Real.sqrt (1 - (c n).zkParam))) =
    τ n / ((c n).sep / -(c n).eta₂)
  dsimp only [τ]; rw [hτ, collisionTime_div_sep_div_neg_eta₂ hc]

/-- Under a uniform eventual positive lower bound on `‖(c n).vel₂‖`, vanishing of `zkParam` is
equivalent to vanishing of `(c n).sep / (c n).eta₂ ^ 2`. -/
theorem tendsto_zkParam_zero_iff_sep_div_eta₂_sq_zero (h : IsInelasticCollapse r z τStar t p)
    {φ : ℕ → ℕ} (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (φ n)))).vel₂‖) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    Tendsto (fun n ↦ (c n).zkParam) atTop (nhds 0) ↔
      Tendsto (fun n ↦ (c n).sep / (c n).eta₂ ^ 2) atTop (nhds 0) := by
  intro c
  refine ⟨fun hζ ↦ ?_, h.tendsto_zkParam_zero_of_sep_div_eta₂_sq_zero hpφ⟩
  rcases h.exists_sep_bound with ⟨B, hB, hsepB⟩
  rcases hw with ⟨wBar, hw_pos, hw_ev⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hζ.const_mul ((1 + B) ^ 2 / (2 * wBar ^ 2)))
    (Eventually.of_forall fun n ↦ div_nonneg
      (h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2).sep_pos.le (sq_nonneg _)) ?_
  filter_upwards [hw_ev] with n hn
  have hc := h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2
  have hη_sq : 0 < (c n).eta₂ ^ 2 := sq_pos_of_neg hc.eta₂_neg
  have hzk_ge : (2 * wBar ^ 2 / (1 + B) ^ 2) * ((c n).sep / (c n).eta₂ ^ 2) ≤ (c n).zkParam := by
    rw [CollisionState.zkParam_def, div_mul_div_comm,
      div_le_div_iff₀ (mul_pos (sq_pos_of_pos (by linarith)) hη_sq)
        (mul_pos (sq_pos_of_pos (by linarith [hc.sep_pos])) hη_sq)]
    have h12 : 2 * wBar ^ 2 ≤ (2 + (c n).sep) * ‖(c n).vel₂‖ ^ 2 :=
      mul_le_mul (by linarith [hc.sep_pos]) (pow_le_pow_left₀ hw_pos.le hn 2)
        (sq_nonneg wBar) (by linarith [hc.sep_pos])
    have hleft : 2 * wBar ^ 2 * (1 + (c n).sep) ^ 2 ≤
        (2 + (c n).sep) * ‖(c n).vel₂‖ ^ 2 * (1 + B) ^ 2 :=
      mul_le_mul h12 (pow_le_pow_left₀ (by linarith [hc.sep_pos])
        (by linarith [hsepB (φ n)]) 2) (sq_nonneg _)
        (mul_nonneg (by linarith [hc.sep_pos]) (sq_nonneg _))
    calc 2 * wBar ^ 2 * (c n).sep * ((1 + (c n).sep) ^ 2 * (c n).eta₂ ^ 2)
        = ((c n).sep * (c n).eta₂ ^ 2) * (2 * wBar ^ 2 * (1 + (c n).sep) ^ 2) := by ring
      _ ≤ ((c n).sep * (c n).eta₂ ^ 2) *
            ((2 + (c n).sep) * ‖(c n).vel₂‖ ^ 2 * (1 + B) ^ 2) :=
          mul_le_mul_of_nonneg_left hleft (mul_nonneg hc.sep_pos.le hη_sq.le)
      _ = (c n).sep * (2 + (c n).sep) * ‖(c n).vel₂‖ ^ 2 * ((1 + B) ^ 2 * (c n).eta₂ ^ 2) := by
          ring
  have hmul_inv := mul_le_mul_of_nonneg_left hzk_ge
    (show 0 ≤ (1 + B) ^ 2 / (2 * wBar ^ 2) by positivity)
  rwa [← mul_assoc, show (1 + B) ^ 2 / (2 * wBar ^ 2) * (2 * wBar ^ 2 / (1 + B) ^ 2) = 1 by
    field_simp [hw_pos.ne', show 1 + B ≠ 0 by linarith], one_mul] at hmul_inv

/-- Under a uniform eventual positive lower bound on `‖(c n).vel₂‖`, `(c n).zkParam → 0`
implies `τ =o[atTop] (fun n ↦ -(c n).eta₂)`. -/
theorem step_dt_isLittleO_neg_eta₂_of_zkParam_tendsto_zero
    (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (φ n)))).vel₂‖)
    (hζ : Tendsto (fun n ↦ (CollisionState.ofState (z (t (φ n)))).zkParam) atTop (nhds 0)) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    (fun n ↦ t (φ n + 1) - t (φ n)) =o[atTop] (fun n ↦ -(c n).eta₂) := by
  intro c
  rcases h.exists_sep_bound with ⟨B, hB, hsepB⟩
  rcases hw with ⟨wBar, hw_pos, hw_ev⟩
  have hO : (fun n ↦ t (φ n + 1) - t (φ n)) =O[atTop]
      (fun n ↦ (c n).zkParam * (-(c n).eta₂)) := by
    refine isBigO_of_eventually_nonneg_le ((1 + B) / wBar ^ 2) ?_
    filter_upwards [hw_ev] with n hn
    rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hτ_pos, hη₂_pos⟩
    have hdiv : (1 + (c n).sep) * (-(c n).eta₂) / ‖(c n).vel₂‖ ^ 2 ≤
        (1 + B) * (-(c n).eta₂) / wBar ^ 2 :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (by linarith [hsepB (φ n)]) hη₂_pos.le) (sq_pos_of_pos hw_pos)
        (pow_le_pow_left₀ hw_pos.le hn 2)
    refine ⟨hτ_pos.le, (hτ ▸ collisionTime_le_mul_zkParam hc).trans ?_⟩
    exact (mul_le_mul_of_nonneg_right hdiv (CollisionState.zkParam_nonneg hc.sep_pos.le)).trans_eq
      (by ring)
  exact isLittleO_of_isBigO_mul_tendsto_zero hO hζ

/-- Unconditional converse: `τ =o[atTop] (fun n ↦ -(c n).eta₂)` implies
`(c n).sep / (c n).eta₂ ^ 2 → 0`, without any lower velocity bound. -/
theorem sep_div_eta₂_sq_tendsto_zero_of_step_dt_isLittleO
    (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hτ : (fun n ↦ t (φ n + 1) - t (φ n)) =o[atTop]
      (fun n ↦ -(CollisionState.ofState (z (t (φ n)))).eta₂)) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    Tendsto (fun n ↦ (c n).sep / (c n).eta₂ ^ 2) atTop (nhds 0) := by
  intro c
  have hdiv0 : Tendsto (fun n ↦ (t (φ n + 1) - t (φ n)) / (-(c n).eta₂)) atTop (nhds 0) :=
    (isLittleO_iff_tendsto fun n hn ↦ absurd hn
      (neg_pos.mpr (h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2).eta₂_neg).ne').mp hτ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hdiv0.const_mul 2)
    (Eventually.of_forall fun n ↦ div_nonneg
      (h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2).sep_pos.le (sq_nonneg _))
    (Eventually.of_forall fun n ↦ ?_)
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, _, _, hη₂_pos⟩
  rw [div_le_iff₀ (sq_pos_of_neg hc.eta₂_neg)]
  have hη₂_ne : (c n).eta₂ ≠ 0 := hc.eta₂_neg.ne
  exact (h.sep_le_two_step_dt_mul (hpφ n).1 (hpφ n).2).trans_eq
    (by dsimp only [c]; field_simp [hη₂_ne])

/-- Unconditional converse: `τ =o[atTop] (fun n ↦ -(c n).eta₂)` implies `(c n).zkParam → 0`,
without any lower velocity bound. -/
theorem zkParam_tendsto_zero_of_step_dt_isLittleO (h : IsInelasticCollapse r z τStar t p)
    {φ : ℕ → ℕ} (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hτ : (fun n ↦ t (φ n + 1) - t (φ n)) =o[atTop]
      (fun n ↦ -(CollisionState.ofState (z (t (φ n)))).eta₂)) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    Tendsto (fun n ↦ (c n).zkParam) atTop (nhds 0) :=
  h.tendsto_zkParam_zero_of_sep_div_eta₂_sq_zero hpφ
    (h.sep_div_eta₂_sq_tendsto_zero_of_step_dt_isLittleO hpφ hτ)

/-- Under a uniform eventual positive lower bound on `‖(c n).vel₂‖`, `τ =o[atTop] (fun n ↦
-(c n).eta₂)` is equivalent to `(c n).zkParam → 0`. -/
theorem step_dt_isLittleO_neg_eta₂_iff_zkParam_tendsto_zero
    (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (φ n)))).vel₂‖) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    ((fun n ↦ t (φ n + 1) - t (φ n)) =o[atTop] (fun n ↦ -(c n).eta₂)) ↔
      Tendsto (fun n ↦ (c n).zkParam) atTop (nhds 0) :=
  ⟨h.zkParam_tendsto_zero_of_step_dt_isLittleO hpφ,
   h.step_dt_isLittleO_neg_eta₂_of_zkParam_tendsto_zero hpφ hw⟩

/-- Under a uniform eventual positive lower bound on `‖(c n).vel₂‖`, `τ =o[atTop] (fun n ↦
-(c n).eta₂)` is equivalent to `(c n).sep / (c n).eta₂ ^ 2 → 0`. -/
theorem step_dt_isLittleO_neg_eta₂_iff_sep_div_eta₂_sq_zero
    (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (φ n)))).vel₂‖) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    ((fun n ↦ t (φ n + 1) - t (φ n)) =o[atTop] (fun n ↦ -(c n).eta₂)) ↔
      Tendsto (fun n ↦ (c n).sep / (c n).eta₂ ^ 2) atTop (nhds 0) :=
  (h.step_dt_isLittleO_neg_eta₂_iff_zkParam_tendsto_zero hpφ hw).trans
    (h.tendsto_zkParam_zero_iff_sep_div_eta₂_sq_zero hpφ hw)

end IsInelasticCollapse

namespace IsZKRegime

variable {d : ℕ} {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Corollary of `IsZKRegime`: along any strictly monotone `(0, 1) → (0, 2)` subsequence with a
uniform eventual positive lower bound on `‖(c n).vel₂‖`, `τ =o[atTop] (fun n ↦ -(c n).eta₂)`. -/
theorem step_dt_isLittleO_neg_eta₂ (hzk : IsZKRegime r z τStar t p) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hw : ∃ wBar > 0, ∀ᶠ n in atTop,
      wBar ≤ ‖(CollisionState.ofState (z (t (φ n)))).vel₂‖) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    (fun n ↦ t (φ n + 1) - t (φ n)) =o[atTop] (fun n ↦ -(c n).eta₂) := by
  have hζ : Tendsto (fun n ↦ (CollisionState.ofState (z (t (φ n)))).zkParam) atTop (nhds 0) := by
    refine (hzk.tendsto_zkParam.comp hφ.tendsto_atTop).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [(hpφ n).2, pairZkParam_eq_zkParam_of_p02]
  exact hzk.collapse.step_dt_isLittleO_neg_eta₂_of_zkParam_tendsto_zero hpφ hw hζ

end IsZKRegime

end ZhouKadanoffRegime

end Papers.arxiv_2402_13803
