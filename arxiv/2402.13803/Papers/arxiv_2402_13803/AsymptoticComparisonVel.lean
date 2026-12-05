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
public import Papers.arxiv_2402_13803.AsymptoticComparison

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Asymptotic Comparison of Contact Directions, Tangential Velocities, and Second-Order Remainders

Formalization of the angular-direction and tangential-velocity difference bounds, the sharp
repaired tangential-velocity exclusion, the bundled Proposition 3.3(I) statement, and the
second-order normal-velocity remainder bounds from Section 3.3 (`\label{PROPOSS3.3AsympCompa__I__}`
and following remark) of Théophile Dolmaire and Juan J. L. Velázquez, *Collapse of inelastic hard
spheres in dimension $d \geq 2$* (`arXiv:2402.13803v1`), proved under standard Lean axioms.

## Main declarations

- `IsInelasticCollapse.collisionMap_ω₁_sub_isBigO`,
  `IsInelasticCollapse.collisionMap_ω₂_sub_isBigO`,
  `IsInelasticCollapse.collisionMap_tang₁_sub_isBigO`,
  `IsInelasticCollapse.collisionMap_tang₂_sub_isBigO`.
- `IsInelasticCollapse.not_tang₂_isBigO_neg_eta₂`,
  `IsInelasticCollapse.not_tang₂_isLittleO_neg_eta₂`.
- `IsInelasticCollapse.asymptotic_comparison_general`,
  `IsInelasticCollapse.asymptotic_comparison_general_consecutive012`.
- `IsInelasticCollapse.collisionMap_eta₁_remainder_isBigO`,
  `IsInelasticCollapse.collisionMap_eta₁_limitAngle_isBigO`,
  `IsInelasticCollapse.collisionMap_eta₂_remainder_isBigO`.

## Source correspondence

Corresponds to `main.tex`, Section 3.3 (lines 726–842):
- `\label{PROPOSS3.3AsympCompa__I__}` (`\eqref{EQUATSS3.3PROPOComp1omga'}`–
  `\eqref{EQUATSS3.3PROPOComp1PerpG}`).
- Second-order normal-velocity remark (`main.tex`, lines 831–840).

## Formalization Notes

- In `\label{PROPOSS3.3AsympCompa__I__}` (`\eqref{EQUATSS3.3PROPOComp1PerpG}`, `main.tex`,
  lines 754–757), the exclusion of $|W_{2,n}^\perp| = o(-\eta_{2,n})$ and
  $|W_{2,n}^\perp| = \mathcal{O}(-\eta_{2,n})$ requires excluding simultaneous vanishing
  $W_{2,n} \to 0$ and $\zeta_n \to 0$ (which occurs in collinear self-similar collapse; see
  `counterexample_prop3_3_tangVel_not_bigO` in `Papers/arxiv_2402_13803/Errata.lean`). Here we
  establish the sharp repaired exclusion under `¬ Tendsto vel₂ 0 ∨ ¬ Tendsto zkParam 0`.
- In the proof of `\label{PROPOSS3.3AsympCompa__I__}` (`main.tex`, line 821),
  $\tau_n \eta_{1,n} |W_{1,n}^\perp|$ is misprinted as $\tau_n^2 \eta_{1,n} |W_{1,n}^\perp|$; by
  $2\eta_{1,n}|W_{1,n}^\perp| \le \eta_{1,n}^2 + |W_{1,n}^\perp|^2$, the printed conclusion
  `\eqref{EQUATSS3.3PROPOComp1PerpD}` remains exact.
- In the remark following `\label{PROPOSS3.3AsympCompa__I__}` (`main.tex`, lines 834, 838), the
  displayed signs print $-\frac{1+r}{2}\cos\overline{\theta}\,\eta_{2,n}$ and $-r\eta_{2,n}$
  instead of $+\frac{1+r}{2}\cos\overline{\theta}\,\eta_{2,n}$ and $+r\eta_{2,n}$ (matching
  `\eqref{SECT6EquatSysteApproxEta_}`); for $\eta_1'$ the $-\eta_{2,n}$ term in the final
  right-hand side absorbs both signs, and we prove both the exact second-order remainder bounds
  and the coarse bound.
-/

public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace
open Asymptotics Filter

section AsymptoticVelocityComparison

variable {d : ℕ}

namespace IsInelasticCollapse

variable {r τStar : ℝ} {z : ℝ → ThreeBodyState d} {t : ℕ → ℝ} {p : ℕ → Pair}

/-- Upper bound `(fun n ↦ (c' n).ω₁ - (c n).ω₁) =O[atTop] (fun n ↦ τ n * (c n).eta₁ +
τ n * ‖(c n).tang₁‖)`. -/
theorem collisionMap_ω₁_sub_isBigO (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ (c' n).ω₁ - (c n).ω₁) =O[atTop]
      (fun n ↦ τ n * (c n).eta₁ + τ n * ‖(c n).tang₁‖) := by
  intro c c' τ
  let M := Real.sqrt (8 * totalKineticEnergy (z 0))
  refine IsBigO.of_bound (2 + (1 / 2 : ℝ) * M * τStar) (Eventually.of_forall fun n ↦ ?_)
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hτ_pos, _⟩
  have hτ_le : τ n ≤ τStar := h.step_dt_le_τStar (φ n)
  have h1d' : 1 ≤ 1 + nextSep (c n) := by linarith [nextSep_pos hc]
  have hdecomp : (c' n).ω₁ - (c n).ω₁ =
      (1 + nextSep (c n))⁻¹ • ((-(nextSep (c n))) • (c n).ω₁ + τ n • (c n).vel₁) := by
    rw [show (c' n).ω₁ = (collisionMap r (c n)).ω₁ from rfl, collisionMap_ω₁]
    dsimp only [τ]; rw [hτ]
    have hinv : (1 + nextSep (c n))⁻¹ * (1 + nextSep (c n)) = 1 :=
      inv_mul_cancel₀ (by linarith)
    calc (1 + nextSep (c n))⁻¹ • ((c n).ω₁ + collisionTime (c n) • (c n).vel₁) - (c n).ω₁
        = (1 + nextSep (c n))⁻¹ • ((c n).ω₁ + collisionTime (c n) • (c n).vel₁) -
            (1 + nextSep (c n))⁻¹ • ((1 + nextSep (c n)) • (c n).ω₁) := by
          rw [smul_smul, hinv, one_smul]
      _ = _ := by rw [← smul_sub]; congr 1; module
  have hnorm_vel : ‖(c n).vel₁‖ ≤ (c n).eta₁ + ‖(c n).tang₁‖ := by
    calc ‖(c n).vel₁‖ = ‖(c n).eta₁ • (c n).ω₁ + (c n).tang₁‖ := by
          rw [← (c n).vel₁_eq_eta₁_add_tang₁]
      _ ≤ ‖(c n).eta₁ • (c n).ω₁‖ + ‖(c n).tang₁‖ := norm_add_le _ _
      _ = (c n).eta₁ + ‖(c n).tang₁‖ := by
          rw [norm_smul, hc.norm_ω₁, mul_one, Real.norm_of_nonneg hc.eta₁_pos.le]
  have hquad := nextSep_le_quad hc
  rw [← hτ, (c n).norm_sq_vel₁ hc.norm_ω₁] at hquad
  have hb := h.vel_eta_tang_bounds hc
  have h1 : τ n * (c n).eta₁ ^ 2 * τ n ≤ (M * τStar) * (τ n * (c n).eta₁) := by
    have hle := mul_le_mul hb.2.2.1 hτ_le hτ_pos.le (Real.sqrt_nonneg _)
    calc τ n * (c n).eta₁ ^ 2 * τ n = ((c n).eta₁ * τ n) * (τ n * (c n).eta₁) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (mul_nonneg hτ_pos.le hc.eta₁_pos.le)
  have h2 : τ n * ‖(c n).tang₁‖ ^ 2 * τ n ≤ (M * τStar) * (τ n * ‖(c n).tang₁‖) := by
    have hle := mul_le_mul hb.2.2.2.1 hτ_le hτ_pos.le (Real.sqrt_nonneg _)
    calc τ n * ‖(c n).tang₁‖ ^ 2 * τ n = (‖(c n).tang₁‖ * τ n) * (τ n * ‖(c n).tang₁‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (mul_nonneg hτ_pos.le (norm_nonneg _))
  have hquad_le : nextSep (c n) ≤
      (1 + (1 / 2 : ℝ) * M * τStar) * (τ n * (c n).eta₁ + τ n * ‖(c n).tang₁‖) := by
    linarith [hc.eta₁_pos, hτ_pos, mul_nonneg hτ_pos.le (norm_nonneg (c n).tang₁)]
  have hinv_le : |(1 + nextSep (c n))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]; exact inv_le_one_of_one_le₀ h1d'
  have hnorm_in : ‖(-(nextSep (c n))) • (c n).ω₁ + τ n • (c n).vel₁‖ ≤
      nextSep (c n) + τ n * ((c n).eta₁ + ‖(c n).tang₁‖) := by
    calc ‖(-(nextSep (c n))) • (c n).ω₁ + τ n • (c n).vel₁‖
        ≤ ‖(-(nextSep (c n))) • (c n).ω₁‖ + ‖τ n • (c n).vel₁‖ := norm_add_le _ _
      _ = nextSep (c n) + τ n * ‖(c n).vel₁‖ := by
          rw [norm_smul, norm_smul, hc.norm_ω₁, mul_one, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (nextSep_pos hc).le, Real.norm_of_nonneg hτ_pos.le]
      _ ≤ nextSep (c n) + τ n * ((c n).eta₁ + ‖(c n).tang₁‖) := by gcongr
  have hrhs_nn : 0 ≤ τ n * (c n).eta₁ + τ n * ‖(c n).tang₁‖ := by
    have := hc.eta₁_pos.le; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hrhs_nn, hdecomp, norm_smul, Real.norm_eq_abs]
  calc |(1 + nextSep (c n))⁻¹| * ‖(-(nextSep (c n))) • (c n).ω₁ + τ n • (c n).vel₁‖
      ≤ 1 * (nextSep (c n) + τ n * ((c n).eta₁ + ‖(c n).tang₁‖)) := by gcongr
    _ ≤ (2 + (1 / 2 : ℝ) * M * τStar) * (τ n * (c n).eta₁ + τ n * ‖(c n).tang₁‖) := by linarith

/-- Upper bound `(fun n ↦ (c' n).ω₂ - (c n).ω₂) =O[atTop] (fun n ↦ τ n * (-(c n).eta₂) +
τ n * ‖(c n).tang₂‖)`. -/
theorem collisionMap_ω₂_sub_isBigO (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ (c' n).ω₂ - (c n).ω₂) =O[atTop]
      (fun n ↦ τ n * (-(c n).eta₂) + τ n * ‖(c n).tang₂‖) := by
  intro c c' τ
  refine IsBigO.of_bound 3 (Eventually.of_forall fun n ↦ ?_)
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hτ_pos, hη₂_pos⟩
  have hsep_le := h.sep_le_two_step_dt_mul (hpφ n).1 (hpφ n).2
  have hnorm_vel : ‖(c n).vel₂‖ ≤ -(c n).eta₂ + ‖(c n).tang₂‖ := by
    calc ‖(c n).vel₂‖ = ‖(c n).eta₂ • (c n).ω₂ + (c n).tang₂‖ := by
          rw [← (c n).vel₂_eq_eta₂_add_tang₂]
      _ ≤ ‖(c n).eta₂ • (c n).ω₂‖ + ‖(c n).tang₂‖ := norm_add_le _ _
      _ = -(c n).eta₂ + ‖(c n).tang₂‖ := by
          rw [norm_smul, hc.norm_ω₂, mul_one, Real.norm_eq_abs, abs_of_neg hc.eta₂_neg]
  have hdiff : (c' n).ω₂ - (c n).ω₂ = (c n).sep • (c n).ω₂ + τ n • (c n).vel₂ := by
    rw [show (c' n).ω₂ = (collisionMap r (c n)).ω₂ from rfl, collisionMap_ω₂]
    dsimp only [τ]; rw [hτ]; module
  have hrhs_nn : 0 ≤ τ n * (-(c n).eta₂) + τ n * ‖(c n).tang₂‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hrhs_nn, hdiff]
  calc ‖(c n).sep • (c n).ω₂ + τ n • (c n).vel₂‖
      ≤ ‖(c n).sep • (c n).ω₂‖ + ‖τ n • (c n).vel₂‖ := norm_add_le _ _
    _ = (c n).sep + τ n * ‖(c n).vel₂‖ := by
        rw [norm_smul, norm_smul, hc.norm_ω₂, mul_one, Real.norm_of_nonneg hc.sep_pos.le,
          Real.norm_of_nonneg hτ_pos.le]
    _ ≤ 2 * (τ n * (-(c n).eta₂)) + τ n * (-(c n).eta₂ + ‖(c n).tang₂‖) := by gcongr
    _ ≤ 3 * (τ n * (-(c n).eta₂) + τ n * ‖(c n).tang₂‖) := by
        nlinarith [mul_nonneg hτ_pos.le (norm_nonneg (c n).tang₂)]

/-- Upper bound `(fun n ↦ (c' n).tang₁ - (c n).tang₁) =O[atTop] (fun n ↦ τ n * (c n).eta₁ ^ 2 +
τ n ^ 2 * (c n).eta₁ * ‖(c n).tang₁‖ + τ n * ‖(c n).tang₁‖ ^ 2 + (-(c n).eta₂))`. -/
theorem collisionMap_tang₁_sub_isBigO (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ (c' n).tang₁ - (c n).tang₁) =O[atTop]
      (fun n ↦ τ n * (c n).eta₁ ^ 2 + τ n ^ 2 * (c n).eta₁ * ‖(c n).tang₁‖ +
        τ n * ‖(c n).tang₁‖ ^ 2 + (-(c n).eta₂)) := by
  intro c c' τ
  rcases h.exists_sep_bound with ⟨B, _, hsepB⟩
  rcases (h.collisionMap_ω₁_sub_isBigO hpφ).bound with ⟨C₁, hC₁⟩
  let M := Real.sqrt (8 * totalKineticEnergy (z 0))
  let C : ℝ := max ((3 / 2 : ℝ) * |C₁| + (1 + (1 / 2 : ℝ) * M * τStar) + 1) (4 * (1 + B))
  have hτStar_nn : 0 ≤ τStar := h.t_zero ▸ (h.t_lt_τStar 0).le
  refine IsBigO.of_bound C ?_
  filter_upwards [hC₁] with n hω₁
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hτ_pos, hη₂_pos⟩
  have h1d' : 1 ≤ 1 + nextSep (c n) := by linarith [nextSep_pos hc]
  have h1d'_ne : 1 + nextSep (c n) ≠ 0 := by linarith
  have hdecomp : (c' n).tang₁ - (c n).tang₁ =
      (c n).eta₁ • ((c n).ω₁ - (c' n).ω₁) +
        ((c n).eta₁ * nextSep (c n) / (1 + nextSep (c n))) • (c' n).ω₁ -
        (τ n * ‖(c n).vel₁‖ ^ 2 / (1 + nextSep (c n))) • (c' n).ω₁ +
        ((1 + r) / 2 * ⟪(c n).vel₂, (c' n).ω₂⟫) •
          (⟪(c' n).ω₁, (c' n).ω₂⟫ • (c' n).ω₁ - (c' n).ω₂) := by
    have htan := collisionMap_tang₁ r (c n)
    rw [inner_vel₁_collisionMap_ω₁] at htan; change (c' n).tang₁ = _ at htan
    rw [htan, (c n).tang₁_def]; dsimp only [τ]; rw [hτ]
    have h1 : (c n).eta₁ -
        ((c n).eta₁ + collisionTime (c n) * ‖(c n).vel₁‖ ^ 2) / (1 + nextSep (c n)) =
        (c n).eta₁ * nextSep (c n) / (1 + nextSep (c n)) -
          collisionTime (c n) * ‖(c n).vel₁‖ ^ 2 / (1 + nextSep (c n)) := by
      field_simp [h1d'_ne]; ring
    calc (c n).vel₁ -
          (((c n).eta₁ + collisionTime (c n) * ‖(c n).vel₁‖ ^ 2) / (1 + nextSep (c n))) •
            (c' n).ω₁ +
          ((1 + r) / 2 * ⟪(c n).vel₂, (c' n).ω₂⟫) •
            (⟪(c' n).ω₁, (c' n).ω₂⟫ • (c' n).ω₁ - (c' n).ω₂) -
          ((c n).vel₁ - (c n).eta₁ • (c n).ω₁)
        = (c n).eta₁ • ((c n).ω₁ - (c' n).ω₁) +
            ((c n).eta₁ - ((c n).eta₁ + collisionTime (c n) * ‖(c n).vel₁‖ ^ 2) /
              (1 + nextSep (c n))) • (c' n).ω₁ +
            ((1 + r) / 2 * ⟪(c n).vel₂, (c' n).ω₂⟫) •
              (⟪(c' n).ω₁, (c' n).ω₂⟫ • (c' n).ω₁ - (c' n).ω₂) := by module
      _ = _ := by rw [h1, sub_smul]; module
  have hηω : ‖(c n).eta₁ • ((c n).ω₁ - (c' n).ω₁)‖ ≤
      (3 / 2 : ℝ) * |C₁| * (τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2) := by
    have hnn₁ : 0 ≤ τ n * (c n).eta₁ + τ n * ‖(c n).tang₁‖ := by
      have := hc.eta₁_pos.le; positivity
    rw [Real.norm_of_nonneg hnn₁] at hω₁
    have hω_le : ‖(c' n).ω₁ - (c n).ω₁‖ ≤ |C₁| * (τ n * (c n).eta₁ + τ n * ‖(c n).tang₁‖) :=
      hω₁.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) hnn₁)
    have hprod_le : τ n * (c n).eta₁ * ‖(c n).tang₁‖ ≤
        (1 / 2 : ℝ) * (τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2) := by
      have hsq : 0 ≤ τ n * ((c n).eta₁ - ‖(c n).tang₁‖) ^ 2 := mul_nonneg hτ_pos.le (sq_nonneg _)
      linarith
    rw [norm_smul, Real.norm_of_nonneg hc.eta₁_pos.le, norm_sub_rev]
    calc (c n).eta₁ * ‖(c' n).ω₁ - (c n).ω₁‖
        ≤ (c n).eta₁ * (|C₁| * (τ n * (c n).eta₁ + τ n * ‖(c n).tang₁‖)) :=
          mul_le_mul_of_nonneg_left hω_le hc.eta₁_pos.le
      _ = |C₁| * (τ n * (c n).eta₁ ^ 2 + τ n * (c n).eta₁ * ‖(c n).tang₁‖) := by ring
      _ ≤ |C₁| * (τ n * (c n).eta₁ ^ 2 +
            (1 / 2 : ℝ) * (τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2)) := by gcongr
      _ ≤ (3 / 2 : ℝ) * |C₁| * (τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2) := by
          have hnn_e : 0 ≤ |C₁| * (τ n * (c n).eta₁ ^ 2) :=
            mul_nonneg (abs_nonneg C₁) (mul_nonneg hτ_pos.le (sq_nonneg _))
          have hnn_t : 0 ≤ |C₁| * (τ n * ‖(c n).tang₁‖ ^ 2) :=
            mul_nonneg (abs_nonneg C₁) (mul_nonneg hτ_pos.le (sq_nonneg _))
          linarith
  have hηd' : ‖((c n).eta₁ * nextSep (c n) / (1 + nextSep (c n))) • (c' n).ω₁‖ ≤
      (1 + (1 / 2 : ℝ) * M * τStar) * (τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2) := by
    have hnn : 0 ≤ (c n).eta₁ * nextSep (c n) := mul_nonneg hc.eta₁_pos.le (nextSep_pos hc).le
    rw [norm_smul, norm_collisionMap_ω₁ hc, mul_one,
      Real.norm_of_nonneg (div_nonneg hnn (by linarith))]
    exact (div_le_self hnn h1d').trans (by
      rw [mul_comm]; exact h.nextSep_mul_eta₁_le (hpφ n).1 (hpφ n).2)
  have hvel₁_term : ‖(τ n * ‖(c n).vel₁‖ ^ 2 / (1 + nextSep (c n))) • (c' n).ω₁‖ ≤
      τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2 := by
    have hnn : 0 ≤ τ n * ‖(c n).vel₁‖ ^ 2 := mul_nonneg hτ_pos.le (sq_nonneg _)
    rw [norm_smul, norm_collisionMap_ω₁ hc, mul_one,
      Real.norm_of_nonneg (div_nonneg hnn (by linarith))]
    exact (div_le_self hnn h1d').trans (by rw [(c n).norm_sq_vel₁ hc.norm_ω₁]; linarith)
  have hvel₂_term : ‖((1 + r) / 2 * ⟪(c n).vel₂, (c' n).ω₂⟫) •
        (⟪(c' n).ω₁, (c' n).ω₂⟫ • (c' n).ω₁ - (c' n).ω₂)‖ ≤ 4 * (1 + B) * (-(c n).eta₂) := by
    have hinner₂ : |⟪(c n).vel₂, (c' n).ω₂⟫| ≤ 2 * (1 + B) * (-(c n).eta₂) := by
      rw [inner_vel₂_collisionMap_ω₂]
      have hmul₂ := collisionTime_mul_normSq_vel₂_le hc
      have hle' : |(1 + (c n).sep) * (c n).eta₂ + collisionTime (c n) * ‖(c n).vel₂‖ ^ 2| ≤
          (1 + (c n).sep) * (-(c n).eta₂) + collisionTime (c n) * ‖(c n).vel₂‖ ^ 2 := by
        calc |(1 + (c n).sep) * (c n).eta₂ + collisionTime (c n) * ‖(c n).vel₂‖ ^ 2|
            ≤ |(1 + (c n).sep) * (c n).eta₂| + |collisionTime (c n) * ‖(c n).vel₂‖ ^ 2| :=
              abs_add_le _ _
          _ = (1 + (c n).sep) * (-(c n).eta₂) + collisionTime (c n) * ‖(c n).vel₂‖ ^ 2 := by
              rw [abs_mul, abs_of_pos (by linarith [hc.sep_pos]), abs_of_neg hc.eta₂_neg,
                abs_of_nonneg (mul_nonneg (collisionTime_pos hc).le (sq_nonneg _))]
      have hsep_B : (1 + (c n).sep) * (-(c n).eta₂) ≤ (1 + B) * (-(c n).eta₂) :=
        mul_le_mul_of_nonneg_right (by linarith [hsepB (φ n)]) hη₂_pos.le
      linarith
    have hvec : ‖⟪(c' n).ω₁, (c' n).ω₂⟫ • (c' n).ω₁ - (c' n).ω₂‖ ≤ 2 := by
      calc ‖⟪(c' n).ω₁, (c' n).ω₂⟫ • (c' n).ω₁ - (c' n).ω₂‖
          ≤ ‖⟪(c' n).ω₁, (c' n).ω₂⟫ • (c' n).ω₁‖ + ‖(c' n).ω₂‖ := norm_sub_le _ _
        _ ≤ 1 * 1 + 1 := by
            rw [norm_smul, Real.norm_eq_abs, norm_collisionMap_ω₁ hc, norm_collisionMap_ω₂ hc]
            linarith [abs_inner_collisionMap_ω_le (r := r) hc]
        _ = 2 := by norm_num
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |(1 + r) / 2| * |⟪(c n).vel₂, (c' n).ω₂⟫| *
          ‖⟪(c' n).ω₁, (c' n).ω₂⟫ • (c' n).ω₁ - (c' n).ω₂‖
        ≤ 1 * (2 * (1 + B) * (-(c n).eta₂)) * 2 := by
          gcongr; exact h.abs_half_one_add_r_le
      _ = 4 * (1 + B) * (-(c n).eta₂) := by ring
  have hrhs_nn : 0 ≤ τ n * (c n).eta₁ ^ 2 + τ n ^ 2 * (c n).eta₁ * ‖(c n).tang₁‖ +
      τ n * ‖(c n).tang₁‖ ^ 2 + (-(c n).eta₂) := by
    have := hc.eta₁_pos.le; positivity
  have htri : ‖(c' n).tang₁ - (c n).tang₁‖ ≤
      ((3 / 2 : ℝ) * |C₁| + (1 + (1 / 2 : ℝ) * M * τStar) + 1) *
        (τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2) + 4 * (1 + B) * (-(c n).eta₂) := by
    rw [hdecomp]
    have h1 := norm_add_le
      ((c n).eta₁ • ((c n).ω₁ - (c' n).ω₁) +
        ((c n).eta₁ * nextSep (c n) / (1 + nextSep (c n))) • (c' n).ω₁ -
        (τ n * ‖(c n).vel₁‖ ^ 2 / (1 + nextSep (c n))) • (c' n).ω₁)
      (((1 + r) / 2 * ⟪(c n).vel₂, (c' n).ω₂⟫) •
        (⟪(c' n).ω₁, (c' n).ω₂⟫ • (c' n).ω₁ - (c' n).ω₂))
    have h2 := norm_sub_le
      ((c n).eta₁ • ((c n).ω₁ - (c' n).ω₁) +
        ((c n).eta₁ * nextSep (c n) / (1 + nextSep (c n))) • (c' n).ω₁)
      ((τ n * ‖(c n).vel₁‖ ^ 2 / (1 + nextSep (c n))) • (c' n).ω₁)
    have h3 := norm_add_le ((c n).eta₁ • ((c n).ω₁ - (c' n).ω₁))
      (((c n).eta₁ * nextSep (c n) / (1 + nextSep (c n))) • (c' n).ω₁)
    linarith
  rw [Real.norm_of_nonneg hrhs_nn]
  have hC1 : (3 / 2 : ℝ) * |C₁| + (1 + (1 / 2 : ℝ) * M * τStar) + 1 ≤ C := le_max_left _ _
  have hC2 : 4 * (1 + B) ≤ C := le_max_right _ _
  have hsum_nn : 0 ≤ τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2 := by positivity
  have hmid_nn : 0 ≤ τ n ^ 2 * (c n).eta₁ * ‖(c n).tang₁‖ := by
    have := hc.eta₁_pos.le; positivity
  have hC_nn : 0 ≤ C := le_trans (by
    have := Real.sqrt_nonneg (8 * totalKineticEnergy (z 0))
    have := abs_nonneg C₁
    positivity) hC1
  nlinarith

/-- Upper bound `(fun n ↦ (c' n).tang₂ - (c n).tang₂) =O[atTop] (fun n ↦ τ n * (c n).eta₂ ^ 2 +
τ n * ‖(c n).tang₂‖ ^ 2)`. -/
theorem collisionMap_tang₂_sub_isBigO (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ (c' n).tang₂ - (c n).tang₂) =O[atTop]
      (fun n ↦ τ n * (c n).eta₂ ^ 2 + τ n * ‖(c n).tang₂‖ ^ 2) := by
  intro c c' τ
  rcases h.exists_sep_bound with ⟨B, hB, hsepB⟩
  let C : ℝ := 2 * (2 + B) + (3 / 2 : ℝ) * (1 + B) + 1
  refine IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hτ_pos, hη₂_pos⟩
  have hsep_le_τ := h.sep_le_two_step_dt_mul (hpφ n).1 (hpφ n).2
  have hdecomp : (c' n).tang₂ - (c n).tang₂ =
      (-(c n).sep * (2 + (c n).sep) * (c n).eta₂) • (c n).ω₂ -
        ((1 + (c n).sep) * (c n).eta₂ * τ n) • (c n).vel₂ -
        (τ n * ‖(c n).vel₂‖ ^ 2) • (c' n).ω₂ := by
    rw [collisionMap_tang₂ r hc, (c n).tang₂_def, inner_vel₂_collisionMap_ω₂]
    have hω₂ : (c' n).ω₂ = (1 + (c n).sep) • (c n).ω₂ + collisionTime (c n) • (c n).vel₂ :=
      collisionMap_ω₂ r (c n)
    dsimp only [τ]; rw [hτ]
    calc (c n).vel₂ -
          ((1 + (c n).sep) * (c n).eta₂ + collisionTime (c n) * ‖(c n).vel₂‖ ^ 2) • (c' n).ω₂ -
          ((c n).vel₂ - (c n).eta₂ • (c n).ω₂)
        = (c n).eta₂ • (c n).ω₂ - ((1 + (c n).sep) * (c n).eta₂) • (c' n).ω₂ -
            (collisionTime (c n) * ‖(c n).vel₂‖ ^ 2) • (c' n).ω₂ := by module
      _ = (c n).eta₂ • (c n).ω₂ - ((1 + (c n).sep) * (c n).eta₂) •
            ((1 + (c n).sep) • (c n).ω₂ + collisionTime (c n) • (c n).vel₂) -
            (collisionTime (c n) * ‖(c n).vel₂‖ ^ 2) • (c' n).ω₂ := by rw [hω₂]
      _ = _ := by rw [smul_add, smul_smul, smul_smul]; module
  have ht1 : ‖(-(c n).sep * (2 + (c n).sep) * (c n).eta₂) • (c n).ω₂‖ ≤
      2 * (2 + B) * (τ n * (c n).eta₂ ^ 2) := by
    have hid : -(c n).sep * (2 + (c n).sep) * (c n).eta₂ =
        (c n).sep * (2 + (c n).sep) * (-(c n).eta₂) := by ring
    have hcoeff : 0 ≤ -(c n).sep * (2 + (c n).sep) * (c n).eta₂ := by
      rw [hid]; exact mul_nonneg (mul_nonneg hc.sep_pos.le (by linarith [hc.sep_pos])) hη₂_pos.le
    rw [norm_smul, hc.norm_ω₂, mul_one, Real.norm_of_nonneg hcoeff, hid]
    have hmul : (c n).sep * (2 + (c n).sep) * (-(c n).eta₂) ≤
        (2 * (τ n * (-(c n).eta₂))) * (2 + B) * (-(c n).eta₂) := by
      gcongr
      · linarith [hc.sep_pos]
      · linarith [hsepB (φ n)]
    linarith [show 2 * (τ n * (-(c n).eta₂)) * (2 + B) * (-(c n).eta₂) =
      2 * (2 + B) * (τ n * (c n).eta₂ ^ 2) by ring]
  have ht2 : ‖((1 + (c n).sep) * (c n).eta₂ * τ n) • (c n).vel₂‖ ≤
      (3 / 2 : ℝ) * (1 + B) * (τ n * (c n).eta₂ ^ 2 + τ n * ‖(c n).tang₂‖ ^ 2) := by
    have hnorm_vel : ‖(c n).vel₂‖ ≤ -(c n).eta₂ + ‖(c n).tang₂‖ := by
      calc ‖(c n).vel₂‖ = ‖(c n).eta₂ • (c n).ω₂ + (c n).tang₂‖ := by
            rw [← (c n).vel₂_eq_eta₂_add_tang₂]
        _ ≤ ‖(c n).eta₂ • (c n).ω₂‖ + ‖(c n).tang₂‖ := norm_add_le _ _
        _ = -(c n).eta₂ + ‖(c n).tang₂‖ := by
            rw [norm_smul, hc.norm_ω₂, mul_one, Real.norm_eq_abs, abs_of_neg hc.eta₂_neg]
    have hcs : τ n * (-(c n).eta₂) * ‖(c n).tang₂‖ ≤
        (1 / 2 : ℝ) * (τ n * (c n).eta₂ ^ 2 + τ n * ‖(c n).tang₂‖ ^ 2) := by
      have hsq : 0 ≤ τ n * (-(c n).eta₂ - ‖(c n).tang₂‖) ^ 2 := mul_nonneg hτ_pos.le (sq_nonneg _)
      linarith
    have h1 := mul_le_mul_of_nonneg_left hnorm_vel (mul_nonneg hτ_pos.le hη₂_pos.le)
    have hτt_nn : 0 ≤ τ n * ‖(c n).tang₂‖ ^ 2 := mul_nonneg hτ_pos.le (sq_nonneg _)
    have hprod : τ n * (-(c n).eta₂) * ‖(c n).vel₂‖ ≤
        (3 / 2 : ℝ) * (τ n * (c n).eta₂ ^ 2 + τ n * ‖(c n).tang₂‖ ^ 2) := by
      have hexp : τ n * (-(c n).eta₂) * (-(c n).eta₂ + ‖(c n).tang₂‖) =
          τ n * (c n).eta₂ ^ 2 + τ n * (-(c n).eta₂) * ‖(c n).tang₂‖ := by ring
      rw [hexp] at h1; linarith
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by linarith [hc.sep_pos]),
      abs_of_neg hc.eta₂_neg, abs_of_pos hτ_pos]
    calc (1 + (c n).sep) * (-(c n).eta₂) * τ n * ‖(c n).vel₂‖
        = (1 + (c n).sep) * (τ n * (-(c n).eta₂) * ‖(c n).vel₂‖) := by ring
      _ ≤ (1 + B) * ((3 / 2 : ℝ) * (τ n * (c n).eta₂ ^ 2 + τ n * ‖(c n).tang₂‖ ^ 2)) := by
          have : 0 ≤ τ n * (-(c n).eta₂) * ‖(c n).vel₂‖ :=
            mul_nonneg (mul_nonneg hτ_pos.le hη₂_pos.le) (norm_nonneg _)
          gcongr; linarith [hsepB (φ n)]
      _ = (3 / 2 : ℝ) * (1 + B) * (τ n * (c n).eta₂ ^ 2 + τ n * ‖(c n).tang₂‖ ^ 2) := by ring
  have ht3 : ‖(τ n * ‖(c n).vel₂‖ ^ 2) • (c' n).ω₂‖ ≤
      τ n * (c n).eta₂ ^ 2 + τ n * ‖(c n).tang₂‖ ^ 2 := by
    rw [norm_smul, norm_collisionMap_ω₂ hc, mul_one,
      Real.norm_of_nonneg (mul_nonneg hτ_pos.le (sq_nonneg _)), (c n).norm_sq_vel₂ hc.norm_ω₂]
    linarith
  have hrhs_nn : 0 ≤ τ n * (c n).eta₂ ^ 2 + τ n * ‖(c n).tang₂‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg hrhs_nn, hdecomp]
  have htri1 := norm_sub_le
    ((-(c n).sep * (2 + (c n).sep) * (c n).eta₂) • (c n).ω₂ -
      ((1 + (c n).sep) * (c n).eta₂ * τ n) • (c n).vel₂)
    ((τ n * ‖(c n).vel₂‖ ^ 2) • (c' n).ω₂)
  have htri2 := norm_sub_le ((-(c n).sep * (2 + (c n).sep) * (c n).eta₂) • (c n).ω₂)
    (((1 + (c n).sep) * (c n).eta₂ * τ n) • (c n).vel₂)
  have hτt_nn : 0 ≤ τ n * ‖(c n).tang₂‖ ^ 2 := by positivity
  dsimp only [C]; nlinarith

/-- Sharp repaired exclusion `\eqref{EQUATSS3.3PROPOComp1PerpG}`: under `HasFiniteMaxGap p .p02`,
if either `vel₂` or `zkParam` fails to converge to `0`, then `(c n).tang₂` cannot be
`O(-(c n).eta₂)`. -/
theorem not_tang₂_isBigO_neg_eta₂ (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hgap02 : HasFiniteMaxGap p .p02)
    (hnondeg :
      let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
      ¬ Tendsto (fun n ↦ (c n).vel₂) atTop (nhds 0) ∨
        ¬ Tendsto (fun n ↦ (c n).zkParam) atTop (nhds 0)) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    ¬ ((fun n ↦ (c n).tang₂) =O[atTop] (fun n ↦ -(c n).eta₂)) := by
  intro c hO
  rcases hO.bound with ⟨C, hC⟩
  have hη₂ : Tendsto (fun n ↦ (c n).eta₂) atTop (nhds 0) := by
    change Tendsto (fun n ↦ normalVel (z (t (φ n))) 0 2) atTop (nhds 0)
    exact (h.tendsto_postCollision_normalVel_zero_of_gap hgap02).comp hφ.tendsto_atTop
  have hvel₂_sq : ∀ᶠ n in atTop, ‖(c n).vel₂‖ ^ 2 ≤ (1 + C ^ 2) * (c n).eta₂ ^ 2 := by
    filter_upwards [hC] with n hn
    have hc := h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2
    rw [Real.norm_of_nonneg (neg_pos.mpr hc.eta₂_neg).le] at hn
    have ht_sq : ‖(c n).tang₂‖ ^ 2 ≤ (C * (-(c n).eta₂)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [(c n).norm_sq_vel₂ hc.norm_ω₂]
    linarith [show (C * (-(c n).eta₂)) ^ 2 = C ^ 2 * (c n).eta₂ ^ 2 by ring]
  have hvel₂_sq_lim : Tendsto (fun n ↦ ‖(c n).vel₂‖ ^ 2) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hη₂.pow 2).const_mul (1 + C ^ 2))
      (Eventually.of_forall fun n ↦ sq_nonneg _) hvel₂_sq
  have hvel₂_lim : Tendsto (fun n ↦ (c n).vel₂) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using hvel₂_sq_lim.sqrt
  have hζ_le : ∀ᶠ n in atTop, (c n).zkParam ≤ 2 * (1 + C ^ 2) * (c n).sep := by
    filter_upwards [hvel₂_sq] with n hn
    have hc := h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2
    have hη_sq : 0 < (c n).eta₂ ^ 2 := sq_pos_of_neg hc.eta₂_neg
    have hratio : ‖(c n).vel₂‖ ^ 2 / (c n).eta₂ ^ 2 ≤ 1 + C ^ 2 := (div_le_iff₀ hη_sq).mpr hn
    have hsep := mul_two_add_div_sq_le hc.sep_pos.le
    have h1 : 1 + (c n).sep ≠ 0 := by linarith [hc.sep_pos]
    have h2 : (c n).eta₂ ≠ 0 := hc.eta₂_neg.ne
    have hid : (c n).zkParam = ((c n).sep * (2 + (c n).sep) / (1 + (c n).sep) ^ 2) *
        (‖(c n).vel₂‖ ^ 2 / (c n).eta₂ ^ 2) := by
      rw [CollisionState.zkParam_def]; field_simp [h1, h2]
    have hnn2 : 0 ≤ ‖(c n).vel₂‖ ^ 2 / (c n).eta₂ ^ 2 := div_nonneg (sq_nonneg _) hη_sq.le
    rw [hid]
    have hmul : ((c n).sep * (2 + (c n).sep) / (1 + (c n).sep) ^ 2) *
        (‖(c n).vel₂‖ ^ 2 / (c n).eta₂ ^ 2) ≤ (2 * (c n).sep) * (1 + C ^ 2) :=
      mul_le_mul hsep hratio hnn2 (by linarith [hc.sep_pos])
    linarith
  have hsep_lim : Tendsto (fun n ↦ (c n).sep) atTop (nhds 0) := by
    change Tendsto (fun n ↦ ‖(z (t (φ n))).pos 2 - (z (t (φ n))).pos 0‖ - 1) atTop (nhds 0)
    exact (h.tendsto_sep_sub_one_of_infCollides (infCollides_of_subseq hφ hpφ).2).comp
      hφ.tendsto_atTop
  have hζ_lim : Tendsto (fun n ↦ (c n).zkParam) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hsep_lim.const_mul (2 * (1 + C ^ 2)))
      (Eventually.of_forall fun n ↦ CollisionState.zkParam_nonneg
        (h.isNextCollision02_of_p01_p02 (hpφ n).1 (hpφ n).2).sep_pos.le)
      hζ_le
  rcases hnondeg with h1 | h2
  · exact h1 hvel₂_lim
  · exact h2 hζ_lim

/-- Sharp repaired exclusion `\eqref{EQUATSS3.3PROPOComp1PerpG}` for little-`o`: under
`HasFiniteMaxGap p .p02`, if either `vel₂` or `zkParam` fails to converge to `0`, then
`(c n).tang₂` cannot be `o(-(c n).eta₂)`. -/
theorem not_tang₂_isLittleO_neg_eta₂ (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hgap02 : HasFiniteMaxGap p .p02)
    (hnondeg :
      let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
      ¬ Tendsto (fun n ↦ (c n).vel₂) atTop (nhds 0) ∨
        ¬ Tendsto (fun n ↦ (c n).zkParam) atTop (nhds 0)) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    ¬ ((fun n ↦ (c n).tang₂) =o[atTop] (fun n ↦ -(c n).eta₂)) :=
  fun ho ↦ h.not_tang₂_isBigO_neg_eta₂ hφ hpφ hgap02 hnondeg ho.isBigO

/-- Bundled general asymptotic comparison proposition along
any strictly monotone `(0, 1) → (0, 2)` collision subsequence with finite maximal gaps. -/
theorem asymptotic_comparison_general (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02)
    (hgap01 : HasFiniteMaxGap p .p01) (hgap02 : HasFiniteMaxGap p .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    τ =Θ[atTop] (fun n ↦ (c n).sep / (-(c n).eta₂)) ∧
    (fun n ↦ (c n).sep) =O[atTop] (fun n ↦ τ n * (-(c n).eta₂)) ∧
    (fun n ↦ (c n).sep) =o[atTop] τ ∧
    (fun n ↦ (c n).sep) =o[atTop] (fun n ↦ -(c n).eta₂) ∧
    (fun n ↦ nextSep (c n)) =O[atTop] (fun n ↦ (c n).eta₁ * τ n + τ n ^ 2 * ‖(c n).tang₁‖ ^ 2) ∧
    (fun n ↦ nextSep (c n)) =O[atTop] (fun n ↦ τ n * ((c n).eta₁ + τ n)) ∧
    (fun n ↦ nextSep (c n)) =o[atTop] τ ∧
    (fun n ↦ (c' n).eta₁) =O[atTop]
      (fun n ↦ (c n).eta₁ + (-(c n).eta₂) + τ n * ‖(c n).tang₁‖ ^ 2) ∧
    (fun n ↦ (c' n).eta₂) =O[atTop] (fun n ↦ -(c n).eta₂) ∧
    (fun n ↦ (c' n).ω₁ - (c n).ω₁) =O[atTop] (fun n ↦ τ n * (c n).eta₁ + τ n * ‖(c n).tang₁‖) ∧
    (fun n ↦ (c' n).ω₂ - (c n).ω₂) =O[atTop]
      (fun n ↦ τ n * (-(c n).eta₂) + τ n * ‖(c n).tang₂‖) ∧
    (fun n ↦ (c' n).tang₁ - (c n).tang₁) =O[atTop]
      (fun n ↦ τ n * (c n).eta₁ ^ 2 + τ n ^ 2 * (c n).eta₁ * ‖(c n).tang₁‖ +
        τ n * ‖(c n).tang₁‖ ^ 2 + (-(c n).eta₂)) ∧
    (fun n ↦ (c' n).tang₂ - (c n).tang₂) =O[atTop]
      (fun n ↦ τ n * (c n).eta₂ ^ 2 + τ n * ‖(c n).tang₂‖ ^ 2) ∧
    ((¬ Tendsto (fun n ↦ (c n).vel₂) atTop (nhds 0) ∨
        ¬ Tendsto (fun n ↦ (c n).zkParam) atTop (nhds 0)) →
      ¬ ((fun n ↦ (c n).tang₂) =O[atTop] (fun n ↦ -(c n).eta₂)) ∧
      ¬ ((fun n ↦ (c n).tang₂) =o[atTop] (fun n ↦ -(c n).eta₂))) :=
  ⟨h.step_dt_isTheta_sep_div hpφ, h.sep_isBigO_step_dt_mul hpφ,
   h.sep_isLittleO_step_dt hφ hpφ hgap02, h.sep_isLittleO_neg_eta₂ hφ hpφ,
   h.nextSep_isBigO_quad hpφ, h.nextSep_isBigO_step_dt_mul hpφ,
   h.nextSep_isLittleO_step_dt hφ hpφ hgap01, h.collisionMap_eta₁_isBigO hpφ,
   h.collisionMap_eta₂_isBigO hpφ, h.collisionMap_ω₁_sub_isBigO hpφ,
   h.collisionMap_ω₂_sub_isBigO hpφ, h.collisionMap_tang₁_sub_isBigO hpφ,
   h.collisionMap_tang₂_sub_isBigO hpφ,
   fun hnd ↦ ⟨h.not_tang₂_isBigO_neg_eta₂ hφ hpφ hgap02 hnd,
     h.not_tang₂_isLittleO_neg_eta₂ hφ hpφ hgap02 hnd⟩⟩

/-- Canonical instantiation of `asymptotic_comparison_general` along `consecutive012Index p`. -/
theorem asymptotic_comparison_general_consecutive012 (h : IsInelasticCollapse r z τStar t p)
    (hp : infConsecutive012 p) (hgap01 : HasFiniteMaxGap p .p01)
    (hgap02 : HasFiniteMaxGap p .p02) :
    let φ := consecutive012Index p
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    τ =Θ[atTop] (fun n ↦ (c n).sep / (-(c n).eta₂)) ∧
    (fun n ↦ (c n).sep) =O[atTop] (fun n ↦ τ n * (-(c n).eta₂)) ∧
    (fun n ↦ (c n).sep) =o[atTop] τ ∧
    (fun n ↦ (c n).sep) =o[atTop] (fun n ↦ -(c n).eta₂) ∧
    (fun n ↦ nextSep (c n)) =O[atTop] (fun n ↦ (c n).eta₁ * τ n + τ n ^ 2 * ‖(c n).tang₁‖ ^ 2) ∧
    (fun n ↦ nextSep (c n)) =O[atTop] (fun n ↦ τ n * ((c n).eta₁ + τ n)) ∧
    (fun n ↦ nextSep (c n)) =o[atTop] τ ∧
    (fun n ↦ (c' n).eta₁) =O[atTop]
      (fun n ↦ (c n).eta₁ + (-(c n).eta₂) + τ n * ‖(c n).tang₁‖ ^ 2) ∧
    (fun n ↦ (c' n).eta₂) =O[atTop] (fun n ↦ -(c n).eta₂) ∧
    (fun n ↦ (c' n).ω₁ - (c n).ω₁) =O[atTop] (fun n ↦ τ n * (c n).eta₁ + τ n * ‖(c n).tang₁‖) ∧
    (fun n ↦ (c' n).ω₂ - (c n).ω₂) =O[atTop]
      (fun n ↦ τ n * (-(c n).eta₂) + τ n * ‖(c n).tang₂‖) ∧
    (fun n ↦ (c' n).tang₁ - (c n).tang₁) =O[atTop]
      (fun n ↦ τ n * (c n).eta₁ ^ 2 + τ n ^ 2 * (c n).eta₁ * ‖(c n).tang₁‖ +
        τ n * ‖(c n).tang₁‖ ^ 2 + (-(c n).eta₂)) ∧
    (fun n ↦ (c' n).tang₂ - (c n).tang₂) =O[atTop]
      (fun n ↦ τ n * (c n).eta₂ ^ 2 + τ n * ‖(c n).tang₂‖ ^ 2) ∧
    ((¬ Tendsto (fun n ↦ (c n).vel₂) atTop (nhds 0) ∨
        ¬ Tendsto (fun n ↦ (c n).zkParam) atTop (nhds 0)) →
      ¬ ((fun n ↦ (c n).tang₂) =O[atTop] (fun n ↦ -(c n).eta₂)) ∧
      ¬ ((fun n ↦ (c n).tang₂) =o[atTop] (fun n ↦ -(c n).eta₂))) :=
  h.asymptotic_comparison_general (strictMono_consecutive012Index hp)
    (pair_consecutive012Index hp) hgap01 hgap02

/-- Second-order normal-velocity remainder for `(c' n).eta₁` (remark following
`\label{PROPOSS3.3AsympCompa__I__}`), giving both the sharp bound in `(d', \tau |W_1|^2, d,
\tau |W_2|^2)` and the coarse bound in `(\tau \eta_1^2, \tau |W_1^\perp|^2, -\eta_2)`. -/
theorem collisionMap_eta₁_remainder_isBigO (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ (c' n).eta₁ - (c n).eta₁ +
        (1 + r) / 2 * ⟪(c' n).ω₁, (c' n).ω₂⟫ * (c n).eta₂) =O[atTop]
      (fun n ↦ (c' n).sep * (c n).eta₁ + τ n * ‖(c n).vel₁‖ ^ 2 +
        (c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2) ∧
    (fun n ↦ (c' n).eta₁ - (c n).eta₁ +
        (1 + r) / 2 * ⟪(c' n).ω₁, (c' n).ω₂⟫ * (c n).eta₂) =O[atTop]
      (fun n ↦ τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2 + (-(c n).eta₂)) := by
  intro c c' τ
  have hexact :
      (fun n ↦ (c' n).eta₁ - (c n).eta₁ +
          (1 + r) / 2 * ⟪(c' n).ω₁, (c' n).ω₂⟫ * (c n).eta₂) =O[atTop]
        (fun n ↦ (c' n).sep * (c n).eta₁ + τ n * ‖(c n).vel₁‖ ^ 2 +
          (c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
    rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hτ_pos, hη₂_pos⟩
    have h1d' : 1 ≤ 1 + nextSep (c n) := by linarith [nextSep_pos hc]
    have hid :
        (c' n).eta₁ - (c n).eta₁ + (1 + r) / 2 * ⟪(c' n).ω₁, (c' n).ω₂⟫ * (c n).eta₂ =
          (-(c n).eta₁ * nextSep (c n) + τ n * ‖(c n).vel₁‖ ^ 2) / (1 + nextSep (c n)) -
            (1 + r) / 2 * ⟪(c' n).ω₁, (c' n).ω₂⟫ *
              ((c n).sep * (c n).eta₂ + τ n * ‖(c n).vel₂‖ ^ 2) := by
      have he := collisionMap_eta₁ r (c n)
      change (c' n).eta₁ = _ at he
      dsimp only [τ]; rw [he, hτ]
      have hne : 1 + nextSep (c n) ≠ 0 := by linarith
      field_simp [hne]; ring
    have h1 : |(-(c n).eta₁ * nextSep (c n) + τ n * ‖(c n).vel₁‖ ^ 2) / (1 + nextSep (c n))| ≤
        (c' n).sep * (c n).eta₁ + τ n * ‖(c n).vel₁‖ ^ 2 := by
      rw [abs_div, abs_of_pos (by linarith : 0 < 1 + nextSep (c n))]
      refine (div_le_self (abs_nonneg _) h1d').trans ?_
      calc |-(c n).eta₁ * nextSep (c n) + τ n * ‖(c n).vel₁‖ ^ 2|
          ≤ |-(c n).eta₁ * nextSep (c n)| + |τ n * ‖(c n).vel₁‖ ^ 2| := abs_add_le _ _
        _ = (c' n).sep * (c n).eta₁ + τ n * ‖(c n).vel₁‖ ^ 2 := by
            rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hc.eta₁_pos.le (nextSep_pos hc).le),
              abs_of_nonneg (mul_nonneg hτ_pos.le (sq_nonneg _)),
              show (c' n).sep = nextSep (c n) from collisionMap_sep r (c n), mul_comm]
    have h2 : |(1 + r) / 2 * ⟪(c' n).ω₁, (c' n).ω₂⟫ *
          ((c n).sep * (c n).eta₂ + τ n * ‖(c n).vel₂‖ ^ 2)| ≤
        (c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2 := by
      have hsum : |(c n).sep * (c n).eta₂ + τ n * ‖(c n).vel₂‖ ^ 2| ≤
          (c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2 := by
        calc |(c n).sep * (c n).eta₂ + τ n * ‖(c n).vel₂‖ ^ 2|
            ≤ |(c n).sep * (c n).eta₂| + |τ n * ‖(c n).vel₂‖ ^ 2| := abs_add_le _ _
          _ = (c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2 := by
              rw [abs_mul, abs_of_pos hc.sep_pos, abs_of_neg hc.eta₂_neg,
                abs_of_nonneg (mul_nonneg hτ_pos.le (sq_nonneg _))]
      rw [abs_mul, abs_mul]
      calc |(1 + r) / 2| * |⟪(c' n).ω₁, (c' n).ω₂⟫| *
            |(c n).sep * (c n).eta₂ + τ n * ‖(c n).vel₂‖ ^ 2|
          ≤ 1 * 1 * ((c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2) := by
            gcongr
            · exact h.abs_half_one_add_r_le
            · exact abs_inner_collisionMap_ω_le hc
        _ = (c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2 := by ring
    have hd'_nn : 0 ≤ (c' n).sep := by
      rw [show (c' n).sep = nextSep (c n) from collisionMap_sep r (c n)]
      exact (nextSep_pos hc).le
    have hrhs_nn : 0 ≤ (c' n).sep * (c n).eta₁ + τ n * ‖(c n).vel₁‖ ^ 2 +
        (c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2 := by
      have hη₁ := hc.eta₁_pos.le
      have hv₁ := sq_nonneg ‖(c n).vel₁‖
      have hv₂ := sq_nonneg ‖(c n).vel₂‖
      have hd_nn := hc.sep_pos.le
      linarith [mul_nonneg hd'_nn hη₁, mul_nonneg hτ_pos.le hv₁, mul_nonneg hd_nn hη₂_pos.le,
        mul_nonneg hτ_pos.le hv₂]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn, hid, one_mul]
    exact (abs_sub _ _).trans (by linarith)
  rcases h.exists_sep_bound with ⟨B, _, hsepB⟩
  let M := Real.sqrt (8 * totalKineticEnergy (z 0))
  let C : ℝ := max (2 + (1 / 2 : ℝ) * M * τStar) (1 + 2 * B)
  refine ⟨hexact, hexact.trans (isBigO_of_eventually_nonneg_le C (Eventually.of_forall fun n ↦ ?_))⟩
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hτ_pos, hη₂_pos⟩
  have hd'_η₁ : (c' n).sep * (c n).eta₁ ≤
      (1 + (1 / 2 : ℝ) * M * τStar) * (τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2) := by
    change nextSep (c n) * (c n).eta₁ ≤ _
    exact h.nextSep_mul_eta₁_le (hpφ n).1 (hpφ n).2
  have hvel₂_le : τ n * ‖(c n).vel₂‖ ^ 2 ≤ (1 + B) * (-(c n).eta₂) := by
    have h1 : τ n * ‖(c n).vel₂‖ ^ 2 ≤ (1 + (c n).sep) * (-(c n).eta₂) := by
      dsimp only [τ]; rw [hτ]; exact collisionTime_mul_normSq_vel₂_le hc
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [hsepB (φ n)]) hη₂_pos.le)
  have hd_η₂ : (c n).sep * (-(c n).eta₂) ≤ B * (-(c n).eta₂) :=
    mul_le_mul_of_nonneg_right (hsepB (φ n)) hη₂_pos.le
  have hvel₁_eq : τ n * ‖(c n).vel₁‖ ^ 2 = τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2 := by
    rw [(c n).norm_sq_vel₁ hc.norm_ω₁]; ring
  have hd'_nn : 0 ≤ (c' n).sep := by
    rw [show (c' n).sep = nextSep (c n) from collisionMap_sep r (c n)]
    exact (nextSep_pos hc).le
  have hnn : 0 ≤ (c' n).sep * (c n).eta₁ + τ n * ‖(c n).vel₁‖ ^ 2 +
      (c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2 := by
    have hη₁ := hc.eta₁_pos.le
    have hv₁ := sq_nonneg ‖(c n).vel₁‖
    have hv₂ := sq_nonneg ‖(c n).vel₂‖
    have hd_nn := hc.sep_pos.le
    linarith [mul_nonneg hd'_nn hη₁, mul_nonneg hτ_pos.le hv₁, mul_nonneg hd_nn hη₂_pos.le,
      mul_nonneg hτ_pos.le hv₂]
  have hC1 : 2 + (1 / 2 : ℝ) * M * τStar ≤ C := le_max_left _ _
  have hC2 : 1 + 2 * B ≤ C := le_max_right _ _
  have hsum_nn : 0 ≤ τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2 := by positivity
  exact ⟨hnn, by nlinarith [hη₂_pos]⟩

/-- Second-order normal-velocity remainder for `(c' n).eta₁` centered at a limiting angle cosine
`cosTheta` when `⟪(c' n).ω₁, (c' n).ω₂⟫ → cosTheta`. -/
theorem collisionMap_eta₁_limitAngle_isBigO (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) {cosTheta : ℝ}
    (hcos : Tendsto (fun n ↦ ⟪(collisionMap r (CollisionState.ofState (z (t (φ n))))).ω₁,
      (collisionMap r (CollisionState.ofState (z (t (φ n))))).ω₂⟫) atTop (nhds cosTheta)) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ (c' n).eta₁ - (c n).eta₁ + (1 + r) / 2 * cosTheta * (c n).eta₂) =O[atTop]
      (fun n ↦ τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2 + (-(c n).eta₂)) := by
  intro c c' τ
  have hrem := (h.collisionMap_eta₁_remainder_isBigO hpφ).2
  have hdiff_cos :
      (fun n ↦ (1 + r) / 2 * (cosTheta - ⟪(c' n).ω₁, (c' n).ω₂⟫) * (c n).eta₂) =O[atTop]
        (fun n ↦ τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2 + (-(c n).eta₂)) := by
    have hev : ∀ᶠ n in atTop, |cosTheta - ⟪(c' n).ω₁, (c' n).ω₂⟫| ≤ 1 := by
      rcases (Metric.tendsto_atTop.mp hcos) 1 one_pos with ⟨N, hN⟩
      exact eventually_atTop.mpr ⟨N, fun n hn ↦ by
        dsimp only [c, c']; rw [abs_sub_comm]; simpa [Real.dist_eq] using (hN n hn).le⟩
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hev] with n hn
    rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, _, hτ_pos, _⟩
    have hrhs_nn : 0 ≤ τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2 + (-(c n).eta₂) := by
      positivity
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn, one_mul, abs_mul, abs_mul,
      abs_of_neg hc.eta₂_neg]
    calc |(1 + r) / 2| * |cosTheta - ⟪(c' n).ω₁, (c' n).ω₂⟫| * (-(c n).eta₂)
        ≤ 1 * 1 * (-(c n).eta₂) := by gcongr; exact h.abs_half_one_add_r_le
      _ ≤ τ n * (c n).eta₁ ^ 2 + τ n * ‖(c n).tang₁‖ ^ 2 + (-(c n).eta₂) := by
          linarith [mul_nonneg hτ_pos.le (sq_nonneg (c n).eta₁),
            mul_nonneg hτ_pos.le (sq_nonneg ‖(c n).tang₁‖)]
  exact (hrem.add hdiff_cos).congr_left fun n ↦ by dsimp only; ring

/-- Second-order normal-velocity remainder `(c' n).eta₂ + r * (c n).eta₂ =O[atTop]
(c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2` (correcting the printed sign `-r \eta_{2,n}`
in the remark of Section 3.3). -/
theorem collisionMap_eta₂_remainder_isBigO (h : IsInelasticCollapse r z τStar t p) {φ : ℕ → ℕ}
    (hpφ : ∀ n, p (φ n) = .p01 ∧ p (φ n + 1) = .p02) :
    let c := fun n ↦ CollisionState.ofState (z (t (φ n)))
    let c' := fun n ↦ collisionMap r (c n)
    let τ := fun n ↦ t (φ n + 1) - t (φ n)
    (fun n ↦ (c' n).eta₂ + r * (c n).eta₂) =O[atTop]
      (fun n ↦ (c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2) := by
  intro c c' τ
  refine IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
  rcases h.step_collision_pos (hpφ n).1 (hpφ n).2 with ⟨hc, hτ, hτ_pos, hη₂_pos⟩
  have hid : (c' n).eta₂ + r * (c n).eta₂ =
      r * ((c n).sep * (-(c n).eta₂) - τ n * ‖(c n).vel₂‖ ^ 2) := by
    rw [show (c' n).eta₂ = (collisionMap r (c n)).eta₂ from rfl, collisionMap_eta₂ r hc]
    dsimp only [τ]; rw [hτ]; ring
  have hrhs_nn : 0 ≤ (c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2 := by
    have := hc.sep_pos.le; positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs_nn, one_mul, hid, abs_mul, abs_of_pos h.r_pos]
  have hdiff : |(c n).sep * (-(c n).eta₂) - τ n * ‖(c n).vel₂‖ ^ 2| ≤
      (c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2 := by
    calc |(c n).sep * (-(c n).eta₂) - τ n * ‖(c n).vel₂‖ ^ 2|
        ≤ |(c n).sep * (-(c n).eta₂)| + |τ n * ‖(c n).vel₂‖ ^ 2| := abs_sub _ _
      _ = (c n).sep * (-(c n).eta₂) + τ n * ‖(c n).vel₂‖ ^ 2 := by
          rw [abs_of_nonneg (mul_nonneg hc.sep_pos.le hη₂_pos.le),
            abs_of_nonneg (mul_nonneg hτ_pos.le (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_right h.r_lt_one.le (abs_nonneg _)).trans (by linarith)

end IsInelasticCollapse

end AsymptoticVelocityComparison

end Papers.arxiv_2402_13803
