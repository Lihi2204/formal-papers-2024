module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.QuantitativeBifurcationTheorems

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Uniform-in-Regularity Semilinear Quantitative Bifurcation Theorem

This module formalizes under standard Lean axioms the uniform-in-`(ε, r)` semilinear quantitative
Lyapunov–Schmidt bifurcation theorem `thm_quant_semilinear` on Hilbert scales
(`arXiv:2412.17733v1`, Section 6.1, Theorem 6.2 `thm: quant`).

## Main declarations

* `Papers.arxiv_2412_17733.thm_quant_semilinear`: uniform-in-`(ε, r)` bifurcation theorem on
  Hilbert scales with `r`-independent amplitude threshold `a_star > 0` via inductive
  zero-derivative-loss elliptic bootstrapping along `scaleLevel k ρ`.

## Source correspondence

* `arXiv:2412.17733v1`, Section 6.1 (`thm: quant`, Step 6): `thm_quant_semilinear`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2412_17733

/-! ### Uniform-in-`(ε, r)` semilinear quantitative bifurcation theorem -/

section SemilinearBifurcation

universe u

private theorem semilinear_step_lip {X : ℝ → Type u} [∀ r, NormedAddCommGroup (X r)]
    [∀ r, NormedSpace ℝ (X r)] (S : HilbertScale X) {ε₀ ρ b₀ r₁ a_star : ℝ}
    (hρ : 0 < ρ) (hr₁_le : r₁ ≤ b₀ / 4) (k : ℕ) (ω₀ : ℝ → ℝ) (ξ : ℝ → ℝ → ℝ)
    (L_step : ℝ → ℝ → X (scaleLevel (k + 1) ρ) →L[ℝ] X (scaleLevel k ρ))
    (G : ℝ → X (scaleLevel k ρ) → ℝ → ℝ → X (scaleLevel k ρ))
    (u_prev : ℝ → ℝ → X (scaleLevel k ρ)) (u_curr : ℝ → ℝ → X (scaleLevel (k + 1) ρ))
    {C_prev L_prev C_curr L_base_xi : ℝ} (hC_prev : 0 ≤ C_prev) (hC_curr : 0 < C_curr)
    (hξ_bd : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → |ξ ε a| ≤ r₁)
    (hξ_lip : ∀ ε, 0 < ε → ε < ε₀ → ∀ a a', |a| ≤ a_star → |a'| ≤ a_star →
      |ξ ε a - ξ ε a'| ≤ L_base_xi * |a - a'|)
    (hu0 : ∀ ε, 0 < ε → ε < ε₀ → u_curr ε 0 = 0)
    (h_coh : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star →
      S.incl (le_scaleLevel_succ k hρ.le) (u_curr ε a) = u_prev ε a)
    (h_eq : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star →
      L_step ε (ω₀ ε + ξ ε a) (u_curr ε a) = G ε (u_prev ε a) (ξ ε a) a)
    (hu_prev_bd : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → ‖u_prev ε a‖ ≤ C_prev * |a|)
    (hu_prev_lip : ∀ ε, 0 < ε → ε < ε₀ → ∀ a a', |a| ≤ a_star → |a'| ≤ a_star →
      ‖u_prev ε a - u_prev ε a'‖ ≤ L_prev * |a - a'|)
    (hu_curr_bd : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → ‖u_curr ε a‖ ≤ C_curr * |a|)
    (ha_star : 0 < a_star) (hr₁ : 0 < r₁)
    (hG_lip : ∀ {Ξ_max A_max R_u R_next : ℝ},
      0 ≤ Ξ_max → 0 ≤ A_max → 0 ≤ R_u → 0 ≤ R_next →
      ∃ L_G > 0, ∀ ε, 0 < ε → ε < ε₀ →
        ∀ (u₁ : X (scaleLevel k ρ)) (u₂_next : X (scaleLevel (k + 1) ρ)) (ξ₁ ξ₂ a₁ a₂ : ℝ),
          |ξ₁| ≤ Ξ_max → |ξ₂| ≤ Ξ_max → |a₁| ≤ A_max → |a₂| ≤ A_max →
          ‖u₁‖ ≤ R_u → ‖u₂_next‖ ≤ R_next →
          ‖G ε u₁ ξ₁ a₁ - G ε (S.incl (le_scaleLevel_succ k hρ.le) u₂_next) ξ₂ a₂‖ ≤
            L_G * (‖u₁ - S.incl (le_scaleLevel_succ k hρ.le) u₂_next‖ + |ξ₁ - ξ₂| + |a₁ - a₂|))
    (hL_lip : ∃ K_L > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ ω₁ ω₂ : ℝ,
      |ω₁ - ω₀ ε| ≤ b₀ / 4 → |ω₂ - ω₀ ε| ≤ b₀ / 4 →
      ‖L_step ε ω₁ - L_step ε ω₂‖ ≤ K_L * |ω₁ - ω₂|)
    (hL_norm : ∃ C_hi > 0, ∃ C_lo > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ ω : ℝ, |ω - ω₀ ε| ≤ b₀ / 4 →
      ∀ (u : X (scaleLevel (k + 1) ρ)) (η : X (scaleLevel k ρ)),
        L_step ε ω u = η → ‖u‖ ≤ C_hi * ‖η‖ + C_lo * ‖S.incl (le_scaleLevel_succ k hρ.le) u‖) :
    ∃ L_curr > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ a a', |a| ≤ a_star → |a'| ≤ a_star →
      ‖u_curr ε a - u_curr ε a'‖ ≤ L_curr * |a - a'| := by
  obtain ⟨L_G, hLG, hGlip⟩ := hG_lip hr₁.le ha_star.le (mul_nonneg hC_prev ha_star.le)
    (mul_nonneg hC_curr.le ha_star.le)
  obtain ⟨K_L, hKL, hLlip⟩ := hL_lip
  obtain ⟨C_hi, hChi, C_lo, hClo, hLnorm⟩ := hL_norm
  let L_rhs : ℝ := L_G * (L_prev + L_base_xi + 1) + K_L * L_base_xi * (C_curr * a_star)
  let L_curr : ℝ := max C_curr (C_hi * L_rhs + C_lo * L_prev)
  refine ⟨L_curr, lt_of_lt_of_le hC_curr (le_max_left _ _), fun ε hε0 hε1 a a' ha ha' ↦ ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; rw [hu0 ε hε0 hε1, zero_sub, norm_neg, zero_sub, abs_neg]
    exact (hu_curr_bd ε hε0 hε1 a' ha').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  by_cases ha'0 : a' = 0
  · subst ha'0; rw [hu0 ε hε0 hε1, sub_zero, sub_zero]
    exact (hu_curr_bd ε hε0 hε1 a ha).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  let ω₁ : ℝ := ω₀ ε + ξ ε a
  let ω₂ : ℝ := ω₀ ε + ξ ε a'
  have hω₁ : |ω₁ - ω₀ ε| ≤ b₀ / 4 := by
    simpa [ω₁] using (hξ_bd ε hε0 hε1 a ha).trans hr₁_le
  have hω₂ : |ω₂ - ω₀ ε| ≤ b₀ / 4 := by
    simpa [ω₂] using (hξ_bd ε hε0 hε1 a' ha').trans hr₁_le
  let η : X (scaleLevel k ρ) := L_step ε ω₁ (u_curr ε a - u_curr ε a')
  have hη_eq : η = (G ε (u_prev ε a) (ξ ε a) a - G ε (u_prev ε a') (ξ ε a') a') -
      (L_step ε ω₁ - L_step ε ω₂) (u_curr ε a') := by
    dsimp [η]; rw [map_sub, h_eq ε hε0 hε1 a ha, sub_apply, ← h_eq ε hε0 hε1 a' ha']; abel
  have hG_diff : ‖G ε (u_prev ε a) (ξ ε a) a - G ε (u_prev ε a') (ξ ε a') a'‖ ≤
      L_G * (L_prev + L_base_xi + 1) * |a - a'| := by
    have h1 := hGlip ε hε0 hε1 (u_prev ε a) (u_curr ε a') (ξ ε a) (ξ ε a') a a'
      (hξ_bd ε hε0 hε1 a ha) (hξ_bd ε hε0 hε1 a' ha') ha ha'
      ((hu_prev_bd ε hε0 hε1 a ha).trans (mul_le_mul_of_nonneg_left ha hC_prev))
      ((hu_curr_bd ε hε0 hε1 a' ha').trans (mul_le_mul_of_nonneg_left ha' hC_curr.le))
    rw [h_coh ε hε0 hε1 a' ha'] at h1
    have h2 : ‖u_prev ε a - u_prev ε a'‖ + |ξ ε a - ξ ε a'| + |a - a'| ≤
        (L_prev + L_base_xi + 1) * |a - a'| := by
      have hp := hu_prev_lip ε hε0 hε1 a a' ha ha'
      have hx := hξ_lip ε hε0 hε1 a a' ha ha'
      linarith only [hp, hx, (by intros; ring :
        ∀ p x d : ℝ, (p + x + 1) * d = p * d + x * d + d) L_prev L_base_xi |a - a'|]
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 hLG.le).trans_eq (mul_assoc _ _ _).symm)
  have hL_diff : ‖(L_step ε ω₁ - L_step ε ω₂) (u_curr ε a')‖ ≤
      K_L * L_base_xi * (C_curr * a_star) * |a - a'| := by
    have h_op := hLlip ε hε0 hε1 ω₁ ω₂ hω₁ hω₂
    have h_ω : |ω₁ - ω₂| ≤ L_base_xi * |a - a'| := by
      simpa [ω₁, ω₂, add_sub_add_left_eq_sub] using hξ_lip ε hε0 hε1 a a' ha ha'
    have h_u' : ‖u_curr ε a'‖ ≤ C_curr * a_star :=
      (hu_curr_bd ε hε0 hε1 a' ha').trans (mul_le_mul_of_nonneg_left ha' hC_curr.le)
    calc ‖(L_step ε ω₁ - L_step ε ω₂) (u_curr ε a')‖
        ≤ ‖L_step ε ω₁ - L_step ε ω₂‖ * ‖u_curr ε a'‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K_L * |ω₁ - ω₂|) * (C_curr * a_star) :=
          mul_le_mul h_op h_u' (norm_nonneg _) (by positivity)
      _ ≤ (K_L * (L_base_xi * |a - a'|)) * (C_curr * a_star) := by gcongr
      _ = K_L * L_base_xi * (C_curr * a_star) * |a - a'| := by ring
  have hη_bd : ‖η‖ ≤ L_rhs * |a - a'| := by
    rw [hη_eq]
    exact (norm_sub_le _ _).trans ((add_le_add hG_diff hL_diff).trans_eq (by dsimp [L_rhs]; ring))
  have h_incl : ‖S.incl (le_scaleLevel_succ k hρ.le) (u_curr ε a - u_curr ε a')‖ ≤
      L_prev * |a - a'| := by
    rw [map_sub, h_coh ε hε0 hε1 a ha, h_coh ε hε0 hε1 a' ha']
    exact hu_prev_lip ε hε0 hε1 a a' ha ha'
  calc ‖u_curr ε a - u_curr ε a'‖
      ≤ C_hi * ‖η‖ + C_lo * ‖S.incl (le_scaleLevel_succ k hρ.le) (u_curr ε a - u_curr ε a')‖ :=
        hLnorm ε hε0 hε1 ω₁ hω₁ (u_curr ε a - u_curr ε a') η rfl
    _ ≤ C_hi * (L_rhs * |a - a'|) + C_lo * (L_prev * |a - a'|) := by gcongr
    _ = (C_hi * L_rhs + C_lo * L_prev) * |a - a'| := by ring
    _ ≤ L_curr * |a - a'| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

private def SemilinearStepSol {X : ℝ → Type u} [∀ r, NormedAddCommGroup (X r)]
    [∀ r, NormedSpace ℝ (X r)] (S : HilbertScale X) (ε₀ ρ : ℝ) (hρ : 0 < ρ)
    (ω₀ : ℝ → ℝ) (ξ : ℝ → ℝ → ℝ) (a_star : ℝ) (k : ℕ)
    (L_step : ℝ → ℝ → X (scaleLevel (k + 1) ρ) →L[ℝ] X (scaleLevel k ρ))
    (G : ℝ → X (scaleLevel k ρ) → ℝ → ℝ → X (scaleLevel k ρ))
    (u_prev : ℝ → ℝ → X (scaleLevel k ρ))
    (u_curr : ℝ → ℝ → X (scaleLevel (k + 1) ρ)) : Prop :=
  (∀ ε a, ¬(0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star) → u_prev ε a = 0) ∧
  (∀ ε a, ¬(0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star) → u_curr ε a = 0) ∧
  (∀ ε, 0 < ε → ε < ε₀ → u_prev ε 0 = 0) ∧
  (∀ ε, 0 < ε → ε < ε₀ → u_curr ε 0 = 0) ∧
  (∀ ε a, S.incl (le_scaleLevel_succ k hρ.le) (u_curr ε a) = u_prev ε a) ∧
  (∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star →
    L_step ε (ω₀ ε + ξ ε a) (u_curr ε a) = G ε (u_prev ε a) (ξ ε a) a) ∧
  (∃ C_prev > 0, ∃ L_prev > 0,
    (∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → ‖u_prev ε a‖ ≤ C_prev * |a|) ∧
    (∀ ε, 0 < ε → ε < ε₀ → ∀ a a', |a| ≤ a_star → |a'| ≤ a_star →
      ‖u_prev ε a - u_prev ε a'‖ ≤ L_prev * |a - a'|)) ∧
  (∃ C_curr > 0, ∃ L_curr > 0,
    (∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → ‖u_curr ε a‖ ≤ C_curr * |a|) ∧
    (∀ ε, 0 < ε → ε < ε₀ → ∀ a a', |a| ≤ a_star → |a'| ≤ a_star →
      ‖u_curr ε a - u_curr ε a'‖ ≤ L_curr * |a - a'|))

private theorem semilinear_lift_step {X : ℝ → Type u} [∀ r, NormedAddCommGroup (X r)]
    [∀ r, NormedSpace ℝ (X r)] (S : HilbertScale X) {ε₀ ρ b₀ r₁ a_star : ℝ}
    (hρ : 0 < ρ) (hr₁_le : r₁ ≤ b₀ / 4) (ha_star : 0 < a_star) (hr₁ : 0 < r₁)
    (ω₀ : ℝ → ℝ) (ξ : ℝ → ℝ → ℝ) {C₀_base L₀_base : ℝ}
    (hC₀_base : 0 < C₀_base) (_hL₀_base : 0 < L₀_base)
    (hξ_0 : ∀ ε, 0 < ε → ε < ε₀ → ξ ε 0 = 0)
    (hξ_bd : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → |ξ ε a| ≤ r₁)
    (hξ_amp : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → |ξ ε a| ≤ C₀_base * |a|)
    (hξ_lip : ∀ ε, 0 < ε → ε < ε₀ → ∀ a a', |a| ≤ a_star → |a'| ≤ a_star →
      |ξ ε a - ξ ε a'| ≤ L₀_base * |a - a'|)
    (k : ℕ) (L_step : ℝ → ℝ → X (scaleLevel (k + 1) ρ) →L[ℝ] X (scaleLevel k ρ))
    (G : ℝ → X (scaleLevel k ρ) → ℝ → ℝ → X (scaleLevel k ρ))
    (u_prev : ℝ → ℝ → X (scaleLevel k ρ)) {C_prev L_prev E : ℝ}
    (hCp : 0 < C_prev) (hLp : 0 < L_prev) (hE : 0 < E)
    (hpo : ∀ ε a, ¬(0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star) → u_prev ε a = 0)
    (hp0 : ∀ ε, 0 < ε → ε < ε₀ → u_prev ε 0 = 0)
    (hpbd : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → ‖u_prev ε a‖ ≤ C_prev * |a|)
    (hplip : ∀ ε, 0 < ε → ε < ε₀ → ∀ a a', |a| ≤ a_star → |a'| ≤ a_star →
      ‖u_prev ε a - u_prev ε a'‖ ≤ L_prev * |a - a'|)
    (h_ex : ∀ (ε a : ℝ), (0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star ∧ a ≠ 0) →
      ∃ u_next : X (scaleLevel (k + 1) ρ),
        S.incl (le_scaleLevel_succ k hρ.le) u_next = u_prev ε a ∧
          L_step ε (ω₀ ε + ξ ε a) u_next = G ε (u_prev ε a) (ξ ε a) a ∧
          ‖u_next‖ ≤ E * (‖G ε (u_prev ε a) (ξ ε a) a‖ + ‖u_prev ε a‖))
    (hG_bound : ∀ {Ξ_max A_max R_u : ℝ}, 0 ≤ Ξ_max → 0 ≤ A_max → 0 ≤ R_u →
      ∃ C_G > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ (u : X (scaleLevel k ρ)) (ξ a : ℝ),
        |ξ| ≤ Ξ_max → |a| ≤ A_max → ‖u‖ ≤ R_u → ‖G ε u ξ a‖ ≤ C_G * (|a| + |ξ|))
    (hG_lip : ∀ {Ξ_max A_max R_u R_next : ℝ}, 0 ≤ Ξ_max → 0 ≤ A_max → 0 ≤ R_u → 0 ≤ R_next →
      ∃ L_G > 0, ∀ ε, 0 < ε → ε < ε₀ →
        ∀ (u₁ : X (scaleLevel k ρ)) (u₂_next : X (scaleLevel (k + 1) ρ)) (ξ₁ ξ₂ a₁ a₂ : ℝ),
          |ξ₁| ≤ Ξ_max → |ξ₂| ≤ Ξ_max → |a₁| ≤ A_max → |a₂| ≤ A_max →
          ‖u₁‖ ≤ R_u → ‖u₂_next‖ ≤ R_next →
          ‖G ε u₁ ξ₁ a₁ - G ε (S.incl (le_scaleLevel_succ k hρ.le) u₂_next) ξ₂ a₂‖ ≤
            L_G * (‖u₁ - S.incl (le_scaleLevel_succ k hρ.le) u₂_next‖ + |ξ₁ - ξ₂| + |a₁ - a₂|))
    (hL_lip : ∃ K_L > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ ω₁ ω₂ : ℝ,
      |ω₁ - ω₀ ε| ≤ b₀ / 4 → |ω₂ - ω₀ ε| ≤ b₀ / 4 →
      ‖L_step ε ω₁ - L_step ε ω₂‖ ≤ K_L * |ω₁ - ω₂|)
    (hL_norm : ∃ C_hi > 0, ∃ C_lo > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ ω : ℝ, |ω - ω₀ ε| ≤ b₀ / 4 →
      ∀ (u : X (scaleLevel (k + 1) ρ)) (η : X (scaleLevel k ρ)),
        L_step ε ω u = η → ‖u‖ ≤ C_hi * ‖η‖ + C_lo * ‖S.incl (le_scaleLevel_succ k hρ.le) u‖) :
    SemilinearStepSol S ε₀ ρ hρ ω₀ ξ a_star k L_step G u_prev
      (fun ε a ↦ if h : 0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star ∧ a ≠ 0 then
        Classical.choose (h_ex ε a h) else 0) := by
  classical
  let u_next : ℝ → ℝ → X (scaleLevel (k + 1) ρ) := fun ε a ↦
    if h : 0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star ∧ a ≠ 0 then Classical.choose (h_ex ε a h) else 0
  obtain ⟨C_G, _, hGb⟩ := hG_bound hr₁.le ha_star.le (mul_nonneg hCp.le ha_star.le)
  obtain ⟨C_G0, _, hGb0⟩ := hG_bound le_rfl le_rfl le_rfl
  have hu_out : ∀ ε a, ¬(0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star) → u_next ε a = 0 := fun ε a h ↦
    dite_eq_right (fun h' ↦ h ⟨h'.1, h'.2.1, h'.2.2.1⟩)
  have hu_0 : ∀ ε, 0 < ε → ε < ε₀ → u_next ε 0 = 0 := fun ε _ _ ↦
    dite_eq_right (fun h ↦ h.2.2.2 rfl)
  have hu_coh : ∀ ε a, S.incl (le_scaleLevel_succ k hρ.le) (u_next ε a) = u_prev ε a := by
    intro ε a
    by_cases h1 : 0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star
    · by_cases ha_ne : a = 0
      · subst ha_ne; rw [hu_0 ε h1.1 h1.2.1, map_zero, hp0 ε h1.1 h1.2.1]
      · have h' : 0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star ∧ a ≠ 0 := ⟨h1.1, h1.2.1, h1.2.2, ha_ne⟩
        rw [show u_next ε a = Classical.choose (h_ex ε a h') from dite_eq_left h']
        exact (Classical.choose_spec (h_ex ε a h')).1
    · rw [hu_out ε a h1, map_zero, hpo ε a h1]
  have hu_eq : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star →
      L_step ε (ω₀ ε + ξ ε a) (u_next ε a) = G ε (u_prev ε a) (ξ ε a) a := by
    intro ε hε0 hε1 a ha
    by_cases ha_ne : a = 0
    · subst ha_ne
      rw [hu_0 ε hε0 hε1, map_zero, hp0 ε hε0 hε1, hξ_0 ε hε0 hε1]
      have h0 := hGb0 ε hε0 hε1 0 0 0 (by simp) (by simp) norm_zero.le
      rw [abs_zero, add_zero, mul_zero] at h0
      exact (norm_eq_zero.1 (le_antisymm h0 (norm_nonneg _))).symm
    · have h' : 0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star ∧ a ≠ 0 := ⟨hε0, hε1, ha, ha_ne⟩
      rw [show u_next ε a = Classical.choose (h_ex ε a h') from dite_eq_left h']
      exact (Classical.choose_spec (h_ex ε a h')).2.1
  let C_next : ℝ := E * (C_G * (1 + C₀_base) + C_prev)
  have hCn : 0 < C_next := by positivity
  have hu_bd : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → ‖u_next ε a‖ ≤ C_next * |a| := by
    intro ε hε0 hε1 a ha
    by_cases ha_ne : a = 0
    · subst ha_ne; rw [hu_0 ε hε0 hε1, norm_zero, abs_zero, mul_zero]
    · have h' : 0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star ∧ a ≠ 0 := ⟨hε0, hε1, ha, ha_ne⟩
      have hnorm : ‖u_next ε a‖ ≤ E * (‖G ε (u_prev ε a) (ξ ε a) a‖ + ‖u_prev ε a‖) := by
        rw [show u_next ε a = Classical.choose (h_ex ε a h') from dite_eq_left h']
        exact (Classical.choose_spec (h_ex ε a h')).2.2
      have hG := hGb ε hε0 hε1 (u_prev ε a) (ξ ε a) a (hξ_bd ε hε0 hε1 a ha) ha
        ((hpbd ε hε0 hε1 a ha).trans (mul_le_mul_of_nonneg_left ha hCp.le))
      have hG' : ‖G ε (u_prev ε a) (ξ ε a) a‖ ≤ C_G * (1 + C₀_base) * |a| := calc
        ‖G ε (u_prev ε a) (ξ ε a) a‖ ≤ C_G * (|a| + |ξ ε a|) := hG
        _ ≤ C_G * (|a| + C₀_base * |a|) := by gcongr; exact hξ_amp ε hε0 hε1 a ha
        _ = C_G * (1 + C₀_base) * |a| := by ring
      have hup := hpbd ε hε0 hε1 a ha
      calc ‖u_next ε a‖
          ≤ E * (‖G ε (u_prev ε a) (ξ ε a) a‖ + ‖u_prev ε a‖) := hnorm
        _ ≤ E * (C_G * (1 + C₀_base) * |a| + C_prev * |a|) := by gcongr
        _ = C_next * |a| := by dsimp [C_next]; ring
  obtain ⟨L_next, hLn, hu_lip⟩ := semilinear_step_lip S hρ hr₁_le k ω₀ ξ L_step G u_prev u_next
    hCp.le hCn hξ_bd hξ_lip hu_0 (fun ε _ _ a _ ↦ hu_coh ε a) hu_eq hpbd hplip hu_bd
    ha_star hr₁ hG_lip hL_lip hL_norm
  exact ⟨hpo, hu_out, hp0, hu_0, hu_coh, hu_eq, ⟨C_prev, hCp, L_prev, hLp, hpbd, hplip⟩,
    ⟨C_next, hCn, L_next, hLn, hu_bd, hu_lip⟩⟩

/-- Uniform-in-`(ε, r)` semilinear quantitative Lyapunov–Schmidt bifurcation theorem on a
Hilbert scale `{X r}` (`arXiv:2412.17733v1`, Theorem 6.2 `thm: quant`), yielding an
`r`-independent amplitude threshold `a_star > 0` and coherent solution branches `ψ_r r hr ε a`
at every regularity order `r ≥ 0` with linear amplitude and parameter-Lipschitz bounds. -/
theorem thm_quant_semilinear {X : ℝ → Type u} [∀ r, NormedAddCommGroup (X r)]
    [∀ r, InnerProductSpace ℝ (X r)] [∀ r, CompleteSpace (X r)]
    (S : HilbertScale X) {ε₀ ρ : ℝ} (hε₀ : 0 < ε₀) (hρ : 0 < ρ)
    (Φ : ℝ → X ρ → ℝ → X 0) (ω₀ : ℝ → ℝ) (ν₁ ν₂ μ₁ μ₂ : ℝ → X ρ)
    (h_triv : ∀ ε, 0 < ε → ε < ε₀ → ∀ ω, Φ ε 0 ω = 0)
    (hd1 : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ : X ρ) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ Φ ε χ ω) φ)
    (hd2 : ∀ ε, 0 < ε → ε < ε₀ →
      ∀ (φ : X ρ) (ω : ℝ), DifferentiableAt ℝ (fun χ ↦ fderiv ℝ (fun ζ ↦ Φ ε ζ ω) χ) φ)
    (hc2 : ∀ ε, 0 < ε → ε < ε₀ → Continuous (fun p : X ρ × ℝ ↦ quantHessian Φ ε p.1 p.2))
    (hdω : ∀ ε, 0 < ε → ε < ε₀ →
      ∀ ω : ℝ, DifferentiableAt ℝ (fun ω' ↦ quantLinOp Φ ε ω') ω)
    (hcω : ∀ ε, 0 < ε → ε < ε₀ → Continuous (fun ω : ℝ ↦ quantLinDeriv Φ ε ω))
    (hker : ∀ ε, 0 < ε → ε < ε₀ →
      LinearMap.ker (quantLinOp Φ ε (ω₀ ε)).toLinearMap =
        Submodule.span ℝ ({ν₁ ε, ν₂ ε} : Set (X ρ)))
    (hcoker : ∀ ε, 0 < ε → ε < ε₀ →
      LinearMap.ker (ContinuousLinearMap.adjoint (quantLinOp Φ ε (ω₀ ε))).toLinearMap =
        Submodule.span ℝ ({S.incl hρ.le (μ₁ ε), S.incl hρ.le (μ₂ ε)} : Set (X 0)))
    (hν₁_norm : ∀ ε, 0 < ε → ε < ε₀ → ‖S.incl hρ.le (ν₁ ε)‖ = 1)
    (hμ₁_norm : ∀ ε, 0 < ε → ε < ε₀ → ‖S.incl hρ.le (μ₁ ε)‖ = 1)
    (hμ_ortho : ∀ ε, 0 < ε → ε < ε₀ →
      inner ℝ (S.incl hρ.le (μ₁ ε)) (S.incl hρ.le (μ₂ ε)) = 0)
    (hμ₂_norm : ∀ ε, 0 < ε → ε < ε₀ → μ₂ ε = 0 ∨ ‖S.incl hρ.le (μ₂ ε)‖ = 1)
    {b₀ M_ν δ_tr C_coerc K_A K_ALip K_B K_BLip : ℝ}
    (hb₀ : 0 < b₀) (hMν : 0 ≤ M_ν) (hδ_tr : 0 < δ_tr) (hC_coerc : 0 < C_coerc)
    (hKA : 0 ≤ K_A) (hKALip : 0 ≤ K_ALip) (hKB : 0 ≤ K_B) (hKBLip : 0 ≤ K_BLip)
    (hν₁_bound : ∀ ε, 0 < ε → ε < ε₀ → ‖ν₁ ε‖ ≤ M_ν)
    (h_transv : ∀ ε, 0 < ε → ε < ε₀ →
      δ_tr ≤ |inner ℝ (quantLinDeriv Φ ε (ω₀ ε) (ν₁ ε)) (S.incl hρ.le (μ₁ ε))|)
    (hcoerc : ∀ ε, 0 < ε → ε < ε₀ →
      ∀ ψ ∈ quantXInfty (S.incl hρ.le) (S.incl hρ.le (ν₁ ε)) (S.incl hρ.le (ν₂ ε)),
        ‖ψ‖ ≤ C_coerc * ‖quantLinOp Φ ε (ω₀ ε) ψ‖)
    (hA0 : ∀ ε, 0 < ε → ε < ε₀ → ‖quantLinDeriv Φ ε (ω₀ ε)‖ ≤ K_A)
    (hALip : ∀ ε, 0 < ε → ε < ε₀ → ∀ ω₁ ω₂ : ℝ, |ω₁ - ω₀ ε| < b₀ → |ω₂ - ω₀ ε| < b₀ →
      ‖quantLinDeriv Φ ε ω₁ - quantLinDeriv Φ ε ω₂‖ ≤ K_ALip * |ω₁ - ω₂|)
    (hB : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ : X ρ) (ω : ℝ), ‖φ‖ + |ω - ω₀ ε| < b₀ →
      ‖quantHessian Φ ε φ ω‖ ≤ K_B)
    (hBLip : ∀ ε, 0 < ε → ε < ε₀ → ∀ (φ₁ φ₂ : X ρ) (ω₁ ω₂ : ℝ),
      ‖φ₁‖ + |ω₁ - ω₀ ε| < b₀ → ‖φ₂‖ + |ω₂ - ω₀ ε| < b₀ →
      ‖quantHessian Φ ε φ₁ ω₁ - quantHessian Φ ε φ₂ ω₂‖ ≤
        K_BLip * (‖φ₁ - φ₂‖ + |ω₁ - ω₂|))
    (h_sym : ∀ ε, 0 < ε → ε < ε₀ → μ₂ ε ≠ 0 →
      ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
        (iW : X ρ →L[ℝ] W) (jW : W →L[ℝ] X 0) (T : W →ₗ[ℝ] X 0),
        jW.comp iW = S.incl hρ.le ∧ Function.Injective jW ∧
        (∀ (φ : X ρ) (ω : ℝ), inner ℝ (Φ ε φ ω) (T (iW φ)) = 0) ∧
        (∀ φ : X ρ,
          inner ℝ (T (iW φ)) (S.incl hρ.le (μ₁ ε)) =
            -inner ℝ (S.incl hρ.le φ) (T (iW (μ₁ ε))) ∧
          inner ℝ (T (iW φ)) (S.incl hρ.le (μ₂ ε)) =
            -inner ℝ (S.incl hρ.le φ) (T (iW (μ₂ ε)))) ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ τ : ℝ, τ ≠ 0 ∧
          T (iW (ν₁ ε)) = (σ * τ) • S.incl hρ.le (μ₂ ε) ∧
          T (iW (μ₁ ε)) = (σ * τ) • S.incl hρ.le (μ₂ ε) ∧
          T (iW (μ₂ ε)) = -(σ * τ) • S.incl hρ.le (μ₁ ε))
    (L_base : ℝ → ℝ → X ρ →L[ℝ] X 0)
    (L_step : (k : ℕ) → ℝ → ℝ → X (scaleLevel (k + 1) ρ) →L[ℝ] X (scaleLevel k ρ))
    (G : (k : ℕ) → ℝ → X (scaleLevel k ρ) → ℝ → ℝ → X (scaleLevel k ρ))
    (hG_coh : ∀ k ε, 0 < ε → ε < ε₀ → ∀ (u : X (scaleLevel (k + 1) ρ)) (ξ a : ℝ),
      S.incl (le_scaleLevel_succ k hρ.le) (G (k + 1) ε u ξ a) =
        G k ε (S.incl (le_scaleLevel_succ k hρ.le) u) ξ a)
    (hL_eq0 : ∀ ε, 0 < ε → ε < ε₀ → ∀ (ψ : X ρ) (ξ a : ℝ), a ≠ 0 →
      Φ ε (a • (ν₁ ε + ψ)) (ω₀ ε + ξ) = 0 →
      L_base ε (ω₀ ε + ξ) ψ = S.incl hρ.le (G 0 ε ψ ξ a))
    (hL_boot0 : ∃ C_b0 > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ ω : ℝ, |ω - ω₀ ε| ≤ b₀ / 4 →
      ∀ (φ rhs : X ρ), L_base ε ω φ = S.incl hρ.le rhs →
        ∃ u₁ : X (scaleLevel 1 ρ),
          S.incl (le_scaleLevel_succ 0 hρ.le) u₁ = φ ∧
            L_step 0 ε ω u₁ = rhs ∧ ‖u₁‖ ≤ C_b0 * (‖rhs‖ + ‖φ‖))
    (hL_step_boot : ∀ k : ℕ, ∃ E > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ ω : ℝ, |ω - ω₀ ε| ≤ b₀ / 4 →
      ∀ (u rhs : X (scaleLevel (k + 1) ρ)),
        L_step k ε ω u = S.incl (le_scaleLevel_succ k hρ.le) rhs →
        ∃ u_next : X (scaleLevel (k + 2) ρ),
          S.incl (le_scaleLevel_succ (k + 1) hρ.le) u_next = u ∧
            L_step (k + 1) ε ω u_next = rhs ∧ ‖u_next‖ ≤ E * (‖rhs‖ + ‖u‖))
    (hG_bound : ∀ (k : ℕ) {Ξ_max A_max R_u : ℝ},
      0 ≤ Ξ_max → 0 ≤ A_max → 0 ≤ R_u →
      ∃ C_G > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ (u : X (scaleLevel k ρ)) (ξ a : ℝ),
        |ξ| ≤ Ξ_max → |a| ≤ A_max → ‖u‖ ≤ R_u → ‖G k ε u ξ a‖ ≤ C_G * (|a| + |ξ|))
    (hG_lip : ∀ (k : ℕ) {Ξ_max A_max R_u R_next : ℝ},
      0 ≤ Ξ_max → 0 ≤ A_max → 0 ≤ R_u → 0 ≤ R_next →
      ∃ L_G > 0, ∀ ε, 0 < ε → ε < ε₀ →
        ∀ (u₁ : X (scaleLevel k ρ)) (u₂_next : X (scaleLevel (k + 1) ρ)) (ξ₁ ξ₂ a₁ a₂ : ℝ),
          |ξ₁| ≤ Ξ_max → |ξ₂| ≤ Ξ_max → |a₁| ≤ A_max → |a₂| ≤ A_max →
          ‖u₁‖ ≤ R_u → ‖u₂_next‖ ≤ R_next →
          ‖G k ε u₁ ξ₁ a₁ - G k ε (S.incl (le_scaleLevel_succ k hρ.le) u₂_next) ξ₂ a₂‖ ≤
            L_G * (‖u₁ - S.incl (le_scaleLevel_succ k hρ.le) u₂_next‖ + |ξ₁ - ξ₂| + |a₁ - a₂|))
    (hL_step_lip : ∀ k : ℕ, ∃ K_L > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ ω₁ ω₂ : ℝ,
      |ω₁ - ω₀ ε| ≤ b₀ / 4 → |ω₂ - ω₀ ε| ≤ b₀ / 4 →
      ‖L_step k ε ω₁ - L_step k ε ω₂‖ ≤ K_L * |ω₁ - ω₂|)
    (hL_step_norm_le : ∀ k : ℕ, ∃ C_hi > 0, ∃ C_lo > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ∀ ω : ℝ, |ω - ω₀ ε| ≤ b₀ / 4 →
      ∀ (u : X (scaleLevel (k + 1) ρ)) (η : X (scaleLevel k ρ)),
        L_step k ε ω u = η →
        ‖u‖ ≤ C_hi * ‖η‖ + C_lo * ‖S.incl (le_scaleLevel_succ k hρ.le) u‖) :
    ∃ a_star > 0, ∃ r₁ > 0,
      ∃ ψ_r : ∀ (r : ℝ), 0 ≤ r → ℝ → ℝ → X r, ∃ ξ : ℝ → ℝ → ℝ,
        r₁ ≤ b₀ / 4 ∧
        (∀ (r : ℝ) (hr : 0 ≤ r), ∃ C_r > 0, ∃ L_r > 0,
          ∀ ε, 0 < ε → ε < ε₀ →
            (∀ a : ℝ, |a| ≤ a_star → ‖ψ_r r hr ε a‖ + |ξ ε a| ≤ C_r * |a|) ∧
            (∀ a a' : ℝ, |a| ≤ a_star → |a'| ≤ a_star →
              ‖ψ_r r hr ε a - ψ_r r hr ε a'‖ + |ξ ε a - ξ ε a'| ≤ L_r * |a - a'|)) ∧
        (∀ ε, 0 < ε → ε < ε₀ →
          (∀ (r : ℝ) (hr : 0 ≤ r), ψ_r r hr ε 0 = 0) ∧ ξ ε 0 = 0 ∧
          (∀ (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s) (a : ℝ),
            S.incl hrs (ψ_r s hs ε a) = ψ_r r hr ε a) ∧
          (∀ a : ℝ, |a| ≤ a_star →
            Φ ε (a • (ν₁ ε + ψ_r ρ hρ.le ε a)) (ω₀ ε + ξ ε a) = 0 ∧
            ψ_r ρ hρ.le ε a ∈
              quantXInfty (S.incl hρ.le) (S.incl hρ.le (ν₁ ε)) (S.incl hρ.le (ν₂ ε)) ∧
            (∀ (r : ℝ) (hr : 0 ≤ r),
              ψ_r r hr ε a ∈
                quantXInfty (S.incl hr) (S.incl hρ.le (ν₁ ε)) (S.incl hρ.le (ν₂ ε))) ∧
            ‖ψ_r ρ hρ.le ε a‖ ≤ r₁ ∧ |ξ ε a| ≤ r₁) ∧
          (∀ (a : ℝ) (ψ' : X ρ) (ξ' : ℝ), |a| ≤ a_star → a ≠ 0 →
            ψ' ∈ quantXInfty (S.incl hρ.le) (S.incl hρ.le (ν₁ ε)) (S.incl hρ.le (ν₂ ε)) →
            ‖ψ'‖ ≤ r₁ → |ξ'| ≤ r₁ →
            Φ ε (a • (ν₁ ε + ψ')) (ω₀ ε + ξ') = 0 →
            ψ' = ψ_r ρ hρ.le ε a ∧ ξ' = ξ ε a)) := by
  classical
  obtain ⟨a_star, ha_star, r₁, hr₁, C₀_base, hC₀_base, L₀_base, hL₀_base,
      ψ₀, ξ, hr₁_le, hbase⟩ :=
    thm_quant_base S hε₀ hρ Φ ω₀ ν₁ ν₂ μ₁ μ₂ h_triv hd1 hd2 hc2 hdω hcω hker hcoker
      hν₁_norm hμ₁_norm hμ_ortho hμ₂_norm hb₀ hMν hδ_tr hC_coerc hKA hKALip hKB hKBLip
      hν₁_bound h_transv hcoerc hA0 hALip hB hBLip h_sym
  let u₀ : ℝ → ℝ → X (scaleLevel 0 ρ) := fun ε a ↦
    if 0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star then ψ₀ ε a else 0
  have hu₀_eq : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → u₀ ε a = ψ₀ ε a :=
    fun ε hε0 hε1 a ha ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨hε0, hε1, ha⟩ h
  have hu₀_out : ∀ ε a, ¬(0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star) → u₀ ε a = 0 :=
    fun ε a h ↦ ite_eq_right_iff.mpr fun h' ↦ absurd h' h
  have hu₀_0 : ∀ ε, 0 < ε → ε < ε₀ → u₀ ε 0 = 0 := fun ε hε0 hε1 ↦ by
    rw [hu₀_eq ε hε0 hε1 0 (by simpa using ha_star.le)]
    exact (hbase ε hε0 hε1).1
  have hu₀_bd : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → ‖u₀ ε a‖ ≤ C₀_base * |a| :=
    fun ε hε0 hε1 a ha ↦ by
      rw [hu₀_eq ε hε0 hε1 a ha]
      exact (le_add_of_nonneg_right (abs_nonneg _)).trans
        ((hbase ε hε0 hε1).2.2.1 a ha).2.2.2.2
  have hu₀_lip : ∀ ε, 0 < ε → ε < ε₀ → ∀ a a', |a| ≤ a_star → |a'| ≤ a_star →
      ‖u₀ ε a - u₀ ε a'‖ ≤ L₀_base * |a - a'| := fun ε hε0 hε1 a a' ha ha' ↦ by
    rw [hu₀_eq ε hε0 hε1 a ha, hu₀_eq ε hε0 hε1 a' ha']
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((hbase ε hε0 hε1).2.2.2.1 a a' ha ha')
  have hξ_0 : ∀ ε, 0 < ε → ε < ε₀ → ξ ε 0 = 0 := fun ε hε0 hε1 ↦ (hbase ε hε0 hε1).2.1
  have hξ_bd : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → |ξ ε a| ≤ r₁ :=
    fun ε hε0 hε1 a ha ↦ ((hbase ε hε0 hε1).2.2.1 a ha).2.2.2.1
  have hξ_amp : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → |ξ ε a| ≤ C₀_base * |a| :=
    fun ε hε0 hε1 a ha ↦
      (le_add_of_nonneg_left (norm_nonneg _)).trans ((hbase ε hε0 hε1).2.2.1 a ha).2.2.2.2
  have hξ_lip : ∀ ε, 0 < ε → ε < ε₀ → ∀ a a', |a| ≤ a_star → |a'| ≤ a_star →
      |ξ ε a - ξ ε a'| ≤ L₀_base * |a - a'| := fun ε hε0 hε1 a a' ha ha' ↦
    (le_add_of_nonneg_left (norm_nonneg _)).trans ((hbase ε hε0 hε1).2.2.2.1 a a' ha ha')
  let StepPack (k : ℕ) : Type u :=
    PSigma fun u_prev : ℝ → ℝ → X (scaleLevel k ρ) ↦
      PSigma fun u_curr : ℝ → ℝ → X (scaleLevel (k + 1) ρ) ↦
        PLift (SemilinearStepSol S ε₀ ρ hρ ω₀ ξ a_star k (L_step k) (G k) u_prev u_curr)
  let basePack : StepPack 0 :=
    let C_b0 : ℝ := Classical.choose hL_boot0
    have hCb0_spec := Classical.choose_spec hL_boot0
    have h_ex : ∀ (ε a : ℝ), (0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star ∧ a ≠ 0) →
        ∃ u₁ : X (scaleLevel 1 ρ),
          S.incl (le_scaleLevel_succ 0 hρ.le) u₁ = u₀ ε a ∧
            L_step 0 ε (ω₀ ε + ξ ε a) u₁ = G 0 ε (u₀ ε a) (ξ ε a) a ∧
            ‖u₁‖ ≤ C_b0 * (‖G 0 ε (u₀ ε a) (ξ ε a) a‖ + ‖u₀ ε a‖) := by
      intro ε a ⟨hε0, hε1, ha, ha_ne⟩
      have hω : |(ω₀ ε + ξ ε a) - ω₀ ε| ≤ b₀ / 4 := by
        simpa [add_sub_cancel_left] using (hξ_bd ε hε0 hε1 a ha).trans hr₁_le
      have hL := hL_eq0 ε hε0 hε1 (ψ₀ ε a) (ξ ε a) a ha_ne ((hbase ε hε0 hε1).2.2.1 a ha).1
      rw [hu₀_eq ε hε0 hε1 a ha]
      exact hCb0_spec.2 ε hε0 hε1 (ω₀ ε + ξ ε a) hω (ψ₀ ε a) (G 0 ε (ψ₀ ε a) (ξ ε a) a) hL
    ⟨u₀, _, ⟨semilinear_lift_step S hρ hr₁_le ha_star hr₁ ω₀ ξ hC₀_base hL₀_base hξ_0 hξ_bd
      hξ_amp hξ_lip 0 (L_step 0) (G 0) u₀ hC₀_base hL₀_base hCb0_spec.1 hu₀_out hu₀_0 hu₀_bd
      hu₀_lip h_ex (fun h1 h2 h3 ↦ hG_bound 0 h1 h2 h3) (fun h1 h2 h3 h4 ↦ hG_lip 0 h1 h2 h3 h4)
      (hL_step_lip 0) (hL_step_norm_le 0)⟩⟩
  let stepPack (k : ℕ) (pk : StepPack k) : StepPack (k + 1) :=
    let E : ℝ := Classical.choose (hL_step_boot k)
    have hE_spec := Classical.choose_spec (hL_step_boot k)
    have h_ex : ∀ (ε a : ℝ), (0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star ∧ a ≠ 0) →
        ∃ u_next : X (scaleLevel (k + 2) ρ),
          S.incl (le_scaleLevel_succ (k + 1) hρ.le) u_next = pk.2.1 ε a ∧
            L_step (k + 1) ε (ω₀ ε + ξ ε a) u_next = G (k + 1) ε (pk.2.1 ε a) (ξ ε a) a ∧
            ‖u_next‖ ≤ E * (‖G (k + 1) ε (pk.2.1 ε a) (ξ ε a) a‖ + ‖pk.2.1 ε a‖) := by
      intro ε a ⟨hε0, hε1, ha, _⟩
      have hω : |(ω₀ ε + ξ ε a) - ω₀ ε| ≤ b₀ / 4 := by
        simpa [add_sub_cancel_left] using (hξ_bd ε hε0 hε1 a ha).trans hr₁_le
      have hL : L_step k ε (ω₀ ε + ξ ε a) (pk.2.1 ε a) =
          S.incl (le_scaleLevel_succ k hρ.le) (G (k + 1) ε (pk.2.1 ε a) (ξ ε a) a) := by
        rw [pk.2.2.down.2.2.2.2.2.1 ε hε0 hε1 a ha, hG_coh k ε hε0 hε1,
          pk.2.2.down.2.2.2.2.1 ε a]
      exact hE_spec.2 ε hε0 hε1 (ω₀ ε + ξ ε a) hω (pk.2.1 ε a)
        (G (k + 1) ε (pk.2.1 ε a) (ξ ε a) a) hL
    have hNextSol : SemilinearStepSol S ε₀ ρ hρ ω₀ ξ a_star (k + 1) (L_step (k + 1)) (G (k + 1))
        pk.2.1 (fun ε a ↦ if h : 0 < ε ∧ ε < ε₀ ∧ |a| ≤ a_star ∧ a ≠ 0 then
          Classical.choose (h_ex ε a h) else 0) := by
      obtain ⟨_, hco, _, hc0, _, _, _, C_curr, hCc, L_curr, hLc, hcbd, hclip⟩ := pk.2.2.down
      exact semilinear_lift_step S hρ hr₁_le ha_star hr₁ ω₀ ξ hC₀_base hL₀_base hξ_0 hξ_bd
        hξ_amp hξ_lip (k + 1) (L_step (k + 1)) (G (k + 1)) pk.2.1 hCc hLc hE_spec.1 hco hc0
        hcbd hclip h_ex (fun h1 h2 h3 ↦ hG_bound (k + 1) h1 h2 h3)
        (fun h1 h2 h3 h4 ↦ hG_lip (k + 1) h1 h2 h3 h4) (hL_step_lip (k + 1))
        (hL_step_norm_le (k + 1))
    ⟨pk.2.1, _, ⟨hNextSol⟩⟩
  let pack : (k : ℕ) → StepPack k := Nat.rec basePack stepPack
  let u : (k : ℕ) → ℝ → ℝ → X (scaleLevel k ρ) := fun k ↦ (pack k).1
  have hu_step_coh : ∀ (k : ℕ) (ε a : ℝ),
      S.incl (le_scaleLevel_succ k hρ.le) (u (k + 1) ε a) = u k ε a := fun k ε a ↦
    (pack k).2.2.down.2.2.2.2.1 ε a
  have hu_coh : ∀ {l m : ℕ} (hlm : l ≤ m) (ε a : ℝ),
      S.incl (scaleLevel_mono hlm hρ.le) (u m ε a) = u l ε a := by
    intro l m hlm ε a
    induction m with
    | zero =>
      obtain rfl : l = 0 := Nat.eq_zero_of_le_zero hlm
      exact S.incl_refl_apply (scaleLevel 0 ρ) (u 0 ε a)
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hlm with rfl | hlt
      · exact S.incl_refl_apply (scaleLevel (m + 1) ρ) (u (m + 1) ε a)
      · have hm : l ≤ m := Nat.lt_succ_iff.1 hlt
        calc S.incl (scaleLevel_mono hlm hρ.le) (u (m + 1) ε a)
            = S.incl (scaleLevel_mono hm hρ.le)
                (S.incl (le_scaleLevel_succ m hρ.le) (u (m + 1) ε a)) := by
              rw [S.incl_comp_apply]
          _ = S.incl (scaleLevel_mono hm hρ.le) (u m ε a) := by rw [hu_step_coh m ε a]
          _ = u l ε a := ih hm
  have hu_0 : ∀ (k : ℕ) (ε : ℝ), 0 < ε → ε < ε₀ → u k ε 0 = 0 := fun k ε hε0 hε1 ↦
    (pack k).2.2.down.2.2.1 ε hε0 hε1
  let ψ_r : ∀ (r : ℝ), 0 ≤ r → ℝ → ℝ → X r := fun r _hr ε a ↦
    S.incl (le_scaleLevel_ceil r hρ) (u (Nat.ceil (r / ρ)) ε a)
  have hψ_rho : ∀ ε, 0 < ε → ε < ε₀ → ∀ a, |a| ≤ a_star → ψ_r ρ hρ.le ε a = ψ₀ ε a := by
    intro ε hε0 hε1 a ha
    have h0 : ψ_r ρ hρ.le ε a =
        S.incl (scaleLevel_mono (Nat.zero_le (Nat.ceil (ρ / ρ))) hρ.le)
          (u (Nat.ceil (ρ / ρ)) ε a) := rfl
    rw [h0, hu_coh (Nat.zero_le _) ε a]
    exact hu₀_eq ε hε0 hε1 a ha
  refine ⟨a_star, ha_star, r₁, hr₁, ψ_r, ξ, hr₁_le, ?_, ?_⟩
  · intro r hr
    let k := Nat.ceil (r / ρ)
    let ι := S.incl (le_scaleLevel_ceil r hρ)
    obtain ⟨C_prev, hCp, L_prev, hLp, hpbd, hplip⟩ := (pack k).2.2.down.2.2.2.2.2.2.1
    refine ⟨‖ι‖ * C_prev + C₀_base,
      add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg _) hCp.le) hC₀_base,
      ‖ι‖ * L_prev + L₀_base,
      add_pos_of_nonneg_of_pos (mul_nonneg (norm_nonneg _) hLp.le) hL₀_base,
      fun ε hε0 hε1 ↦ ⟨fun a ha ↦ ?_, fun a a' ha ha' ↦ ?_⟩⟩
    · have h1 : ‖ψ_r r hr ε a‖ ≤ ‖ι‖ * (C_prev * |a|) :=
        (ι.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hpbd ε hε0 hε1 a ha) (norm_nonneg _))
      have h2 := hξ_amp ε hε0 hε1 a ha
      calc ‖ψ_r r hr ε a‖ + |ξ ε a|
          ≤ ‖ι‖ * (C_prev * |a|) + C₀_base * |a| := add_le_add h1 h2
        _ = (‖ι‖ * C_prev + C₀_base) * |a| := by ring
    · have h1 : ‖ψ_r r hr ε a - ψ_r r hr ε a'‖ ≤ ‖ι‖ * (L_prev * |a - a'|) := by
        rw [show ψ_r r hr ε a - ψ_r r hr ε a' = ι (u k ε a - u k ε a') from (map_sub ι _ _).symm]
        exact (ι.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hplip ε hε0 hε1 a a' ha ha') (norm_nonneg _))
      have h2 := hξ_lip ε hε0 hε1 a a' ha ha'
      calc ‖ψ_r r hr ε a - ψ_r r hr ε a'‖ + |ξ ε a - ξ ε a'|
          ≤ ‖ι‖ * (L_prev * |a - a'|) + L₀_base * |a - a'| := add_le_add h1 h2
        _ = (‖ι‖ * L_prev + L₀_base) * |a - a'| := by ring
  · intro ε hε0 hε1
    have hψ_coh : ∀ (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r ≤ s) (a : ℝ),
        S.incl hrs (ψ_r s hs ε a) = ψ_r r hr ε a := by
      intro r s hr hs hrs a
      let kr := Nat.ceil (r / ρ)
      let ks := Nat.ceil (s / ρ)
      have hk : kr ≤ ks := Nat.ceil_mono (div_le_div_of_nonneg_right hrs hρ.le)
      calc S.incl hrs (ψ_r s hs ε a)
          = S.incl (hrs.trans (le_scaleLevel_ceil s hρ)) (u ks ε a) := by
              dsimp [ψ_r]; rw [S.incl_comp_apply]
        _ = S.incl (le_scaleLevel_ceil r hρ)
              (S.incl (scaleLevel_mono hk hρ.le) (u ks ε a)) := by rw [S.incl_comp_apply]
        _ = ψ_r r hr ε a := by rw [hu_coh hk ε a]
    refine ⟨fun r hr ↦ by dsimp [ψ_r]; rw [hu_0 _ ε hε0 hε1, map_zero],
      (hbase ε hε0 hε1).2.1, hψ_coh, fun a ha ↦ ?_, fun a ψ' ξ' ha ha_ne hψ' hψn hξn hΦ' ↦ ?_⟩
    · have hbase_a := (hbase ε hε0 hε1).2.2.1 a ha
      rw [← hψ_rho ε hε0 hε1 a ha] at hbase_a
      refine ⟨hbase_a.1, hbase_a.2.1, fun r hr ↦ ?_, hbase_a.2.2.1, hbase_a.2.2.2.1⟩
      rw [mem_quantXInfty]
      have h_incl_eq : S.incl hr (ψ_r r hr ε a) = S.incl hρ.le (ψ_r ρ hρ.le ε a) := by
        let kr := Nat.ceil (r / ρ)
        calc S.incl hr (ψ_r r hr ε a)
            = S.incl (hr.trans (le_scaleLevel_ceil r hρ)) (u kr ε a) := by
                dsimp [ψ_r]; rw [S.incl_comp_apply]
          _ = S.incl (hρ.le.trans (scaleLevel_mono (Nat.zero_le kr) hρ.le)) (u kr ε a) := rfl
          _ = S.incl hρ.le (S.incl (scaleLevel_mono (Nat.zero_le kr) hρ.le) (u kr ε a)) :=
                (S.incl_comp_apply hρ.le (scaleLevel_mono (Nat.zero_le kr) hρ.le) (u kr ε a)).symm
          _ = S.incl hρ.le (u 0 ε a) := by rw [hu_coh (Nat.zero_le kr) ε a]
          _ = S.incl hρ.le (ψ_r ρ hρ.le ε a) := by
                change S.incl hρ.le (u₀ ε a) = _
                rw [hψ_rho ε hε0 hε1 a ha, hu₀_eq ε hε0 hε1 a ha]
      rw [h_incl_eq]
      exact (mem_quantXInfty _ _ _ _).1 hbase_a.2.1
    · rw [hψ_rho ε hε0 hε1 a ha]
      exact (hbase ε hε0 hε1).2.2.2.2 a ψ' ξ' ha ha_ne hψ' hψn hξn hΦ'

end SemilinearBifurcation

end Papers.arxiv_2412_17733
