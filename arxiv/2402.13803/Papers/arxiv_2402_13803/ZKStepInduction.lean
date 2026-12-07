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

public import Papers.arxiv_2402_13803.ZKStep

/-!
# Discrete Zhou–Kadanoff Bootstrap Induction

Formalization of the base step, inductive propagation, and exponential contraction of normal
approach speeds and the Zhou–Kadanoff parameter along `zkStateSeq` from Section 4.3 of Théophile
Dolmaire and Juan J. L. Velázquez, *Collapse
of inelastic hard spheres in dimension $d \geq 2$* (`arXiv:2402.13803v2`).

## Main declarations

- Bootstrap induction: `ZKStepInv_zero`, `ZKStepInv_succ`, `ZKStepInv_forall`.
- Orbit admissibility and contraction corollaries: `zkStateSeq_isNextCollision02`,
  `neg_eta₂_zkStateSeq_le_pow`, `zkParam_zkStateSeq_succ_le`, `zkParam_zkStateSeq_le_pow`,
  `abs_neg_inner_ω_zkStateSeq_sub_le`.

## Source correspondence

Corresponds to `main.tex`, Section 4.3 (lines 1357–1660, proof of
`\label{THEORSS4.1ExistenCollapse}`):
- Base case and induction step (`\eqref{EQUATSS4.1Recurrence_Cnd1}`–
  `\eqref{EQUATSS4.1Recurrence_Cnd10}`, `\eqref{EQUATSS4.1Recurrence_CndT}`):
  `ZKStepInv_zero`, `ZKStepInv_succ`, `ZKStepInv_forall`.

All proofs rely only on standard Lean axioms.

## Formalization Notes

Uses the repaired bootstrap constants and two-sided velocity-drift estimates documented in
`Papers.arxiv_2402_13803.ZKRecurrence`, absorbing the $(1 + d_n)$ factor in $\zeta_{n+1}$ at
`main.tex:1559` via the smallness of $d_n \le \overline{d}$ and preserving $V_0 \le
|W_{\cdot,n}|^2 \le V_1$ via absolute-value parity velocity-drift bounds.
-/

public section

namespace Papers.arxiv_2402_13803

open scoped RealInnerProductSpace

section BootstrapStepEstimates

variable {d : ℕ} {r cosNeg δθ : ℝ}

private lemma zkParam_step_le {c : CollisionState d}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hc : c.IsNextCollision02) (hsep : c.sep ≤ zkSepBar r cosNeg δθ)
    (hζ : c.zkParam ≤ zkZetaBar r cosNeg)
    (hv1 : ‖c.vel₁‖ ^ 2 ≤ zkV₁ r cosNeg) (hv2_lo : zkV₀ r cosNeg ≤ ‖c.vel₂‖ ^ 2)
    (hv2'_hi : ‖(zkStep r c).vel₂‖ ^ 2 ≤ zkV₁ r cosNeg)
    (hx : |c.eta₁ / (-c.eta₂) - zkPhiMinus r cosNeg| ≤ zkDeltaX r cosNeg)
    (hy : |(-(zkStep r c).eta₂) / (-c.eta₂) -
      (zkAlpha r cosNeg - zkPhiMinus r cosNeg)| ≤ zkDeltaX r cosNeg) :
    (zkStep r c).zkParam ≤ (1 - zkH₅ r cosNeg / 4) * c.zkParam := by
  let c' := zkStep r c
  let ζ := c.zkParam
  let Rx := c.eta₁ / (-c.eta₂)
  let Ry := (-c'.eta₂) / (-c.eta₂)
  let K := zkV₁ r cosNeg / zkV₀ r cosNeg
  have hv0 : 0 < zkV₀ r cosNeg := zkV₀_pos hr0 hr1 hcos0
  have hv1_pos : 0 < zkV₁ r cosNeg := zkV₁_pos hr0 hr1 hcos0
  have hK_pos : 0 < K := div_pos hv1_pos hv0
  have hδ2_pos : 0 < zkDelta₂ r cosNeg := zkDelta₂_pos hr0 hr1 hcos0
  have hh5_pos : 0 < zkH₅ r cosNeg := zkH₅_pos hr0 hr1 hcos0
  have hh5_lt : zkH₅ r cosNeg < 1 / 2 := zkH₅_lt_half hr0 hr1 hcos0
  have hα_pos : 0 < zkAlpha r cosNeg := zkAlpha_pos hr0 hcos0
  have hζ_nn : 0 ≤ ζ := CollisionState.zkParam_nonneg hc.sep_pos.le
  have hRy_ge_δ2 : zkDelta₂ r cosNeg ≤ Ry := by
    have h1 := (abs_le.mp (hy.trans zkDeltaX_le_2)).1
    rw [zkDelta₂_def] at h1 ⊢; dsimp only [Ry, c']; linarith
  have hRy_pos : 0 < Ry := hδ2_pos.trans_le hRy_ge_δ2
  have hc'_eta2_sq : c'.eta₂ ^ 2 = Ry ^ 2 * (-c.eta₂) ^ 2 := by
    have hne : c.eta₂ ≠ 0 := hc.eta₂_neg.ne
    dsimp only [Ry]; field_simp [hne]
  have hRx_pos : 0 < Rx := div_pos hc.eta₁_pos (neg_pos.mpr hc.eta₂_neg)
  have hRx_le_half : Rx ≤ zkAlpha r cosNeg / 2 := by
    have h1 := (abs_le.mp (hx.trans zkDeltaX_le_1)).2
    rw [zkDelta₁_def] at h1; dsimp only [Rx]; linarith
  have hd'_pos : 0 < c'.sep := by dsimp only [c']; rw [zkStep_sep]; exact nextSep_pos hc
  have hd_lt1 : c.sep ≤ 1 := hsep.trans zkSepBar_lt_one.le
  have hζ_step1 : c'.zkParam ≤ 2 * c'.sep * ‖c'.vel₂‖ ^ 2 / c'.eta₂ ^ 2 := by
    rw [CollisionState.zkParam_def, ← div_mul_div_comm (c'.sep * (2 + c'.sep))]
    refine (mul_le_mul_of_nonneg_right (mul_two_add_div_sq_le hd'_pos.le)
      (div_nonneg (sq_nonneg _) (sq_nonneg _))).trans_eq ?_
    rw [mul_div_assoc]
  have hquad_sqrt : 2 * (1 + c.sep) * (1 - Real.sqrt (1 - ζ)) ≤ (1 + c.sep + ζ) * ζ := by
    have hq := one_sub_sqrt_le_quadratic hζ_nn (hζ.trans zkZetaBar_le_1)
    have hmul := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2 * (1 + c.sep) by linarith [hc.sep_pos])
    nlinarith [sq_nonneg ζ]
  have h2d'_div : 2 * c'.sep / (-c.eta₂) ^ 2 ≤
      Rx * (1 + c.sep + ζ) * ζ / ‖c.vel₂‖ ^ 2 + 4 * ‖c.vel₁‖ ^ 2 * ζ ^ 2 / ‖c.vel₂‖ ^ 4 := by
    have h2d' : 2 * c'.sep ≤ 2 * c.eta₁ * collisionTime c + ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2 :=
      by dsimp only [c']; rw [zkStep_sep]; linarith [nextSep_le_quadratic hc]
    have hne : c.eta₂ ≠ 0 := hc.eta₂_neg.ne
    have hτ1 : 2 * c.eta₁ * collisionTime c / (-c.eta₂) ^ 2 ≤
        Rx * (1 + c.sep + ζ) * ζ / ‖c.vel₂‖ ^ 2 := by
      have hid : 2 * c.eta₁ * collisionTime c / (-c.eta₂) ^ 2 =
          Rx * (2 * (1 + c.sep) * (1 - Real.sqrt (1 - ζ))) / ‖c.vel₂‖ ^ 2 := by
        rw [collisionTime_def]; dsimp only [Rx, ζ]; field_simp [hne, hc.normSq_vel₂_pos.ne']
      rw [hid, mul_assoc Rx]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hquad_sqrt hRx_pos.le) (sq_nonneg _)
    have hτ2 : ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2 / (-c.eta₂) ^ 2 ≤
        4 * ‖c.vel₁‖ ^ 2 * ζ ^ 2 / ‖c.vel₂‖ ^ 4 := by
      have hτ_sq : collisionTime c ^ 2 ≤ (2 * (-c.eta₂) / ‖c.vel₂‖ ^ 2 * ζ) ^ 2 :=
        pow_le_pow_left₀ (collisionTime_pos hc).le (collisionTime_le_two_mul_zkParam hc hd_lt1) 2
      calc ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2 / (-c.eta₂) ^ 2
          ≤ ‖c.vel₁‖ ^ 2 * (2 * (-c.eta₂) / ‖c.vel₂‖ ^ 2 * ζ) ^ 2 / (-c.eta₂) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_sq (sq_nonneg _)) (sq_nonneg _)
        _ = 4 * ‖c.vel₁‖ ^ 2 * ζ ^ 2 / ‖c.vel₂‖ ^ 4 := by
            field_simp [hne, hc.normSq_vel₂_pos.ne']; ring
    calc 2 * c'.sep / (-c.eta₂) ^ 2
        ≤ (2 * c.eta₁ * collisionTime c + ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2) / (-c.eta₂) ^ 2 :=
          div_le_div_of_nonneg_right h2d' (sq_nonneg _)
      _ = 2 * c.eta₁ * collisionTime c / (-c.eta₂) ^ 2 +
            ‖c.vel₁‖ ^ 2 * collisionTime c ^ 2 / (-c.eta₂) ^ 2 := add_div _ _ _
      _ ≤ Rx * (1 + c.sep + ζ) * ζ / ‖c.vel₂‖ ^ 2 +
            4 * ‖c.vel₁‖ ^ 2 * ζ ^ 2 / ‖c.vel₂‖ ^ 4 := add_le_add hτ1 hτ2
  have hW_ratio : ‖c'.vel₂‖ ^ 2 / ‖c.vel₂‖ ^ 2 ≤ K := div_le_div₀ hv1_pos.le hv2'_hi hv0 hv2_lo
  have hW1_ratio : ‖c.vel₁‖ ^ 2 / ‖c.vel₂‖ ^ 2 ≤ K := div_le_div₀ hv1_pos.le hv1 hv0 hv2_lo
  have hRy_inv_sq : 1 / Ry ^ 2 ≤ 1 / zkDelta₂ r cosNeg ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hδ2_pos) (pow_le_pow_left₀ hδ2_pos.le hRy_ge_δ2 2)
  have hφ_Ry : zkPhiMinus r cosNeg / Ry ^ 2 ≤ 1 - zkH₅ r cosNeg := by
    have h1 := (abs_le.mp (hy.trans zkDeltaX_le_5)).1
    rw [zkDelta₅_def] at h1
    have hrt_le : Real.sqrt (zkPhiMinus r cosNeg / (1 - zkH₅ r cosNeg)) ≤ Ry := by
      dsimp only [Ry, c'] at h1 ⊢; linarith
    have h1mh5 : 0 < 1 - zkH₅ r cosNeg := by linarith
    have hφ_nn : 0 ≤ zkPhiMinus r cosNeg := (zkPhiMinus_pos hr0 hr1 hcos0).le
    have hsq : zkPhiMinus r cosNeg / (1 - zkH₅ r cosNeg) ≤ Ry ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg hφ_nn h1mh5.le)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
    rw [div_le_iff₀ (sq_pos_of_pos hRy_pos)]; linarith [(div_le_iff₀ h1mh5).mp hsq]
  have hp1 : K * (zkPhiMinus r cosNeg / Ry ^ 2) ≤ 1 - zkH₅ r cosNeg / 2 :=
    (mul_le_mul_of_nonneg_left hφ_Ry hK_pos.le).trans
      (zkV₁_div_zkV₀_mul_one_sub_zkH₅ hr0 hr1 hcos0).le
  have hp2 : K * ((Rx - zkPhiMinus r cosNeg) / Ry ^ 2) ≤ zkH₅ r cosNeg / 12 := by
    have hx_le : Rx - zkPhiMinus r cosNeg ≤
        zkV₀ r cosNeg / zkV₁ r cosNeg * (zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg / 12) :=
      (le_abs_self _).trans (hx.trans zkDeltaX_le_6)
    have hdiv : (Rx - zkPhiMinus r cosNeg) / Ry ^ 2 ≤
        (zkV₀ r cosNeg / zkV₁ r cosNeg * (zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg / 12)) *
          (1 / zkDelta₂ r cosNeg ^ 2) := by
      by_cases hsign : 0 ≤ Rx - zkPhiMinus r cosNeg
      · rw [div_eq_mul_one_div]; exact mul_le_mul hx_le hRy_inv_sq (by positivity) (by positivity)
      · exact (div_nonpos_of_nonpos_of_nonneg (not_le.mp hsign).le
          (sq_nonneg _)).trans (by positivity)
    calc K * ((Rx - zkPhiMinus r cosNeg) / Ry ^ 2)
        ≤ K * ((zkV₀ r cosNeg / zkV₁ r cosNeg * (zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg / 12)) *
            (1 / zkDelta₂ r cosNeg ^ 2)) := mul_le_mul_of_nonneg_left hdiv hK_pos.le
      _ = zkH₅ r cosNeg / 12 := by dsimp only [K]; field_simp [hv0.ne', hv1_pos.ne', hδ2_pos.ne']
  have hp3 : K * (Rx * c.sep / Ry ^ 2) ≤ zkH₅ r cosNeg / 12 := by
    have hRx_half : Rx ≤ 1 / 2 := by linarith [hRx_le_half, zkAlpha_lt_one hr0 hr1 hcos0 hcos1]
    have hsep5 := hsep.trans zkSepBar_le_5
    have hprod : Rx * c.sep * (1 / Ry ^ 2) ≤
        (1 / 2) * (zkV₀ r cosNeg * zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg / (6 * zkV₁ r cosNeg)) *
          (1 / zkDelta₂ r cosNeg ^ 2) :=
      mul_le_mul (mul_le_mul hRx_half hsep5 hc.sep_pos.le (by norm_num)) hRy_inv_sq
        (by positivity) (by positivity)
    calc K * (Rx * c.sep / Ry ^ 2)
        = K * (Rx * c.sep * (1 / Ry ^ 2)) := by rw [div_eq_mul_one_div]
      _ ≤ K * ((1 / 2) * (zkV₀ r cosNeg * zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg /
            (6 * zkV₁ r cosNeg)) * (1 / zkDelta₂ r cosNeg ^ 2)) :=
          mul_le_mul_of_nonneg_left hprod hK_pos.le
      _ = zkH₅ r cosNeg / 12 := by
          dsimp only [K]; field_simp [hv0.ne', hv1_pos.ne', hδ2_pos.ne']; ring
  have hp4 : (K * (Rx / Ry ^ 2) + K ^ 2 * (4 / Ry ^ 2)) * ζ ≤ zkH₅ r cosNeg / 12 := by
    have hcoeff : K * (Rx / Ry ^ 2) + K ^ 2 * (4 / Ry ^ 2) ≤
        (K * (zkAlpha r cosNeg / 2) + K ^ 2 * 4) * (1 / zkDelta₂ r cosNeg ^ 2) := by
      have h1 : Rx / Ry ^ 2 ≤ zkAlpha r cosNeg / 2 * (1 / zkDelta₂ r cosNeg ^ 2) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul hRx_le_half hRy_inv_sq (by positivity) (by positivity)
      have h2 : 4 / Ry ^ 2 ≤ 4 * (1 / zkDelta₂ r cosNeg ^ 2) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hRy_inv_sq (by norm_num)
      linarith [mul_le_mul_of_nonneg_left h1 hK_pos.le, mul_le_mul_of_nonneg_left h2 (sq_nonneg K)]
    have hζ2 := hζ.trans zkZetaBar_le_2
    have hden_pos : 0 < zkAlpha r cosNeg + 8 * zkV₁ r cosNeg / zkV₀ r cosNeg := by positivity
    calc (K * (Rx / Ry ^ 2) + K ^ 2 * (4 / Ry ^ 2)) * ζ
        ≤ ((K * (zkAlpha r cosNeg / 2) + K ^ 2 * 4) * (1 / zkDelta₂ r cosNeg ^ 2)) *
            (zkV₀ r cosNeg * zkDelta₂ r cosNeg ^ 2 * zkH₅ r cosNeg /
              (6 * zkV₁ r cosNeg * (zkAlpha r cosNeg + 8 * zkV₁ r cosNeg / zkV₀ r cosNeg))) :=
          mul_le_mul hcoeff hζ2 hζ_nn (by positivity)
      _ = zkH₅ r cosNeg / 12 := by
          dsimp only [K]; field_simp [hv0.ne', hv1_pos.ne', hδ2_pos.ne', hden_pos.ne']; ring
  have hcomb : c'.zkParam ≤
      (K * (Rx * (1 + c.sep + ζ) / Ry ^ 2) + K ^ 2 * (4 * ζ / Ry ^ 2)) * ζ := by
    have hstep2 : c'.zkParam ≤
        ((‖c'.vel₂‖ ^ 2 / ‖c.vel₂‖ ^ 2) * (Rx * (1 + c.sep + ζ) / Ry ^ 2) +
          (‖c'.vel₂‖ ^ 2 / ‖c.vel₂‖ ^ 2) * (‖c.vel₁‖ ^ 2 / ‖c.vel₂‖ ^ 2) *
            (4 * ζ / Ry ^ 2)) * ζ := by
      calc c'.zkParam
          ≤ 2 * c'.sep * ‖c'.vel₂‖ ^ 2 / (Ry ^ 2 * (-c.eta₂) ^ 2) := hc'_eta2_sq ▸ hζ_step1
        _ = (2 * c'.sep / (-c.eta₂) ^ 2) * (‖c'.vel₂‖ ^ 2 / Ry ^ 2) := by
            rw [mul_comm (Ry ^ 2), div_mul_div_comm]
        _ ≤ (Rx * (1 + c.sep + ζ) * ζ / ‖c.vel₂‖ ^ 2 +
              4 * ‖c.vel₁‖ ^ 2 * ζ ^ 2 / ‖c.vel₂‖ ^ 4) * (‖c'.vel₂‖ ^ 2 / Ry ^ 2) :=
            mul_le_mul_of_nonneg_right h2d'_div (div_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = ((‖c'.vel₂‖ ^ 2 / ‖c.vel₂‖ ^ 2) * (Rx * (1 + c.sep + ζ) / Ry ^ 2) +
              (‖c'.vel₂‖ ^ 2 / ‖c.vel₂‖ ^ 2) * (‖c.vel₁‖ ^ 2 / ‖c.vel₂‖ ^ 2) *
                (4 * ζ / Ry ^ 2)) * ζ := by field_simp [hc.normSq_vel₂_pos.ne', hRy_pos.ne']
    have h1 : (‖c'.vel₂‖ ^ 2 / ‖c.vel₂‖ ^ 2) * (Rx * (1 + c.sep + ζ) / Ry ^ 2) ≤
        K * (Rx * (1 + c.sep + ζ) / Ry ^ 2) :=
      mul_le_mul_of_nonneg_right hW_ratio
        (div_nonneg (mul_nonneg hRx_pos.le (by linarith [hc.sep_pos])) (sq_nonneg _))
    have h2 : (‖c'.vel₂‖ ^ 2 / ‖c.vel₂‖ ^ 2) * (‖c.vel₁‖ ^ 2 / ‖c.vel₂‖ ^ 2) ≤ K ^ 2 := by
      rw [sq K]
      exact mul_le_mul hW_ratio hW1_ratio (div_nonneg (sq_nonneg _) (sq_nonneg _)) hK_pos.le
    have h3 : (‖c'.vel₂‖ ^ 2 / ‖c.vel₂‖ ^ 2) * (‖c.vel₁‖ ^ 2 / ‖c.vel₂‖ ^ 2) *
        (4 * ζ / Ry ^ 2) ≤ K ^ 2 * (4 * ζ / Ry ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (div_nonneg (by linarith) (sq_nonneg _))
    exact hstep2.trans (mul_le_mul_of_nonneg_right (add_le_add h1 h3) hζ_nn)
  have hsplit : K * (Rx * (1 + c.sep + ζ) / Ry ^ 2) + K ^ 2 * (4 * ζ / Ry ^ 2) =
      K * (zkPhiMinus r cosNeg / Ry ^ 2) + K * ((Rx - zkPhiMinus r cosNeg) / Ry ^ 2) +
        K * (Rx * c.sep / Ry ^ 2) + (K * (Rx / Ry ^ 2) + K ^ 2 * (4 / Ry ^ 2)) * ζ := by
    field_simp [hRy_pos.ne']; ring
  exact hcomb.trans (mul_le_mul_of_nonneg_right (by linarith [hsplit, hp1, hp2, hp3, hp4]) hζ_nn)

private lemma ratio_x_step_le {c : CollisionState d}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hc : c.IsNextCollision02) (hsep : c.sep ≤ zkSepBar r cosNeg δθ)
    (hζ : c.zkParam ≤ zkZetaBar r cosNeg)
    (hy : |(-(zkStep r c).eta₂) / (-c.eta₂) -
      (zkAlpha r cosNeg - zkPhiMinus r cosNeg)| ≤ zkDeltaX r cosNeg) :
    |(zkStep r c).eta₁ / (-(zkStep r c).eta₂) - zkPhiMinus r cosNeg| ≤
      (1 - zkH₄ r cosNeg / 2) * zkDeltaX r cosNeg := by
  let Ry := (-(zkStep r c).eta₂) / (-c.eta₂)
  let A := zkAlpha r cosNeg - zkPhiMinus r cosNeg
  have hr_lt1 : r < 1 := r_lt_one_of_lt_stabi hr1
  have hδ2_pos : 0 < zkDelta₂ r cosNeg := zkDelta₂_pos hr0 hr1 hcos0
  have hA_pos : 0 < A := zkAlpha_sub_zkPhiMinus_pos hr0 hr1 hcos0
  have hRy_ge_δ2 : zkDelta₂ r cosNeg ≤ Ry := by
    have h1 := (abs_le.mp (hy.trans zkDeltaX_le_2)).1
    rw [zkDelta₂_def] at h1 ⊢; dsimp only [Ry]; linarith
  have hRy_pos : 0 < Ry := hδ2_pos.trans_le hRy_ge_δ2
  have hη_pos : 0 < -c.eta₂ := neg_pos.mpr hc.eta₂_neg
  have hη1_eq : (zkStep r c).eta₁ / (-(zkStep r c).eta₂) =
      r * (1 + c.sep) * Real.sqrt (1 - c.zkParam) / Ry := by
    rw [zkStep_eta₁, collisionMap_eta₂_collSpec r hc]
    dsimp only [Ry]; field_simp [hη_pos.ne', hRy_pos.ne']
  have hφ_eq : zkPhiMinus r cosNeg = r / A :=
    eq_div_of_mul_eq hA_pos.ne' (zkPhiMinus_mul_sub hr0 hr1 hcos0)
  have hid : r * (1 + c.sep) * Real.sqrt (1 - c.zkParam) / Ry - zkPhiMinus r cosNeg =
      r * ((1 + c.sep) * Real.sqrt (1 - c.zkParam) - 1) / Ry + r * (A - Ry) / (Ry * A) := by
    rw [hφ_eq]; field_simp [hRy_pos.ne', hA_pos.ne']; ring
  have ht1 : |r * ((1 + c.sep) * Real.sqrt (1 - c.zkParam) - 1) / Ry| ≤
      zkH₄ r cosNeg / 2 * zkDeltaX r cosNeg := by
    have hmax : |(1 + c.sep) * Real.sqrt (1 - c.zkParam) - 1| ≤
        zkH₄ r cosNeg * zkDelta₂ r cosNeg * zkDeltaX r cosNeg / 2 :=
      (abs_one_add_mul_sqrt_sub_one_le hc.sep_pos.le
        (CollisionState.zkParam_nonneg hc.sep_pos.le) hc.zkParam_lt_one.le).trans
        (max_le (hsep.trans zkSepBar_le_3) (hζ.trans zkZetaBar_le_3))
    rw [abs_div, abs_mul, abs_of_pos hr0, abs_of_pos hRy_pos]
    have hnum : r * |(1 + c.sep) * Real.sqrt (1 - c.zkParam) - 1| ≤
        zkH₄ r cosNeg * zkDelta₂ r cosNeg * zkDeltaX r cosNeg / 2 := by
      calc r * |(1 + c.sep) * Real.sqrt (1 - c.zkParam) - 1|
          ≤ 1 * |(1 + c.sep) * Real.sqrt (1 - c.zkParam) - 1| :=
            mul_le_mul_of_nonneg_right hr_lt1.le (abs_nonneg _)
        _ ≤ zkH₄ r cosNeg * zkDelta₂ r cosNeg * zkDeltaX r cosNeg / 2 := by linarith
    have hnn : 0 ≤ zkH₄ r cosNeg * zkDelta₂ r cosNeg * zkDeltaX r cosNeg / 2 :=
      (abs_nonneg _).trans hmax
    calc r * |(1 + c.sep) * Real.sqrt (1 - c.zkParam) - 1| / Ry
        ≤ (zkH₄ r cosNeg * zkDelta₂ r cosNeg * zkDeltaX r cosNeg / 2) / zkDelta₂ r cosNeg :=
          div_le_div₀ hnn hnum hδ2_pos hRy_ge_δ2
      _ = zkH₄ r cosNeg / 2 * zkDeltaX r cosNeg := by field_simp [hδ2_pos.ne']
  have ht2 : |r * (A - Ry) / (Ry * A)| ≤ (1 - zkH₄ r cosNeg) * zkDeltaX r cosNeg := by
    have h1mh4 : 0 < 1 - zkH₄ r cosNeg := by linarith [zkH₄_lt_half hr0 hr1 hcos0]
    have hrt_Ry : Real.sqrt (r / (1 - zkH₄ r cosNeg)) ≤ Ry := by
      have h1 := (abs_le.mp (hy.trans zkDeltaX_le_4)).1
      rw [zkDelta₄_def] at h1; dsimp only [Ry]; linarith
    have hrt_A : Real.sqrt (r / (1 - zkH₄ r cosNeg)) ≤ A := by
      have h1 := zkDelta₄_pos hr0 hr1 hcos0
      rw [zkDelta₄_def] at h1; dsimp only [A]; linarith
    have hprod : r / (1 - zkH₄ r cosNeg) ≤ Ry * A := by
      calc r / (1 - zkH₄ r cosNeg)
          = Real.sqrt (r / (1 - zkH₄ r cosNeg)) * Real.sqrt (r / (1 - zkH₄ r cosNeg)) :=
            (Real.mul_self_sqrt (div_nonneg hr0.le h1mh4.le)).symm
        _ ≤ Ry * A := mul_le_mul hrt_Ry hrt_A (Real.sqrt_nonneg _) hRy_pos.le
    rw [abs_div, abs_mul, abs_of_pos hr0, abs_sub_comm, abs_of_pos (mul_pos hRy_pos hA_pos)]
    have hdx_nn : 0 ≤ zkDeltaX r cosNeg := (abs_nonneg _).trans hy
    calc r * |Ry - A| / (Ry * A)
        ≤ r * zkDeltaX r cosNeg / (r / (1 - zkH₄ r cosNeg)) :=
          div_le_div₀ (mul_nonneg hr0.le hdx_nn) (mul_le_mul_of_nonneg_left hy hr0.le)
            (div_pos hr0 h1mh4) hprod
      _ = (1 - zkH₄ r cosNeg) * zkDeltaX r cosNeg := by field_simp [hr0.ne', h1mh4.ne']
  rw [hη1_eq, hid]
  exact (abs_add_le _ _).trans (by linarith)

private lemma ratio_y_le_of_ratio_x {c : CollisionState d}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hc : c.IsNextCollision02)
    (hsep : c.sep ≤ zkSepBar r cosNeg δθ) (hζ : c.zkParam ≤ zkZetaBar r cosNeg)
    (hη : -c.eta₂ ≤ zkEtaBar r cosNeg δθ)
    (hv1 : ‖c.vel₁‖ ^ 2 ≤ zkV₁ r cosNeg) (hv2_lo : zkV₀ r cosNeg ≤ ‖c.vel₂‖ ^ 2)
    (hcos' : |(-⟪(zkStep r c).ω₁, (zkStep r c).ω₂⟫) - cosNeg| ≤ zkDeltaTheta r cosNeg δθ)
    (hx0 : |c.eta₁ / (-c.eta₂) - zkPhiMinus r cosNeg| ≤
      (1 - zkH₄ r cosNeg / 2) * zkDeltaX r cosNeg) :
    |(-(zkStep r c).eta₂) / (-c.eta₂) - (zkAlpha r cosNeg - zkPhiMinus r cosNeg)| ≤
      zkDeltaX r cosNeg := by
  let Rx := c.eta₁ / (-c.eta₂)
  let d' := nextSep c
  let cos' := -⟪(zkStep r c).ω₁, (zkStep r c).ω₂⟫
  have hr_lt1 : r < 1 := r_lt_one_of_lt_stabi hr1
  have hv0 : 0 < zkV₀ r cosNeg := zkV₀_pos hr0 hr1 hcos0
  have hv1_pos : 0 < zkV₁ r cosNeg := zkV₁_pos hr0 hr1 hcos0
  have hh4_pos : 0 < zkH₄ r cosNeg := zkH₄_pos hr0 hr1 hcos0
  have hdx_pos : 0 < zkDeltaX r cosNeg := zkDeltaX_pos hr0 hr1 hcos0 hcos1
  have hd'_pos : 0 < d' := nextSep_pos hc
  have hη_pos : 0 < -c.eta₂ := neg_pos.mpr hc.eta₂_neg
  have h1d' : 1 < 1 + d' := by linarith
  have hid : (-(zkStep r c).eta₂) / (-c.eta₂) - (zkAlpha r cosNeg - zkPhiMinus r cosNeg) =
      (zkPhiMinus r cosNeg - Rx) + (d' / (1 + d')) * Rx +
        ((1 + c.sep) * Real.sqrt (1 - c.zkParam) - 1) * ((1 + r) / 2 * cos') +
        (1 + r) / 2 * (cos' - cosNeg) +
        (-(collisionTime c / (-c.eta₂) * ‖c.vel₁‖ ^ 2 / (1 + d'))) := by
    rw [zkStep_eta₂, collisionMap_eta₁_collSpec r hc, zkAlpha_def]
    dsimp only [Rx, d', cos']
    rw [zkStep_ω₁, zkStep_ω₂]
    field_simp [hη_pos.ne', hc.eta₂_neg.ne, (show 1 + nextSep c ≠ 0 by linarith)]
    ring
  have ht0 : |zkPhiMinus r cosNeg - Rx| ≤ (1 - zkH₄ r cosNeg / 2) * zkDeltaX r cosNeg := by
    rw [abs_sub_comm]; exact hx0
  have ht1 : |(d' / (1 + d')) * Rx| ≤ zkH₄ r cosNeg * zkDeltaX r cosNeg / 8 := by
    have hRx_le1 : Rx ≤ 1 := by
      have hx_le : Rx - zkPhiMinus r cosNeg ≤ zkDelta₁ r cosNeg :=
        (le_abs_self _).trans (hx0.trans ((by nlinarith : (1 - zkH₄ r cosNeg / 2) *
          zkDeltaX r cosNeg ≤ zkDeltaX r cosNeg).trans zkDeltaX_le_1))
      rw [zkDelta₁_def] at hx_le
      dsimp only [Rx] at hx_le ⊢
      linarith [zkAlpha_lt_one hr0 hr1 hcos0 hcos1]
    have hd'_bar : d' ≤ zkSepBar r cosNeg δθ :=
      (nextSep_le_three_mul hr0 hr1 hcos0 hc (hsep.trans zkSepBar_lt_one.le) hv1 hv2_lo hη).2.2
    rw [abs_mul, abs_of_pos (div_pos hd'_pos (by linarith)),
      abs_of_pos (div_pos hc.eta₁_pos hη_pos)]
    calc (d' / (1 + d')) * Rx
        ≤ d' * 1 := mul_le_mul (div_le_self hd'_pos.le h1d'.le) hRx_le1
          (div_pos hc.eta₁_pos hη_pos).le hd'_pos.le
      _ ≤ zkH₄ r cosNeg * zkDeltaX r cosNeg / 8 := by linarith [hd'_bar.trans zkSepBar_le_4]
  have ht2 : |((1 + c.sep) * Real.sqrt (1 - c.zkParam) - 1) * ((1 + r) / 2 * cos')| ≤
      zkH₄ r cosNeg * zkDeltaX r cosNeg / 8 := by
    have hmax : |(1 + c.sep) * Real.sqrt (1 - c.zkParam) - 1| ≤
        zkH₄ r cosNeg * zkDeltaX r cosNeg / 8 :=
      (abs_one_add_mul_sqrt_sub_one_le hc.sep_pos.le
        (CollisionState.zkParam_nonneg hc.sep_pos.le) hc.zkParam_lt_one.le).trans
        (max_le (hsep.trans zkSepBar_le_4) (hζ.trans zkZetaBar_le_4))
    have hcos_abs : |(1 + r) / 2 * cos'| ≤ 1 := by
      have h1 : |cos'| ≤ 1 := by
        dsimp only [cos']; rw [zkStep_ω₁, zkStep_ω₂, abs_neg]
        exact (abs_real_inner_le_norm _ _).trans
          (by rw [norm_collisionMap_ω₂ hc, norm_collisionMap_ω₁ hc, mul_one])
      rw [abs_mul, abs_of_pos (by linarith : 0 < (1 + r) / 2)]
      nlinarith [abs_nonneg cos']
    rw [abs_mul]
    calc |(1 + c.sep) * Real.sqrt (1 - c.zkParam) - 1| * |(1 + r) / 2 * cos'|
        ≤ (zkH₄ r cosNeg * zkDeltaX r cosNeg / 8) * 1 :=
          mul_le_mul hmax hcos_abs (abs_nonneg _) (by positivity)
      _ = zkH₄ r cosNeg * zkDeltaX r cosNeg / 8 := mul_one _
  have ht3 : |(1 + r) / 2 * (cos' - cosNeg)| ≤ zkH₄ r cosNeg * zkDeltaX r cosNeg / 8 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < (1 + r) / 2)]
    have h2 : |cos' - cosNeg| ≤ zkH₄ r cosNeg * zkDeltaX r cosNeg / 8 := by
      linarith [hcos'.trans zkDeltaTheta_le_2]
    calc (1 + r) / 2 * |cos' - cosNeg|
        ≤ 1 * (zkH₄ r cosNeg * zkDeltaX r cosNeg / 8) :=
          mul_le_mul (by linarith) h2 (abs_nonneg _) zero_le_one
      _ = zkH₄ r cosNeg * zkDeltaX r cosNeg / 8 := one_mul _
  have ht4 : |-(collisionTime c / (-c.eta₂) * ‖c.vel₁‖ ^ 2 / (1 + d'))| ≤
      zkH₄ r cosNeg * zkDeltaX r cosNeg / 8 := by
    have hτ_pos : 0 < collisionTime c := collisionTime_pos hc
    rw [abs_neg, abs_of_nonneg (div_nonneg
      (mul_nonneg (div_nonneg hτ_pos.le hη_pos.le) (sq_nonneg _)) (by linarith))]
    have hτ_div : collisionTime c / (-c.eta₂) ≤ 2 * c.zkParam / zkV₀ r cosNeg := by
      rw [div_le_iff₀ hη_pos]
      have h1 := collisionTime_le_two_div_zkV₀_mul hr0 hr1 hcos0 hc
        (hsep.trans zkSepBar_lt_one.le) hv2_lo
      linarith [show 2 * (-c.eta₂) / zkV₀ r cosNeg * c.zkParam =
        2 * c.zkParam / zkV₀ r cosNeg * (-c.eta₂) by ring]
    have hζ5 := hζ.trans zkZetaBar_le_5
    calc collisionTime c / (-c.eta₂) * ‖c.vel₁‖ ^ 2 / (1 + d')
        ≤ collisionTime c / (-c.eta₂) * ‖c.vel₁‖ ^ 2 :=
          div_le_self (mul_nonneg (div_nonneg hτ_pos.le hη_pos.le) (sq_nonneg _)) h1d'.le
      _ ≤ (2 * c.zkParam / zkV₀ r cosNeg) * zkV₁ r cosNeg :=
          mul_le_mul hτ_div hv1 (sq_nonneg _)
            (div_nonneg (mul_nonneg two_pos.le (CollisionState.zkParam_nonneg hc.sep_pos.le))
              hv0.le)
      _ ≤ (2 * (zkV₀ r cosNeg * zkH₄ r cosNeg * zkDeltaX r cosNeg / (16 * zkV₁ r cosNeg)) /
            zkV₀ r cosNeg) * zkV₁ r cosNeg := by gcongr
      _ = zkH₄ r cosNeg * zkDeltaX r cosNeg / 8 := by field_simp [hv0.ne', hv1_pos.ne']; ring
  rw [hid]
  have habs5 : ∀ a b e f g : ℝ, |a + b + e + f + g| ≤ |a| + |b| + |e| + |f| + |g| :=
    fun a b e f g ↦ by
      linarith [abs_add_le (a + b + e + f) g, abs_add_le (a + b + e) f,
        abs_add_le (a + b) e, abs_add_le a b]
  exact (habs5 _ _ _ _ _).trans (by linarith)

private lemma eta₂_step_of_ratio_y {c : CollisionState d}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hη_neg : c.eta₂ < 0)
    (hy : |(-(zkStep r c).eta₂) / (-c.eta₂) -
      (zkAlpha r cosNeg - zkPhiMinus r cosNeg)| ≤ zkDeltaX r cosNeg) :
    (zkStep r c).eta₂ < 0 ∧ -(zkStep r c).eta₂ ≤ zkCη r cosNeg * (-c.eta₂) := by
  have hη_pos : 0 < -c.eta₂ := neg_pos.mpr hη_neg
  have hlo : zkDelta₂ r cosNeg ≤ (-(zkStep r c).eta₂) / (-c.eta₂) := by
    have h1 := (abs_le.mp (hy.trans zkDeltaX_le_2)).1
    rw [zkDelta₂_def] at h1 ⊢; linarith
  have hhi : (-(zkStep r c).eta₂) / (-c.eta₂) ≤ zkCη r cosNeg := by
    have h1 := (abs_le.mp (hy.trans zkDeltaX_le_3)).2
    rw [zkDelta₃_def] at h1; rw [zkCη_def, zkDelta₃_def]; linarith
  have hpos' : 0 < -(zkStep r c).eta₂ := by
    have hmul := mul_pos ((zkDelta₂_pos hr0 hr1 hcos0).trans_le hlo) hη_pos
    rwa [div_mul_cancel₀ _ hη_pos.ne'] at hmul
  exact ⟨by linarith, (div_le_iff₀ hη_pos).mp hhi⟩

private lemma neg_eta₂_le_pow_of_step {c₀ : CollisionState d}
    (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    {m : ℕ} (hstep : ∀ k < m,
      -(zkStateSeq r c₀ (k + 1)).eta₂ ≤ zkCη r cosNeg * (-(zkStateSeq r c₀ k).eta₂)) :
    -(zkStateSeq r c₀ m).eta₂ ≤ zkCη r cosNeg ^ m * (-c₀.eta₂) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc -(zkStateSeq r c₀ (m + 1)).eta₂
        ≤ zkCη r cosNeg * (-(zkStateSeq r c₀ m).eta₂) := hstep m (Nat.lt_succ_self m)
      _ ≤ zkCη r cosNeg * (zkCη r cosNeg ^ m * (-c₀.eta₂)) :=
          mul_le_mul_of_nonneg_left (ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
            (zkCη_pos hr0 hr1 hcos0).le
      _ = zkCη r cosNeg ^ (m + 1) * (-c₀.eta₂) := by rw [pow_succ']; ring

private lemma neg_inner_nonneg_of_abs_sub_le
    (hr0 : 0 < r) (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    {x : ℝ} (hx : |x - cosNeg| ≤ zkDeltaTheta r cosNeg δθ) : 0 ≤ x := by
  have hcos_pos : 0 < cosNeg := by
    have ht0 : 0 < r ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hr0 (1 / 3 : ℝ)
    exact (by positivity : 0 < 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r)).trans hcos0
  linarith [(abs_le.mp (hx.trans zkDeltaTheta_le_1)).1]

end BootstrapStepEstimates

section BootstrapInduction

variable {d : ℕ} {r cosNeg δθ : ℝ} {c₀ : CollisionState d}

/-- Base step `n = 0` of the discrete Zhou–Kadanoff bootstrap invariant. -/
theorem ZKStepInv_zero (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) :
    ZKStepInv r cosNeg δθ c₀ 0 := by
  have hvdiff : 0 < zkV₁ r cosNeg - zkV₀ r cosNeg := sub_pos.mpr (zkV₀_lt_zkV₁ hr0 hr1 hcos0)
  have hv1_lo : zkV₀ r cosNeg ≤ ‖c₀.vel₁‖ ^ 2 := by linarith [hinit.vel₁_sq_ge]
  have hv1_hi : ‖c₀.vel₁‖ ^ 2 ≤ zkV₁ r cosNeg := by linarith [hinit.vel₁_sq_le]
  have hv2_lo : zkV₀ r cosNeg ≤ ‖c₀.vel₂‖ ^ 2 := by linarith [hinit.vel₂_sq_ge]
  have hv2_hi : ‖c₀.vel₂‖ ^ 2 ≤ zkV₁ r cosNeg := by linarith [hinit.vel₂_sq_le]
  have hv1_pos : 0 < zkV₁ r cosNeg := zkV₁_pos hr0 hr1 hcos0
  have hη2_ne : c₀.eta₂ ^ 2 ≠ 0 := (sq_pos_of_neg hinit.eta₂_neg).ne'
  have hζ0 : c₀.zkParam ≤ zkZetaBar r cosNeg := by
    rw [CollisionState.zkParam_def, ← div_mul_div_comm (c₀.sep * (2 + c₀.sep))]
    calc (c₀.sep * (2 + c₀.sep) / (1 + c₀.sep) ^ 2) * (‖c₀.vel₂‖ ^ 2 / c₀.eta₂ ^ 2)
        ≤ (2 * c₀.sep) * (zkV₁ r cosNeg / c₀.eta₂ ^ 2) :=
          mul_le_mul (mul_two_add_div_sq_le hinit.sep_pos.le)
            (div_le_div_of_nonneg_right hv2_hi (sq_nonneg _))
            (div_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_nonneg two_pos.le hinit.sep_pos.le)
      _ ≤ (2 * (zkZetaBar r cosNeg / (2 * zkV₁ r cosNeg) * c₀.eta₂ ^ 2)) *
            (zkV₁ r cosNeg / c₀.eta₂ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinit.sep_le_zeta_mul_sq two_pos.le) (by positivity)
      _ = zkZetaBar r cosNeg := by field_simp [hv1_pos.ne', hη2_ne, hinit.eta₂_neg.ne]
  have hnext0 : c₀.IsNextCollision02 :=
    ⟨hinit.isAdmissible, hinit.eta₁_pos, hinit.eta₂_neg, hζ0.trans_lt zkZetaBar_lt_one⟩
  have hdt_nn : 0 ≤ zkDeltaTheta r cosNeg δθ := by
    linarith [abs_nonneg ((-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg), hinit.abs_cos_sub_le]
  have hcos0_nn : 0 ≤ -⟪c₀.ω₁, c₀.ω₂⟫ :=
    neg_inner_nonneg_of_abs_sub_le (δθ := δθ) hr0 hcos0 (hinit.abs_cos_sub_le.trans (by linarith))
  have hcos1_step : |(-⟪(zkStep r c₀).ω₁, (zkStep r c₀).ω₂⟫) - cosNeg| ≤
      |(-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg| + c₀.sep +
        (14 * (∑ k ∈ Finset.range 0, zkCη r cosNeg ^ k) + 11 * zkCη r cosNeg ^ 0) *
          (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c₀.eta₂) := by
    have hstep := abs_inner_ω_step_le hr0 hr1 hcos0 hnext0
      (hinit.sep_le_sepBar.trans zkSepBar_lt_one.le) hinit.neg_eta₂_le hv1_hi hv2_lo hv2_hi
    have htri : |(-⟪(zkStep r c₀).ω₁, (zkStep r c₀).ω₂⟫) - cosNeg| ≤
        |(-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg| +
          |(-⟪(zkStep r c₀).ω₁, (zkStep r c₀).ω₂⟫) - (-⟪c₀.ω₁, c₀.ω₂⟫)| := by
      have heq : (-⟪(zkStep r c₀).ω₁, (zkStep r c₀).ω₂⟫) - cosNeg =
          ((-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg) +
            ((-⟪(zkStep r c₀).ω₁, (zkStep r c₀).ω₂⟫) - (-⟪c₀.ω₁, c₀.ω₂⟫)) := by ring
      rw [heq]; exact abs_add_le _ _
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero, mul_one]
    linarith
  have hcos1_dt : |(-⟪(zkStep r c₀).ω₁, (zkStep r c₀).ω₂⟫) - cosNeg| ≤
      zkDeltaTheta r cosNeg δθ := by
    have htel := cos_telescopic_bound_le hr0 hr1 hcos0 hcos1 hinit 0
    linarith
  have hx0_strong : |c₀.eta₁ / (-c₀.eta₂) - zkPhiMinus r cosNeg| ≤
      (1 - zkH₄ r cosNeg / 2) * zkDeltaX r cosNeg := by
    rw [← zkX₀Bound_def]; exact hinit.abs_ratio_x₀_le
  rw [zkStepInv_def]
  dsimp only
  rw [zkStateSeq_zero, zkStateSeq_succ, zkStateSeq_zero]
  refine ⟨hinit.isAdmissible, hinit.sep_le_sepBar, hinit.eta₁_pos, hinit.eta₂_neg,
    fun k hk ↦ by rw [Nat.le_zero.mp hk, zkStateSeq_zero]; exact hinit.neg_eta₂_le,
    fun k hk ↦ absurd hk (Nat.not_lt_zero k), hζ0,
    fun s hs ↦ sep12_gt_one_of_bounds hr0 hr1 hcos0 hnext0 hinit.sep_le_sepBar
      hinit.neg_eta₂_le hv1_hi hv2_lo hv2_hi hcos0_nn hs,
    hv1_lo, hv1_hi, hv2_lo, hv2_hi,
    by simp, by simp, hcos1_step,
    hinit.abs_ratio_x₀_le.trans (zkX₀Bound_lt_zkDeltaX hr0 hr1 hcos0 hcos1).le,
    ratio_y_le_of_ratio_x hr0 hr1 hcos0 hcos1 hnext0 hinit.sep_le_sepBar hζ0
      hinit.neg_eta₂_le hv1_hi hv2_lo hcos1_dt hx0_strong⟩

/-- Inductive step `n → n + 1` of the discrete Zhou–Kadanoff bootstrap invariant. -/
theorem ZKStepInv_succ (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) {n : ℕ}
    (hn : ZKStepInv r cosNeg δθ c₀ n) :
    ZKStepInv r cosNeg δθ c₀ (n + 1) := by
  let cn := zkStateSeq r c₀ n
  let cn1 := zkStateSeq r c₀ (n + 1)
  have hcn1_eq : cn1 = zkStep r cn := zkStateSeq_succ r c₀ n
  have hnext : cn.IsNextCollision02 := hn.isNextCollision02
  have hcη0 : 0 < zkCη r cosNeg := zkCη_pos hr0 hr1 hcos0
  have hcη1 : zkCη r cosNeg < 1 := zkCη_lt_one hr0 hr1 hcos0 hcos1
  have hv0 : 0 < zkV₀ r cosNeg := zkV₀_pos hr0 hr1 hcos0
  have hv1_pos : 0 < zkV₁ r cosNeg := zkV₁_pos hr0 hr1 hcos0
  have hadm1 : cn1.IsAdmissible := by
    rw [hcn1_eq, zkStep_def]
    exact ⟨norm_collisionMap_ω₂ (r := r) hnext, norm_collisionMap_ω₁ (r := r) hnext,
      nextSep_pos hnext⟩
  rcases nextSep_le_three_mul hr0 hr1 hcos0 hnext (hn.sep_le.trans zkSepBar_lt_one.le)
    hn.vel₁_sq_le hn.vel₂_sq_ge (hn.neg_eta₂_le le_rfl) with ⟨_, hd1_three, hsep1⟩
  have hsep1' : cn1.sep ≤ zkSepBar r cosNeg δθ := by rwa [hcn1_eq, zkStep_sep]
  have heta1_pos1 : 0 < cn1.eta₁ := by
    rw [hcn1_eq, zkStep_eta₁, collisionMap_eta₂_collSpec r hnext]
    exact mul_pos (mul_pos (mul_pos hr0 (by linarith [hnext.sep_pos]))
      (Real.sqrt_pos.mpr (sub_pos.mpr hnext.zkParam_lt_one))) (neg_pos.mpr hnext.eta₂_neg)
  rcases eta₂_step_of_ratio_y hr0 hr1 hcos0 hn.eta₂_neg (hcn1_eq ▸ hn.abs_ratio_y_le) with
    ⟨heta2_neg1', heta2_step_n⟩
  have heta2_neg1 : cn1.eta₂ < 0 := hcn1_eq.symm ▸ heta2_neg1'
  have hstep_all : ∀ k < n + 1,
      -(zkStateSeq r c₀ (k + 1)).eta₂ ≤ zkCη r cosNeg * (-(zkStateSeq r c₀ k).eta₂) := by
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact hn.neg_eta₂_step_le hlt
    · simpa only [cn1, cn, zkStateSeq_succ] using heta2_step_n
  have hpow_n : -cn.eta₂ ≤ zkCη r cosNeg ^ n * (-c₀.eta₂) :=
    neg_eta₂_le_pow_of_step hr0 hr1 hcos0 fun k hk ↦ hn.neg_eta₂_step_le hk
  have hpow_n1 : -cn1.eta₂ ≤ zkCη r cosNeg ^ (n + 1) * (-c₀.eta₂) :=
    neg_eta₂_le_pow_of_step hr0 hr1 hcos0 hstep_all
  have hη_bar_all : ∀ k ≤ n + 1, -(zkStateSeq r c₀ k).eta₂ ≤ zkEtaBar r cosNeg δθ := by
    intro k hk
    rcases Nat.of_le_succ hk with hle | rfl
    · exact hn.neg_eta₂_le hle
    · calc -cn1.eta₂ ≤ zkCη r cosNeg * (-cn.eta₂) := hcn1_eq.symm ▸ heta2_step_n
        _ ≤ 1 * zkEtaBar r cosNeg δθ :=
            mul_le_mul hcη1.le (hn.neg_eta₂_le le_rfl) (by linarith [hn.eta₂_neg]) zero_le_one
        _ = zkEtaBar r cosNeg δθ := one_mul _
  rcases abs_vel_drift_step (cosNeg := cosNeg) hr0 hr1 hnext
    (hn.sep_le.trans zkSepBar_lt_one.le) ((hn.neg_eta₂_le le_rfl).trans zkEtaBar_le_1)
    hn.vel₁_sq_le with ⟨hdrift1_step, hdrift2_step⟩
  have heven_succ : Even (n + 1) ↔ ¬ Even n := Nat.even_add_one
  have hdrift1 : |‖cn1.vel₁‖ ^ 2 - (if Even (n + 1) then ‖c₀.vel₁‖ ^ 2 else ‖c₀.vel₂‖ ^ 2)| ≤
      4 * (Real.sqrt (zkV₁ r cosNeg) + 2) *
        (∑ k ∈ Finset.range (n + 1), zkCη r cosNeg ^ k) * (-c₀.eta₂) := by
    have hpar : (if Even (n + 1) then ‖c₀.vel₁‖ ^ 2 else ‖c₀.vel₂‖ ^ 2) =
        (if Even n then ‖c₀.vel₂‖ ^ 2 else ‖c₀.vel₁‖ ^ 2) := by
      by_cases he : Even n <;> simp [heven_succ, he]
    rw [hpar, Finset.sum_range_succ]
    have htri : |‖cn1.vel₁‖ ^ 2 - (if Even n then ‖c₀.vel₂‖ ^ 2 else ‖c₀.vel₁‖ ^ 2)| ≤
        |‖cn1.vel₁‖ ^ 2 - ‖cn.vel₂‖ ^ 2| +
          |‖cn.vel₂‖ ^ 2 - (if Even n then ‖c₀.vel₂‖ ^ 2 else ‖c₀.vel₁‖ ^ 2)| := by
      have heq : ‖cn1.vel₁‖ ^ 2 - (if Even n then ‖c₀.vel₂‖ ^ 2 else ‖c₀.vel₁‖ ^ 2) =
          (‖cn1.vel₁‖ ^ 2 - ‖cn.vel₂‖ ^ 2) +
            (‖cn.vel₂‖ ^ 2 - (if Even n then ‖c₀.vel₂‖ ^ 2 else ‖c₀.vel₁‖ ^ 2)) := by ring
      rw [heq]; exact abs_add_le _ _
    have hs1 : |‖cn1.vel₁‖ ^ 2 - ‖cn.vel₂‖ ^ 2| ≤
        4 * (Real.sqrt (zkV₁ r cosNeg) + 2) * (zkCη r cosNeg ^ n * (-c₀.eta₂)) :=
      (hcn1_eq ▸ hdrift1_step).trans (mul_le_mul_of_nonneg_left hpow_n (by positivity))
    linarith [hn.abs_vel₂_drift_le]
  have hdrift2 : |‖cn1.vel₂‖ ^ 2 - (if Even (n + 1) then ‖c₀.vel₂‖ ^ 2 else ‖c₀.vel₁‖ ^ 2)| ≤
      4 * (Real.sqrt (zkV₁ r cosNeg) + 2) *
        (∑ k ∈ Finset.range (n + 1), zkCη r cosNeg ^ k) * (-c₀.eta₂) := by
    have hpar : (if Even (n + 1) then ‖c₀.vel₂‖ ^ 2 else ‖c₀.vel₁‖ ^ 2) =
        (if Even n then ‖c₀.vel₁‖ ^ 2 else ‖c₀.vel₂‖ ^ 2) := by
      by_cases he : Even n <;> simp [heven_succ, he]
    rw [hpar, Finset.sum_range_succ]
    have htri : |‖cn1.vel₂‖ ^ 2 - (if Even n then ‖c₀.vel₁‖ ^ 2 else ‖c₀.vel₂‖ ^ 2)| ≤
        |‖cn1.vel₂‖ ^ 2 - ‖cn.vel₁‖ ^ 2| +
          |‖cn.vel₁‖ ^ 2 - (if Even n then ‖c₀.vel₁‖ ^ 2 else ‖c₀.vel₂‖ ^ 2)| := by
      have heq : ‖cn1.vel₂‖ ^ 2 - (if Even n then ‖c₀.vel₁‖ ^ 2 else ‖c₀.vel₂‖ ^ 2) =
          (‖cn1.vel₂‖ ^ 2 - ‖cn.vel₁‖ ^ 2) +
            (‖cn.vel₁‖ ^ 2 - (if Even n then ‖c₀.vel₁‖ ^ 2 else ‖c₀.vel₂‖ ^ 2)) := by ring
      rw [heq]; exact abs_add_le _ _
    have hs2 : |‖cn1.vel₂‖ ^ 2 - ‖cn.vel₁‖ ^ 2| ≤
        4 * (Real.sqrt (zkV₁ r cosNeg) + 2) * (zkCη r cosNeg ^ n * (-c₀.eta₂)) :=
      (hcn1_eq ▸ hdrift2_step).trans (mul_le_mul_of_nonneg_left hpow_n (by positivity))
    linarith [hn.abs_vel₁_drift_le]
  have hdr_third : 4 * (Real.sqrt (zkV₁ r cosNeg) + 2) *
      (∑ k ∈ Finset.range (n + 1), zkCη r cosNeg ^ k) * (-c₀.eta₂) ≤
      (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 := by
    have h1mc : 0 < 1 - zkCη r cosNeg := sub_pos.mpr hcη1
    have hden : 0 < Real.sqrt (zkV₁ r cosNeg) + 2 := by positivity
    have hsum := sum_geom_le_one_div hcη0.le hcη1 (n + 1)
    have hη5 := hinit.neg_eta₂_le.trans zkEtaBar_le_5
    calc 4 * (Real.sqrt (zkV₁ r cosNeg) + 2) *
            (∑ k ∈ Finset.range (n + 1), zkCη r cosNeg ^ k) * (-c₀.eta₂)
        ≤ 4 * (Real.sqrt (zkV₁ r cosNeg) + 2) * (1 / (1 - zkCη r cosNeg)) *
            ((1 - zkCη r cosNeg) * (zkV₁ r cosNeg - zkV₀ r cosNeg) /
              (12 * (Real.sqrt (zkV₁ r cosNeg) + 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity)) hη5
            (by linarith [hinit.eta₂_neg]) (by positivity)
      _ = (zkV₁ r cosNeg - zkV₀ r cosNeg) / 3 := by
          field_simp [h1mc.ne', hden.ne']; ring
  have hv1_bounds : zkV₀ r cosNeg ≤ ‖cn1.vel₁‖ ^ 2 ∧ ‖cn1.vel₁‖ ^ 2 ≤ zkV₁ r cosNeg := by
    have habs := abs_le.mp (hdrift1.trans hdr_third)
    by_cases he : Even (n + 1) <;> simp only [he, ↓reduceIte] at habs
    · exact ⟨by linarith [hinit.vel₁_sq_ge], by linarith [hinit.vel₁_sq_le]⟩
    · exact ⟨by linarith [hinit.vel₂_sq_ge], by linarith [hinit.vel₂_sq_le]⟩
  have hv2_bounds : zkV₀ r cosNeg ≤ ‖cn1.vel₂‖ ^ 2 ∧ ‖cn1.vel₂‖ ^ 2 ≤ zkV₁ r cosNeg := by
    have habs := abs_le.mp (hdrift2.trans hdr_third)
    by_cases he : Even (n + 1) <;> simp only [he, ↓reduceIte] at habs
    · exact ⟨by linarith [hinit.vel₂_sq_ge], by linarith [hinit.vel₂_sq_le]⟩
    · exact ⟨by linarith [hinit.vel₁_sq_ge], by linarith [hinit.vel₁_sq_le]⟩
  have hζ1_step : cn1.zkParam ≤ (1 - zkH₅ r cosNeg / 4) * cn.zkParam := by
    rw [hcn1_eq]
    exact zkParam_step_le hr0 hr1 hcos0 hcos1 hnext hn.sep_le hn.zkParam_le
      hn.vel₁_sq_le hn.vel₂_sq_ge (hcn1_eq ▸ hv2_bounds.2) hn.abs_ratio_x_le
      (hcn1_eq ▸ hn.abs_ratio_y_le)
  have hζ1 : cn1.zkParam ≤ zkZetaBar r cosNeg := by
    calc cn1.zkParam ≤ (1 - zkH₅ r cosNeg / 4) * cn.zkParam := hζ1_step
      _ ≤ 1 * zkZetaBar r cosNeg :=
          mul_le_mul (by linarith [zkH₅_pos hr0 hr1 hcos0]) hn.zkParam_le
            (CollisionState.zkParam_nonneg hnext.sep_pos.le) zero_le_one
      _ = zkZetaBar r cosNeg := one_mul _
  have hnext1 : cn1.IsNextCollision02 :=
    ⟨hadm1, heta1_pos1, heta2_neg1, hζ1.trans_lt zkZetaBar_lt_one⟩
  have hdt_nn : 0 ≤ zkDeltaTheta r cosNeg δθ := by
    linarith [abs_nonneg ((-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg), hinit.abs_cos_sub_le]
  have hcos1_nn : 0 ≤ -⟪cn1.ω₁, cn1.ω₂⟫ := by
    have h1 : |(-⟪cn1.ω₁, cn1.ω₂⟫) - cosNeg| ≤ zkDeltaTheta r cosNeg δθ := by
      linarith [hn.abs_cos_succ_sub_le, cos_telescopic_bound_le hr0 hr1 hcos0 hcos1 hinit n]
    exact neg_inner_nonneg_of_abs_sub_le hr0 hcos0 h1
  have hcos2_step : |(-⟪(zkStateSeq r c₀ (n + 2)).ω₁, (zkStateSeq r c₀ (n + 2)).ω₂⟫) - cosNeg| ≤
      |(-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg| + c₀.sep +
        (14 * (∑ k ∈ Finset.range (n + 1), zkCη r cosNeg ^ k) + 11 * zkCη r cosNeg ^ (n + 1)) *
          (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-c₀.eta₂) := by
    have hstep := abs_inner_ω_step_le hr0 hr1 hcos0 hnext1
      (hsep1'.trans zkSepBar_lt_one.le) (hη_bar_all (n + 1) le_rfl)
      hv1_bounds.2 hv2_bounds.1 hv2_bounds.2
    have hcn2 : zkStateSeq r c₀ (n + 2) = zkStep r cn1 := zkStateSeq_succ r c₀ (n + 1)
    rw [hcn2, Finset.sum_range_succ]
    have htri : |(-⟪(zkStep r cn1).ω₁, (zkStep r cn1).ω₂⟫) - cosNeg| ≤
        |(-⟪cn1.ω₁, cn1.ω₂⟫) - cosNeg| +
          |(-⟪(zkStep r cn1).ω₁, (zkStep r cn1).ω₂⟫) - (-⟪cn1.ω₁, cn1.ω₂⟫)| := by
      have heq : (-⟪(zkStep r cn1).ω₁, (zkStep r cn1).ω₂⟫) - cosNeg =
          ((-⟪cn1.ω₁, cn1.ω₂⟫) - cosNeg) +
            ((-⟪(zkStep r cn1).ω₁, (zkStep r cn1).ω₂⟫) - (-⟪cn1.ω₁, cn1.ω₂⟫)) := by ring
      rw [heq]; exact abs_add_le _ _
    have hd1_le : cn1.sep ≤
        3 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (zkCη r cosNeg ^ n * (-c₀.eta₂)) := by
      rw [hcn1_eq, zkStep_sep]
      exact hd1_three.trans (mul_le_mul_of_nonneg_left hpow_n (by positivity))
    have h11_le : 11 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) * (-cn1.eta₂) ≤
        11 * (Real.sqrt (zkV₁ r cosNeg) / zkV₀ r cosNeg) *
          (zkCη r cosNeg ^ (n + 1) * (-c₀.eta₂)) :=
      mul_le_mul_of_nonneg_left hpow_n1 (by positivity)
    linarith [hn.abs_cos_succ_sub_le]
  have hx1_strong : |cn1.eta₁ / (-cn1.eta₂) - zkPhiMinus r cosNeg| ≤
      (1 - zkH₄ r cosNeg / 2) * zkDeltaX r cosNeg := by
    rw [hcn1_eq]
    exact ratio_x_step_le hr0 hr1 hcos0 hnext hn.sep_le hn.zkParam_le
      (hcn1_eq ▸ hn.abs_ratio_y_le)
  have hx1_le : |cn1.eta₁ / (-cn1.eta₂) - zkPhiMinus r cosNeg| ≤ zkDeltaX r cosNeg :=
    hx1_strong.trans (by nlinarith [zkH₄_pos hr0 hr1 hcos0, zkDeltaX_pos hr0 hr1 hcos0 hcos1])
  have hcos2_dt : |(-⟪(zkStep r cn1).ω₁, (zkStep r cn1).ω₂⟫) - cosNeg| ≤
      zkDeltaTheta r cosNeg δθ := by
    have hcn2 : zkStateSeq r c₀ (n + 2) = zkStep r cn1 := zkStateSeq_succ r c₀ (n + 1)
    linarith [hcn2 ▸ hcos2_step, cos_telescopic_bound_le hr0 hr1 hcos0 hcos1 hinit (n + 1)]
  rw [zkStepInv_def]
  refine ⟨hadm1, hsep1', heta1_pos1, heta2_neg1, hη_bar_all, hstep_all, hζ1,
    fun s hs ↦ sep12_gt_one_of_bounds hr0 hr1 hcos0 hnext1 hsep1' (hη_bar_all (n + 1) le_rfl)
      hv1_bounds.2 hv2_bounds.1 hv2_bounds.2 hcos1_nn hs,
    hv1_bounds.1, hv1_bounds.2, hv2_bounds.1, hv2_bounds.2, hdrift1, hdrift2, hcos2_step,
    hx1_le, ?_⟩
  have hcn2 : zkStateSeq r c₀ (n + 2) = zkStep r cn1 := zkStateSeq_succ r c₀ (n + 1)
  rw [hcn2]
  exact ratio_y_le_of_ratio_x hr0 hr1 hcos0 hcos1 hnext1 hsep1' hζ1
    (hη_bar_all (n + 1) le_rfl) hv1_bounds.2 hv2_bounds.1 hcos2_dt hx1_strong

/-- Full discrete Zhou–Kadanoff bootstrap invariant for all `n : ℕ`. -/
theorem ZKStepInv_forall (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    ZKStepInv r cosNeg δθ c₀ n := by
  induction n with
  | zero => exact ZKStepInv_zero hr0 hr1 hcos0 hcos1 hinit
  | succ n ih => exact ZKStepInv_succ hr0 hr1 hcos0 hcos1 hinit ih

/-- Every iterate `zkStateSeq r c₀ n` satisfies `IsNextCollision02`. -/
theorem zkStateSeq_isNextCollision02 (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    (zkStateSeq r c₀ n).IsNextCollision02 :=
  (ZKStepInv_forall hr0 hr1 hcos0 hcos1 hinit n).isNextCollision02

/-- Exponential contraction `-(zkStateSeq r c₀ n).eta₂ ≤ zkCη r cosNeg ^ n * (-c₀.eta₂)` of the
approaching normal speed along the discrete orbit. -/
theorem neg_eta₂_zkStateSeq_le_pow (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    -(zkStateSeq r c₀ n).eta₂ ≤ zkCη r cosNeg ^ n * (-c₀.eta₂) :=
  neg_eta₂_le_pow_of_step hr0 hr1 hcos0
    fun _ hk ↦ (ZKStepInv_forall hr0 hr1 hcos0 hcos1 hinit n).neg_eta₂_step_le hk

/-- One-step contraction `(zkStateSeq r c₀ (n + 1)).zkParam ≤ (1 - zkH₅ / 4) *
(zkStateSeq r c₀ n).zkParam` of the Zhou–Kadanoff parameter. -/
theorem zkParam_zkStateSeq_succ_le (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    (zkStateSeq r c₀ (n + 1)).zkParam ≤
      (1 - zkH₅ r cosNeg / 4) * (zkStateSeq r c₀ n).zkParam := by
  have hn := ZKStepInv_forall hr0 hr1 hcos0 hcos1 hinit n
  have hn1 := ZKStepInv_forall hr0 hr1 hcos0 hcos1 hinit (n + 1)
  rw [zkStateSeq_succ]
  exact zkParam_step_le hr0 hr1 hcos0 hcos1 hn.isNextCollision02 hn.sep_le hn.zkParam_le
    hn.vel₁_sq_le hn.vel₂_sq_ge (zkStateSeq_succ r c₀ n ▸ hn1.vel₂_sq_le)
    hn.abs_ratio_x_le (zkStateSeq_succ r c₀ n ▸ hn.abs_ratio_y_le)

/-- Exponential contraction `(zkStateSeq r c₀ n).zkParam ≤ (1 - zkH₅ / 4) ^ n * c₀.zkParam` of
the Zhou–Kadanoff parameter. -/
theorem zkParam_zkStateSeq_le_pow (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    (zkStateSeq r c₀ n).zkParam ≤ (1 - zkH₅ r cosNeg / 4) ^ n * c₀.zkParam := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh5 : zkH₅ r cosNeg < 1 / 2 := zkH₅_lt_half hr0 hr1 hcos0
    calc (zkStateSeq r c₀ (n + 1)).zkParam
        ≤ (1 - zkH₅ r cosNeg / 4) * (zkStateSeq r c₀ n).zkParam :=
          zkParam_zkStateSeq_succ_le hr0 hr1 hcos0 hcos1 hinit n
      _ ≤ (1 - zkH₅ r cosNeg / 4) * ((1 - zkH₅ r cosNeg / 4) ^ n * c₀.zkParam) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - zkH₅ r cosNeg / 4) ^ (n + 1) * c₀.zkParam := by rw [pow_succ']; ring

/-- Uniform angle stability `|(-⟪ω_{1,n}, ω_{2,n}⟫) - cosNeg| ≤ zkDeltaTheta r cosNeg δθ` along
the discrete orbit. -/
theorem abs_neg_inner_ω_zkStateSeq_sub_le (hr0 : 0 < r) (hr1 : r < 9 - 4 * Real.sqrt 5)
    (hcos0 : 2 * r ^ (1 / 3 : ℝ) * (1 + r ^ (1 / 3 : ℝ)) / (1 + r) < cosNeg)
    (hcos1 : cosNeg ≤ 1) (hinit : ZKInitCond r cosNeg δθ c₀) (n : ℕ) :
    |(-⟪(zkStateSeq r c₀ n).ω₁, (zkStateSeq r c₀ n).ω₂⟫) - cosNeg| ≤
      zkDeltaTheta r cosNeg δθ := by
  have hdt_nn : 0 ≤ zkDeltaTheta r cosNeg δθ := by
    linarith [abs_nonneg ((-⟪c₀.ω₁, c₀.ω₂⟫) - cosNeg), hinit.abs_cos_sub_le]
  cases n with
  | zero => rw [zkStateSeq_zero]; linarith [hinit.abs_cos_sub_le]
  | succ m =>
    have hm := (ZKStepInv_forall hr0 hr1 hcos0 hcos1 hinit m).abs_cos_succ_sub_le
    linarith [cos_telescopic_bound_le hr0 hr1 hcos0 hcos1 hinit m]

end BootstrapInduction

end Papers.arxiv_2402_13803
