module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinedu Eleh, Masuzyo Mwanza, Ekene
   Aguegboh, Hans-Werner van Wyk, "GeoAdaLer: Geometric Insights into Adaptive Stochastic
   Gradient Descent Algorithms", arXiv:2405.16255 (v2), https://arxiv.org/abs/2405.16255.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LiminfLimsup
public import Papers.arxiv_2405_16255.StochasticBasic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Online Convex Optimization Regret Bounds, Corollaries, and 2D Witnesses

This module builds on `Papers.arxiv_2405_16255.StochasticBasic` to formalize the main online
regret guarantees, asymptotic average regret corollaries, and moving 2D intended-domain witnesses
from Section 5.2 and Appendix C of Chinedu Eleh, Masuzyo Mwanza, Ekene Aguegboh, and Hans-Werner
van Wyk, *"GeoAdaLer: Geometric Insights into Adaptive Stochastic Gradient Descent Algorithms"*
(`arXiv:2405.16255v2`), under standard Lean axioms. The companion concrete counterexamples live in
`Papers.arxiv_2405_16255.StochasticCounterexamples`.

## Main declarations

* `Papers.arxiv_2405_16255.geoRegretBound`, `geoRegretBoundGamma`, `geoRegretBoundSq`:
  the Equation (11) cumulative regret bound (`γ = 1`), the `γ`-explicit bound, and its `G²` variant.
* `Papers.arxiv_2405_16255.onlineRegret_le_geoRegretBoundGamma`,
  `onlineRegret_le_geoRegretBoundSq`, `onlineRegret_le_geoRegretBound`,
  `onlineRegret_le_geoRegretBoundGamma_pow`, `onlineRegret_le_geoRegretBound_pow`,
  `onlineRegret_geoAdaMax_le_geoRegretBoundGamma`,
  `onlineRegret_geoAdaMax_le_geoRegretBoundGamma_of_mono`,
  `onlineRegret_geoAdaMax_le_geoRegretBoundGamma_of_nonexpansive`: `O(√T)` regret bounds
  (Section 5.2, Theorem 4) for `GeoAdaLer` under `betaSchedule` (`β λ^{t-1}`) and
  `betaSchedulePow` (`β λ^t`), plus `GeoAdaMax` (`β = 0` and `β ∈ [0, 1)`).
* `Papers.arxiv_2405_16255.tendsto_geoRegretBoundGamma_div_atTop`,
  `tendsto_geoRegretBound_div_atTop`, `limsup_ereal_regret_div_le_zero`,
  `limsup_regret_div_le_zero`, `corollary_limsup_onlineRegret_div_le_zero`,
  `corollary_limsup_onlineRegret_div_le_zero_pow`,
  `corollary_limsup_ereal_onlineRegret_div_le_zero`,
  `isBoundedUnder_ge_onlineRegret_div_of_grad_le`, `bddBelow_limsup_set_of_grad_le`,
  `corollary_limsup_onlineRegret_geoAdaMax_div_le_zero`: Section 5.2 Corollary 1 (`limsup ≤ 0`),
  its `EReal` counterpart, and lower-bound guards preventing totalized `ℝ`-`limsup` degeneracy.
* `Papers.arxiv_2405_16255.benchmarkIter2D`, `benchmarkIter2D_regret_le`,
  `benchmarkBetaIter2D`, `benchmarkBetaMom2D`, `benchmarkBetaIter2D_regret_le`,
  `benchmarkBetaIter2D_limsup_le_zero`: moving 2D intended-domain trajectories on
  `EuclideanSpace ℝ (Fin 2)` jointly inhabiting all Theorem 4 and Corollary 1 hypotheses for both
  `β = 0` and `β = 1 / 4 > 0`.

## Source correspondence

* Section 5.2, Theorem 4 (Equation (11)) and Appendix C: `geoRegretBound`, `geoRegretBoundGamma`,
  `geoRegretBoundSq`, `onlineRegret_le_geoRegretBoundGamma`, `onlineRegret_le_geoRegretBoundSq`,
  `onlineRegret_le_geoRegretBound`, `onlineRegret_le_geoRegretBoundGamma_pow`,
  `onlineRegret_le_geoRegretBound_pow`, `onlineRegret_geoAdaMax_le_geoRegretBoundGamma`,
  `onlineRegret_geoAdaMax_le_geoRegretBoundGamma_of_mono`,
  `onlineRegret_geoAdaMax_le_geoRegretBoundGamma_of_nonexpansive`.
* Section 5.2, Corollary 1: `tendsto_geoRegretBoundGamma_div_atTop`,
  `tendsto_geoRegretBound_div_atTop`, `limsup_ereal_regret_div_le_zero`,
  `limsup_regret_div_le_zero`, `corollary_limsup_onlineRegret_div_le_zero`,
  `corollary_limsup_ereal_onlineRegret_div_le_zero`,
  `isBoundedUnder_ge_onlineRegret_div_of_grad_le`, `bddBelow_limsup_set_of_grad_le`,
  `corollary_limsup_onlineRegret_geoAdaMax_div_le_zero`.

## Formalization notes

See `Papers/arxiv_2405_16255/README.md` (`## Formalization Notes` and `## Refuted Key Results`) and
`Papers.arxiv_2405_16255.StochasticCounterexamples` for full details and concrete counterexamples
for the `γ = 1` specialization in Theorem 4, the non-expansive step-progress condition in
Appendix C line 912, and the intermediate Appendix C lines 938 & 957 monotonicity discrepancy.
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology InnerProductSpace BigOperators

namespace Papers.arxiv_2405_16255

variable {E : Type*}

/-! ### Section 5.2 & Appendix C: Theorem 4 Regret Bounds and GeoAdaMax Regret -/

/-- Cumulative regret bound formula from Equation (11) of Theorem 4 (`γ = 1` specialization):
`(D² √(G² + 1) √T + G (2 √T - 1)) / (2 (1 - β)) + D G β (1 - λ^T) / ((1 - β) (1 - λ))`. -/
@[expose] def geoRegretBound (D G β lam : ℝ) (T : ℕ) : ℝ :=
  (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) +
      G * (2 * Real.sqrt (T : ℝ) - 1)) / (2 * (1 - β)) +
    D * G * β * (1 - lam ^ T) / ((1 - β) * (1 - lam))

theorem geoRegretBound_def (D G β lam : ℝ) (T : ℕ) :
    geoRegretBound D G β lam T =
      (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) +
          G * (2 * Real.sqrt (T : ℝ) - 1)) / (2 * (1 - β)) +
        D * G * β * (1 - lam ^ T) / ((1 - β) * (1 - lam)) :=
  rfl

/-- `γ`-explicit cumulative regret bound for `GeoAdaLer` under stepsize `γ_t = γ / √t`:
`(D² √(G² + 1) √T / γ + γ G (2 √T - 1)) / (2 (1 - β)) + D G β (1 - λ^T) / ((1 - β) (1 - λ))`. -/
@[expose] def geoRegretBoundGamma (D G γ β lam : ℝ) (T : ℕ) : ℝ :=
  (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) / γ +
      γ * G * (2 * Real.sqrt (T : ℝ) - 1)) / (2 * (1 - β)) +
    D * G * β * (1 - lam ^ T) / ((1 - β) * (1 - lam))

theorem geoRegretBoundGamma_def (D G γ β lam : ℝ) (T : ℕ) :
    geoRegretBoundGamma D G γ β lam T =
      (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) / γ +
          γ * G * (2 * Real.sqrt (T : ℝ) - 1)) / (2 * (1 - β)) +
        D * G * β * (1 - lam ^ T) / ((1 - β) * (1 - lam)) :=
  rfl

/-- At `γ = 1` (`γ_t = 1 / √t`), `geoRegretBoundGamma` equals `geoRegretBound`. -/
@[simp, grind =]
theorem geoRegretBoundGamma_one (D G β lam : ℝ) (T : ℕ) :
    geoRegretBoundGamma D G 1 β lam T = geoRegretBound D G β lam T := by
  simp [geoRegretBoundGamma, geoRegretBound]

/-- Squared-gradient `G²` cumulative regret bound from Appendix C (`main.tex:924`):
`(D² √(G² + 1) √T / γ + γ G² (2 √T - 1)) / (2 (1 - β)) + D G β (1 - λ^T) / ((1 - β) (1 - λ))`.
-/
@[expose] def geoRegretBoundSq (D G γ β lam : ℝ) (T : ℕ) : ℝ :=
  (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) / γ +
      γ * G ^ 2 * (2 * Real.sqrt (T : ℝ) - 1)) / (2 * (1 - β)) +
    D * G * β * (1 - lam ^ T) / ((1 - β) * (1 - lam))

theorem geoRegretBoundSq_def (D G γ β lam : ℝ) (T : ℕ) :
    geoRegretBoundSq D G γ β lam T =
      (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) / γ +
          γ * G ^ 2 * (2 * Real.sqrt (T : ℝ) - 1)) / (2 * (1 - β)) +
        D * G * β * (1 - lam ^ T) / ((1 - β) * (1 - lam)) :=
  rfl

section RegretTheorems

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem norm_momentum_le_of_emaStep_seq {f : ℕ → E → ℝ} {x m : ℕ → E}
    {βseq : ℕ → ℝ} {G : ℝ} {T : ℕ}
    (hβ0 : ∀ t ∈ Finset.Icc 1 T, 0 ≤ βseq t)
    (hβ1 : ∀ t ∈ Finset.Icc 1 T, βseq t ≤ 1)
    (hgrad : ∀ t ∈ Finset.Icc 1 T, ‖gradient (f t) (x t)‖ ≤ G) (hm0 : ‖m 0‖ ≤ G)
    (hm : ∀ t ∈ Finset.Icc 1 T,
      m t = emaStep (βseq t) (m (t - 1)) (gradient (f t) (x t))) :
    ∀ t ≤ T, ‖m t‖ ≤ G := by
  intro t
  induction t with
  | zero => intro _; exact hm0
  | succ t ih =>
    intro ht
    have hmem : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.le_add_left 1 t, ht⟩
    rw [hm (t + 1) hmem, Nat.add_sub_cancel]
    exact norm_emaStep_le G (hβ0 (t + 1) hmem) (hβ1 (t + 1) hmem)
      (ih (Nat.le_of_succ_le ht)) (hgrad (t + 1) hmem)

private theorem onlineRegret_le_schedule_aux
    {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E} {βseq : ℕ → ℝ} {D G γ β lam : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : 0 ≤ D) (hG : 0 ≤ G) (hγ : 0 < γ) (hβ_lt : β < 1)
    (hβ0 : ∀ t ∈ Finset.Icc 1 T, 0 ≤ βseq t) (hβ_le : ∀ t ∈ Finset.Icc 1 T, βseq t ≤ β)
    (hβ_sum : ∑ t ∈ Finset.Icc 1 T, βseq t / (1 - βseq t) ≤
      β * (1 - lam ^ T) / ((1 - β) * (1 - lam)))
    (hconv : ∀ t ∈ Finset.Icc 1 T, IsFirstOrderConvex (f t))
    (hgrad : ∀ t ∈ Finset.Icc 1 T, ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t ∈ Finset.Icc 1 T, ‖x t - x_star‖ ≤ D) (hm0 : ‖m 0‖ ≤ G)
    (hm : ∀ t ∈ Finset.Icc 1 T,
      m t = emaStep (βseq t) (m (t - 1)) (gradient (f t) (x t)))
    (hstep : ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) = geoAdaLerParamStep (gammaSchedule γ t) (x t) (m t))
    (h_prog : ∀ t ∈ Finset.Icc 1 T, ‖x (t + 1) - x_star‖ ≤ ‖x t - x_star‖)
    {C : ℝ} (hC : 0 ≤ C)
    (h_third : ∀ m_t : E, ‖m_t‖ ≤ G → ‖m_t‖ ^ 2 / Real.sqrt (‖m_t‖ ^ 2 + 1) ≤ C) :
    onlineRegret f x x_star T ≤
      (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) / γ +
          γ * C * (2 * Real.sqrt (T : ℝ) - 1)) / (2 * (1 - β)) +
        D * G * β * (1 - lam ^ T) / ((1 - β) * (1 - lam)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ_lt
  have hβ1 : ∀ t ∈ Finset.Icc 1 T, βseq t ≤ 1 := fun t ht ↦ (hβ_le t ht).trans hβ_lt.le
  have hm_norm := norm_momentum_le_of_emaStep_seq hβ0 hβ1 hgrad hm0 hm
  have hγ_pos : ∀ t ∈ Finset.Icc 1 T, 0 < gammaSchedule γ t :=
    fun t ht ↦ gammaSchedule_pos hγ (Finset.mem_Icc.mp ht).1
  have hγ_anti : ∀ t ∈ Finset.Icc 2 T, gammaSchedule γ t ≤ gammaSchedule γ (t - 1) :=
    fun t ht ↦ gammaSchedule_anti hγ.le (by have := (Finset.mem_Icc.mp ht).1; omega)
      (Nat.sub_le t 1)
  have h_step : ∀ t ∈ Finset.Icc 1 T,
      ⟪gradient (f t) (x t), x t - x_star⟫_ℝ ≤
        (Real.sqrt (G ^ 2 + 1) / (2 * (1 - β))) *
            ((1 / gammaSchedule γ t) * (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2)) +
          D * G * (βseq t / (1 - βseq t)) +
          (γ * C / (2 * (1 - β))) * (1 / Real.sqrt (t : ℝ)) := by
    intro t ht
    have ht_icc := Finset.mem_Icc.mp ht
    have hγt : 0 < gammaSchedule γ t := hγ_pos t ht
    have hβt0 : 0 ≤ βseq t := hβ0 t ht
    have hβt_le : βseq t ≤ β := hβ_le t ht
    have hβt1 : βseq t < 1 := hβt_le.trans_lt hβ_lt
    have h1βt : 0 < 1 - βseq t := sub_pos.mpr hβt1
    have hmt : ‖m t‖ ≤ G := hm_norm t ht_icc.2
    have hmprev : ‖m (t - 1)‖ ≤ G := hm_norm (t - 1) (Nat.le_trans (Nat.sub_le t 1) ht_icc.2)
    have h_one := inner_grad_sub_le_one_step_aux C hγt hβt0 hβt1
      (x t) x_star (m (t - 1)) (gradient (f t) (x t))
      (by rw [← hm t ht]; exact h_third (m t) hmt)
    rw [← hm t ht, ← hstep t ht] at h_one
    have hdiff_nonneg : 0 ≤ ‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h_prog t ht) 2)
    have h_sqrt_le : Real.sqrt (‖m t‖ ^ 2 + 1) ≤ Real.sqrt (G ^ 2 + 1) :=
      Real.sqrt_le_sqrt (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) hmt 2) 1)
    have h_sub_β : 1 - β ≤ 1 - βseq t := sub_le_sub_left hβt_le 1
    have h_term1 :
        (Real.sqrt (‖m t‖ ^ 2 + 1) / (2 * gammaSchedule γ t * (1 - βseq t))) *
            (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2) ≤
          (Real.sqrt (G ^ 2 + 1) / (2 * (1 - β))) *
            ((1 / gammaSchedule γ t) * (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2)) := by
      have h_den : 2 * gammaSchedule γ t * (1 - β) ≤ 2 * gammaSchedule γ t * (1 - βseq t) :=
        mul_le_mul_of_nonneg_left h_sub_β (by positivity)
      have h_div := div_le_div₀ (Real.sqrt_nonneg _) h_sqrt_le (by positivity) h_den
      have h_id : Real.sqrt (G ^ 2 + 1) / (2 * gammaSchedule γ t * (1 - β)) =
          (Real.sqrt (G ^ 2 + 1) / (2 * (1 - β))) * (1 / gammaSchedule γ t) := by
        rw [mul_right_comm 2 (gammaSchedule γ t) (1 - β), ← div_div, div_eq_mul_one_div]
      rw [h_id] at h_div
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_div hdiff_nonneg
    have h_term2 :
        (βseq t / (1 - βseq t)) * (‖m (t - 1)‖ * ‖x t - x_star‖) ≤
          D * G * (βseq t / (1 - βseq t)) := by
      have hprod := mul_le_mul hmprev (hdist t ht) (norm_nonneg _) hG
      linarith [mul_le_mul_of_nonneg_left hprod (div_nonneg hβt0 h1βt.le)]
    have h_term3 : (gammaSchedule γ t / (2 * (1 - βseq t))) * C ≤
        (γ * C / (2 * (1 - β))) * (1 / Real.sqrt (t : ℝ)) := by
      have h_lr_div : gammaSchedule γ t / (2 * (1 - βseq t)) ≤
          gammaSchedule γ t / (2 * (1 - β)) :=
        div_le_div_of_nonneg_left hγt.le (by positivity)
          (mul_le_mul_of_nonneg_left h_sub_β zero_le_two)
      have h_mul := mul_le_mul_of_nonneg_right h_lr_div hC
      have h_id : (gammaSchedule γ t / (2 * (1 - β))) * C =
          (γ * C / (2 * (1 - β))) * (1 / Real.sqrt (t : ℝ)) := by
        rw [gammaSchedule_def, div_eq_mul_one_div γ]
        ring
      rwa [h_id] at h_mul
    linarith
  have h_tele := sum_inv_gamma_mul_norm_sq_sub_le hT hγ_pos hγ_anti hdist
  have h_sqrt_sum := sum_inv_sqrt_le_two_mul_sqrt_sub_one hT
  have h_tele_eval : D ^ 2 / gammaSchedule γ T = D ^ 2 * Real.sqrt (T : ℝ) / γ := by
    rw [gammaSchedule_def, div_div_eq_mul_div]
  calc
    onlineRegret f x x_star T ≤
        ∑ t ∈ Finset.Icc 1 T, ⟪gradient (f t) (x t), x t - x_star⟫_ℝ :=
      onlineRegret_le_sum_inner hconv
    _ ≤ (Real.sqrt (G ^ 2 + 1) / (2 * (1 - β))) *
          (∑ t ∈ Finset.Icc 1 T,
            (1 / gammaSchedule γ t) * (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2)) +
        D * G * (∑ t ∈ Finset.Icc 1 T, βseq t / (1 - βseq t)) +
        (γ * C / (2 * (1 - β))) * (∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ))) := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using Finset.sum_le_sum h_step
    _ ≤ (Real.sqrt (G ^ 2 + 1) / (2 * (1 - β))) * (D ^ 2 / gammaSchedule γ T) +
        D * G * (β * (1 - lam ^ T) / ((1 - β) * (1 - lam))) +
        (γ * C / (2 * (1 - β))) * (2 * Real.sqrt (T : ℝ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_left h_tele
        (by positivity : 0 ≤ Real.sqrt (G ^ 2 + 1) / (2 * (1 - β)))
      have h2 := mul_le_mul_of_nonneg_left hβ_sum (mul_nonneg hD hG)
      have h3 := mul_le_mul_of_nonneg_left h_sqrt_sum
        (div_nonneg (mul_nonneg hγ.le hC) (by positivity : 0 ≤ 2 * (1 - β)))
      linarith
    _ = (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) / γ +
          γ * C * (2 * Real.sqrt (T : ℝ) - 1)) / (2 * (1 - β)) +
        D * G * β * (1 - lam ^ T) / ((1 - β) * (1 - lam)) := by
      rw [h_tele_eval]
      ring

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem div_sqrt_add_one_le_of_le (G : ℝ) {m_t : E} (hm : ‖m_t‖ ≤ G) :
    ‖m_t‖ ^ 2 / Real.sqrt (‖m_t‖ ^ 2 + 1) ≤ G := by
  calc
    ‖m_t‖ ^ 2 / Real.sqrt (‖m_t‖ ^ 2 + 1) = ‖m_t‖ * geoAnnealingFactor m_t := by
      rw [geoAnnealingFactor_def, sq, mul_div_assoc]
    _ ≤ ‖m_t‖ * 1 := mul_le_mul_of_nonneg_left (geoAnnealingFactor_le_one m_t) (norm_nonneg m_t)
    _ = ‖m_t‖ := mul_one _
    _ ≤ G := hm

/-- **GeoAdaLer Online Regret Theorem (General `γ > 0`, `betaSchedule` `β λ^{t-1}`)**
(Section 5.2, Theorem 4): under the standing online convex optimization assumptions and
non-expansive step progress `‖x_{t+1} - x^*‖ ≤ ‖x_t - x^*‖`,
`onlineRegret f x x_star T ≤ geoRegretBoundGamma D G γ β lam T`. -/
theorem onlineRegret_le_geoRegretBoundGamma
    {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E} {D G γ β lam : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : 0 ≤ D) (hG : 0 ≤ G) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hconv : ∀ t ∈ Finset.Icc 1 T, IsFirstOrderConvex (f t))
    (hgrad : ∀ t ∈ Finset.Icc 1 T, ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t ∈ Finset.Icc 1 T, ‖x t - x_star‖ ≤ D) (hm0 : ‖m 0‖ ≤ G)
    (hm : ∀ t ∈ Finset.Icc 1 T,
      m t = emaStep (betaSchedule β lam t) (m (t - 1)) (gradient (f t) (x t)))
    (hstep : ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) = geoAdaLerParamStep (gammaSchedule γ t) (x t) (m t))
    (h_prog : ∀ t ∈ Finset.Icc 1 T, ‖x (t + 1) - x_star‖ ≤ ‖x t - x_star‖) :
    onlineRegret f x x_star T ≤ geoRegretBoundGamma D G γ β lam T :=
  onlineRegret_le_schedule_aux hT hD hG hγ hβ1
    (fun t _ ↦ betaSchedule_nonneg hβ0 hlam0.le t)
    (fun t _ ↦ betaSchedule_le_beta hβ0 hlam0.le hlam1.le t)
    (sum_betaSchedule_div_one_sub_le hβ0 hβ1 hlam0 hlam1 T)
    hconv hgrad hdist hm0 hm hstep h_prog hG (fun _ ↦ div_sqrt_add_one_le_of_le G)

/-- **GeoAdaLer Online Regret Theorem (Squared-Gradient `G²` Variant, Appendix C line 924)**:
under the standing assumptions and non-expansive step progress,
`onlineRegret f x x_star T ≤ geoRegretBoundSq D G γ β lam T`. -/
theorem onlineRegret_le_geoRegretBoundSq
    {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E} {D G γ β lam : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : 0 ≤ D) (hG : 0 ≤ G) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hconv : ∀ t ∈ Finset.Icc 1 T, IsFirstOrderConvex (f t))
    (hgrad : ∀ t ∈ Finset.Icc 1 T, ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t ∈ Finset.Icc 1 T, ‖x t - x_star‖ ≤ D) (hm0 : ‖m 0‖ ≤ G)
    (hm : ∀ t ∈ Finset.Icc 1 T,
      m t = emaStep (betaSchedule β lam t) (m (t - 1)) (gradient (f t) (x t)))
    (hstep : ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) = geoAdaLerParamStep (gammaSchedule γ t) (x t) (m t))
    (h_prog : ∀ t ∈ Finset.Icc 1 T, ‖x (t + 1) - x_star‖ ≤ ‖x t - x_star‖) :
    onlineRegret f x x_star T ≤ geoRegretBoundSq D G γ β lam T := by
  refine onlineRegret_le_schedule_aux hT hD hG hγ hβ1
    (fun t _ ↦ betaSchedule_nonneg hβ0 hlam0.le t)
    (fun t _ ↦ betaSchedule_le_beta hβ0 hlam0.le hlam1.le t)
    (sum_betaSchedule_div_one_sub_le hβ0 hβ1 hlam0 hlam1 T)
    hconv hgrad hdist hm0 hm hstep h_prog (sq_nonneg G) fun m_t hm_le ↦ ?_
  exact (div_le_self (sq_nonneg ‖m_t‖)
    (Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖m_t‖]))).trans
    (pow_le_pow_left₀ (norm_nonneg m_t) hm_le 2)

/-- **GeoAdaLer Online Regret Theorem (`γ = 1` Specialization, Equation (11))**:
for `γ = 1` (`γ_t = 1 / √t`), `onlineRegret f x x_star T ≤ geoRegretBound D G β lam T`. -/
theorem onlineRegret_le_geoRegretBound
    {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E} {D G β lam : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hconv : ∀ t ∈ Finset.Icc 1 T, IsFirstOrderConvex (f t))
    (hgrad : ∀ t ∈ Finset.Icc 1 T, ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t ∈ Finset.Icc 1 T, ‖x t - x_star‖ ≤ D) (hm0 : ‖m 0‖ ≤ G)
    (hm : ∀ t ∈ Finset.Icc 1 T,
      m t = emaStep (betaSchedule β lam t) (m (t - 1)) (gradient (f t) (x t)))
    (hstep : ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) = geoAdaLerParamStep (gammaSchedule 1 t) (x t) (m t))
    (h_prog : ∀ t ∈ Finset.Icc 1 T, ‖x (t + 1) - x_star‖ ≤ ‖x t - x_star‖) :
    onlineRegret f x x_star T ≤ geoRegretBound D G β lam T := by
  simpa using onlineRegret_le_geoRegretBoundGamma hT hD hG zero_lt_one hβ0 hβ1 hlam0 hlam1
    hconv hgrad hdist hm0 hm hstep h_prog

/-- **GeoAdaLer Online Regret Theorem (General `γ > 0`, Shifted Schedule `β̃_t = β λ^t`)**:
covers the `β_t = β λ^t` variant written directly in Theorem 4 (`main.tex:450`). -/
theorem onlineRegret_le_geoRegretBoundGamma_pow
    {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E} {D G γ β lam : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : 0 ≤ D) (hG : 0 ≤ G) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hconv : ∀ t ∈ Finset.Icc 1 T, IsFirstOrderConvex (f t))
    (hgrad : ∀ t ∈ Finset.Icc 1 T, ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t ∈ Finset.Icc 1 T, ‖x t - x_star‖ ≤ D) (hm0 : ‖m 0‖ ≤ G)
    (hm : ∀ t ∈ Finset.Icc 1 T,
      m t = emaStep (betaSchedulePow β lam t) (m (t - 1)) (gradient (f t) (x t)))
    (hstep : ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) = geoAdaLerParamStep (gammaSchedule γ t) (x t) (m t))
    (h_prog : ∀ t ∈ Finset.Icc 1 T, ‖x (t + 1) - x_star‖ ≤ ‖x t - x_star‖) :
    onlineRegret f x x_star T ≤ geoRegretBoundGamma D G γ β lam T :=
  onlineRegret_le_schedule_aux hT hD hG hγ hβ1
    (fun t _ ↦ betaSchedulePow_nonneg hβ0 hlam0.le t)
    (fun t _ ↦ betaSchedulePow_le_beta hβ0 hlam0.le hlam1.le t)
    (sum_betaSchedulePow_div_one_sub_le hβ0 hβ1 hlam0 hlam1 T)
    hconv hgrad hdist hm0 hm hstep h_prog hG (fun _ ↦ div_sqrt_add_one_le_of_le G)

/-- **GeoAdaLer Online Regret Theorem (`γ = 1`, Shifted Schedule `β̃_t = β λ^t`)**. -/
theorem onlineRegret_le_geoRegretBound_pow
    {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E} {D G β lam : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hconv : ∀ t ∈ Finset.Icc 1 T, IsFirstOrderConvex (f t))
    (hgrad : ∀ t ∈ Finset.Icc 1 T, ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t ∈ Finset.Icc 1 T, ‖x t - x_star‖ ≤ D) (hm0 : ‖m 0‖ ≤ G)
    (hm : ∀ t ∈ Finset.Icc 1 T,
      m t = emaStep (betaSchedulePow β lam t) (m (t - 1)) (gradient (f t) (x t)))
    (hstep : ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) = geoAdaLerParamStep (gammaSchedule 1 t) (x t) (m t))
    (h_prog : ∀ t ∈ Finset.Icc 1 T, ‖x (t + 1) - x_star‖ ≤ ‖x t - x_star‖) :
    onlineRegret f x x_star T ≤ geoRegretBound D G β lam T := by
  simpa using onlineRegret_le_geoRegretBoundGamma_pow hT hD hG zero_lt_one hβ0 hβ1 hlam0 hlam1
    hconv hgrad hdist hm0 hm hstep h_prog

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem geoAdaMaxU_le_sq_add_one {m : ℕ → E} {G : ℝ} {t : ℕ}
    (hm : ∀ s ≤ t, ‖m s‖ ≤ G) : geoAdaMaxU m t ≤ G ^ 2 + 1 := by
  induction t with
  | zero =>
    rw [geoAdaMaxU_zero]
    exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (hm 0 le_rfl) 2) 1
  | succ t ih =>
    rw [geoAdaMaxU_succ]
    refine max_le ?_ (ih fun s hs ↦ hm s (Nat.le_succ_of_le hs))
    exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (hm (t + 1) le_rfl) 2) 1

/-- **Unconditional GeoAdaMax Regret Theorem (`β = 0`)**: with the running-maximum denominator
`u_t = geoAdaMaxU m t`, the telescoping weight `√u_t / (2 γ_t)` is automatically non-decreasing,
so `onlineRegret f x x_star T ≤ geoRegretBoundGamma D G γ 0 lam T` without assuming
`‖x_{t+1} - x^*‖ ≤ ‖x_t - x^*‖`. -/
theorem onlineRegret_geoAdaMax_le_geoRegretBoundGamma
    {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E} {D G γ : ℝ} (lam : ℝ) {T : ℕ}
    (hT : 1 ≤ T) (hγ : 0 < γ) (hconv : ∀ t ∈ Finset.Icc 1 T, IsFirstOrderConvex (f t))
    (hm0 : ‖m 0‖ ≤ G) (hm : ∀ t ∈ Finset.Icc 1 T, m t = gradient (f t) (x t))
    (hgrad : ∀ t ∈ Finset.Icc 1 T, ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t ∈ Finset.Icc 1 T, ‖x t - x_star‖ ≤ D)
    (hstep : ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) = geoAdaMaxParamStep (gammaSchedule γ t) (x t) m t) :
    onlineRegret f x x_star T ≤ geoRegretBoundGamma D G γ 0 lam T := by
  have hG : 0 ≤ G := (norm_nonneg (m 0)).trans hm0
  have hm_all : ∀ s ≤ T, ‖m s‖ ≤ G := fun s hs ↦ by
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · exact hm0
    · have hmem : s ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨hpos, hs⟩
      rw [hm s hmem]; exact hgrad s hmem
  have h_one_step : ∀ t ∈ Finset.Icc 1 T,
      ⟪gradient (f t) (x t), x t - x_star⟫_ℝ ≤
        (Real.sqrt (geoAdaMaxU m t) / (2 * gammaSchedule γ t)) *
            (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2) +
          (γ * G / 2) * (1 / Real.sqrt (t : ℝ)) := by
    intro t ht
    have hγt : 0 < gammaSchedule γ t := gammaSchedule_pos hγ (Finset.mem_Icc.mp ht).1
    set S := Real.sqrt (geoAdaMaxU m t)
    have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr (geoAdaMaxU_pos m t)).ne'
    have hsub : x (t + 1) - x_star = (x t - x_star) - (gammaSchedule γ t / S) • m t := by
      rw [hstep t ht, geoAdaMaxParamStep_def, geoAdaMaxUpdate_def, neg_smul, ← sub_eq_add_neg]; abel
    have hnorm : ‖x (t + 1) - x_star‖ ^ 2 =
        ‖x t - x_star‖ ^ 2 - (2 * gammaSchedule γ t / S) * ⟪m t, x t - x_star⟫_ℝ +
          (gammaSchedule γ t / S) ^ 2 * ‖m t‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, inner_smul_right, real_inner_comm (x t - x_star) (m t),
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have h_zero := sub_eq_zero.mpr hnorm
    have hγt_ne : gammaSchedule γ t ≠ 0 := hγt.ne'
    have h_key : ⟪m t, x t - x_star⟫_ℝ -
        ((S / (2 * gammaSchedule γ t)) * (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2) +
          (gammaSchedule γ t / 2) * (‖m t‖ ^ 2 / S)) =
      (S / (2 * gammaSchedule γ t)) *
        (‖x (t + 1) - x_star‖ ^ 2 -
          (‖x t - x_star‖ ^ 2 - (2 * gammaSchedule γ t / S) * ⟪m t, x t - x_star⟫_ℝ +
            (gammaSchedule γ t / S) ^ 2 * ‖m t‖ ^ 2)) := by field_simp [hγt_ne, hS_ne]; ring
    rw [h_zero, mul_zero] at h_key
    have h_eq : ⟪gradient (f t) (x t), x t - x_star⟫_ℝ =
        (S / (2 * gammaSchedule γ t)) * (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2) +
          (gammaSchedule γ t / 2) * (‖m t‖ ^ 2 / S) := by
      rw [← hm t ht]; exact sub_eq_zero.mp h_key
    have h_ratio : ‖m t‖ ^ 2 / S ≤ G := by
      calc
        ‖m t‖ ^ 2 / S = ‖m t‖ * geoAdaMaxCos m t := by rw [geoAdaMaxCos_def, sq, mul_div_assoc]
        _ ≤ ‖m t‖ * 1 := mul_le_mul_of_nonneg_left (geoAdaMaxCos_le_one m t) (norm_nonneg _)
        _ = ‖m t‖ := mul_one _
        _ ≤ G := hm_all t (Finset.mem_Icc.mp ht).2
    have h_term2 :
        (gammaSchedule γ t / 2) * (‖m t‖ ^ 2 / S) ≤ (γ * G / 2) * (1 / Real.sqrt (t : ℝ)) := by
      calc
        (gammaSchedule γ t / 2) * (‖m t‖ ^ 2 / S) ≤ (gammaSchedule γ t / 2) * G :=
          mul_le_mul_of_nonneg_left h_ratio (by positivity)
        _ = (γ * G / 2) * (1 / Real.sqrt (t : ℝ)) := by
          rw [gammaSchedule_def, div_eq_mul_one_div γ]; ring
    linarith
  let a : ℕ → ℝ := fun t ↦ Real.sqrt (geoAdaMaxU m t) / (2 * gammaSchedule γ t)
  have ha_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ a t := fun t ht ↦ by
    have hγt : 0 < gammaSchedule γ t := gammaSchedule_pos hγ (Finset.mem_Icc.mp ht).1
    exact div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have ha_mono : ∀ t ∈ Finset.Icc 2 T, a (t - 1) ≤ a t := fun t ht ↦ by
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    have hγt : 0 < gammaSchedule γ t := gammaSchedule_pos hγ (by omega)
    exact div_le_div₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (geoAdaMaxU_mono m (Nat.sub_le t 1))) (by positivity)
      (mul_le_mul_of_nonneg_left (gammaSchedule_anti hγ.le (by omega) (Nat.sub_le t 1)) zero_le_two)
  have h_tele := sum_mul_sub_succ_le (a := a) (d := fun t ↦ ‖x t - x_star‖ ^ 2) (M := D ^ 2)
    hT ha_nonneg ha_mono (sq_nonneg _)
    (fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hdist t ht) 2)
  have haT_le : a T * D ^ 2 ≤ (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) / γ) / 2 := by
    have hγT : 0 < gammaSchedule γ T := gammaSchedule_pos hγ hT
    have huT : Real.sqrt (geoAdaMaxU m T) ≤ Real.sqrt (G ^ 2 + 1) :=
      Real.sqrt_le_sqrt (geoAdaMaxU_le_sq_add_one hm_all)
    calc
      a T * D ^ 2 ≤ (Real.sqrt (G ^ 2 + 1) / (2 * gammaSchedule γ T)) * D ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right huT (by positivity)) (sq_nonneg D)
      _ = (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) / γ) / 2 := by
        rw [gammaSchedule_def, ← div_div, div_div_eq_mul_div]; ring
  have h_sqrt_sum := sum_inv_sqrt_le_two_mul_sqrt_sub_one hT
  calc
    onlineRegret f x x_star T ≤
        ∑ t ∈ Finset.Icc 1 T, ⟪gradient (f t) (x t), x t - x_star⟫_ℝ :=
      onlineRegret_le_sum_inner hconv
    _ ≤ (∑ t ∈ Finset.Icc 1 T, a t * (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2)) +
        (γ * G / 2) * (∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ))) := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using Finset.sum_le_sum h_one_step
    _ ≤ (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) / γ) / 2 +
        (γ * G / 2) * (2 * Real.sqrt (T : ℝ) - 1) := by
      have h1 := h_tele.trans haT_le
      have h2 := mul_le_mul_of_nonneg_left h_sqrt_sum (by positivity : 0 ≤ γ * G / 2)
      linarith
    _ = geoRegretBoundGamma D G γ 0 lam T := by simp [geoRegretBoundGamma]; ring

omit [CompleteSpace E] in
private theorem inner_grad_sub_eq_one_step_geoAdaMax {γ_t β_t : ℝ}
    (hγ : γ_t ≠ 0) (hβ : β_t ≠ 1) (x_t x_star m_prev g_t : E)
    {m : ℕ → E} {t : ℕ} (hm_t : m t = emaStep β_t m_prev g_t) :
    let x_next := geoAdaMaxParamStep γ_t x_t m t
    ⟪g_t, x_t - x_star⟫_ℝ =
      (Real.sqrt (geoAdaMaxU m t) / (2 * γ_t * (1 - β_t))) *
          (‖x_t - x_star‖ ^ 2 - ‖x_next - x_star‖ ^ 2) -
        (β_t / (1 - β_t)) * ⟪m_prev, x_t - x_star⟫_ℝ +
        (γ_t / (2 * (1 - β_t))) * (‖m t‖ ^ 2 / Real.sqrt (geoAdaMaxU m t)) := by
  dsimp only
  set S := Real.sqrt (geoAdaMaxU m t)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr (geoAdaMaxU_pos m t)).ne'
  have h1β : 1 - β_t ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hsub : geoAdaMaxParamStep γ_t x_t m t - x_star = (x_t - x_star) - (γ_t / S) • m t := by
    rw [geoAdaMaxParamStep_def, geoAdaMaxUpdate_def, neg_smul, ← sub_eq_add_neg]; abel
  have h_inner :
      ⟪m t, x_t - x_star⟫_ℝ =
        β_t * ⟪m_prev, x_t - x_star⟫_ℝ + (1 - β_t) * ⟪g_t, x_t - x_star⟫_ℝ := by
    simp [hm_t, emaStep_def, inner_add_left, inner_smul_left]
  have hnorm :
      ‖geoAdaMaxParamStep γ_t x_t m t - x_star‖ ^ 2 =
        ‖x_t - x_star‖ ^ 2 - (2 * γ_t / S) * ⟪m t, x_t - x_star⟫_ℝ +
          (γ_t / S) ^ 2 * ‖m t‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real, inner_smul_right, real_inner_comm (x_t - x_star) (m t),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [h_inner] at hnorm
  have h_zero := sub_eq_zero.mpr hnorm
  have h_key :
      ⟪g_t, x_t - x_star⟫_ℝ -
        ((S / (2 * γ_t * (1 - β_t))) *
            (‖x_t - x_star‖ ^ 2 - ‖geoAdaMaxParamStep γ_t x_t m t - x_star‖ ^ 2) -
          (β_t / (1 - β_t)) * ⟪m_prev, x_t - x_star⟫_ℝ +
          (γ_t / (2 * (1 - β_t))) * (‖m t‖ ^ 2 / S)) =
      (S / (2 * γ_t * (1 - β_t))) *
        (‖geoAdaMaxParamStep γ_t x_t m t - x_star‖ ^ 2 -
          (‖x_t - x_star‖ ^ 2 -
            (2 * γ_t / S) *
              (β_t * ⟪m_prev, x_t - x_star⟫_ℝ + (1 - β_t) * ⟪g_t, x_t - x_star⟫_ℝ) +
            (γ_t / S) ^ 2 * ‖m t‖ ^ 2)) := by
    field_simp [hγ, h1β, hS_ne]
    ring
  rw [h_zero, mul_zero] at h_key
  exact sub_eq_zero.mp h_key

omit [CompleteSpace E] in
private theorem inner_grad_sub_le_one_step_geoAdaMax {γ_t β_t : ℝ}
    (hγ : 0 < γ_t) (hβ0 : 0 ≤ β_t) (hβ1 : β_t < 1) (x_t x_star m_prev g_t : E)
    {m : ℕ → E} {t : ℕ} (hm_t : m t = emaStep β_t m_prev g_t) :
    let x_next := geoAdaMaxParamStep γ_t x_t m t
    ⟪g_t, x_t - x_star⟫_ℝ ≤
      (Real.sqrt (geoAdaMaxU m t) / (2 * γ_t * (1 - β_t))) *
          (‖x_t - x_star‖ ^ 2 - ‖x_next - x_star‖ ^ 2) +
        (β_t / (1 - β_t)) * (‖m_prev‖ * ‖x_t - x_star‖) +
        (γ_t / (2 * (1 - β_t))) * ‖m t‖ := by
  dsimp only
  have h1β : 0 < 1 - β_t := sub_pos.mpr hβ1
  have h_eq := inner_grad_sub_eq_one_step_geoAdaMax hγ.ne' hβ1.ne x_t x_star m_prev g_t hm_t
  dsimp only at h_eq
  have h_cs : -⟪m_prev, x_t - x_star⟫_ℝ ≤ ‖m_prev‖ * ‖x_t - x_star‖ := by
    rw [← inner_neg_right, neg_sub, norm_sub_rev x_t x_star]
    exact real_inner_le_norm m_prev (x_star - x_t)
  have h_cs_mul :
      -(β_t / (1 - β_t)) * ⟪m_prev, x_t - x_star⟫_ℝ ≤
        (β_t / (1 - β_t)) * (‖m_prev‖ * ‖x_t - x_star‖) := by
    have hcoeff : 0 ≤ β_t / (1 - β_t) := div_nonneg hβ0 h1β.le
    nlinarith
  have h_ratio : ‖m t‖ ^ 2 / Real.sqrt (geoAdaMaxU m t) ≤ ‖m t‖ := by
    calc
      ‖m t‖ ^ 2 / Real.sqrt (geoAdaMaxU m t) = ‖m t‖ * geoAdaMaxCos m t := by
        rw [geoAdaMaxCos_def, sq, mul_div_assoc]
      _ ≤ ‖m t‖ * 1 := mul_le_mul_of_nonneg_left (geoAdaMaxCos_le_one m t) (norm_nonneg _)
      _ = ‖m t‖ := mul_one _
  have h_mul := mul_le_mul_of_nonneg_left h_ratio (by positivity : 0 ≤ γ_t / (2 * (1 - β_t)))
  linarith

/-- **GeoAdaMax Online Regret Theorem with Momentum (`β ∈ [0, 1)`, Monotone-Weight Case)**:
whenever the combined schedule weight `γ_t (1 - β_t)` is non-increasing, the `GeoAdaMax`
telescoping weight `√u_t / (2 γ_t (1 - β_t))` is non-decreasing, yielding
`onlineRegret f x x_star T ≤ geoRegretBoundGamma D G γ β lam T` without non-expansive step
progress. -/
theorem onlineRegret_geoAdaMax_le_geoRegretBoundGamma_of_mono
    {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E} {D G γ β lam : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : 0 ≤ D) (hG : 0 ≤ G) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hconv : ∀ t ∈ Finset.Icc 1 T, IsFirstOrderConvex (f t))
    (hgrad : ∀ t ∈ Finset.Icc 1 T, ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t ∈ Finset.Icc 1 T, ‖x t - x_star‖ ≤ D) (hm0 : ‖m 0‖ ≤ G)
    (hm : ∀ t ∈ Finset.Icc 1 T,
      m t = emaStep (betaSchedule β lam t) (m (t - 1)) (gradient (f t) (x t)))
    (hstep : ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) = geoAdaMaxParamStep (gammaSchedule γ t) (x t) m t)
    (h_weight_anti : ∀ t ∈ Finset.Icc 2 T,
      gammaSchedule γ t * (1 - betaSchedule β lam t) ≤
        gammaSchedule γ (t - 1) * (1 - betaSchedule β lam (t - 1))) :
    onlineRegret f x x_star T ≤ geoRegretBoundGamma D G γ β lam T := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hβ_le : ∀ t ∈ Finset.Icc 1 T, betaSchedule β lam t ≤ β :=
    fun t _ ↦ betaSchedule_le_beta hβ0 hlam0.le hlam1.le t
  have hβ0_seq : ∀ t ∈ Finset.Icc 1 T, 0 ≤ betaSchedule β lam t :=
    fun t _ ↦ betaSchedule_nonneg hβ0 hlam0.le t
  have hβ1_seq : ∀ t ∈ Finset.Icc 1 T, betaSchedule β lam t ≤ 1 :=
    fun t ht ↦ (hβ_le t ht).trans hβ1.le
  have hm_norm := norm_momentum_le_of_emaStep_seq hβ0_seq hβ1_seq hgrad hm0 hm
  let a : ℕ → ℝ :=
    fun t ↦ Real.sqrt (geoAdaMaxU m t) / (2 * gammaSchedule γ t * (1 - betaSchedule β lam t))
  have h_one_step : ∀ t ∈ Finset.Icc 1 T,
      ⟪gradient (f t) (x t), x t - x_star⟫_ℝ ≤
        a t * (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2) +
          D * G * (betaSchedule β lam t / (1 - betaSchedule β lam t)) +
          (γ * G / (2 * (1 - β))) * (1 / Real.sqrt (t : ℝ)) := by
    intro t ht
    have ht_icc := Finset.mem_Icc.mp ht
    have hγt : 0 < gammaSchedule γ t := gammaSchedule_pos hγ ht_icc.1
    have hβt0 : 0 ≤ betaSchedule β lam t := hβ0_seq t ht
    have hβt_le : betaSchedule β lam t ≤ β := hβ_le t ht
    have hβt1 : betaSchedule β lam t < 1 := hβt_le.trans_lt hβ1
    have h1βt : 0 < 1 - betaSchedule β lam t := sub_pos.mpr hβt1
    have h_one := inner_grad_sub_le_one_step_geoAdaMax hγt hβt0 hβt1
      (x t) x_star (m (t - 1)) (gradient (f t) (x t)) (hm t ht)
    dsimp only at h_one
    rw [← hstep t ht] at h_one
    have hmt : ‖m t‖ ≤ G := hm_norm t ht_icc.2
    have hmprev : ‖m (t - 1)‖ ≤ G := hm_norm (t - 1) (Nat.le_trans (Nat.sub_le t 1) ht_icc.2)
    have h_term2 :
        (betaSchedule β lam t / (1 - betaSchedule β lam t)) *
            (‖m (t - 1)‖ * ‖x t - x_star‖) ≤
          D * G * (betaSchedule β lam t / (1 - betaSchedule β lam t)) := by
      have hprod := mul_le_mul hmprev (hdist t ht) (norm_nonneg _) hG
      linarith [mul_le_mul_of_nonneg_left hprod (div_nonneg hβt0 h1βt.le)]
    have h_term3 :
        (gammaSchedule γ t / (2 * (1 - betaSchedule β lam t))) * ‖m t‖ ≤
          (γ * G / (2 * (1 - β))) * (1 / Real.sqrt (t : ℝ)) := by
      have h_sub_β : 1 - β ≤ 1 - betaSchedule β lam t := sub_le_sub_left hβt_le 1
      have h_lr_div :
          gammaSchedule γ t / (2 * (1 - betaSchedule β lam t)) ≤
            gammaSchedule γ t / (2 * (1 - β)) :=
        div_le_div_of_nonneg_left hγt.le (by positivity)
          (mul_le_mul_of_nonneg_left h_sub_β zero_le_two)
      have h_mul := mul_le_mul h_lr_div hmt (norm_nonneg _) (by positivity)
      have h_id :
          (gammaSchedule γ t / (2 * (1 - β))) * G =
            (γ * G / (2 * (1 - β))) * (1 / Real.sqrt (t : ℝ)) := by
        rw [gammaSchedule_def, div_eq_mul_one_div γ]
        ring
      rwa [h_id] at h_mul
    linarith
  have ha_nonneg : ∀ t ∈ Finset.Icc 1 T, 0 ≤ a t := fun t ht ↦ by
    have hγt : 0 < gammaSchedule γ t := gammaSchedule_pos hγ (Finset.mem_Icc.mp ht).1
    have h1βt : 0 < 1 - betaSchedule β lam t :=
      one_sub_betaSchedule_pos hβ0 hβ1 hlam0.le hlam1.le t
    exact div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have ha_mono : ∀ t ∈ Finset.Icc 2 T, a (t - 1) ≤ a t := fun t ht ↦ by
    have ht2 : 2 ≤ t := (Finset.mem_Icc.mp ht).1
    have hγt : 0 < gammaSchedule γ t := gammaSchedule_pos hγ (by omega)
    have h1βt : 0 < 1 - betaSchedule β lam t :=
      one_sub_betaSchedule_pos hβ0 hβ1 hlam0.le hlam1.le t
    have h_den :
        2 * gammaSchedule γ t * (1 - betaSchedule β lam t) ≤
          2 * gammaSchedule γ (t - 1) * (1 - betaSchedule β lam (t - 1)) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h_weight_anti t ht) zero_le_two
    exact div_le_div₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (geoAdaMaxU_mono m (Nat.sub_le t 1))) (by positivity) h_den
  have h_tele := sum_mul_sub_succ_le (a := a) (d := fun t ↦ ‖x t - x_star‖ ^ 2) (M := D ^ 2)
    hT ha_nonneg ha_mono (sq_nonneg _)
    (fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hdist t ht) 2)
  have haT_le :
      a T * D ^ 2 ≤
        (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) / γ) / (2 * (1 - β)) := by
    have hγT : 0 < gammaSchedule γ T := gammaSchedule_pos hγ hT
    have huT : Real.sqrt (geoAdaMaxU m T) ≤ Real.sqrt (G ^ 2 + 1) :=
      Real.sqrt_le_sqrt (geoAdaMaxU_le_sq_add_one hm_norm)
    have h_sub_β : 1 - β ≤ 1 - betaSchedule β lam T :=
      one_sub_beta_le_one_sub_betaSchedule hβ0 hlam0.le hlam1.le T
    have h_den : 2 * gammaSchedule γ T * (1 - β) ≤
        2 * gammaSchedule γ T * (1 - betaSchedule β lam T) := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h_sub_β hγT.le) zero_le_two
    have haT_div : a T ≤ Real.sqrt (G ^ 2 + 1) / (2 * gammaSchedule γ T * (1 - β)) :=
      div_le_div₀ (Real.sqrt_nonneg _) huT (by positivity) h_den
    calc
      a T * D ^ 2 ≤ (Real.sqrt (G ^ 2 + 1) / (2 * gammaSchedule γ T * (1 - β))) * D ^ 2 :=
        mul_le_mul_of_nonneg_right haT_div (sq_nonneg D)
      _ = (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) / γ) / (2 * (1 - β)) := by
        rw [gammaSchedule_def]
        field_simp [hγ.ne', h1β.ne']
  have hβ_sum := sum_betaSchedule_div_one_sub_le hβ0 hβ1 hlam0 hlam1 T
  have h_sqrt_sum := sum_inv_sqrt_le_two_mul_sqrt_sub_one hT
  calc
    onlineRegret f x x_star T ≤
        ∑ t ∈ Finset.Icc 1 T, ⟪gradient (f t) (x t), x t - x_star⟫_ℝ :=
      onlineRegret_le_sum_inner hconv
    _ ≤ (∑ t ∈ Finset.Icc 1 T, a t * (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2)) +
        D * G * (∑ t ∈ Finset.Icc 1 T, betaSchedule β lam t / (1 - betaSchedule β lam t)) +
        (γ * G / (2 * (1 - β))) * (∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ))) := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using Finset.sum_le_sum h_one_step
    _ ≤ (D ^ 2 * Real.sqrt (G ^ 2 + 1) * Real.sqrt (T : ℝ) / γ) / (2 * (1 - β)) +
        D * G * (β * (1 - lam ^ T) / ((1 - β) * (1 - lam))) +
        (γ * G / (2 * (1 - β))) * (2 * Real.sqrt (T : ℝ) - 1) := by
      have h1 := h_tele.trans haT_le
      have h2 := mul_le_mul_of_nonneg_left hβ_sum (mul_nonneg hD hG)
      have h3 := mul_le_mul_of_nonneg_left h_sqrt_sum
        (div_nonneg (mul_nonneg hγ.le hG) (by positivity : 0 ≤ 2 * (1 - β)))
      linarith
    _ = geoRegretBoundGamma D G γ β lam T := by rw [geoRegretBoundGamma_def]; ring

/-- **GeoAdaMax Online Regret Theorem with Momentum (`β ∈ [0, 1)`, Non-Expansive Step Case)**:
for arbitrary decay schedules `β ∈ [0, 1)` and `λ ∈ (0, 1)` under non-expansive step progress
`‖x_{t+1} - x^*‖ ≤ ‖x_t - x^*‖`, `onlineRegret f x x_star T ≤ geoRegretBoundGamma D G γ β lam T`.
-/
theorem onlineRegret_geoAdaMax_le_geoRegretBoundGamma_of_nonexpansive
    {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E} {D G γ β lam : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : 0 ≤ D) (hG : 0 ≤ G) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hconv : ∀ t ∈ Finset.Icc 1 T, IsFirstOrderConvex (f t))
    (hgrad : ∀ t ∈ Finset.Icc 1 T, ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t ∈ Finset.Icc 1 T, ‖x t - x_star‖ ≤ D) (hm0 : ‖m 0‖ ≤ G)
    (hm : ∀ t ∈ Finset.Icc 1 T,
      m t = emaStep (betaSchedule β lam t) (m (t - 1)) (gradient (f t) (x t)))
    (hstep : ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) = geoAdaMaxParamStep (gammaSchedule γ t) (x t) m t)
    (h_prog : ∀ t ∈ Finset.Icc 1 T, ‖x (t + 1) - x_star‖ ≤ ‖x t - x_star‖) :
    onlineRegret f x x_star T ≤ geoRegretBoundGamma D G γ β lam T := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hβ_le : ∀ t ∈ Finset.Icc 1 T, betaSchedule β lam t ≤ β :=
    fun t _ ↦ betaSchedule_le_beta hβ0 hlam0.le hlam1.le t
  have hβ0_seq : ∀ t ∈ Finset.Icc 1 T, 0 ≤ betaSchedule β lam t :=
    fun t _ ↦ betaSchedule_nonneg hβ0 hlam0.le t
  have hβ1_seq : ∀ t ∈ Finset.Icc 1 T, betaSchedule β lam t ≤ 1 :=
    fun t ht ↦ (hβ_le t ht).trans hβ1.le
  have hm_norm := norm_momentum_le_of_emaStep_seq hβ0_seq hβ1_seq hgrad hm0 hm
  have hγ_pos : ∀ t ∈ Finset.Icc 1 T, 0 < gammaSchedule γ t :=
    fun t ht ↦ gammaSchedule_pos hγ (Finset.mem_Icc.mp ht).1
  have hγ_anti : ∀ t ∈ Finset.Icc 2 T, gammaSchedule γ t ≤ gammaSchedule γ (t - 1) :=
    fun t ht ↦ gammaSchedule_anti hγ.le (by have := (Finset.mem_Icc.mp ht).1; omega)
      (Nat.sub_le t 1)
  have h_one_step : ∀ t ∈ Finset.Icc 1 T,
      ⟪gradient (f t) (x t), x t - x_star⟫_ℝ ≤
        (Real.sqrt (G ^ 2 + 1) / (2 * (1 - β))) *
            ((1 / gammaSchedule γ t) * (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2)) +
          D * G * (betaSchedule β lam t / (1 - betaSchedule β lam t)) +
          (γ * G / (2 * (1 - β))) * (1 / Real.sqrt (t : ℝ)) := by
    intro t ht
    have ht_icc := Finset.mem_Icc.mp ht
    have hγt : 0 < gammaSchedule γ t := hγ_pos t ht
    have hβt0 : 0 ≤ betaSchedule β lam t := hβ0_seq t ht
    have hβt_le : betaSchedule β lam t ≤ β := hβ_le t ht
    have hβt1 : betaSchedule β lam t < 1 := hβt_le.trans_lt hβ1
    have h1βt : 0 < 1 - betaSchedule β lam t := sub_pos.mpr hβt1
    have h_one := inner_grad_sub_le_one_step_geoAdaMax hγt hβt0 hβt1
      (x t) x_star (m (t - 1)) (gradient (f t) (x t)) (hm t ht)
    dsimp only at h_one
    rw [← hstep t ht] at h_one
    have hmt : ‖m t‖ ≤ G := hm_norm t ht_icc.2
    have hmprev : ‖m (t - 1)‖ ≤ G := hm_norm (t - 1) (Nat.le_trans (Nat.sub_le t 1) ht_icc.2)
    have hdiff_nonneg : 0 ≤ ‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (h_prog t ht) 2)
    have h_sqrt_le : Real.sqrt (geoAdaMaxU m t) ≤ Real.sqrt (G ^ 2 + 1) :=
      Real.sqrt_le_sqrt (geoAdaMaxU_le_sq_add_one fun s hs ↦ hm_norm s (hs.trans ht_icc.2))
    have h_sub_β : 1 - β ≤ 1 - betaSchedule β lam t := sub_le_sub_left hβt_le 1
    have h_term1 :
        (Real.sqrt (geoAdaMaxU m t) / (2 * gammaSchedule γ t * (1 - betaSchedule β lam t))) *
            (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2) ≤
          (Real.sqrt (G ^ 2 + 1) / (2 * (1 - β))) *
            ((1 / gammaSchedule γ t) * (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2)) := by
      have h_den :
          2 * gammaSchedule γ t * (1 - β) ≤
            2 * gammaSchedule γ t * (1 - betaSchedule β lam t) :=
        mul_le_mul_of_nonneg_left h_sub_β (by positivity)
      have h_div := div_le_div₀ (Real.sqrt_nonneg _) h_sqrt_le (by positivity) h_den
      have h_id :
          Real.sqrt (G ^ 2 + 1) / (2 * gammaSchedule γ t * (1 - β)) =
            (Real.sqrt (G ^ 2 + 1) / (2 * (1 - β))) * (1 / gammaSchedule γ t) := by
        rw [mul_right_comm 2 (gammaSchedule γ t) (1 - β), ← div_div, div_eq_mul_one_div]
      rw [h_id] at h_div
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h_div hdiff_nonneg
    have h_term2 :
        (betaSchedule β lam t / (1 - betaSchedule β lam t)) *
            (‖m (t - 1)‖ * ‖x t - x_star‖) ≤
          D * G * (betaSchedule β lam t / (1 - betaSchedule β lam t)) := by
      have hprod := mul_le_mul hmprev (hdist t ht) (norm_nonneg _) hG
      linarith [mul_le_mul_of_nonneg_left hprod (div_nonneg hβt0 h1βt.le)]
    have h_term3 :
        (gammaSchedule γ t / (2 * (1 - betaSchedule β lam t))) * ‖m t‖ ≤
          (γ * G / (2 * (1 - β))) * (1 / Real.sqrt (t : ℝ)) := by
      have h_lr_div :
          gammaSchedule γ t / (2 * (1 - betaSchedule β lam t)) ≤
            gammaSchedule γ t / (2 * (1 - β)) :=
        div_le_div_of_nonneg_left hγt.le (by positivity)
          (mul_le_mul_of_nonneg_left h_sub_β zero_le_two)
      have h_mul := mul_le_mul h_lr_div hmt (norm_nonneg _) (by positivity)
      have h_id :
          (gammaSchedule γ t / (2 * (1 - β))) * G =
            (γ * G / (2 * (1 - β))) * (1 / Real.sqrt (t : ℝ)) := by
        rw [gammaSchedule_def, div_eq_mul_one_div γ]
        ring
      rwa [h_id] at h_mul
    linarith
  have h_tele := sum_inv_gamma_mul_norm_sq_sub_le hT hγ_pos hγ_anti hdist
  have hβ_sum := sum_betaSchedule_div_one_sub_le hβ0 hβ1 hlam0 hlam1 T
  have h_sqrt_sum := sum_inv_sqrt_le_two_mul_sqrt_sub_one hT
  have h_tele_eval : D ^ 2 / gammaSchedule γ T = D ^ 2 * Real.sqrt (T : ℝ) / γ := by
    rw [gammaSchedule_def, div_div_eq_mul_div]
  calc
    onlineRegret f x x_star T ≤
        ∑ t ∈ Finset.Icc 1 T, ⟪gradient (f t) (x t), x t - x_star⟫_ℝ :=
      onlineRegret_le_sum_inner hconv
    _ ≤ (Real.sqrt (G ^ 2 + 1) / (2 * (1 - β))) *
          (∑ t ∈ Finset.Icc 1 T,
            (1 / gammaSchedule γ t) * (‖x t - x_star‖ ^ 2 - ‖x (t + 1) - x_star‖ ^ 2)) +
        D * G * (∑ t ∈ Finset.Icc 1 T, betaSchedule β lam t / (1 - betaSchedule β lam t)) +
        (γ * G / (2 * (1 - β))) * (∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ))) := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using Finset.sum_le_sum h_one_step
    _ ≤ (Real.sqrt (G ^ 2 + 1) / (2 * (1 - β))) * (D ^ 2 / gammaSchedule γ T) +
        D * G * (β * (1 - lam ^ T) / ((1 - β) * (1 - lam))) +
        (γ * G / (2 * (1 - β))) * (2 * Real.sqrt (T : ℝ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_left h_tele
        (by positivity : 0 ≤ Real.sqrt (G ^ 2 + 1) / (2 * (1 - β)))
      have h2 := mul_le_mul_of_nonneg_left hβ_sum (mul_nonneg hD hG)
      have h3 := mul_le_mul_of_nonneg_left h_sqrt_sum
        (div_nonneg (mul_nonneg hγ.le hG) (by positivity : 0 ≤ 2 * (1 - β)))
      linarith
    _ = geoRegretBoundGamma D G γ β lam T := by
      rw [h_tele_eval, geoRegretBoundGamma_def]
      ring

end RegretTheorems

/-! ### Section 5.2, Corollary 1: Asymptotic Average Regret Guarantee -/

section AsymptoticRegret

private theorem sqrt_div_self_eq_sqrt_inv (x : ℝ) : Real.sqrt x / x = Real.sqrt x⁻¹ := by
  rcases le_or_gt x 0 with hx | hx
  · rw [Real.sqrt_eq_zero_of_nonpos hx, zero_div,
      Real.sqrt_eq_zero_of_nonpos (inv_nonpos.mpr hx)]
  · have hsqrt_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    calc
      Real.sqrt x / x = Real.sqrt x / (Real.sqrt x * Real.sqrt x) := by
        rw [Real.mul_self_sqrt hx.le]
      _ = (Real.sqrt x)⁻¹ := by rw [← div_div, div_self hsqrt_ne, one_div]
      _ = Real.sqrt x⁻¹ := (Real.sqrt_inv x).symm

private theorem tendsto_sqrt_nat_div_nat_atTop :
    Tendsto (fun T : ℕ ↦ Real.sqrt (T : ℝ) / (T : ℝ)) atTop (𝓝 0) := by
  simp_rw [sqrt_div_self_eq_sqrt_inv]
  have h_inv : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h_comp : Tendsto (fun T : ℕ ↦ Real.sqrt ((T : ℝ)⁻¹)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp h_inv
  rwa [Real.sqrt_zero] at h_comp

private theorem tendsto_one_sub_pow_div_nat_atTop {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    Tendsto (fun T : ℕ ↦ (1 - lam ^ T) / (T : ℝ)) atTop (𝓝 0) := by
  have h_inv : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_inv
    (fun T ↦ div_nonneg (sub_nonneg.mpr (pow_le_one₀ hlam0 hlam1)) (Nat.cast_nonneg T))
    (fun T ↦ ?_)
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg T))
    (sub_le_self 1 (pow_nonneg hlam0 T))

/-- Average `γ`-explicit regret bound `geoRegretBoundGamma D G γ β lam T / T → 0` as `T → ∞`. -/
theorem tendsto_geoRegretBoundGamma_div_atTop (D G γ β : ℝ) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    Tendsto (fun T : ℕ ↦ geoRegretBoundGamma D G γ β lam T / (T : ℝ)) atTop (𝓝 0) := by
  let c1 : ℝ := (D ^ 2 * Real.sqrt (G ^ 2 + 1) / γ + 2 * γ * G) / (2 * (1 - β))
  let c2 : ℝ := -(γ * G / (2 * (1 - β)))
  let c3 : ℝ := D * G * β / ((1 - β) * (1 - lam))
  have h_eq : (fun T : ℕ ↦ geoRegretBoundGamma D G γ β lam T / (T : ℝ)) =
      fun T : ℕ ↦ c1 * (Real.sqrt (T : ℝ) / (T : ℝ)) + c2 * (T : ℝ)⁻¹ +
        c3 * ((1 - lam ^ T) / (T : ℝ)) := by ext T; dsimp [geoRegretBoundGamma, c1, c2, c3]; ring
  rw [h_eq]
  have h1 : Tendsto (fun T : ℕ ↦ c1 * (Real.sqrt (T : ℝ) / (T : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_sqrt_nat_div_nat_atTop.const_mul c1
  have h2 : Tendsto (fun T : ℕ ↦ c2 * (T : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul c2
  have h3 : Tendsto (fun T : ℕ ↦ c3 * ((1 - lam ^ T) / (T : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_sub_pow_div_nat_atTop hlam0 hlam1).const_mul c3
  simpa using (h1.add h2).add h3

/-- Average regret bound `geoRegretBound D G β lam T / T → 0` as `T → ∞`. -/
theorem tendsto_geoRegretBound_div_atTop (D G β : ℝ) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    Tendsto (fun T : ℕ ↦ geoRegretBound D G β lam T / (T : ℝ)) atTop (𝓝 0) := by
  simpa using tendsto_geoRegretBoundGamma_div_atTop D G 1 β hlam0 hlam1

theorem isBoundedUnder_le_regret_div_atTop {R : ℕ → ℝ} {D G γ β lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hR : ∀ T ≥ 1, R T ≤ geoRegretBoundGamma D G γ β lam T) :
    IsBoundedUnder (· ≤ ·) atTop (fun T : ℕ ↦ R T / (T : ℝ)) := by
  refine (tendsto_geoRegretBoundGamma_div_atTop D G γ β hlam0 hlam1).isBoundedUnder_le.mono_le ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact div_le_div_of_nonneg_right (hR T hT) (Nat.cast_nonneg T)

theorem eventually_regret_div_le {R : ℕ → ℝ} {D G γ β lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hR : ∀ T ≥ 1, R T ≤ geoRegretBoundGamma D G γ β lam T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, R T / (T : ℝ) ≤ ε := by
  have h_ev := (tendsto_geoRegretBoundGamma_div_atTop D G γ β hlam0 hlam1).eventually
    (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop 1, h_ev] with T hT hlt
  exact (div_le_div_of_nonneg_right (hR T hT) (Nat.cast_nonneg T)).trans hlt.le

/-- **Asymptotic Average Regret Guarantee (`EReal` Form)**:
`limsup_{T → ∞} (R(T) / T : EReal) ≤ 0`. -/
theorem limsup_ereal_regret_div_le_zero {R : ℕ → ℝ} {D G γ β lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hR : ∀ T ≥ 1, R T ≤ geoRegretBoundGamma D G γ β lam T) :
    Filter.limsup (fun T : ℕ ↦ ((R T / (T : ℝ) : ℝ) : EReal)) atTop ≤ 0 := by
  have h_tendsto :
      Tendsto (fun T : ℕ ↦ ((geoRegretBoundGamma D G γ β lam T / (T : ℝ) : ℝ) : EReal))
        atTop (𝓝 (0 : EReal)) :=
    (continuous_coe_real_ereal.tendsto (0 : ℝ)).comp
      (tendsto_geoRegretBoundGamma_div_atTop D G γ β hlam0 hlam1)
  have h_le : ∀ᶠ T : ℕ in atTop, ((R T / (T : ℝ) : ℝ) : EReal) ≤
      ((geoRegretBoundGamma D G γ β lam T / (T : ℝ) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with T hT
    exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right (hR T hT) (Nat.cast_nonneg T))
  exact (Filter.limsup_le_limsup h_le).trans h_tendsto.limsup_eq.le

/-- **Asymptotic Average Regret Guarantee (`ℝ` Form)**:
`limsup_{T → ∞} R(T) / T ≤ 0` whenever `R T ≤ geoRegretBoundGamma D G γ β lam T` for `T ≥ 1`. -/
theorem limsup_regret_div_le_zero {R : ℕ → ℝ} {D G γ β lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hR : ∀ T ≥ 1, R T ≤ geoRegretBoundGamma D G γ β lam T) :
    Filter.limsup (fun T : ℕ ↦ R T / (T : ℝ)) atTop ≤ 0 := by
  by_cases h_bdd : BddBelow { a : ℝ | ∀ᶠ T : ℕ in atTop, R T / (T : ℝ) ≤ a }
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add, Filter.limsup_eq]
    exact csInf_le h_bdd (eventually_regret_div_le hlam0 hlam1 hR hε)
  · rw [Filter.limsup_eq, Real.sInf_of_not_bddBelow h_bdd]

theorem limsup_regret_div_le_zero_of_geoRegretBound {R : ℕ → ℝ} {D G β lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hR : ∀ T ≥ 1, R T ≤ geoRegretBound D G β lam T) :
    Filter.limsup (fun T : ℕ ↦ R T / (T : ℝ)) atTop ≤ 0 := by
  refine limsup_regret_div_le_zero (D := D) (G := G) (γ := 1) (β := β) hlam0 hlam1 fun T hT ↦ ?_
  simpa using hR T hT

private theorem onlineRegret_le_geoRegretBoundGamma_of_forall [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E}
    {D G γ β lam : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hconv : ∀ t : ℕ, 1 ≤ t → IsFirstOrderConvex (f t))
    (hgrad : ∀ t : ℕ, 1 ≤ t → ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t : ℕ, 1 ≤ t → ‖x t - x_star‖ ≤ D) (hm0 : ‖m 0‖ ≤ G)
    (hm : ∀ t : ℕ, 1 ≤ t →
      m t = emaStep (betaSchedule β lam t) (m (t - 1)) (gradient (f t) (x t)))
    (hstep : ∀ t : ℕ, 1 ≤ t →
      x (t + 1) = geoAdaLerParamStep (gammaSchedule γ t) (x t) (m t))
    (h_prog : ∀ t : ℕ, 1 ≤ t → ‖x (t + 1) - x_star‖ ≤ ‖x t - x_star‖) :
    ∀ T ≥ 1, onlineRegret f x x_star T ≤ geoRegretBoundGamma D G γ β lam T :=
  fun _ hT ↦ onlineRegret_le_geoRegretBoundGamma hT hD hG hγ hβ0 hβ1 hlam0 hlam1
    (fun t ht ↦ hconv t (Finset.mem_Icc.mp ht).1)
    (fun t ht ↦ hgrad t (Finset.mem_Icc.mp ht).1)
    (fun t ht ↦ hdist t (Finset.mem_Icc.mp ht).1) hm0
    (fun t ht ↦ hm t (Finset.mem_Icc.mp ht).1)
    (fun t ht ↦ hstep t (Finset.mem_Icc.mp ht).1)
    (fun t ht ↦ h_prog t (Finset.mem_Icc.mp ht).1)

/-- **Corollary 1 (`GeoAdaLer`, Section 5.2, `main.tex:464–470`)**: under the standing Theorem 4
assumptions and non-expansive step progress for all `t ≥ 1`, the average online regret satisfies
`Filter.limsup (fun T : ℕ ↦ onlineRegret f x x_star T / (T : ℝ)) atTop ≤ 0`. -/
theorem corollary_limsup_onlineRegret_div_le_zero [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E} {D G γ β lam : ℝ}
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hconv : ∀ t : ℕ, 1 ≤ t → IsFirstOrderConvex (f t))
    (hgrad : ∀ t : ℕ, 1 ≤ t → ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t : ℕ, 1 ≤ t → ‖x t - x_star‖ ≤ D) (hm0 : ‖m 0‖ ≤ G)
    (hm : ∀ t : ℕ, 1 ≤ t →
      m t = emaStep (betaSchedule β lam t) (m (t - 1)) (gradient (f t) (x t)))
    (hstep : ∀ t : ℕ, 1 ≤ t →
      x (t + 1) = geoAdaLerParamStep (gammaSchedule γ t) (x t) (m t))
    (h_prog : ∀ t : ℕ, 1 ≤ t → ‖x (t + 1) - x_star‖ ≤ ‖x t - x_star‖) :
    Filter.limsup (fun T : ℕ ↦ onlineRegret f x x_star T / (T : ℝ)) atTop ≤ 0 :=
  limsup_regret_div_le_zero hlam0.le hlam1.le
    (onlineRegret_le_geoRegretBoundGamma_of_forall hD hG hγ hβ0 hβ1 hlam0 hlam1
      hconv hgrad hdist hm0 hm hstep h_prog)

/-- **Corollary 1 (`GeoAdaLer`, Shifted Schedule `β̃_t = β λ^t`)**: asymptotic average regret
guarantee for the literal `β_t = β λ^t` schedule in Theorem 4 (`main.tex:450`). -/
theorem corollary_limsup_onlineRegret_div_le_zero_pow [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E}
    {D G γ β lam : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hconv : ∀ t : ℕ, 1 ≤ t → IsFirstOrderConvex (f t))
    (hgrad : ∀ t : ℕ, 1 ≤ t → ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t : ℕ, 1 ≤ t → ‖x t - x_star‖ ≤ D) (hm0 : ‖m 0‖ ≤ G)
    (hm : ∀ t : ℕ, 1 ≤ t →
      m t = emaStep (betaSchedulePow β lam t) (m (t - 1)) (gradient (f t) (x t)))
    (hstep : ∀ t : ℕ, 1 ≤ t →
      x (t + 1) = geoAdaLerParamStep (gammaSchedule γ t) (x t) (m t))
    (h_prog : ∀ t : ℕ, 1 ≤ t → ‖x (t + 1) - x_star‖ ≤ ‖x t - x_star‖) :
    Filter.limsup (fun T : ℕ ↦ onlineRegret f x x_star T / (T : ℝ)) atTop ≤ 0 :=
  limsup_regret_div_le_zero hlam0.le hlam1.le fun _ hT ↦
    onlineRegret_le_geoRegretBoundGamma_pow hT hD hG hγ hβ0 hβ1 hlam0 hlam1
      (fun t ht ↦ hconv t (Finset.mem_Icc.mp ht).1)
      (fun t ht ↦ hgrad t (Finset.mem_Icc.mp ht).1)
      (fun t ht ↦ hdist t (Finset.mem_Icc.mp ht).1) hm0
      (fun t ht ↦ hm t (Finset.mem_Icc.mp ht).1)
      (fun t ht ↦ hstep t (Finset.mem_Icc.mp ht).1)
      (fun t ht ↦ h_prog t (Finset.mem_Icc.mp ht).1)

/-- **Asymptotic Average Regret Guarantee (`EReal` Form for `GeoAdaLer`)**:
`Filter.limsup (fun T : ℕ ↦ ((onlineRegret f x x_star T / (T : ℝ) : ℝ) : EReal)) atTop ≤ 0`,
avoiding totalized real-valued `limsup` degeneracy when average regret diverges to `-∞`. -/
theorem corollary_limsup_ereal_onlineRegret_div_le_zero [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E}
    {D G γ β lam : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) (hγ : 0 < γ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hconv : ∀ t : ℕ, 1 ≤ t → IsFirstOrderConvex (f t))
    (hgrad : ∀ t : ℕ, 1 ≤ t → ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t : ℕ, 1 ≤ t → ‖x t - x_star‖ ≤ D) (hm0 : ‖m 0‖ ≤ G)
    (hm : ∀ t : ℕ, 1 ≤ t →
      m t = emaStep (betaSchedule β lam t) (m (t - 1)) (gradient (f t) (x t)))
    (hstep : ∀ t : ℕ, 1 ≤ t →
      x (t + 1) = geoAdaLerParamStep (gammaSchedule γ t) (x t) (m t))
    (h_prog : ∀ t : ℕ, 1 ≤ t → ‖x (t + 1) - x_star‖ ≤ ‖x t - x_star‖) :
    Filter.limsup (fun T : ℕ ↦ ((onlineRegret f x x_star T / (T : ℝ) : ℝ) : EReal)) atTop ≤ 0 :=
  limsup_ereal_regret_div_le_zero hlam0.le hlam1.le
    (onlineRegret_le_geoRegretBoundGamma_of_forall hD hG hγ hβ0 hβ1 hlam0 hlam1
      hconv hgrad hdist hm0 hm hstep h_prog)

/-- **Uniform Lower Bound on Average Online Regret**: when each `f_t` is convex,
`‖∇f_t(x^*)‖ ≤ G`, and `‖x_t - x^*‖ ≤ D` for `t ≥ 1`, first-order convexity gives
`f_t(x^*) - f_t(x_t) ≤ ⟪∇f_t(x^*), x^* - x_t⟫ ≤ G D`, so
`-(G * D) ≤ onlineRegret f x x_star T / (T : ℝ)` for every `T ≥ 1`. -/
theorem isBoundedUnder_ge_onlineRegret_div_of_grad_le [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : ℕ → E → ℝ} {x : ℕ → E} {x_star : E}
    {D G : ℝ} (hconv : ∀ t : ℕ, 1 ≤ t → IsFirstOrderConvex (f t))
    (hgrad_star : ∀ t : ℕ, 1 ≤ t → ‖gradient (f t) x_star‖ ≤ G)
    (hdist : ∀ t : ℕ, 1 ≤ t → ‖x t - x_star‖ ≤ D) :
    ∀ T ≥ 1, -(G * D) ≤ onlineRegret f x x_star T / (T : ℝ) := by
  intro T hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have h_term : ∀ t ∈ Finset.Icc 1 T, -(G * D) ≤ f t (x t) - f t x_star := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have h_sub := (hconv t ht1).sub_le_inner x_star (x t)
    have h_cs : ⟪gradient (f t) x_star, x_star - x t⟫_ℝ ≤
        ‖gradient (f t) x_star‖ * ‖x_star - x t‖ :=
      real_inner_le_norm _ _
    have hG_nn : 0 ≤ G := (norm_nonneg _).trans (hgrad_star t ht1)
    have h_prod : ‖gradient (f t) x_star‖ * ‖x_star - x t‖ ≤ G * D :=
      mul_le_mul (hgrad_star t ht1) (by rw [norm_sub_rev]; exact hdist t ht1)
        (norm_nonneg _) hG_nn
    linarith
  have h_sum : (T : ℝ) * (-(G * D)) ≤ onlineRegret f x x_star T := by
    calc
      (T : ℝ) * (-(G * D)) = ∑ _ ∈ Finset.Icc 1 T, -(G * D) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ onlineRegret f x x_star T := by
        rw [onlineRegret_def]
        exact Finset.sum_le_sum h_term
  exact (le_div_iff₀ hT_pos).mpr (by simpa [mul_comm] using h_sum)

/-- **`BddBelow` Guard for the Real `limsup` Set**: under convexity, `‖∇f_t(x^*)‖ ≤ G`, and
`‖x_t - x^*‖ ≤ D`, `{ a : ℝ | ∀ᶠ T : ℕ in atTop, onlineRegret f x x_star T / (T : ℝ) ≤ a }`
is bounded below by `-(G * D)`, so the real `Filter.limsup` is non-degenerate. -/
theorem bddBelow_limsup_set_of_grad_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : ℕ → E → ℝ} {x : ℕ → E} {x_star : E} {D G : ℝ}
    (hD : 0 ≤ D) (hG : 0 ≤ G)
    (hconv : ∀ t : ℕ, 1 ≤ t → IsFirstOrderConvex (f t))
    (hgrad_star : ∀ t : ℕ, 1 ≤ t → ‖gradient (f t) x_star‖ ≤ G)
    (hdist : ∀ t : ℕ, 1 ≤ t → ‖x t - x_star‖ ≤ D) :
    BddBelow { a : ℝ | ∀ᶠ T : ℕ in atTop, onlineRegret f x x_star T / (T : ℝ) ≤ a } := by
  have h_all : ∀ T : ℕ, -(G * D) ≤ onlineRegret f x x_star T / (T : ℝ) := fun T ↦ by
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · rw [onlineRegret_zero, zero_div, neg_nonpos]
      exact mul_nonneg hG hD
    · exact isBoundedUnder_ge_onlineRegret_div_of_grad_le hconv hgrad_star hdist T hT
  refine ⟨-(G * D), fun a ha ↦ ?_⟩
  change ∀ᶠ T : ℕ in atTop, onlineRegret f x x_star T / (T : ℝ) ≤ a at ha
  obtain ⟨T, hTa⟩ := ha.exists
  exact (h_all T).trans hTa

/-- **Corollary 1 (`GeoAdaMax`, `β = 0`)**: unconditional asymptotic average regret guarantee for
`GeoAdaMax` (`Filter.limsup (fun T ↦ onlineRegret f x x_star T / T) atTop ≤ 0`) without assuming
non-expansive step progress. -/
theorem corollary_limsup_onlineRegret_geoAdaMax_div_le_zero [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : ℕ → E → ℝ} {x m : ℕ → E} {x_star : E}
    {D G γ : ℝ} (hγ : 0 < γ)
    (hconv : ∀ t : ℕ, 1 ≤ t → IsFirstOrderConvex (f t))
    (hm0 : ‖m 0‖ ≤ G) (hm : ∀ t : ℕ, 1 ≤ t → m t = gradient (f t) (x t))
    (hgrad : ∀ t : ℕ, 1 ≤ t → ‖gradient (f t) (x t)‖ ≤ G)
    (hdist : ∀ t : ℕ, 1 ≤ t → ‖x t - x_star‖ ≤ D)
    (hstep : ∀ t : ℕ, 1 ≤ t →
      x (t + 1) = geoAdaMaxParamStep (gammaSchedule γ t) (x t) m t) :
    Filter.limsup (fun T : ℕ ↦ onlineRegret f x x_star T / (T : ℝ)) atTop ≤ 0 :=
  limsup_regret_div_le_zero (D := D) (G := G) (γ := γ) (β := 0) (lam := 0) le_rfl zero_le_one
    fun _ hT ↦ onlineRegret_geoAdaMax_le_geoRegretBoundGamma 0 hT hγ
      (fun t ht ↦ hconv t (Finset.mem_Icc.mp ht).1)
      hm0
      (fun t ht ↦ hm t (Finset.mem_Icc.mp ht).1)
      (fun t ht ↦ hgrad t (Finset.mem_Icc.mp ht).1)
      (fun t ht ↦ hdist t (Finset.mem_Icc.mp ht).1)
      (fun t ht ↦ hstep t (Finset.mem_Icc.mp ht).1)

end AsymptoticRegret

/-! ### Joint Intended-Domain 2D Witnesses (`β = 0` and `β = 1 / 4 > 0`) -/

section Benchmark2D

/-- Concrete 2D quadratic loss `f(x) = (1 / 2) ‖x‖²` on `EuclideanSpace ℝ (Fin 2)`. -/
def quadLoss2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2

private theorem quadLoss2D_sub_linear (x y : EuclideanSpace ℝ (Fin 2)) :
    quadLoss2D y - quadLoss2D x - ⟪x, y - x⟫_ℝ = (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  dsimp [quadLoss2D]
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]; ring

theorem hasGradientAt_quadLoss2D (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt quadLoss2D x x := by
  rw [← hasGradientWithinAt_univ, hasGradientWithinAt_iff_tendsto, nhdsWithin_univ]
  have h_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        ‖y - x‖⁻¹ * ‖quadLoss2D y - quadLoss2D x - ⟪x, y - x⟫_ℝ‖) =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - x‖ := by
    ext y; rw [quadLoss2D_sub_linear, Real.norm_of_nonneg (by positivity)]
    by_cases h : ‖y - x‖ = 0 <;> [simp [h]; field_simp [h]]
  rw [h_eq]
  have h_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - x‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  simpa using h_cont.tendsto x

@[simp, grind =]
theorem gradient_quadLoss2D (x : EuclideanSpace ℝ (Fin 2)) : gradient quadLoss2D x = x :=
  (hasGradientAt_quadLoss2D x).gradient

theorem isFirstOrderConvex_quadLoss2D : IsFirstOrderConvex quadLoss2D := by
  refine ⟨fun x ↦ (hasGradientAt_quadLoss2D x).differentiableAt, fun x y ↦ ?_⟩
  rw [gradient_quadLoss2D]
  have hdiff := quadLoss2D_sub_linear x y
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by positivity
  linarith

/-- Nonzero initial point `(3 / 5, 4 / 5)` on the unit circle of `EuclideanSpace ℝ (Fin 2)`. -/
def benchmarkInit2D : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]

theorem norm_sq_benchmarkInit2D : ‖benchmarkInit2D‖ ^ 2 = 1 := by
  rw [benchmarkInit2D, EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num

@[simp, grind =]
theorem norm_benchmarkInit2D : ‖benchmarkInit2D‖ = 1 := by
  have h := congrArg Real.sqrt norm_sq_benchmarkInit2D
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at h

theorem benchmarkInit2D_ne_zero : benchmarkInit2D ≠ 0 := by
  intro h; have hnorm : ‖benchmarkInit2D‖ = 0 := by simp [h]
  linarith [norm_benchmarkInit2D]

/-- Moving 2D `GeoAdaLer` trajectory on `quadLoss2D` with `x_1 = (3 / 5, 4 / 5)`, `γ = 1`, `β = 0`.
-/
def benchmarkIter2D : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => benchmarkInit2D
  | 1 => benchmarkInit2D
  | t + 2 =>
    geoAdaLerParamStep (gammaSchedule 1 (t + 1)) (benchmarkIter2D (t + 1)) (benchmarkIter2D (t + 1))

theorem benchmarkIter2D_succ {t : ℕ} (ht : 1 ≤ t) :
    benchmarkIter2D (t + 1) =
      geoAdaLerParamStep (gammaSchedule 1 t) (benchmarkIter2D t) (benchmarkIter2D t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [add_comm 1 k]; rfl

theorem benchmarkIter2D_one_ne_zero : benchmarkIter2D 1 ≠ 0 := benchmarkInit2D_ne_zero

theorem benchmarkIter2D_two_ne_one : benchmarkIter2D 2 ≠ benchmarkIter2D 1 := by
  intro h
  have hstep : benchmarkIter2D 2 - benchmarkIter2D 1 =
      -(gammaSchedule 1 1 / Real.sqrt (‖benchmarkInit2D‖ ^ 2 + 1)) • benchmarkInit2D := by
    change geoAdaLerParamStep (gammaSchedule 1 1) benchmarkInit2D benchmarkInit2D -
        benchmarkInit2D = _
    rw [geoAdaLerParamStep_def, neg_smul]; abel
  rw [h, sub_self, gammaSchedule_one] at hstep
  have hne : -(1 / Real.sqrt (‖benchmarkInit2D‖ ^ 2 + 1)) • benchmarkInit2D ≠ 0 :=
    smul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero (by positivity))) benchmarkInit2D_ne_zero
  exact hne hstep.symm

private theorem norm_geoAdaLerParamStep_self_le (v : EuclideanSpace ℝ (Fin 2)) {t : ℕ}
    (ht : 1 ≤ t) : ‖geoAdaLerParamStep (gammaSchedule 1 t) v v‖ ≤ ‖v‖ := by
  let c : ℝ := gammaSchedule 1 t / Real.sqrt (‖v‖ ^ 2 + 1)
  have h_eq : geoAdaLerParamStep (gammaSchedule 1 t) v v = (1 - c) • v := by
    rw [geoAdaLerParamStep_def, sub_smul, one_smul]
  have hsqrt_t : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr ht)
  have hsqrt_v : (1 : ℝ) ≤ Real.sqrt (‖v‖ ^ 2 + 1) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖v‖])
  have hc0 : 0 ≤ c := by dsimp [c]; rw [gammaSchedule_def]; positivity
  have hc1 : c ≤ 1 := by
    dsimp [c]; rw [gammaSchedule_def]
    exact (div_le_self (by positivity) hsqrt_v).trans (div_le_self zero_le_one hsqrt_t)
  rw [h_eq, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hc1)]
  exact mul_le_of_le_one_left (norm_nonneg v) (sub_le_self 1 hc0)

theorem norm_benchmarkIter2D_succ_le {t : ℕ} (ht : 1 ≤ t) :
    ‖benchmarkIter2D (t + 1)‖ ≤ ‖benchmarkIter2D t‖ := by
  rw [benchmarkIter2D_succ ht]; exact norm_geoAdaLerParamStep_self_le (benchmarkIter2D t) ht

theorem norm_benchmarkIter2D_le_one (t : ℕ) : ‖benchmarkIter2D t‖ ≤ 1 := by
  induction t with
  | zero => simp [benchmarkIter2D]
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp [benchmarkIter2D]
    · exact (norm_benchmarkIter2D_succ_le ht).trans ih

/-- Moving 2D `β = 0` trajectory `benchmarkIter2D` satisfies all hypotheses of
`onlineRegret_le_geoRegretBound` with `D = 1, G = 1, β = 0, λ = 1 / 2` for every `T ≥ 1`. -/
theorem benchmarkIter2D_regret_le (T : ℕ) (hT : 1 ≤ T) :
    onlineRegret (fun _ ↦ quadLoss2D) benchmarkIter2D (0 : EuclideanSpace ℝ (Fin 2)) T ≤
      geoRegretBound 1 1 0 (1 / 2) T := by
  let m := dynamicEma (betaSchedule 0 (1 / 2)) (fun k ↦ gradient quadLoss2D (benchmarkIter2D k))
  refine onlineRegret_le_geoRegretBound (m := m) hT zero_le_one zero_le_one le_rfl zero_lt_one
    (by norm_num) (by norm_num) (fun _ _ ↦ isFirstOrderConvex_quadLoss2D)
    (fun t _ ↦ by rw [gradient_quadLoss2D]; exact norm_benchmarkIter2D_le_one t)
    (fun t _ ↦ by rw [sub_zero]; exact norm_benchmarkIter2D_le_one t)
    (by simp [m]) (fun _ ht ↦ dynamicEma_eq_emaStep (Finset.mem_Icc.mp ht).1)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hmt : m t = benchmarkIter2D t := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht1; rw [add_comm 1 k]; simp [m]
    rw [hmt]; exact benchmarkIter2D_succ ht1
  · rw [sub_zero, sub_zero]; exact norm_benchmarkIter2D_succ_le (Finset.mem_Icc.mp ht).1

theorem benchmarkIter2D_limsup_le_zero :
    Filter.limsup
        (fun T : ℕ ↦
          onlineRegret (fun _ ↦ quadLoss2D) benchmarkIter2D
            (0 : EuclideanSpace ℝ (Fin 2)) T / (T : ℝ))
        atTop ≤ 0 :=
  limsup_regret_div_le_zero_of_geoRegretBound (D := 1) (G := 1) (β := 0) (lam := 1 / 2)
    (by norm_num) (by norm_num) benchmarkIter2D_regret_le

/-- Scalar `(a_t, b_t)` recurrence for a moving 2D `GeoAdaLer` trajectory with positive momentum
`β = 1 / 4 > 0`, `λ = 1 / 2`, `γ = 1` on `quadLoss2D`. -/
def benchmarkBetaPair : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (1, 3 / 4)
  | t + 2 =>
    let ab := benchmarkBetaPair (t + 1)
    let aNext := ab.1 - (gammaSchedule 1 (t + 1) / Real.sqrt (ab.2 ^ 2 + 1)) * ab.2
    let βNext := betaSchedule (1 / 4) (1 / 2) (t + 2)
    (aNext, βNext * ab.2 + (1 - βNext) * aNext)

/-- 2D `GeoAdaLer` iterate sequence with `β = 1 / 4 > 0`, `λ = 1 / 2`, `γ = 1`. -/
def benchmarkBetaIter2D (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (benchmarkBetaPair t).1 • benchmarkInit2D

/-- 2D `GeoAdaLer` dynamic-EMA momentum sequence matching `benchmarkBetaIter2D`. -/
def benchmarkBetaMom2D (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  (benchmarkBetaPair t).2 • benchmarkInit2D

private theorem benchmarkBetaPair_succ {t : ℕ} (ht : 1 ≤ t) :
    let ab := benchmarkBetaPair t
    let aNext := ab.1 - (gammaSchedule 1 t / Real.sqrt (ab.2 ^ 2 + 1)) * ab.2
    let βNext := betaSchedule (1 / 4) (1 / 2) (t + 1)
    benchmarkBetaPair (t + 1) = (aNext, βNext * ab.2 + (1 - βNext) * aNext) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht; rw [add_comm 1 k]; rfl

private theorem benchmarkBetaPair_two : benchmarkBetaPair 2 = (2 / 5, 71 / 160) := by
  have h := benchmarkBetaPair_succ (t := 1) le_rfl
  dsimp only at h
  have h1 : benchmarkBetaPair 1 = (1, 3 / 4) := rfl
  have hsqrt : Real.sqrt ((3 / 4 : ℝ) ^ 2 + 1) = 5 / 4 := by
    rw [show (3 / 4 : ℝ) ^ 2 + 1 = (5 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hβ2 : betaSchedule (1 / 4 : ℝ) (1 / 2) 2 = 1 / 8 := by simp [betaSchedule_def]; norm_num
  rw [h1, gammaSchedule_one, hsqrt, hβ2] at h
  rw [h]; norm_num

private theorem benchmarkBetaPair_three_bounds :
    (93 / 1120 : ℝ) ≤ (benchmarkBetaPair 3).1 ∧ (benchmarkBetaPair 3).1 ≤ 2 / 5 ∧
      0 ≤ (benchmarkBetaPair 3).2 ∧
      (benchmarkBetaPair 3).2 ≤ (4 / 3) * (benchmarkBetaPair 3).1 := by
  have h := benchmarkBetaPair_succ (t := 2) (by decide)
  dsimp only at h
  rw [benchmarkBetaPair_two] at h
  have hβ3 : betaSchedule (1 / 4 : ℝ) (1 / 2) 3 = 1 / 16 := by simp [betaSchedule_def]; norm_num
  rw [hβ3] at h
  set delta := (gammaSchedule 1 2 / Real.sqrt ((71 / 160 : ℝ) ^ 2 + 1)) * (71 / 160)
  have hdelta0 : 0 ≤ delta := by dsimp [delta]; rw [gammaSchedule_def]; positivity
  have hsqrt2 : (7 / 5 : ℝ) < Real.sqrt (2 : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_g : (1 : ℝ) ≤ Real.sqrt ((71 / 160 : ℝ) ^ 2 + 1) :=
    Real.one_le_sqrt.mpr (by norm_num)
  have hdelta1 : delta ≤ 71 / 224 := by
    have hgam0 : 0 ≤ gammaSchedule 1 2 := (gammaSchedule_pos zero_lt_one (by decide : 1 ≤ 2)).le
    have hgam : gammaSchedule 1 2 ≤ 5 / 7 := by
      rw [gammaSchedule_def]; push_cast
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hfac : gammaSchedule 1 2 / Real.sqrt ((71 / 160 : ℝ) ^ 2 + 1) ≤ 5 / 7 :=
      (div_le_self hgam0 hsqrt_g).trans hgam
    calc
      delta ≤ (5 / 7 : ℝ) * (71 / 160) :=
        mul_le_mul_of_nonneg_right hfac (by norm_num)
      _ = 71 / 224 := by norm_num
  have ha3 : (benchmarkBetaPair 3).1 = 2 / 5 - delta := by rw [h]
  have hb3 : (benchmarkBetaPair 3).2 =
      (1 / 16 : ℝ) * (71 / 160) + (15 / 16) * (2 / 5 - delta) := by
    rw [h]; dsimp only; ring
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem benchmarkBetaPair_ge_three_inv : ∀ t : ℕ, 3 ≤ t →
    0 < (benchmarkBetaPair t).1 ∧ (benchmarkBetaPair t).1 ≤ 1 ∧
      0 ≤ (benchmarkBetaPair t).2 ∧
      (benchmarkBetaPair t).2 ≤ (4 / 3) * (benchmarkBetaPair t).1 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    have hb := benchmarkBetaPair_three_bounds
    exact ⟨by linarith, by linarith, hb.2.2.1, hb.2.2.2⟩
  | succ t ht3 ih =>
    obtain ⟨ha_pos, ha_le, hb_nonneg, hb_le⟩ := ih
    have h := benchmarkBetaPair_succ (by omega : 1 ≤ t)
    dsimp only at h
    set a := (benchmarkBetaPair t).1
    set b := (benchmarkBetaPair t).2
    set δ := (gammaSchedule 1 t / Real.sqrt (b ^ 2 + 1)) * b
    have hsqrt_t : (5 / 3 : ℝ) < Real.sqrt (t : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      have ht_cast : (3 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht3
      linarith
    have hsqrt_b : (1 : ℝ) ≤ Real.sqrt (b ^ 2 + 1) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg b])
    have hgam0 : 0 ≤ gammaSchedule 1 t := (gammaSchedule_pos zero_lt_one (by omega : 1 ≤ t)).le
    have hgam_le : gammaSchedule 1 t ≤ 3 / 5 := by
      rw [gammaSchedule_def, div_le_iff₀ (by positivity)]
      linarith
    have hfac_le : gammaSchedule 1 t / Real.sqrt (b ^ 2 + 1) ≤ 3 / 5 :=
      (div_le_self hgam0 hsqrt_b).trans hgam_le
    have hδ0 : 0 ≤ δ := by dsimp [δ]; rw [gammaSchedule_def]; positivity
    have hδ_le : δ ≤ (4 / 5 : ℝ) * a := by
      calc
        δ ≤ (3 / 5 : ℝ) * b := mul_le_mul_of_nonneg_right hfac_le hb_nonneg
        _ ≤ (3 / 5 : ℝ) * ((4 / 3) * a) := mul_le_mul_of_nonneg_left hb_le (by norm_num)
        _ = (4 / 5 : ℝ) * a := by ring
    have haNext : (benchmarkBetaPair (t + 1)).1 = a - δ := by rw [h]
    have haNext_low : (1 / 5 : ℝ) * a ≤ (benchmarkBetaPair (t + 1)).1 := by linarith
    have haNext_pos : 0 < (benchmarkBetaPair (t + 1)).1 := by linarith
    have haNext_le : (benchmarkBetaPair (t + 1)).1 ≤ 1 := by linarith
    set βNext := betaSchedule (1 / 4 : ℝ) (1 / 2) (t + 1)
    have hβ0 : 0 ≤ βNext := betaSchedule_nonneg (by norm_num) (by norm_num) (t + 1)
    have hβ_le : βNext ≤ 1 / 32 := by
      dsimp only [βNext]
      rw [betaSchedule_def, Nat.add_sub_cancel]
      have hpow : (1 / 2 : ℝ) ^ t ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) ht3
      linarith
    have hβ1 : βNext ≤ 1 := by linarith
    have hbNext_eq : (benchmarkBetaPair (t + 1)).2 =
        βNext * b + (1 - βNext) * (benchmarkBetaPair (t + 1)).1 := by
      rw [h]
    have hbNext_nonneg : 0 ≤ (benchmarkBetaPair (t + 1)).2 := by
      rw [hbNext_eq]
      exact add_nonneg (mul_nonneg hβ0 hb_nonneg) (mul_nonneg (sub_nonneg.mpr hβ1) haNext_pos.le)
    have hb_step_le : βNext * b ≤ (5 / 24 : ℝ) * (benchmarkBetaPair (t + 1)).1 := by
      have hb_bound : b ≤ (20 / 3 : ℝ) * (benchmarkBetaPair (t + 1)).1 := by linarith
      calc
        βNext * b ≤ (1 / 32 : ℝ) * ((20 / 3 : ℝ) * (benchmarkBetaPair (t + 1)).1) :=
          mul_le_mul hβ_le hb_bound hb_nonneg (by norm_num)
        _ = (5 / 24 : ℝ) * (benchmarkBetaPair (t + 1)).1 := by ring
    have h1β_le : (1 - βNext) * (benchmarkBetaPair (t + 1)).1 ≤ (benchmarkBetaPair (t + 1)).1 :=
      mul_le_of_le_one_left haNext_pos.le (sub_le_self 1 hβ0)
    have hbNext_le :
        (benchmarkBetaPair (t + 1)).2 ≤ (4 / 3 : ℝ) * (benchmarkBetaPair (t + 1)).1 := by
      rw [hbNext_eq]
      linarith
    exact ⟨haNext_pos, haNext_le, hbNext_nonneg, hbNext_le⟩

private theorem benchmarkBetaPair_all_bounds {t : ℕ} (ht : 1 ≤ t) :
    0 ≤ (benchmarkBetaPair t).1 ∧ (benchmarkBetaPair t).1 ≤ 1 ∧
      (benchmarkBetaPair (t + 1)).1 ≤ (benchmarkBetaPair t).1 := by
  rcases (by omega : t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | ht3
  · change 0 ≤ (benchmarkBetaPair 1).1 ∧ (benchmarkBetaPair 1).1 ≤ 1 ∧
      (benchmarkBetaPair 2).1 ≤ (benchmarkBetaPair 1).1
    rw [benchmarkBetaPair_two]
    have h1 : (benchmarkBetaPair 1).1 = 1 := rfl
    rw [h1]; norm_num
  · have hb2 := benchmarkBetaPair_two
    have hb3 := benchmarkBetaPair_three_bounds
    change 0 ≤ (benchmarkBetaPair 2).1 ∧ (benchmarkBetaPair 2).1 ≤ 1 ∧
      (benchmarkBetaPair 3).1 ≤ (benchmarkBetaPair 2).1
    rw [hb2]; exact ⟨by norm_num, by norm_num, hb3.2.1⟩
  · obtain ⟨ha0, ha1, hb0, _⟩ := benchmarkBetaPair_ge_three_inv t ht3
    have h := benchmarkBetaPair_succ (by omega : 1 ≤ t)
    dsimp only at h
    have haNext : (benchmarkBetaPair (t + 1)).1 =
        (benchmarkBetaPair t).1 -
          (gammaSchedule 1 t / Real.sqrt ((benchmarkBetaPair t).2 ^ 2 + 1)) *
            (benchmarkBetaPair t).2 := by
      rw [h]
    have hδ0 : 0 ≤ (gammaSchedule 1 t / Real.sqrt ((benchmarkBetaPair t).2 ^ 2 + 1)) *
        (benchmarkBetaPair t).2 := by
      rw [gammaSchedule_def]; positivity
    exact ⟨ha0.le, ha1, by linarith⟩

theorem benchmarkBetaIter2D_two_ne_one : benchmarkBetaIter2D 2 ≠ benchmarkBetaIter2D 1 := by
  intro h
  have hnorm := congrArg norm h
  rw [benchmarkBetaIter2D, benchmarkBetaIter2D, norm_smul, norm_smul, norm_benchmarkInit2D,
    mul_one, mul_one, benchmarkBetaPair_two] at hnorm
  have h1 : (benchmarkBetaPair 1).1 = 1 := rfl
  rw [h1] at hnorm
  norm_num at hnorm

/-- Moving 2D positive-momentum witness (`β = 1 / 4 > 0`, `λ = 1 / 2`, `γ = 1`):
jointly inhabits ALL hypotheses of `onlineRegret_le_geoRegretBound` on `EuclideanSpace ℝ (Fin 2)`
for every horizon `T ≥ 1`. -/
theorem benchmarkBetaIter2D_regret_le (T : ℕ) (hT : 1 ≤ T) :
    onlineRegret (fun _ ↦ quadLoss2D) benchmarkBetaIter2D (0 : EuclideanSpace ℝ (Fin 2)) T ≤
      geoRegretBound 1 1 (1 / 4) (1 / 2) T := by
  refine onlineRegret_le_geoRegretBound (m := benchmarkBetaMom2D) hT zero_le_one zero_le_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ ↦ isFirstOrderConvex_quadLoss2D)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (by simp [benchmarkBetaMom2D, benchmarkBetaPair])
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have hb := benchmarkBetaPair_all_bounds (Finset.mem_Icc.mp ht).1
    rw [gradient_quadLoss2D, benchmarkBetaIter2D, norm_smul, norm_benchmarkInit2D, mul_one,
      Real.norm_of_nonneg hb.1]
    exact hb.2.1
  · have hb := benchmarkBetaPair_all_bounds (Finset.mem_Icc.mp ht).1
    rw [sub_zero, benchmarkBetaIter2D, norm_smul, norm_benchmarkInit2D, mul_one,
      Real.norm_of_nonneg hb.1]
    exact hb.2.1
  · have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    rw [gradient_quadLoss2D, benchmarkBetaMom2D, benchmarkBetaMom2D, benchmarkBetaIter2D,
      emaStep_def, smul_smul, smul_smul, ← add_smul]
    rcases (by omega : t = 1 ∨ 2 ≤ t) with rfl | ht2
    · have hb0 : (benchmarkBetaPair 0).2 = 0 := rfl
      have hb1 : (benchmarkBetaPair 1).2 = 3 / 4 := rfl
      have ha1 : (benchmarkBetaPair 1).1 = 1 := rfl
      simp [hb0, hb1, ha1, betaSchedule_one]; norm_num
    · have hsuc := benchmarkBetaPair_succ (by omega : 1 ≤ t - 1)
      rw [show t - 1 + 1 = t by omega] at hsuc
      rw [hsuc]
  · have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hnorm_m : ‖benchmarkBetaMom2D t‖ = |(benchmarkBetaPair t).2| := by
      rw [benchmarkBetaMom2D, norm_smul, norm_benchmarkInit2D, mul_one, Real.norm_eq_abs]
    rw [benchmarkBetaIter2D, benchmarkBetaIter2D, benchmarkBetaPair_succ ht1]
    dsimp only
    rw [geoAdaLerParamStep_def, hnorm_m, sq_abs, benchmarkBetaMom2D, smul_smul, ← sub_smul]
  · have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hb_t := benchmarkBetaPair_all_bounds ht1
    have hb_next := benchmarkBetaPair_all_bounds (Nat.le_succ_of_le ht1)
    rw [sub_zero, sub_zero, benchmarkBetaIter2D, benchmarkBetaIter2D, norm_smul, norm_smul,
      norm_benchmarkInit2D, mul_one, mul_one, Real.norm_of_nonneg hb_t.1,
      Real.norm_of_nonneg hb_next.1]
    exact hb_t.2.2

theorem benchmarkBetaIter2D_limsup_le_zero :
    Filter.limsup
        (fun T : ℕ ↦
          onlineRegret (fun _ ↦ quadLoss2D) benchmarkBetaIter2D
            (0 : EuclideanSpace ℝ (Fin 2)) T / (T : ℝ))
        atTop ≤ 0 :=
  limsup_regret_div_le_zero_of_geoRegretBound (D := 1) (G := 1) (β := 1 / 4) (lam := 1 / 2)
    (by norm_num) (by norm_num) benchmarkBetaIter2D_regret_le

end Benchmark2D

end Papers.arxiv_2405_16255
