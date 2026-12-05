module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Nikita Doikov, Martin
   Jaggi, "Improving Stochastic Cubic Newton with Momentum", arXiv:2410.19644,
   https://arxiv.org/abs/2410.19644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19644.CubicStep
public import Papers.arxiv_2410_19644.MomentumBounds

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Polish.Basic


/-!
# Convex One-Step Recurrence, Inversion, and Momentum Noise Cancellation

One-step expectation recurrence, abstract convex recurrence inversion (Repairs A and B), and
momentum noise cancellation for Stochastic Cubic Newton with Momentum (SCNM) from Chayti, Doikov,
and Jaggi, *Improving Stochastic Cubic Newton with Momentum* (`arXiv:2410.19644`, Section 3.3 and
Appendix C.4). All proofs use standard Lean axioms only.

## Main declarations

* `composite_convex_step_recurrence`: composite convex one-step expectation recurrence.
* `convex_recurrence_min_le_of_nonneg`: Repair A recurrence inversion under `0 ≤ a_t`.
* `convex_recurrence_min_le_unconditional`: Repair B unconditional recurrence inversion.
* `composite_convex_avg_noise_le`: average momentum-cancellation noise bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_19644

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Private Algebraic Helpers -/

section AlgebraicHelpers

private lemma add_rpow_two_thirds_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ ((2 : ℝ) / 3) ≤ u ^ ((2 : ℝ) / 3) + v ^ ((2 : ℝ) / 3) := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · simp [show u = 0 by linarith, show v = 0 by linarith]
  · have hle : ∀ {w : ℝ}, 0 ≤ w → w ≤ u + v → w / (u + v) ≤ (w / (u + v)) ^ ((2 : ℝ) / 3) := by
      intro w hw hwu; rcases eq_or_lt_of_le hw with rfl | hwpos
      · simp
      · exact (Real.rpow_one _).symm.trans_le <| Real.rpow_le_rpow_of_exponent_ge
          (div_pos hwpos hpos) ((div_le_one hpos).mpr hwu) (by norm_num)
    have hdu := hle hu (by linarith); have hdv := hle hv (by linarith)
    rw [Real.div_rpow hu hpos.le] at hdu; rw [Real.div_rpow hv hpos.le] at hdv
    have h1 : (1 : ℝ) = u / (u + v) + v / (u + v) := by rw [← add_div, div_self hpos.ne']
    exact (one_le_div (Real.rpow_pos_of_pos hpos _)).mp <| by
      linarith [add_div (u ^ ((2 : ℝ) / 3)) (v ^ ((2 : ℝ) / 3)) ((u + v) ^ ((2 : ℝ) / 3))]

private lemma max_rpow_le_add {u v p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (max u v) ^ p ≤ u ^ p + v ^ p := by
  rcases le_total u v with h | h
  · rw [max_eq_right h]; linarith [Real.rpow_nonneg hu p]
  · rw [max_eq_left h]; linarith [Real.rpow_nonneg hv p]

private lemma four_mul_sqrt3_mul_ten_rpow_le :
    4 * Real.sqrt 3 * (10 : ℝ) ^ ((3 : ℝ) / 4) ≤ 40 := by
  have h4 : (4 * Real.sqrt 3 * (10 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) ≤ (40 : ℝ) ^ (4 : ℕ) := by
    have hsq3 : Real.sqrt 3 ^ (4 : ℕ) = 9 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
    have h10 : ((10 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 1000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]; norm_num
    rw [mul_pow, mul_pow, hsq3, h10]; norm_num
  by_contra hlt; push Not at hlt
  linarith [pow_lt_pow_left₀ hlt (by norm_num : (0 : ℝ) ≤ 40) (by norm_num : 4 ≠ 0)]

end AlgebraicHelpers

/-! ### 2. Composite Convex One-Step Expectation Recurrence -/

section CompositeOneStep

variable {d : ℕ} {Ω : Type*}

/-- **Composite convex one-step expectation recurrence**: combining
`IsCompositeCubicStep.exists_subgradient_progress`, `convex_composite_subgrad_bound`, and Jensen's
inequality for `u ↦ u ^ (3 / 2)` on `[0, ∞)` yields
`(1 / (1008 √M D^(3 / 2))) * F_{t+1}^(3 / 2) - a_t ≤ F_t - F_{t+1}`. -/
theorem composite_convex_step_recurrence {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L M D : ℝ} (hM : 0 < M) (hLM : L ≤ M) (hD : 0 < D)
    {fTilde ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hfTilde : TauCeti.HasLipschitzHessian L fTilde)
    (hfTilde_conv : ConvexOn ℝ Set.univ fTilde) (hψ : ConvexOn ℝ Set.univ ψ)
    {xStar : EuclideanSpace ℝ (Fin d)} (hxStar : ∀ z, fTilde xStar + ψ xStar ≤ fTilde z + ψ z)
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {t : ℕ}
    (hH_symm : ∀ ω, (H t ω).IsSymm)
    (hstep : ∀ ω, IsCompositeCubicStep M (g t ω) (H t ω) ψ (x t ω) (x (t + 1) ω))
    (hbdd : ∀ ω, ‖x (t + 1) ω - xStar‖ ≤ D)
    (hf_int_t : Integrable (fun ω ↦ fTilde (x t ω) + ψ (x t ω)) μ)
    (hf_int_succ : Integrable (fun ω ↦ fTilde (x (t + 1) ω) + ψ (x (t + 1) ω)) μ)
    (hf_rpow_int : Integrable (fun ω ↦
      ((fTilde (x (t + 1) ω) + ψ (x (t + 1) ω)) - (fTilde xStar + ψ xStar)) ^ ((3 : ℝ) / 2)) μ)
    (hr_int : Integrable (fun ω ↦ ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ)) μ)
    (hg_int : Integrable (fun ω ↦ ‖g t ω - gradient fTilde (x t ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hH_int : Integrable (fun ω ↦ ‖H t ω - hessianMatrix fTilde (x t ω)‖ ^ (3 : ℕ)) μ) :
    (1 / (1008 * Real.sqrt M * D ^ ((3 : ℝ) / 2))) *
          ((∫ ω, (fTilde (x (t + 1) ω) + ψ (x (t + 1) ω)) ∂μ) - (fTilde xStar + ψ xStar)) ^
            ((3 : ℝ) / 2) -
        ∫ ω, (4 * ‖g t ω - gradient fTilde (x t ω)‖ ^ ((3 : ℝ) / 2) / Real.sqrt M +
          73 * ‖H t ω - hessianMatrix fTilde (x t ω)‖ ^ (3 : ℕ) / M ^ (2 : ℕ) -
          M * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) / 72) ∂μ ≤
      ((∫ ω, (fTilde (x t ω) + ψ (x t ω)) ∂μ) - (fTilde xStar + ψ xStar)) -
        ((∫ ω, (fTilde (x (t + 1) ω) + ψ (x (t + 1) ω)) ∂μ) - (fTilde xStar + ψ xStar)) := by
  let δ : Ω → ℝ := fun ω ↦ (fTilde (x (t + 1) ω) + ψ (x (t + 1) ω)) - (fTilde xStar + ψ xStar)
  let noise : Ω → ℝ := fun ω ↦
    4 * ‖g t ω - gradient fTilde (x t ω)‖ ^ ((3 : ℝ) / 2) / Real.sqrt M +
      73 * ‖H t ω - hessianMatrix fTilde (x t ω)‖ ^ (3 : ℕ) / M ^ (2 : ℕ) -
      M * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) / 72
  have hδ_nn : ∀ ω, 0 ≤ δ ω := fun ω ↦ sub_nonneg.mpr (hxStar (x (t + 1) ω))
  have hD32_pos : 0 < D ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hD _
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hpt : ∀ ω,
      (1 / (1008 * Real.sqrt M * D ^ ((3 : ℝ) / 2))) * (δ ω) ^ ((3 : ℝ) / 2) - noise ω ≤
        (fTilde (x t ω) + ψ (x t ω)) - (fTilde (x (t + 1) ω) + ψ (x (t + 1) ω)) := fun ω ↦ by
    obtain ⟨vψ, hvψ_mem, _, hprog⟩ :=
      (hstep ω).exists_subgradient_progress hM hLM hfTilde hfTilde_conv hψ (hH_symm ω)
    have hpow := Real.rpow_le_rpow (hδ_nn ω)
      (convex_composite_subgrad_bound hfTilde_conv hfTilde.differentiable hvψ_mem (hbdd ω))
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.mul_rpow hD.le (norm_nonneg _)] at hpow
    have hscale : (1 / (1008 * Real.sqrt M * D ^ ((3 : ℝ) / 2))) * (δ ω) ^ ((3 : ℝ) / 2) ≤
        (1 / (1008 * Real.sqrt M)) * ‖gradient fTilde (x (t + 1) ω) + vψ‖ ^ ((3 : ℝ) / 2) :=
      (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq
        (by field_simp [hsqrtM_pos.ne', hD32_pos.ne'])
    rw [norm_sub_rev (x t ω) (x (t + 1) ω), norm_sub_rev (gradient fTilde (x t ω)) (g t ω),
      norm_sub_rev (hessianMatrix fTilde (x t ω)) (H t ω)] at hprog
    dsimp only [noise]; linarith
  have hnoise_int : Integrable noise μ :=
    (((hg_int.const_mul 4).div_const _).add ((hH_int.const_mul 73).div_const _)).sub
      ((hr_int.const_mul M).div_const 72)
  have hL_int : Integrable
      (fun ω ↦ (1 / (1008 * Real.sqrt M * D ^ ((3 : ℝ) / 2))) * (δ ω) ^ ((3 : ℝ) / 2) - noise ω)
      μ := (hf_rpow_int.const_mul _).sub hnoise_int
  have hint := integral_mono hL_int (hf_int_t.sub hf_int_succ) hpt
  simp only [Pi.sub_apply] at hint
  rw [integral_sub (hf_rpow_int.const_mul _) hnoise_int, integral_const_mul,
    integral_sub hf_int_t hf_int_succ] at hint
  have hδ_mean : ∫ ω, δ ω ∂μ =
      (∫ ω, (fTilde (x (t + 1) ω) + ψ (x (t + 1) ω)) ∂μ) - (fTilde xStar + ψ xStar) := by
    dsimp only [δ]; rw [integral_sub hf_int_succ (integrable_const _), integral_const,
      probReal_univ, one_smul]
  have hjensen := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).map_integral_le
    (Real.continuous_rpow_const (by norm_num)).continuousOn isClosed_Ici
    (Eventually.of_forall fun ω ↦ Set.mem_Ici.mpr (hδ_nn ω))
    (hf_int_succ.sub (integrable_const _)) hf_rpow_int
  rw [hδ_mean] at hjensen
  linarith [mul_le_mul_of_nonneg_left hjensen
    (show 0 ≤ 1 / (1008 * Real.sqrt M * D ^ ((3 : ℝ) / 2)) by positivity)]

end CompositeOneStep

/-! ### 3. Abstract Convex Recurrence Bounds (Repairs A and B) -/

section AbstractRecurrence

private lemma sum_a_le_of_avg {M A : ℝ} {T : ℕ} {a : ℕ → ℝ} (hM : 0 < M) (hT : 1 ≤ T)
    (ha_avg : (Real.sqrt M / (T : ℝ)) * ∑ t ∈ Finset.range T, a t ≤ A) :
    ∑ t ∈ Finset.range T, a t ≤ (T : ℝ) * A / Real.sqrt M := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrtM : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hmul := mul_le_mul_of_nonneg_left ha_avg (show 0 ≤ (T : ℝ) / Real.sqrt M by positivity)
  linarith [show ∑ t ∈ Finset.range T, a t =
      (T : ℝ) / Real.sqrt M * (Real.sqrt M / (T : ℝ) * ∑ t ∈ Finset.range T, a t) by
        field_simp [hT_pos.ne', hsqrtM.ne'],
    show (T : ℝ) / Real.sqrt M * A = (T : ℝ) * A / Real.sqrt M by ring]

/-- **Abstract convex recurrence bound (Repair A, nonnegative `a_t`)**: under the one-step
recurrence `C * F_{t+1}^(3 / 2) - a_t ≤ F_t - F_{t+1}` and `0 ≤ a_t` for `t < T`,
`min_{0 ≤ t ≤ T} F_t ≤ 36 / (C^2 T^2) + F_0 exp(-T / 3) + (3 A / (C √M))^(2 / 3)`. -/
theorem convex_recurrence_min_le_of_nonneg {C M A : ℝ} {T : ℕ} {F a : ℕ → ℝ}
    (hC : 0 < C) (hM : 0 < M) (hT : 1 ≤ T) (hF_nn : ∀ t ≤ T, 0 ≤ F t)
    (hrec : ∀ t < T, C * (F (t + 1)) ^ ((3 : ℝ) / 2) - a t ≤ F t - F (t + 1))
    (ha_nn : ∀ t < T, 0 ≤ a t) (hA_nn : 0 ≤ A)
    (ha_avg : (Real.sqrt M / (T : ℝ)) * ∑ t ∈ Finset.range T, a t ≤ A) :
    (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T)) F ≤
      36 / (C ^ (2 : ℕ) * (T : ℝ) ^ (2 : ℕ)) +
        F 0 * Real.exp (-(T : ℝ) / 3) + (3 * A / (C * Real.sqrt M)) ^ ((2 : ℝ) / 3) := by
  set ε : ℝ := (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T)) F
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hε_le : ∀ t ≤ T, ε ≤ F t := fun t ht ↦
    Finset.inf'_le F (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  have hε_nn : 0 ≤ ε :=
    Finset.le_inf' _ _ fun t ht ↦ hF_nn t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
  have hF0_nn : 0 ≤ F 0 := hF_nn 0 (Nat.zero_le T)
  have ht1_nn : 0 ≤ 36 / (C ^ (2 : ℕ) * (T : ℝ) ^ (2 : ℕ)) := by positivity
  have ht2_nn : 0 ≤ F 0 * Real.exp (-(T : ℝ) / 3) := by positivity
  have ht3_nn : 0 ≤ (3 * A / (C * Real.sqrt M)) ^ ((2 : ℝ) / 3) :=
    Real.rpow_nonneg (by positivity) _
  rcases eq_or_lt_of_le hε_nn with hε0 | hε_pos
  · rw [← hε0]; linarith
  · have hF_pos : ∀ t ≤ T, 0 < F t := fun t ht ↦ lt_of_lt_of_le hε_pos (hε_le t ht)
    have hε32_pos : 0 < ε ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hε_pos _
    have hε32_eq : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hε_pos.le (by norm_num)]; norm_num
    have hstep_inv : ∀ t ∈ Finset.range T,
        (C / 2) * (1 + (Real.log (F (t + 1)) - Real.log (F t))) - a t / (2 * ε ^ ((3 : ℝ) / 2)) ≤
          1 / Real.sqrt (F (t + 1)) - 1 / Real.sqrt (F t) := fun t ht ↦ by
      have htT : t < T := Finset.mem_range.mp ht
      have hFt_pos := hF_pos t htT.le; have hFs_pos := hF_pos (t + 1) htT
      have hu_pos := Real.sqrt_pos.mpr hFt_pos; have hv_pos := Real.sqrt_pos.mpr hFs_pos
      have hden_pos : 0 < 2 * F t * Real.sqrt (F (t + 1)) := by positivity
      have hdiv_conc : (F t - F (t + 1)) / (2 * F t * Real.sqrt (F (t + 1))) ≤
          1 / Real.sqrt (F (t + 1)) - 1 / Real.sqrt (F t) :=
        (div_le_div_of_nonneg_right (show F t - F (t + 1) ≤
            2 * Real.sqrt (F t) * (Real.sqrt (F t) - Real.sqrt (F (t + 1))) by
          nlinarith [sq_nonneg (Real.sqrt (F t) - Real.sqrt (F (t + 1))),
            Real.sq_sqrt hFt_pos.le, Real.sq_sqrt hFs_pos.le]) hden_pos.le).trans_eq <| by
          have hsq := Real.mul_self_sqrt hFt_pos.le
          field_simp [hFt_pos.ne', hu_pos.ne', hv_pos.ne']; nlinarith
      have hFs32 : (F (t + 1)) ^ ((3 : ℝ) / 2) = F (t + 1) * Real.sqrt (F (t + 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hFs_pos.le (by norm_num)]; norm_num
      have hsplit : (C * (F (t + 1)) ^ ((3 : ℝ) / 2) - a t) / (2 * F t * Real.sqrt (F (t + 1))) =
          (C / 2) * (F (t + 1) / F t) - a t / (2 * F t * Real.sqrt (F (t + 1))) := by
        rw [sub_div, hFs32]; field_simp [hFt_pos.ne', hv_pos.ne']
      have ha_le : a t / (2 * F t * Real.sqrt (F (t + 1))) ≤ a t / (2 * ε ^ ((3 : ℝ) / 2)) :=
        div_le_div_of_nonneg_left (ha_nn t htT) (by positivity) <| by
          rw [hε32_eq]; nlinarith [hε_le t htT.le, Real.sqrt_le_sqrt (hε_le (t + 1) htT),
            Real.sqrt_nonneg ε]
      have hlog : 1 + (Real.log (F (t + 1)) - Real.log (F t)) ≤ F (t + 1) / F t := by
        rw [← Real.log_div hFs_pos.ne' hFt_pos.ne']
        linarith [Real.log_le_sub_one_of_pos (div_pos hFs_pos hFt_pos)]
      linarith [div_le_div_of_nonneg_right (hrec t htT) hden_pos.le,
        mul_le_mul_of_nonneg_left hlog (show 0 ≤ C / 2 by positivity)]
    have hsum := Finset.sum_le_sum hstep_inv
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one,
      Finset.sum_range_sub (fun s ↦ Real.log (F s)) T,
      Finset.sum_range_sub (fun s ↦ 1 / Real.sqrt (F s)) T, ← Finset.sum_div] at hsum
    have hrhs_le : 1 / Real.sqrt (F T) - 1 / Real.sqrt (F 0) ≤ 1 / Real.sqrt ε := by
      linarith [one_div_le_one_div_of_le (Real.sqrt_pos.mpr hε_pos)
        (Real.sqrt_le_sqrt (hε_le T le_rfl)), show 0 ≤ 1 / Real.sqrt (F 0) by positivity]
    have hlog_lb : -Real.log (F 0 / ε) ≤ Real.log (F T) - Real.log (F 0) := by
      rw [Real.log_div (hF_pos 0 (Nat.zero_le T)).ne' hε_pos.ne']
      linarith [Real.log_le_log hε_pos (hε_le T le_rfl)]
    have hsum_a_le : (∑ t ∈ Finset.range T, a t) / (2 * ε ^ ((3 : ℝ) / 2)) ≤
        (T : ℝ) * A / (2 * ε ^ ((3 : ℝ) / 2) * Real.sqrt M) :=
      (div_le_div_of_nonneg_right (sum_a_le_of_avg hM hT ha_avg) (by positivity)).trans_eq
        (by rw [div_div, mul_comm (Real.sqrt M)])
    have hmaster : (C / 2) * (T : ℝ) ≤ 1 / Real.sqrt ε + (C / 2) * Real.log (F 0 / ε) +
        (T : ℝ) * A / (2 * ε ^ ((3 : ℝ) / 2) * Real.sqrt M) := by
      linarith [mul_le_mul_of_nonneg_left hlog_lb (show 0 ≤ C / 2 by positivity)]
    have hcases : (C / 6) * (T : ℝ) ≤ 1 / Real.sqrt ε ∨
        (C / 6) * (T : ℝ) ≤ (C / 2) * Real.log (F 0 / ε) ∨
        (C / 6) * (T : ℝ) ≤ (T : ℝ) * A / (2 * ε ^ ((3 : ℝ) / 2) * Real.sqrt M) := by
      by_contra hnot; push Not at hnot; linarith
    rcases hcases with hc1 | hc2 | hc3
    · have hsqrt_le : Real.sqrt ε ≤ 6 / (C * (T : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hC hT_pos)]
        have hmul := mul_le_mul_of_nonneg_right hc1 (Real.sqrt_pos.mpr hε_pos).le
        rw [one_div_mul_cancel (Real.sqrt_pos.mpr hε_pos).ne'] at hmul; linarith
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg ε) hsqrt_le 2
      rw [Real.sq_sqrt hε_pos.le, div_pow, mul_pow] at hsq; norm_num at hsq; linarith
    · have hexp := Real.exp_le_exp.mpr (show (T : ℝ) / 3 ≤ Real.log (F 0 / ε) by nlinarith [hC])
      rw [Real.exp_log (div_pos (hF_pos 0 (Nat.zero_le T)) hε_pos)] at hexp
      have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hε_pos).mp hexp)
        (Real.exp_pos (-(T : ℝ) / 3)).le
      rw [← mul_assoc, ← Real.exp_add, show -(T : ℝ) / 3 + (T : ℝ) / 3 = 0 by ring,
        Real.exp_zero, one_mul] at hmul; linarith
    · have hpow_le : ε ^ ((3 : ℝ) / 2) ≤ 3 * A / (C * Real.sqrt M) := by
        have hc3' : C / 6 ≤ A / (2 * ε ^ ((3 : ℝ) / 2) * Real.sqrt M) := by
          have hm := mul_le_mul_of_nonneg_left hc3 (inv_pos.mpr hT_pos).le
          rw [show (T : ℝ)⁻¹ * ((C / 6) * (T : ℝ)) = C / 6 by field_simp [hT_pos.ne'],
            show (T : ℝ)⁻¹ * ((T : ℝ) * A / (2 * ε ^ ((3 : ℝ) / 2) * Real.sqrt M)) =
              A / (2 * ε ^ ((3 : ℝ) / 2) * Real.sqrt M) by field_simp [hT_pos.ne']] at hm; exact hm
        rw [le_div_iff₀ (mul_pos hC hsqrtM_pos)]
        have hmul := mul_le_mul_of_nonneg_right hc3'
          (show 0 ≤ 2 * ε ^ ((3 : ℝ) / 2) * Real.sqrt M by positivity)
        rw [div_mul_cancel₀ _ (by positivity)] at hmul; linarith
      have hrpow := Real.rpow_le_rpow hε32_pos.le hpow_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [← Real.rpow_mul hε_pos.le] at hrpow; norm_num at hrpow; linarith

/-- **Abstract convex recurrence bound (Repair B, unconditional)**: dropping the sign assumption
on `a_t`, direct summation of `C * F_{t+1}^(3 / 2) - a_t ≤ F_t - F_{t+1}` over `t < T` yields
`min_{0 ≤ t ≤ T} F_t ≤ (F_0 / (C T))^(2 / 3) + (A / (C √M))^(2 / 3)`. -/
theorem convex_recurrence_min_le_unconditional {C M A : ℝ} {T : ℕ} {F a : ℕ → ℝ}
    (hC : 0 < C) (hM : 0 < M) (hT : 1 ≤ T) (hF_nn : ∀ t ≤ T, 0 ≤ F t)
    (hrec : ∀ t < T, C * (F (t + 1)) ^ ((3 : ℝ) / 2) - a t ≤ F t - F (t + 1))
    (hA_nn : 0 ≤ A) (ha_avg : (Real.sqrt M / (T : ℝ)) * ∑ t ∈ Finset.range T, a t ≤ A) :
    (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T)) F ≤
      (F 0 / (C * (T : ℝ))) ^ ((2 : ℝ) / 3) + (A / (C * Real.sqrt M)) ^ ((2 : ℝ) / 3) := by
  set ε : ℝ := (Finset.range (T + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero T)) F
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hε_le : ∀ t ≤ T, ε ≤ F t := fun t ht ↦
    Finset.inf'_le F (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
  have hε_nn : 0 ≤ ε :=
    Finset.le_inf' _ _ fun t ht ↦ hF_nn t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))
  have hsum := Finset.sum_le_sum fun t (ht : t ∈ Finset.range T) ↦ hrec t (Finset.mem_range.mp ht)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have htelesc : ∑ t ∈ Finset.range T, (F t - F (t + 1)) = F 0 - F T := by
    simpa only [sub_neg_eq_add, neg_add_eq_sub] using Finset.sum_range_sub (fun s ↦ -F s) T
  have hmin_sum : (T : ℝ) * ε ^ ((3 : ℝ) / 2) ≤ ∑ t ∈ Finset.range T, (F (t + 1)) ^ ((3 : ℝ) / 2) :=
    (show (T : ℝ) * ε ^ ((3 : ℝ) / 2) = ∑ _t ∈ Finset.range T, ε ^ ((3 : ℝ) / 2) by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]).trans_le
    (Finset.sum_le_sum fun t ht ↦
      Real.rpow_le_rpow hε_nn (hε_le (t + 1) (Finset.mem_range.mp ht)) (by norm_num))
  have hCTε : C * (T : ℝ) * ε ^ ((3 : ℝ) / 2) ≤ F 0 + (T : ℝ) * A / Real.sqrt M := by
    linarith [hF_nn T le_rfl, mul_le_mul_of_nonneg_left hmin_sum hC.le, htelesc,
      sum_a_le_of_avg hM hT ha_avg]
  have hε32_le : ε ^ ((3 : ℝ) / 2) ≤ F 0 / (C * (T : ℝ)) + A / (C * Real.sqrt M) := by
    have hdiv := div_le_div_of_nonneg_right hCTε (mul_pos hC hT_pos).le
    rw [mul_div_cancel_left₀ _ (mul_pos hC hT_pos).ne'] at hdiv
    exact hdiv.trans_eq (by field_simp [hC.ne', hT_pos.ne', hsqrtM_pos.ne'])
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hε_nn _) hε32_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
  rw [← Real.rpow_mul hε_nn] at hrpow; norm_num at hrpow
  exact hrpow.trans (add_rpow_two_thirds_le (div_nonneg (hF_nn 0 (Nat.zero_le T)) (by positivity))
    (div_nonneg hA_nn (by positivity)))

end AbstractRecurrence

/-! ### 4. Average Noise Cancellation Bound -/

section NoiseCancellation

variable {d : ℕ} {Ω : Type*}

private lemma rpow_three_quarters_le_of_scnmAlpha {a_g L M : ℝ} {T : ℕ}
    (ha_g0 : 0 ≤ a_g) (hL : 0 < L) (hM : 0 < M) (hT : 1 ≤ T) :
    (scnmAlpha a_g L M T) ^ ((3 : ℝ) / 4) ≤
      a_g ^ ((9 : ℝ) / 14) / (T : ℝ) ^ ((3 : ℝ) / 7) +
        (10 : ℝ) ^ ((3 : ℝ) / 4) * (L / M) ^ ((3 : ℝ) / 8) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [scnmAlpha_def]; refine (max_rpow_le_add (by positivity) (by positivity)).trans_eq ?_
  rw [Real.div_rpow (Real.rpow_nonneg ha_g0 _) (Real.rpow_nonneg hT_pos.le _),
    Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul ha_g0, ← Real.rpow_mul hT_pos.le,
    ← Real.rpow_mul (div_nonneg hL.le hM.le)]; norm_num

private lemma grad_init_term_le_of_scnmAlpha {a_g L M σ_g : ℝ} {T : ℕ}
    (ha_g0 : 0 ≤ a_g) (hσg : 0 ≤ σ_g) (hT : 1 ≤ T) :
    12 / (scnmAlpha a_g L M T * (T : ℝ)) * (a_g * σ_g) ^ ((3 : ℝ) / 2) ≤
      12 * a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rcases eq_or_lt_of_le ha_g0 with rfl | ha_g_pos
  · simp [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0),
      Real.zero_rpow (by norm_num : (9 : ℝ) / 14 ≠ 0)]
  · have hinv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 12) (by positivity)
      (mul_le_mul_of_nonneg_right (rpow_div_le_scnmAlpha a_g L M T) hT_pos.le)
    refine (mul_le_mul_of_nonneg_right hinv (Real.rpow_nonneg (mul_nonneg ha_g0 hσg) _)).trans_eq ?_
    rw [Real.mul_rpow ha_g0 hσg, show a_g ^ ((3 : ℝ) / 2) = a_g ^ ((6 : ℝ) / 7) *
      a_g ^ ((9 : ℝ) / 14) by rw [← Real.rpow_add ha_g_pos]; norm_num]
    nth_rw 2 [show (T : ℝ) = (T : ℝ) ^ ((4 : ℝ) / 7) * (T : ℝ) ^ ((3 : ℝ) / 7) by
      rw [← Real.rpow_add hT_pos]; norm_num]
    field_simp [(Real.rpow_pos_of_pos ha_g_pos _).ne', (Real.rpow_pos_of_pos hT_pos _).ne']

private lemma hess_init_term_le_of_scnmBeta {a_h L M σ_h : ℝ} {T : ℕ}
    (ha_h0 : 0 ≤ a_h) (hM : 0 < M) (hσh : 0 ≤ σ_h) (hT : 1 ≤ T) :
    730 / (M ^ ((3 : ℝ) / 2) * (scnmBeta a_h L M T * (T : ℝ))) * (a_h * σ_h) ^ (3 : ℕ) ≤
      730 * a_h ^ ((9 : ℝ) / 5) * σ_h ^ (3 : ℕ) /
        (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hM32 : 0 < M ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hM _
  rcases eq_or_lt_of_le ha_h0 with rfl | ha_h_pos
  · simp [Real.zero_rpow (by norm_num : (9 : ℝ) / 5 ≠ 0)]
  · have hinv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 730) (by positivity)
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (rpow_div_le_scnmBeta a_h L M T) hT_pos.le) hM32.le)
    refine (mul_le_mul_of_nonneg_right hinv (pow_nonneg (mul_nonneg ha_h0 hσh) 3)).trans_eq ?_
    rw [mul_pow, show a_h ^ (3 : ℕ) = a_h ^ ((6 : ℝ) / 5) * a_h ^ ((9 : ℝ) / 5) by
      rw [← Real.rpow_add ha_h_pos, ← Real.rpow_natCast]; norm_num]
    nth_rw 2 [show (T : ℝ) = (T : ℝ) ^ ((2 : ℝ) / 5) * (T : ℝ) ^ ((3 : ℝ) / 5) by
      rw [← Real.rpow_add hT_pos]; norm_num]
    field_simp [hM32.ne', (Real.rpow_pos_of_pos ha_h_pos _).ne',
      (Real.rpow_pos_of_pos hT_pos _).ne']

private lemma hess_noise_term_le_of_scnmBeta {d : ℕ} {a_h L M σ_h δ_h : ℝ} {T : ℕ}
    (ha_h0 : 0 ≤ a_h) (hL : 0 < L) (hM : 0 < M) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h) (hT : 1 ≤ T) :
    (73 / M ^ ((3 : ℝ) / 2)) * (scnmBeta a_h L M T) ^ ((3 : ℝ) / 2) *
        hessEffCubeVar d σ_h δ_h (scnmBeta a_h L M T) ≤
      73 * a_h ^ ((9 : ℝ) / 5) *
          hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5)) /
          (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5)) +
        73 * (46 : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / M ^ (3 : ℕ) *
          hessEffCubeVar d σ_h δ_h (46 * (L / M)) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set u : ℝ := a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5); set v : ℝ := 46 * (L / M)
  have hu_nn : 0 ≤ u := by positivity
  have hv_nn : 0 ≤ v := by positivity
  have hmax : (max u v) ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h (max u v) ≤
      u ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h u +
        v ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h v := by
    rcases le_total u v with h | h
    · rw [max_eq_right h]; linarith [mul_nonneg (Real.rpow_nonneg hu_nn ((3 : ℝ) / 2))
        (hessEffCubeVar_nonneg (d := d) hσh hδh hu_nn)]
    · rw [max_eq_left h]; linarith [mul_nonneg (Real.rpow_nonneg hv_nn ((3 : ℝ) / 2))
        (hessEffCubeVar_nonneg (d := d) hσh hδh hv_nn)]
  have hu_pow : u ^ ((3 : ℝ) / 2) = a_h ^ ((9 : ℝ) / 5) / (T : ℝ) ^ ((3 : ℝ) / 5) := by
    dsimp only [u]; rw [Real.div_rpow (Real.rpow_nonneg ha_h0 _) (Real.rpow_nonneg hT_pos.le _),
      ← Real.rpow_mul ha_h0, ← Real.rpow_mul hT_pos.le]; norm_num
  have hv_pow : v ^ ((3 : ℝ) / 2) =
      (46 : ℝ) ^ ((3 : ℝ) / 2) * (L ^ ((3 : ℝ) / 2) / M ^ ((3 : ℝ) / 2)) := by
    dsimp only [v]; rw [Real.mul_rpow (by norm_num) (div_nonneg hL.le hM.le),
      Real.div_rpow hL.le hM.le]
  rw [scnmBeta_def, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq ?_
  rw [hu_pow, hv_pow, mul_add]; congr 1
  · ring
  · rw [show M ^ (3 : ℕ) = M ^ ((3 : ℝ) / 2) * M ^ ((3 : ℝ) / 2) by
      rw [← Real.rpow_add hM]; norm_num]
    field_simp [(Real.rpow_pos_of_pos hM _).ne']

private lemma sigma_cube_le_hessEffCubeVar {d : ℕ} {σ_h δ_h β : ℝ}
    (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h) (hβ : 0 ≤ β) :
    σ_h ^ (3 : ℕ) ≤ hessEffCubeVar d σ_h δ_h β := by
  rw [hessEffCubeVar_def]
  have hr : (1 : ℝ) ≤ (hessDimFactor d) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (le_trans (by norm_num) (three_le_hessDimFactor d)) (by norm_num)
  have hr_nn : 0 ≤ hessDimFactor d := (hessDimFactor_pos d).le
  nlinarith [pow_nonneg hσh 3,
    show 0 ≤ 512 * (hessDimFactor d) ^ (3 : ℕ) * β ^ ((3 : ℝ) / 2) * δ_h ^ (3 : ℕ) by positivity]

/-- **Average noise cancellation bound**: with `α = scnmAlpha a_g L M T`,
`β = scnmBeta a_h L M T`, and `M ≥ 100 L`, step-norm cubic dissipation cancels the momentum
iterate-drift terms in `(√M / T) ∑_{t < T} a_t`. -/
theorem composite_convex_avg_noise_le {m0 : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0}
    {L M a_g a_h σ_g σ_h δ_h : ℝ} {T : ℕ} (hL : 0 < L) (hML : 100 * L ≤ M) (hT : 1 ≤ T)
    (ha_g0 : 0 ≤ a_g) (ha_g1 : a_g ≤ 1) (ha_h0 : 0 ≤ a_h) (ha_h1 : a_h ≤ 1)
    (hσg : 0 ≤ σ_g) (hσh : 0 ≤ σ_h) (hδh : 0 ≤ δ_h)
    {fTilde : EuclideanSpace ℝ (Fin d) → ℝ} (hfTilde : TauCeti.HasLipschitzHessian L fTilde)
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hg : IsITGradMomentum (scnmAlpha a_g L M T) x g gradOracle)
    (hH : IsHBHessMomentum (scnmBeta a_h L M T) x H hessOracle)
    (hx_meas : ∀ s, AEStronglyMeasurable (x s) μ) (hg0_meas : AEStronglyMeasurable (g 0) μ)
    (hH0_meas : AEStronglyMeasurable (H 0) μ)
    (hn0_int : Integrable (fun ω ↦ ‖g 0 ω - gradient fTilde (x 0 ω)‖ ^ ((3 : ℝ) / 2)) μ)
    (hn0_bound : ∫ ω, ‖g 0 ω - gradient fTilde (x 0 ω)‖ ^ ((3 : ℝ) / 2) ∂μ ≤
      (a_g * σ_g) ^ ((3 : ℝ) / 2))
    (hN0_int : Integrable (fun ω ↦ ‖H 0 ω - hessianMatrix fTilde (x 0 ω)‖ ^ (3 : ℕ)) μ)
    (hN0_cube : ∫ ω, ‖H 0 ω - hessianMatrix fTilde (x 0 ω)‖ ^ (3 : ℕ) ∂μ ≤ (a_h * σ_h) ^ (3 : ℕ))
    (hr_int : ∀ k, Integrable (fun ω ↦ ‖x (k + 1) ω - x k ω‖ ^ (3 : ℕ)) μ)
    (hn : IsMartingaleDifference (fun k ω ↦ gradOracle (k + 1)
      (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
      gradient fTilde (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))) ℱ μ)
    (hn_L2 : ∀ k, MemLp (fun ω ↦ gradOracle (k + 1)
      (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
      gradient fTilde (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))) 2 μ)
    (hn_var : ∀ k, ∫ ω, ‖gradOracle (k + 1)
      (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω)) ω -
      gradient fTilde (transportPoint (scnmAlpha a_g L M T) (x k ω) (x (k + 1) ω))‖ ^ (2 : ℕ) ∂μ ≤
      σ_g ^ (2 : ℕ))
    (hN_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)]
      (fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix fTilde (x (k + 1) ω)))
    (hN_symm : ∀ k, ∀ᵐ ω ∂μ,
      (hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix fTilde (x (k + 1) ω)).IsSymm)
    (hN_mean : ∀ k, μ[fun ω ↦ hessOracle (k + 1) (x (k + 1) ω) ω -
      hessianMatrix fTilde (x (k + 1) ω) | ℱ k] =ᵐ[μ] 0)
    (hN_var : ∀ k, ∀ᵐ ω ∂μ, μ[fun ω' ↦ (hessOracle (k + 1) (x (k + 1) ω') ω' -
      hessianMatrix fTilde (x (k + 1) ω')) ^ (2 : ℕ) | ℱ k] ω ≤
      σ_h ^ (2 : ℕ) • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hN_bdd : ∀ k, ∀ᵐ ω ∂μ,
      ‖hessOracle (k + 1) (x (k + 1) ω) ω - hessianMatrix fTilde (x (k + 1) ω)‖ ≤ δ_h) :
    (Real.sqrt M / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, (4 * ‖g t ω - gradient fTilde (x t ω)‖ ^ ((3 : ℝ) / 2) / Real.sqrt M +
          73 * ‖H t ω - hessianMatrix fTilde (x t ω)‖ ^ (3 : ℕ) / M ^ (2 : ℕ) -
          M * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) / 72) ∂μ ≤
      40 * (L / M) ^ ((3 : ℝ) / 8) * σ_g ^ ((3 : ℝ) / 2) +
        73 * (46 : ℝ) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / M ^ (3 : ℕ) *
          hessEffCubeVar d σ_h δ_h (46 * (L / M)) +
        20 * a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7) +
        803 * a_h ^ ((9 : ℝ) / 5) *
          hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5)) /
          (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5)) := by
  have hM : 0 < M := by linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM
  have hM32_pos : 0 < M ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hM _
  set α : ℝ := scnmAlpha a_g L M T; set β : ℝ := scnmBeta a_h L M T
  have hα0 := scnmAlpha_pos (a_g := a_g) (T := T) hL hM
  have hα1 := scnmAlpha_le_one hM hML ha_g0 ha_g1 hT
  have hβ0 := scnmBeta_pos (a_h := a_h) (T := T) hL hM
  have hβ1 := scnmBeta_le_one hM hML ha_h0 ha_h1 hT
  have hsplit_t : ∀ t,
      ∫ ω, (4 * ‖g t ω - gradient fTilde (x t ω)‖ ^ ((3 : ℝ) / 2) / Real.sqrt M +
          73 * ‖H t ω - hessianMatrix fTilde (x t ω)‖ ^ (3 : ℕ) / M ^ (2 : ℕ) -
          M * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) / 72) ∂μ =
        4 / Real.sqrt M * ∫ ω, ‖g t ω - gradient fTilde (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ +
          73 / M ^ (2 : ℕ) * ∫ ω, ‖H t ω - hessianMatrix fTilde (x t ω)‖ ^ (3 : ℕ) ∂μ -
          M / 72 * ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ := fun t ↦ by
    have h1 := ((integrable_norm_it_grad_error_rpow hα0 hα1 hfTilde hg hx_meas hg0_meas hn0_int
      hr_int hn hn_L2 t).const_mul 4).div_const (Real.sqrt M)
    have h2 := ((integrable_norm_hb_hess_error_cube hβ0 hβ1 hfTilde hH hx_meas hH0_meas hN0_int
      hr_int hN_meas hN_bdd t).const_mul 73).div_const (M ^ (2 : ℕ))
    have h3 := ((hr_int t).const_mul M).div_const 72
    have hsub := integral_sub (h1.add h2) h3; have hadd := integral_add h1 h2
    simp only [Pi.add_apply] at hsub hadd; rw [hsub, hadd]
    simp only [mul_div_right_comm, integral_const_mul]
  have hsum_eq :
      (Real.sqrt M / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, (4 * ‖g t ω - gradient fTilde (x t ω)‖ ^ ((3 : ℝ) / 2) / Real.sqrt M +
            73 * ‖H t ω - hessianMatrix fTilde (x t ω)‖ ^ (3 : ℕ) / M ^ (2 : ℕ) -
            M * ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) / 72) ∂μ =
        4 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖g t ω - gradient fTilde (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ) +
          (73 / M ^ ((3 : ℝ) / 2)) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖H t ω - hessianMatrix fTilde (x t ω)‖ ^ (3 : ℕ) ∂μ) -
          (M ^ ((3 : ℝ) / 2) / 72) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
            ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ) := by
    simp_rw [hsplit_t]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, show M ^ (2 : ℕ) = Real.sqrt M * M ^ ((3 : ℝ) / 2) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM]; norm_num,
      show M ^ ((3 : ℝ) / 2) = Real.sqrt M * M by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hM.ne']; norm_num]
    field_simp [hT_pos.ne', hsqrtM_pos.ne', hM32_pos.ne']
  rw [hsum_eq]
  have hgrad_bd := it_grad_momentum_bound hα0 hα1 (mul_nonneg ha_g0 hσg) hσg hfTilde hg hn0_int
    hn0_bound hr_int hn hn_L2 hn_var hT
  have hhess_bd := hb_hess_momentum_bound hβ0 hβ1 (mul_nonneg ha_h0 hσh) hσh hδh hfTilde hH
    hN0_int hN0_cube hr_int hN_meas hN_symm hN_mean hN_var hN_bdd hT
  set R : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, ‖x (t + 1) ω - x t ω‖ ^ (3 : ℕ) ∂μ
  have hR_nn : 0 ≤ R := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3)
  have hcancel := mul_nonpos_of_nonpos_of_nonneg
    (scnmCondition_damped_le_zero hL.le hM hα0 hα1 hβ0 (scnmCondition_of_scnmParams hL hM)) hR_nn
  have hcomb :
      4 * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖g t ω - gradient fTilde (x t ω)‖ ^ ((3 : ℝ) / 2) ∂μ) +
        (73 / M ^ ((3 : ℝ) / 2)) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          ∫ ω, ‖H t ω - hessianMatrix fTilde (x t ω)‖ ^ (3 : ℕ) ∂μ) -
        (M ^ ((3 : ℝ) / 2) / 72) * R ≤
      12 / (α * (T : ℝ)) * (a_g * σ_g) ^ ((3 : ℝ) / 2) +
        4 * Real.sqrt 3 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) +
        730 / (M ^ ((3 : ℝ) / 2) * (β * (T : ℝ))) * (a_h * σ_h) ^ (3 : ℕ) +
        (73 / M ^ ((3 : ℝ) / 2)) * β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β := by
    have hg4 := mul_le_mul_of_nonneg_left hgrad_bd (by norm_num : (0 : ℝ) ≤ 4)
    have hh73 := mul_le_mul_of_nonneg_left hhess_bd (by positivity : 0 ≤ 73 / M ^ ((3 : ℝ) / 2))
    linarith [show 4 * (3 / (α * (T : ℝ)) * (a_g * σ_g) ^ ((3 : ℝ) / 2) +
            Real.sqrt 3 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) +
            Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) * R) +
          73 / M ^ ((3 : ℝ) / 2) * (10 / (β * (T : ℝ)) * (a_h * σ_h) ^ (3 : ℕ) +
            β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β +
            9 * (1 - β) * L ^ (3 : ℕ) / β ^ (3 : ℕ) * R) - M ^ ((3 : ℝ) / 2) / 72 * R =
        12 / (α * (T : ℝ)) * (a_g * σ_g) ^ ((3 : ℝ) / 2) +
          4 * Real.sqrt 3 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) +
          730 / (M ^ ((3 : ℝ) / 2) * (β * (T : ℝ))) * (a_h * σ_h) ^ (3 : ℕ) +
          (73 / M ^ ((3 : ℝ) / 2)) * β ^ ((3 : ℝ) / 2) * hessEffCubeVar d σ_h δ_h β +
          (4 * Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) +
            (73 / M ^ ((3 : ℝ) / 2)) * (9 * (1 - β) * L ^ (3 : ℕ) / β ^ (3 : ℕ)) -
            M ^ ((3 : ℝ) / 2) / 72) * R by ring]
  have hg_noise : 4 * Real.sqrt 3 * α ^ ((3 : ℝ) / 4) * σ_g ^ ((3 : ℝ) / 2) ≤
      8 * a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7) +
        40 * (L / M) ^ ((3 : ℝ) / 8) * σ_g ^ ((3 : ℝ) / 2) := by
    have hsqrt3_le : 4 * Real.sqrt 3 ≤ 8 := by
      linarith [Real.sqrt_le_iff.mpr (by norm_num : (0 : ℝ) ≤ 2 ∧ (3 : ℝ) ≤ 2 ^ 2)]
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_three_quarters_le_of_scnmAlpha ha_g0 hL hM hT) (by positivity : 0 ≤ 4 * Real.sqrt 3))
      (Real.rpow_nonneg hσg ((3 : ℝ) / 2))
    have h2 : 4 * Real.sqrt 3 * (a_g ^ ((9 : ℝ) / 14) / (T : ℝ) ^ ((3 : ℝ) / 7)) *
          σ_g ^ ((3 : ℝ) / 2) ≤
        8 * a_g ^ ((9 : ℝ) / 14) * σ_g ^ ((3 : ℝ) / 2) / (T : ℝ) ^ ((3 : ℝ) / 7) :=
      (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hsqrt3_le
        (by positivity : 0 ≤ a_g ^ ((9 : ℝ) / 14) / (T : ℝ) ^ ((3 : ℝ) / 7) *
          σ_g ^ ((3 : ℝ) / 2))).trans_eq (by ring))
    have h3 : 4 * Real.sqrt 3 * ((10 : ℝ) ^ ((3 : ℝ) / 4) * (L / M) ^ ((3 : ℝ) / 8)) *
          σ_g ^ ((3 : ℝ) / 2) ≤ 40 * (L / M) ^ ((3 : ℝ) / 8) * σ_g ^ ((3 : ℝ) / 2) :=
      (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right four_mul_sqrt3_mul_ten_rpow_le
        (by positivity : 0 ≤ (L / M) ^ ((3 : ℝ) / 8) * σ_g ^ ((3 : ℝ) / 2))).trans_eq (by ring))
    rw [mul_add, add_mul] at h1; linarith
  have hh_init' : 730 * a_h ^ ((9 : ℝ) / 5) * σ_h ^ (3 : ℕ) /
        (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5)) ≤
      730 * a_h ^ ((9 : ℝ) / 5) *
        hessEffCubeVar d σ_h δ_h (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5)) /
        (M ^ ((3 : ℝ) / 2) * (T : ℝ) ^ ((3 : ℝ) / 5)) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sigma_cube_le_hessEffCubeVar (d := d) hσh hδh (by positivity)) (by positivity))
      (by positivity)
  have hg_init := grad_init_term_le_of_scnmAlpha (L := L) (M := M) ha_g0 hσg hT
  have hh_init := hess_init_term_le_of_scnmBeta (L := L) ha_h0 hM hσh hT
  have hh_noise := hess_noise_term_le_of_scnmBeta (d := d) ha_h0 hL hM hσh hδh hT
  simp only [mul_assoc, mul_div_assoc] at hg_init hg_noise hh_init hh_init' hh_noise ⊢
  linarith

end NoiseCancellation

end Papers.arxiv_2410_19644

end
