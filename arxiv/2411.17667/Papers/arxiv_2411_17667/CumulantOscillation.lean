module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.HolderMomentBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cumulant Growth Constants and Reverse Log-Weight Oscillation Bound

Formalizes the cumulant growth constants `A₁, A₂, A_{1,δ}, A_{2,δ}` (`eqs. 661--662, 1262,
1266`), Jensen lower bound `0 ≤ Γ_ξ(1)`, and the pairwise oscillation bound for the reverse
log-weight `h_ξ(w) - h_ξ(w₀)` on `(S^d_1)^K` in Section 4.4 and Appendix Section 7.3 of
`arXiv:2411.17667` (`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, lines 658--668,
1171--1240).

## Main declarations

- `Papers.«arxiv-2411.17667».constA1`,
  `Papers.«arxiv-2411.17667».constA2`,
  `Papers.«arxiv-2411.17667».constA1Delta`,
  `Papers.«arxiv-2411.17667».constA2Delta`.
- `Papers.«arxiv-2411.17667».revCGF_one_nonneg`.
- `Papers.«arxiv-2411.17667».revLogWeight_sub_le_general`.

## Source correspondence

- Section 4.4 & Appendix Section 7.3 (`eqs. 661--662, 1262, 1266`, lines 1171--1240).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2411_17667

/-! ### 1. Cumulant Growth Constants and Analytic Tail Bounds -/

/-- Cumulant growth constant `A₁ = 2 a₁ + 8 a₂` (`eq. 661`). -/
def constA1 (a₁ a₂ : ℝ) : ℝ :=
  2 * a₁ + 8 * a₂

theorem constA1_def (a₁ a₂ : ℝ) : constA1 a₁ a₂ = 2 * a₁ + 8 * a₂ := rfl

/-- Cumulant growth constant `A₂ = 2 √(2 a₂)` (`eq. 662`). -/
def constA2 (a₂ : ℝ) : ℝ :=
  2 * √(2 * a₂)

theorem constA2_def (a₂ : ℝ) : constA2 a₂ = 2 * √(2 * a₂) := rfl

/-- Refined `δ`-dependent cumulant growth constant `A_{1,δ} = 2 a₁ + 4 a₂ / (1 - H(δ))`
(`eq. 1262`). -/
def constA1Delta (a₁ a₂ δ : ℝ) : ℝ :=
  2 * a₁ + 4 * (1 / (1 - revH δ)) * a₂

theorem constA1Delta_def (a₁ a₂ δ : ℝ) :
    constA1Delta a₁ a₂ δ = 2 * a₁ + 4 * (1 / (1 - revH δ)) * a₂ := rfl

/-- Refined `δ`-dependent cumulant growth constant `A_{2,δ} = 2 √(a₂ / (1 - H(δ)))`
(`eq. 1266`). -/
def constA2Delta (a₂ δ : ℝ) : ℝ :=
  2 * √((1 / (1 - revH δ)) * a₂)

theorem constA2Delta_def (a₂ δ : ℝ) :
    constA2Delta a₂ δ = 2 * √((1 / (1 - revH δ)) * a₂) := rfl

theorem constA1_nonneg {a₁ a₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) : 0 ≤ constA1 a₁ a₂ := by
  rw [constA1]; positivity

theorem constA2_nonneg (a₂ : ℝ) : 0 ≤ constA2 a₂ := by
  rw [constA2]; positivity

theorem constA1Delta_le_constA1 {a₁ a₂ δ : ℝ} (ha₂ : 0 ≤ a₂) (hδ0 : 0 < δ) (hδ : δ ≤ 0.054) :
    constA1Delta a₁ a₂ δ ≤ constA1 a₁ a₂ := by
  have hH : revH δ ≤ 1 / 2 := revH_le_half hδ0 hδ
  have h1d : 1 / (1 - revH δ) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [constA1Delta, constA1]
  nlinarith

theorem constA2Delta_le_constA2 {a₂ δ : ℝ} (ha₂ : 0 ≤ a₂) (hδ0 : 0 < δ) (hδ : δ ≤ 0.054) :
    constA2Delta a₂ δ ≤ constA2 a₂ := by
  have hH : revH δ ≤ 1 / 2 := revH_le_half hδ0 hδ
  have h1d : 1 / (1 - revH δ) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [constA2Delta, constA2]
  have hmul : (1 / (1 - revH δ)) * a₂ ≤ 2 * a₂ := mul_le_mul_of_nonneg_right h1d ha₂
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmul) zero_le_two

private lemma delta_tail_factor_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.116) :
    (δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1) ≤ 0.48 := by
  have hmono : MonotoneOn (fun t : ℝ ↦ -t * Real.log t) (Set.Icc δ 0.116) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ -t * Real.log t) (Set.Icc δ 0.116) :=
      continuousOn_id.neg.mul (Real.continuousOn_log.mono fun t ht ↦ (hδ0.trans_le ht.1).ne')
    have hdiff :
        DifferentiableOn ℝ (fun t : ℝ ↦ -t * Real.log t) (interior (Set.Icc δ 0.116)) :=
      fun t ht ↦ (differentiableAt_id.neg.mul
        (Real.differentiableAt_log
          (hδ0.trans_le (interior_subset ht).1).ne')).differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Icc δ 0.116) hcont hdiff fun t ht ↦ ?_
    have ht_pos : 0 < t := hδ0.trans_le (interior_subset ht).1
    have hd : HasDerivAt (fun s : ℝ ↦ -s * Real.log s) (-Real.log t - 1) t := by
      have h := (hasDerivAt_id t).neg.mul (Real.hasDerivAt_log ht_pos.ne')
      convert h using 1
      · ext s; simp [neg_mul]
      · simp; field_simp [ht_pos.ne']; ring
    rw [hd.deriv]
    have ht_le : t ≤ 0.116 := (interior_subset ht).2
    have hlog_ub : Real.log t ≤ Real.log 0.116 := Real.log_le_log ht_pos ht_le
    have hlog_116 : Real.log 0.116 ≤ -1 := by
      have hexp : (0.116 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      exact (Real.log_le_log (by norm_num) hexp).trans_eq (Real.log_exp (-1))
    linarith
  have hdlog_le : δ * Real.log (1 / δ) ≤ 0.116 * Real.log (1 / 0.116) := by
    have hm := hmono (Set.left_mem_Icc.mpr hδ) (Set.right_mem_Icc.mpr hδ) hδ
    simpa [one_div, Real.log_inv] using hm
  have hlog116_ub : Real.log (1 / 0.116) ≤ 2.1571 := by
    have hsplit : (1 : ℝ) / 0.116 = 2 ^ 3 * (125 / 116) := by norm_num
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have hlog2 := Real.log_two_lt_d9
    have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 125 / 116)
    push_cast
    linarith
  have hlog_nn : 0 ≤ 2 * Real.log (1 / δ) :=
    mul_nonneg zero_le_two (Real.log_nonneg (by rw [one_le_div hδ0]; linarith))
  have hsqrt_le : √(2 * Real.log (1 / δ)) ≤ Real.log (1 / δ) + 1 / 2 := by
    nlinarith [sq_nonneg (√(2 * Real.log (1 / δ)) - 1), Real.sq_sqrt hlog_nn]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hlog116_ub (by norm_num : (0 : ℝ) ≤ 0.116)]

private lemma sqrt_two_log_add_delta_le {K d : ℕ} (hK : 2 ≤ K) (hd : 2 ≤ d)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.116) :
    √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) +
      (δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1) ≤
    √(1.4) * √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) := by
  have hK_ge : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have harg_ge : (8 : ℝ) / 0.116 ≤ 2 * (K : ℝ) * (d : ℝ) / δ := by
    have hnum : (8 : ℝ) ≤ 2 * (K : ℝ) * (d : ℝ) := by nlinarith
    exact div_le_div₀ (by positivity) hnum hδ0 hδ
  have hexp4_lt : Real.exp 4 < (8 : ℝ) / 0.116 := by
    have he1 : Real.exp 1 ≤ 2.7183 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he4]
    calc (Real.exp 1) ^ 4 ≤ (2.7183 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
      _ < (8 : ℝ) / 0.116 := by norm_num
  have hlog_gt : 4 < Real.log (2 * (K : ℝ) * (d : ℝ) / δ) := by
    have hlt : Real.exp 4 < 2 * (K : ℝ) * (d : ℝ) / δ := hexp4_lt.trans_le harg_ge
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) hlt
  have hsqrt_gt : (2.828 : ℝ) ≤ √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.828)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsqrt14 : (1.18 : ℝ) ≤ √(1.4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.18)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hdel := delta_tail_factor_le hδ0 hδ
  nlinarith

/-! ### 2. Oscillation Bound for `revLogWeight` and Jensen Bound for `revCGF` -/

private lemma continuous_revLogWeight {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hd : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    Continuous (revLogWeight x y c ψ β ρ δ ξ) := by
  have hZ_cont : Continuous (logCouplingNormConst x ρ δ) :=
    (contDiff_logCouplingNormConst hN hK hd x hρ hδ0 hδ1.le).continuous
  have heq : revLogWeight x y c ψ β ρ δ ξ =
      fun w ↦ (-β * sqLoss x y c ψ w - (ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2) -
        logCouplingNormConst x ρ δ w := by
    ext w; exact revLogWeight_def x y c ψ β ρ δ ξ w
  rw [heq]
  have h1 : Continuous (fun w ↦ -β * sqLoss x y c ψ w) :=
    continuous_const.mul (continuous_sqLoss x y c hψ)
  have h2 : Continuous (fun w ↦ (ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2) :=
    continuous_const.mul ((continuous_const.sub (dataLinearMap x).continuous).norm.pow 2)
  exact (h1.sub h2).sub hZ_cont

theorem integrable_revLogWeight {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hd : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    Integrable (revLogWeight x y c ψ β ρ δ ξ) (continuousPriorMeasure K d) := by
  have hw_cont := continuous_revLogWeight hN hK hd x y c hψ β hρ hδ0 hδ1 ξ
  obtain ⟨M, hM⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn hw_cont.continuousOn
  refine Integrable.of_mem_Icc (-M) M hw_cont.measurable.aemeasurable ?_
  filter_upwards [ae_mem_productL1Ball_continuousPriorMeasure K d] with w hw
  exact abs_le.mp (by simpa [Real.norm_eq_abs] using hM w hw)

theorem integrable_exp_mul_centeredRevLogWeight {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hd : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (τ : ℝ) :
    Integrable (fun w ↦ Real.exp (τ * centeredRevLogWeight x y c ψ β ρ δ ξ w))
      (continuousPriorMeasure K d) := by
  have hw_cont := continuous_revLogWeight hN hK hd x y c hψ β hρ hδ0 hδ1 ξ
  have hcent_cont : Continuous (centeredRevLogWeight x y c ψ β ρ δ ξ) := by
    have heq : centeredRevLogWeight x y c ψ β ρ δ ξ =
        fun w ↦ revLogWeight x y c ψ β ρ δ ξ w -
          ∫ w₀, revLogWeight x y c ψ β ρ δ ξ w₀ ∂continuousPriorMeasure K d := by
      ext w; exact centeredRevLogWeight_def x y c ψ β ρ δ ξ w
    rw [heq]
    exact hw_cont.sub continuous_const
  have hexp_cont : Continuous (fun w ↦ Real.exp (τ * centeredRevLogWeight x y c ψ β ρ δ ξ w)) :=
    Real.continuous_exp.comp (continuous_const.mul hcent_cont)
  obtain ⟨M, hM⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn
    hexp_cont.continuousOn
  refine Integrable.of_mem_Icc (-M) M hexp_cont.measurable.aemeasurable ?_
  filter_upwards [ae_mem_productL1Ball_continuousPriorMeasure K d] with w hw
  have hle : ‖Real.exp (τ * centeredRevLogWeight x y c ψ β ρ δ ξ w)‖ ≤ M := hM w hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hle
  have hexp_pos : 0 < Real.exp (τ * centeredRevLogWeight x y c ψ β ρ δ ξ w) := Real.exp_pos _
  exact ⟨by linarith, hle⟩

theorem revCGF_one_nonneg {N K d : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (hd : 1 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    0 ≤ revCGF x y c ψ β ρ δ ξ 1 := by
  let P₀ := continuousPriorMeasure K d
  have hw_int : Integrable (revLogWeight x y c ψ β ρ δ ξ) P₀ :=
    integrable_revLogWeight hN hK hd x y c hψ β hρ hδ0 hδ1 ξ
  have hcent_int : Integrable (centeredRevLogWeight x y c ψ β ρ δ ξ) P₀ :=
    hw_int.sub (integrable_const _)
  have hexp_int : Integrable (fun w ↦ Real.exp (centeredRevLogWeight x y c ψ β ρ δ ξ w)) P₀ := by
    simpa only [one_mul] using
      integrable_exp_mul_centeredRevLogWeight hN hK hd x y c hψ β hρ hδ0 hδ1 ξ 1
  have hjensen := convexOn_exp.map_integral_le continuous_exp.continuousOn
    isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _) hcent_int hexp_int
  have hmean0 : ∫ w, centeredRevLogWeight x y c ψ β ρ δ ξ w ∂P₀ = 0 := by
    simp_rw [centeredRevLogWeight_def]
    rw [integral_sub hw_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  rw [hmean0, Real.exp_zero] at hjensen
  rw [revCGF_def]
  simp only [one_mul]
  exact Real.log_nonneg hjensen

theorem revLogWeight_sub_le_general {N K d : ℕ}
    (hN : 1 ≤ N) (hK : 2 ≤ K) (hd : 2 ≤ d)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} {a₀ a₁ β V ρ δ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hβ : 0 < β) (hV : 0 ≤ V) (hρ : 0 < ρ)
    (hδ0 : 0 < δ) (hδ : δ ≤ 0.116)
    (hx : ∀ (i : Fin N) (j : Fin d), |x i j| ≤ 1)
    (hc : ∀ k : Fin K, |c k| ≤ V / (K : ℝ))
    (hψ₀ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |ψ t| ≤ a₀)
    (hψ₁ : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |deriv ψ t| ≤ a₁)
    {ξ : EuclideanSpace ℝ (Fin N × Fin K)} (hξ : ξ ∈ constraintSetB (K := K) x ρ δ)
    {w w₀ : EuclideanSpace ℝ (Fin K × Fin d)}
    (hw : w ∈ productL1Ball K d) (hw₀ : w₀ ∈ productL1Ball K d) :
    revLogWeight x y c ψ β ρ δ ξ w - revLogWeight x y c ψ β ρ δ ξ w₀ ≤
      2 * a₁ * residualBound y a₀ V * V * β * (N : ℝ) +
        4 * ρ * (K : ℝ) * (N : ℝ) +
        2 * √(ρ * (N : ℝ) * (K : ℝ)) *
          √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(1.4 * (K : ℝ)) := by
  have hδ1 : δ < 1 := by linarith
  have hZ_c2 : ContDiff ℝ 2 (logCouplingNormConst (K := K) x ρ δ) :=
    contDiff_logCouplingNormConst (K := K) hN (by omega) (by omega) x hρ hδ0 hδ1.le
  let g : EuclideanSpace ℝ (Fin K × Fin d) → ℝ := revLogWeight x y c ψ β ρ δ ξ
  have hg_c1 : ContDiff ℝ 1 g := by
    have heq : g = fun w ↦ (-β * sqLoss x y c ψ w - (ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2) -
        logCouplingNormConst x ρ δ w := by
      ext w; exact revLogWeight_def x y c ψ β ρ δ ξ w
    rw [heq]
    have h1 : ContDiff ℝ 1 (fun w ↦ -β * sqLoss x y c ψ w) :=
      contDiff_const.mul ((contDiff_sqLoss x y c hψ).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    have h2 : ContDiff ℝ 1 (fun w ↦ (ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2) :=
      contDiff_const.mul ((contDiff_const.sub (dataLinearMap x).contDiff).norm_sq ℝ)
    exact (h1.sub h2).sub (hZ_c2.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  let u : EuclideanSpace ℝ (Fin K × Fin d) := w - w₀
  let γ : ℝ → EuclideanSpace ℝ (Fin K × Fin d) := fun t ↦ w₀ + t • u
  have hγ_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : γ t ∈ productL1Ball K d := by
    have heq : γ t = (1 - t) • w₀ + t • w := by dsimp [γ, u]; module
    rw [heq]
    exact (convex_productL1Ball K d) hw₀ hw (by linarith [ht.2]) ht.1 (by ring)
  have hγ_deriv (t : ℝ) : HasDerivAt γ u t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const u).const_add w₀
  have hcomp_deriv (t : ℝ) :
      HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) u) t :=
    (hg_c1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  obtain ⟨t, ht_mem, ht_eq⟩ := exists_hasDerivAt_eq_slope (g ∘ γ)
    (fun t ↦ fderiv ℝ g (γ t) u) zero_lt_one
    (hg_c1.continuous.comp (by dsimp [γ]; fun_prop)).continuousOn (fun t _ ↦ hcomp_deriv t)
  have hdiff_eq : g w - g w₀ = fderiv ℝ g (γ t) u := by
    have h1 : (g ∘ γ) 1 = g w := by simp [γ, u]
    have h0 : (g ∘ γ) 0 = g w₀ := by simp [γ]
    rw [← h1, ← h0]
    rw [sub_zero, div_one] at ht_eq
    exact ht_eq.symm
  let wt : EuclideanSpace ℝ (Fin K × Fin d) := γ t
  have hwt_ball : wt ∈ productL1Ball K d := hγ_mem (Set.Ioo_subset_Icc_self ht_mem)
  have hfd_split : fderiv ℝ g wt u =
      fderiv ℝ (fun v ↦ -β * sqLoss x y c ψ v) wt u +
        fderiv ℝ (fun v ↦ -(ρ / 2) * ‖ξ - dataLinearMap x v‖ ^ 2) wt u -
        fderiv ℝ (logCouplingNormConst x ρ δ) wt u := by
    have hc1_a : DifferentiableAt ℝ (fun v ↦ -β * sqLoss x y c ψ v) wt :=
      (contDiff_const.mul (contDiff_sqLoss x y c hψ)).differentiable
        (by norm_num : (2 : WithTop ℕ∞) ≠ 0) wt
    have hc1_b : DifferentiableAt ℝ (fun v ↦ -(ρ / 2) * ‖ξ - dataLinearMap x v‖ ^ 2) wt :=
      ((contDiff_const.mul
        ((contDiff_const.sub (dataLinearMap x).contDiff).norm_sq ℝ)).differentiable
          (by norm_num : (2 : WithTop ℕ∞) ≠ 0) wt)
    have hc1_c : DifferentiableAt ℝ (logCouplingNormConst x ρ δ) wt :=
      hZ_c2.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) wt
    have hg_eq : g = ((fun v ↦ -β * sqLoss x y c ψ v) +
        (fun v ↦ -(ρ / 2) * ‖ξ - dataLinearMap x v‖ ^ 2)) -
        logCouplingNormConst x ρ δ := by
      ext v
      have h1 := revLogWeight_def x y c ψ β ρ δ ξ v
      dsimp only [g]
      simp only [Pi.sub_apply, Pi.add_apply]
      linarith
    rw [hg_eq, fderiv_sub (hc1_a.add hc1_b) hc1_c, fderiv_add hc1_a hc1_b]
    simp
  have hfd_quad : fderiv ℝ (fun v ↦ -(ρ / 2) * ‖ξ - dataLinearMap x v‖ ^ 2) wt u =
      ρ * ⟪ξ - dataLinearMap x wt, dataLinearMap x u⟫ := by
    let A := dataLinearMap (K := K) x
    have hsub : HasFDerivAt (fun v ↦ ξ - A v) (-A) wt := A.hasFDerivAt.const_sub ξ
    have hnorm := hsub.norm_sq.const_mul (-(ρ / 2))
    rw [hnorm.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      innerSL_apply_apply, smul_eq_mul, inner_neg_right, A]
    ring
  have hgoal_eq : revLogWeight x y c ψ β ρ δ ξ w - revLogWeight x y c ψ β ρ δ ξ w₀ =
      g w - g w₀ := rfl
  rw [hgoal_eq, hdiff_eq, hfd_split,
    fderiv_neg_mul_sqLoss_apply x y c (hψ.differentiable (by norm_num)) β wt u, hfd_quad]
  have hu_inner (k : Fin K) (i : Fin N) : |⟪neuronBlock k u, x i⟫| ≤ 2 := by
    have h1 := abs_inner_le_one_of_mem_productL1Ball hw k (hx i)
    have h2 := abs_inner_le_one_of_mem_productL1Ball hw₀ k (hx i)
    have hsub : ⟪neuronBlock k u, x i⟫ = ⟪neuronBlock k w, x i⟫ - ⟪neuronBlock k w₀, x i⟫ := by
      simp [u, map_sub, inner_sub_left]
    rw [hsub]
    exact (abs_sub _ _).trans (by linarith)
  have hpart1 :
      (β * ∑ i : Fin N, residual x y c ψ wt i *
          ∑ k : Fin K, c k * deriv ψ ⟪neuronBlock k wt, x i⟫ * ⟪neuronBlock k u, x i⟫) -
        ρ * ⟪dataLinearMap x wt, dataLinearMap x u⟫ ≤
      2 * a₁ * residualBound y a₀ V * V * β * (N : ℝ) + 2 * ρ * (K : ℝ) * (N : ℝ) := by
    have hrew : (β * ∑ i : Fin N, residual x y c ψ wt i *
          ∑ k : Fin K, c k * deriv ψ ⟪neuronBlock k wt, x i⟫ * ⟪neuronBlock k u, x i⟫) -
        ρ * ⟪dataLinearMap x wt, dataLinearMap x u⟫ =
        ∑ k : Fin K, ∑ i : Fin N,
          (β * residual x y c ψ wt i * c k * deriv ψ ⟪neuronBlock k wt, x i⟫ -
            ρ * ⟪neuronBlock k wt, x i⟫) * ⟪neuronBlock k u, x i⟫ := by
      have hA : β * ∑ i : Fin N, residual x y c ψ wt i *
          ∑ k : Fin K, c k * deriv ψ ⟪neuronBlock k wt, x i⟫ * ⟪neuronBlock k u, x i⟫ =
          ∑ k : Fin K, ∑ i : Fin N,
            (β * residual x y c ψ wt i * c k * deriv ψ ⟪neuronBlock k wt, x i⟫) *
              ⟪neuronBlock k u, x i⟫ := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin N, β * (residual x y c ψ wt i *
              ∑ k : Fin K, c k * deriv ψ ⟪neuronBlock k wt, x i⟫ * ⟪neuronBlock k u, x i⟫)
            = ∑ i : Fin N, ∑ k : Fin K,
                (β * residual x y c ψ wt i * c k * deriv ψ ⟪neuronBlock k wt, x i⟫) *
                  ⟪neuronBlock k u, x i⟫ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = _ := Finset.sum_comm
      have hB : ρ * ⟪dataLinearMap x wt, dataLinearMap x u⟫ =
          ∑ k : Fin K, ∑ i : Fin N, (ρ * ⟪neuronBlock k wt, x i⟫) * ⟪neuronBlock k u, x i⟫ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, dataLinearMap_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hA, hB, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrew]
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    calc ∑ k : Fin K, ∑ i : Fin N,
          (β * residual x y c ψ wt i * c k * deriv ψ ⟪neuronBlock k wt, x i⟫ -
            ρ * ⟪neuronBlock k wt, x i⟫) * ⟪neuronBlock k u, x i⟫
        ≤ ∑ k : Fin K, ∑ i : Fin N,
            2 * (β * residualBound y a₀ V * (V / (K : ℝ)) * a₁ + ρ) := by
          refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
          have hinner_mem : ⟪neuronBlock k wt, x i⟫ ∈ Set.Icc (-1 : ℝ) 1 :=
            abs_le.mp (abs_inner_le_one_of_mem_productL1Ball hwt_ball k (hx i))
          have hres := abs_residual_le_residualBound y hwt_ball hx hV hc hψ₀ i
          have hd1 := hψ₁ _ hinner_mem
          have hwt_in := abs_inner_le_one_of_mem_productL1Ball hwt_ball k (hx i)
          have hcoeff : |β * residual x y c ψ wt i * c k * deriv ψ ⟪neuronBlock k wt, x i⟫ -
              ρ * ⟪neuronBlock k wt, x i⟫| ≤
              β * residualBound y a₀ V * (V / (K : ℝ)) * a₁ + ρ := by
            calc |β * residual x y c ψ wt i * c k * deriv ψ ⟪neuronBlock k wt, x i⟫ -
                  ρ * ⟪neuronBlock k wt, x i⟫|
                ≤ |β * residual x y c ψ wt i * c k * deriv ψ ⟪neuronBlock k wt, x i⟫| +
                  |ρ * ⟪neuronBlock k wt, x i⟫| := abs_sub _ _
              _ = β * |residual x y c ψ wt i| * |c k| * |deriv ψ ⟪neuronBlock k wt, x i⟫| +
                  ρ * |⟪neuronBlock k wt, x i⟫| := by
                  simp only [abs_mul, abs_of_pos hβ, abs_of_pos hρ]
              _ ≤ β * residualBound y a₀ V * (V / (K : ℝ)) * a₁ + ρ * 1 := by
                  have hVN : 0 ≤ residualBound y a₀ V :=
                    residualBound_nonneg y ((abs_nonneg _).trans (hψ₀ _ hinner_mem)) hV
                  have hmul1 : β * |residual x y c ψ wt i| * |c k| *
                      |deriv ψ ⟪neuronBlock k wt, x i⟫| ≤
                      β * residualBound y a₀ V * (V / (K : ℝ)) * a₁ := by
                    refine mul_le_mul ?_ hd1 (abs_nonneg _) (by positivity)
                    exact mul_le_mul (mul_le_mul_of_nonneg_left hres hβ.le) (hc k)
                      (abs_nonneg _) (by positivity)
                  exact add_le_add hmul1 (mul_le_mul_of_nonneg_left hwt_in hρ.le)
              _ = β * residualBound y a₀ V * (V / (K : ℝ)) * a₁ + ρ := by ring
          calc (β * residual x y c ψ wt i * c k * deriv ψ ⟪neuronBlock k wt, x i⟫ -
                ρ * ⟪neuronBlock k wt, x i⟫) * ⟪neuronBlock k u, x i⟫
              ≤ |(β * residual x y c ψ wt i * c k * deriv ψ ⟪neuronBlock k wt, x i⟫ -
                  ρ * ⟪neuronBlock k wt, x i⟫) * ⟪neuronBlock k u, x i⟫| := le_abs_self _
            _ = |β * residual x y c ψ wt i * c k * deriv ψ ⟪neuronBlock k wt, x i⟫ -
                  ρ * ⟪neuronBlock k wt, x i⟫| * |⟪neuronBlock k u, x i⟫| := abs_mul _ _
            _ ≤ (β * residualBound y a₀ V * (V / (K : ℝ)) * a₁ + ρ) * 2 :=
                mul_le_mul hcoeff (hu_inner k i) (abs_nonneg _)
                  (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hβ.le
                    (residualBound_nonneg y ((abs_nonneg _).trans (hψ₀ _ hinner_mem)) hV))
                    (div_nonneg hV hK_pos.le)) ((abs_nonneg _).trans hd1)) hρ.le)
            _ = 2 * (β * residualBound y a₀ V * (V / (K : ℝ)) * a₁ + ρ) := by ring
      _ = (K : ℝ) * ((N : ℝ) * (2 * (β * residualBound y a₀ V * (V / (K : ℝ)) * a₁ + ρ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = 2 * a₁ * residualBound y a₀ V * V * β * (N : ℝ) + 2 * ρ * (K : ℝ) * (N : ℝ) := by
          field_simp [hK_pos.ne']
  have hpart2 : ρ * ⟪ξ, dataLinearMap x u⟫ ≤
      2 * ρ * (K : ℝ) * (N : ℝ) +
        2 * √(ρ * (N : ℝ) * (K : ℝ)) *
          √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(K : ℝ) := by
    have hB_bound := mem_constraintSetB_iff.mp hξ
    have hsplit : ⟪ξ, dataLinearMap x u⟫ =
        ∑ k : Fin K, ∑ j : Fin d, (∑ i : Fin N, ξ (i, k) * x i j) * u (k, j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, dataLinearMap_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, neuronBlock_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hu_l1 (k : Fin K) : ∑ j : Fin d, |u (k, j)| ≤ 2 := by
      have hw_k : ∑ j : Fin d, |w (k, j)| ≤ 1 := by
        simpa [neuronBlock_apply] using mem_unitLpBall_one_iff.mp (hw k)
      have hw₀_k : ∑ j : Fin d, |w₀ (k, j)| ≤ 1 := by
        simpa [neuronBlock_apply] using mem_unitLpBall_one_iff.mp (hw₀ k)
      calc ∑ j : Fin d, |u (k, j)|
          ≤ ∑ j : Fin d, (|w (k, j)| + |w₀ (k, j)|) :=
            Finset.sum_le_sum fun j _ ↦ by simpa [u] using abs_sub (w (k, j)) (w₀ (k, j))
        _ = (∑ j : Fin d, |w (k, j)|) + (∑ j : Fin d, |w₀ (k, j)|) := Finset.sum_add_distrib
        _ ≤ 1 + 1 := add_le_add hw_k hw₀_k
        _ = 2 := by norm_num
    have hsum_le : ⟪ξ, dataLinearMap x u⟫ ≤
        2 * (K : ℝ) * constraintThreshold N K d ρ δ := by
      rw [hsplit]
      calc ∑ k : Fin K, ∑ j : Fin d, (∑ i : Fin N, ξ (i, k) * x i j) * u (k, j)
          ≤ ∑ k : Fin K, ∑ j : Fin d, constraintThreshold N K d ρ δ * |u (k, j)| := by
            refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            calc (∑ i : Fin N, ξ (i, k) * x i j) * u (k, j)
                ≤ |(∑ i : Fin N, ξ (i, k) * x i j) * u (k, j)| := le_abs_self _
              _ = |∑ i : Fin N, ξ (i, k) * x i j| * |u (k, j)| := abs_mul _ _
              _ = |∑ i : Fin N, x i j * ξ (i, k)| * |u (k, j)| := by
                  congr 1; simp_rw [mul_comm]
              _ ≤ constraintThreshold N K d ρ δ * |u (k, j)| :=
                  mul_le_mul_of_nonneg_right (hB_bound j k) (abs_nonneg _)
        _ = ∑ k : Fin K, constraintThreshold N K d ρ δ * ∑ j : Fin d, |u (k, j)| :=
            Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ _ : Fin K, constraintThreshold N K d ρ δ * 2 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hu_l1 k)
              (constraintThreshold_pos hN (by omega) (by omega) hρ hδ0 hδ1.le).le
        _ = 2 * (K : ℝ) * constraintThreshold N K d ρ δ := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hsqrt_id : ρ * (K : ℝ) * √((N : ℝ) / ρ) = √(ρ * (N : ℝ) * (K : ℝ)) * √(K : ℝ) := by
      rw [Real.sqrt_div (Nat.cast_nonneg N), Real.sqrt_mul (by positivity), Real.sqrt_mul hρ.le]
      have hρ_sq : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ.le
      have hK_sq : √(K : ℝ) * √(K : ℝ) = (K : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg K)
      calc ρ * (K : ℝ) * (√(N : ℝ) / √ρ)
          = (√ρ * √ρ) * (√(K : ℝ) * √(K : ℝ)) * (√(N : ℝ) / √ρ) := by rw [hρ_sq, hK_sq]
        _ = (√ρ * √(N : ℝ) * √(K : ℝ)) * √(K : ℝ) := by
            field_simp [(Real.sqrt_pos.mpr hρ).ne']
    have hq_le : stdGaussianUpperQuantile (δ / (2 * (K : ℝ) * (d : ℝ))) ≤
        √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) := by
      have hαhalf : δ / (2 * (K : ℝ) * (d : ℝ)) ≤ 1 / 2 := by
        have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        rw [div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      have hq := stdGaussianUpperQuantile_le_sqrt_two_log (by positivity) hαhalf
      have hinv : 1 / (δ / (2 * (K : ℝ) * (d : ℝ))) = 2 * (K : ℝ) * (d : ℝ) / δ := by
        field_simp [hδ0.ne']
      rwa [hinv] at hq
    calc ρ * ⟪ξ, dataLinearMap x u⟫
        ≤ ρ * (2 * (K : ℝ) * constraintThreshold N K d ρ δ) :=
          mul_le_mul_of_nonneg_left hsum_le hρ.le
      _ = 2 * ρ * (K : ℝ) * (N : ℝ) +
            2 * (ρ * (K : ℝ) * √((N : ℝ) / ρ)) *
              stdGaussianUpperQuantile (δ / (2 * (K : ℝ) * (d : ℝ))) := by
          rw [constraintThreshold_def]; ring
      _ ≤ 2 * ρ * (K : ℝ) * (N : ℝ) +
            2 * (ρ * (K : ℝ) * √((N : ℝ) / ρ)) *
              √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) := by
          gcongr
      _ = 2 * ρ * (K : ℝ) * (N : ℝ) +
            2 * √(ρ * (N : ℝ) * (K : ℝ)) *
              √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(K : ℝ) := by
          rw [hsqrt_id]; ring
  have hpart3 : -fderiv ℝ (logCouplingNormConst x ρ δ) wt u ≤
      2 * √(ρ * (N : ℝ) * (K : ℝ)) *
        ((δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1)) := by
    have hfd_abs := abs_fderiv_logCouplingNormConst_le hN (by omega) (by omega) hx hρ hδ0
      (hδ.trans (by norm_num)) hwt_ball u
    have hdir_le : dirNoiseVar x ρ u ≤ 4 * (N : ℝ) * (K : ℝ) / ρ := by
      rw [dirNoiseVar_def]
      refine div_le_div_of_nonneg_right ?_ hρ.le
      calc ∑ i : Fin N, ∑ k : Fin K, ⟪neuronBlock k u, x i⟫ ^ 2
          ≤ ∑ _ : Fin N, ∑ _ : Fin K, (4 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
            have h := hu_inner k i
            rw [← sq_abs]
            nlinarith [sq_abs ⟪neuronBlock k u, x i⟫, abs_nonneg ⟪neuronBlock k u, x i⟫]
        _ = 4 * (N : ℝ) * (K : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hsqrt_dir : ρ * √(dirNoiseVar x ρ u) ≤ 2 * √(ρ * (N : ℝ) * (K : ℝ)) := by
      have hsq : √(dirNoiseVar x ρ u) ≤ 2 * √((N : ℝ) * (K : ℝ)) / √ρ := by
        calc √(dirNoiseVar x ρ u)
            ≤ √(4 * (N : ℝ) * (K : ℝ) / ρ) := Real.sqrt_le_sqrt hdir_le
          _ = √(4 * ((N : ℝ) * (K : ℝ))) / √ρ := by
              rw [Real.sqrt_div (by positivity)]; ring_nf
          _ = 2 * √((N : ℝ) * (K : ℝ)) / √ρ := by
              rw [Real.sqrt_mul (by norm_num), show √4 = 2 by
                rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num]
      calc ρ * √(dirNoiseVar x ρ u)
          ≤ ρ * (2 * √((N : ℝ) * (K : ℝ)) / √ρ) := mul_le_mul_of_nonneg_left hsq hρ.le
        _ = 2 * √(ρ * (N : ℝ) * (K : ℝ)) := by
            rw [Real.sqrt_mul (mul_nonneg hρ.le (Nat.cast_nonneg N)), Real.sqrt_mul hρ.le]
            have hρ_sq : √ρ * √ρ = ρ := Real.mul_self_sqrt hρ.le
            calc ρ * (2 * √((N : ℝ) * (K : ℝ)) / √ρ)
                = (√ρ * √ρ) * (2 * (√(N : ℝ) * √(K : ℝ)) / √ρ) := by
                  rw [hρ_sq, Real.sqrt_mul (Nat.cast_nonneg N)]
              _ = 2 * (√ρ * √(N : ℝ) * √(K : ℝ)) := by
                  field_simp [(Real.sqrt_pos.mpr hρ).ne']
    calc -fderiv ℝ (logCouplingNormConst x ρ δ) wt u
        ≤ |fderiv ℝ (logCouplingNormConst x ρ δ) wt u| := neg_le_abs _
      _ ≤ ρ * √(dirNoiseVar x ρ u) * (δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1) := hfd_abs
      _ ≤ 2 * √(ρ * (N : ℝ) * (K : ℝ)) *
            ((δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1)) := by
          have htail_nn : 0 ≤ (δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1) := by positivity
          calc ρ * √(dirNoiseVar x ρ u) * (δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1)
              = (ρ * √(dirNoiseVar x ρ u)) *
                  ((δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1)) := by ring
            _ ≤ (2 * √(ρ * (N : ℝ) * (K : ℝ))) *
                  ((δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1)) :=
                mul_le_mul_of_nonneg_right hsqrt_dir htail_nn
  have hK_ge1 : (1 : ℝ) ≤ √(K : ℝ) := by
    have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
    simpa using Real.sqrt_le_sqrt this
  have hcomb23 :
      2 * √(ρ * (N : ℝ) * (K : ℝ)) *
        √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(K : ℝ) +
      2 * √(ρ * (N : ℝ) * (K : ℝ)) *
        ((δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1)) ≤
      2 * √(ρ * (N : ℝ) * (K : ℝ)) *
        √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(1.4 * (K : ℝ)) := by
    have h1 : 2 * √(ρ * (N : ℝ) * (K : ℝ)) *
          ((δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1)) ≤
        2 * √(ρ * (N : ℝ) * (K : ℝ)) * √(K : ℝ) *
          ((δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1)) := by
      have htail_nn : 0 ≤ (δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1) := by positivity
      calc 2 * √(ρ * (N : ℝ) * (K : ℝ)) *
            ((δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1))
          = 2 * √(ρ * (N : ℝ) * (K : ℝ)) * 1 *
              ((δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1)) := by ring
        _ ≤ 2 * √(ρ * (N : ℝ) * (K : ℝ)) * √(K : ℝ) *
              ((δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1)) := by gcongr
    have h2 := sqrt_two_log_add_delta_le hK hd hδ0 hδ
    have hsqrt_mul : √(1.4) * √(K : ℝ) = √(1.4 * (K : ℝ)) :=
      (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1.4) (K : ℝ)).symm
    calc 2 * √(ρ * (N : ℝ) * (K : ℝ)) *
          √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(K : ℝ) +
        2 * √(ρ * (N : ℝ) * (K : ℝ)) *
          ((δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1))
        ≤ 2 * √(ρ * (N : ℝ) * (K : ℝ)) * √(K : ℝ) *
            (√(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) +
              (δ / (1 - δ)) * (√(2 * Real.log (1 / δ)) + 1)) := by linarith
      _ ≤ 2 * √(ρ * (N : ℝ) * (K : ℝ)) * √(K : ℝ) *
            (√(1.4) * √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * √(ρ * (N : ℝ) * (K : ℝ)) *
            √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * (√(1.4) * √(K : ℝ)) := by ring
      _ = 2 * √(ρ * (N : ℝ) * (K : ℝ)) *
            √(2 * Real.log (2 * (K : ℝ) * (d : ℝ) / δ)) * √(1.4 * (K : ℝ)) := by rw [hsqrt_mul]
  have hsplit_inner : ρ * ⟪ξ - dataLinearMap x wt, dataLinearMap x u⟫ =
      ρ * ⟪ξ, dataLinearMap x u⟫ - ρ * ⟪dataLinearMap x wt, dataLinearMap x u⟫ := by
    rw [inner_sub_left]; ring
  linarith


end Papers.arxiv_2411_17667

end
