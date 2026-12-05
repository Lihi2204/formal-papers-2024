module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koulik Khamaru, Cun-Hui Zhang, "Inference
   with the Upper Confidence Bound Algorithm", arXiv:2408.04595 (v1),
   https://arxiv.org/abs/2408.04595. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04595.RootStability
public import Papers.arxiv_2408_04595.UCBBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Arm-Pull Stability of the UCB Algorithm (Theorem 3.1)

This module proves the asymptotic ratio convergence `lilScale (K T) T / √(2 log T) → 0`, the
pathwise uniform stability theorem on `goodEvent` combining the sandwich bounds of `UCBBounds` with
the characteristic root perturbation bounds of `RootStability`, and Theorem 3.1 (`bandit_stability`)
of Khamaru and Zhang (arXiv:2408.04595v1).

## Main declarations

* `Papers.«arxiv-2408.04595».tendsto_lilScale_div_sqrt_two_log`: convergence
  `lilScale (K T) T / √(2 log T) → 0` under `log (K T) / log T → 0`.
* `Papers.«arxiv-2408.04595».armPull_ratio_sub_one_le_on_goodEvent`: deterministic pathwise
  arm-pull stability on `goodEvent` for general `K`, `T`, and near-optimal arm density `δ₀`.
* `Papers.«arxiv-2408.04595».bandit_stability`: Theorem 3.1, establishing
  `IsArmStable` for every arm `a : Fin K` under fixed `K` and `Δ_a / √(2 log T) → 0`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace Papers.arxiv_2408_04595

public section

section AsymptoticScale

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have htwo_div : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_id)
  refine squeeze_zero' ?_ ?_ htwo_div
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlog_sq : Real.log x = 2 * Real.log (Real.sqrt x) := by
      have : x = (Real.sqrt x) ^ 2 := (Real.sq_sqrt hx_pos.le).symm
      conv_lhs => rw [this, Real.log_pow]
      ring
    have hlog_le : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    calc Real.log x / x
        = (2 * Real.log (Real.sqrt x)) / (Real.sqrt x * Real.sqrt x) := by
          rw [hlog_sq, Real.mul_self_sqrt hx_pos.le]
      _ ≤ (2 * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) :=
          div_le_div_of_nonneg_right (by linarith) (mul_nonneg hsqrt_pos.le hsqrt_pos.le)
      _ = 2 / Real.sqrt x := by field_simp [hsqrt_pos.ne']

/-- If `log (K T) / log T → 0` as `T → ∞`, then `lilScale (K T) T / √(2 log T) → 0`. -/
theorem tendsto_lilScale_div_sqrt_two_log {K : ℕ → ℕ}
    (hK_growth : Tendsto (fun T : ℕ ↦ Real.log (K T) / Real.log T) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ ↦ lilScale (K T) T / Real.sqrt (2 * Real.log T)) atTop (𝓝 0) := by
  have hlogT : Tendsto (fun T : ℕ ↦ Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog :
      Tendsto (fun T : ℕ ↦ Real.log (Real.log T) / Real.log T) atTop (𝓝 0) :=
    tendsto_log_div_self_atTop.comp hlogT
  have hinside :
      Tendsto (fun T : ℕ ↦
        (7 * Real.log (Real.log T) + 3 * Real.log (K T)) / (2 * Real.log T)) atTop (𝓝 0) := by
    have hlin :
        Tendsto (fun T : ℕ ↦
          (7 / 2 : ℝ) * (Real.log (Real.log T) / Real.log T) +
            (3 / 2 : ℝ) * (Real.log (K T) / Real.log T)) atTop (𝓝 0) := by
      simpa using (hloglog.const_mul (7 / 2 : ℝ)).add (hK_growth.const_mul (3 / 2 : ℝ))
    refine hlin.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with T hT
    have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    field_simp [hlog_pos.ne']
  have hsqrt :
      Tendsto (fun T : ℕ ↦
        Real.sqrt ((7 * Real.log (Real.log T) + 3 * Real.log (K T)) / (2 * Real.log T)))
        atTop (𝓝 0) := by
    have h1 := Real.continuous_sqrt.continuousAt.tendsto.comp hinside
    rw [Real.sqrt_zero] at h1
    exact h1
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with T hT
  have hlog_gt1 : 1 < Real.log T := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log T := Real.log_lt_log (Real.exp_pos 1)
          (lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hT))
  have hnum_nn : 0 ≤ 7 * Real.log (Real.log T) + 3 * Real.log (K T) := by
    have h1 : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hlog_gt1.le
    have h2 : 0 ≤ Real.log (K T) := Real.log_natCast_nonneg (K T)
    linarith
  rw [lilScale_def, Real.sqrt_div hnum_nn]

end AsymptoticScale

section PathwiseStability

private lemma optimal_arm_pull_setup_of_goodEvent {Ω : Type*} {K T : ℕ} (hK : 0 < K)
    (hKT4 : 4 * K ≤ T)
    {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ lam : Fin K → ℝ} {B : ℝ} {ω : Ω}
    (hucb : IsUCBAllocation A X T ω) (hreal : IsRewardTableRealization A X Y T ω)
    (hgood : ω ∈ goodEvent Y μ lam T) (hlam_nn : ∀ b, 0 ≤ lam b) (hlam_le : ∀ b, lam b ≤ B)
    (hB : B * lilScale K T ≤ (1 / 12) * Real.sqrt (2 * Real.log T))
    (hΔ_nn : ∀ b, 0 ≤ μ ⟨0, hK⟩ - μ b) :
    K ≤ T ∧ 2 ≤ T ∧ 0 < Real.log T ∧ 0 < 2 * Real.log T ∧
      0 < Real.sqrt (2 * Real.log T) ∧
      (∀ b, lam b * lilScale K T ≤ (1 / 12) * Real.sqrt (2 * Real.log T)) ∧
      (∀ b, lam b * lilScale K T < Real.sqrt (2 * Real.log T)) ∧
      (T : ℝ) / (2 * (K : ℝ)) ≤ (pullCount A ⟨0, hK⟩ T ω : ℝ) ∧
      (2 : ℝ) ≤ (T : ℝ) / (2 * (K : ℝ)) ∧
      2 ≤ pullCount A ⟨0, hK⟩ T ω := by
  have hKT : K ≤ T := by omega
  have hT : 2 ≤ T := by omega
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have h2log_pos : 0 < 2 * Real.log T := by positivity
  have hsqrt2log_pos : 0 < Real.sqrt (2 * Real.log T) := Real.sqrt_pos.mpr h2log_pos
  have hg_nn : 0 ≤ lilScale K T := Real.sqrt_nonneg _
  have hB12 : ∀ b, lam b * lilScale K T ≤ (1 / 12) * Real.sqrt (2 * Real.log T) := fun b ↦
    (mul_le_mul_of_nonneg_right (hlam_le b) hg_nn).trans hB
  have hB_lt : ∀ b, lam b * lilScale K T < Real.sqrt (2 * Real.log T) := fun b ↦
    (hB12 b).trans_lt (by linarith)
  have hn0_ge_TK : (T : ℝ) / (2 * (K : ℝ)) ≤ (pullCount A ⟨0, hK⟩ T ω : ℝ) :=
    optimal_arm_pull_ge_div_two_K hK hKT4 hucb hreal hgood hlam_nn hB12 hΔ_nn
  have hTK_ge2 : (2 : ℝ) ≤ (T : ℝ) / (2 * (K : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have : (4 : ℝ) * (K : ℝ) ≤ (T : ℝ) := by exact_mod_cast hKT4
    linarith
  have hn0_ge2 : 2 ≤ pullCount A ⟨0, hK⟩ T ω := by
    have : (2 : ℝ) ≤ (pullCount A ⟨0, hK⟩ T ω : ℝ) := hTK_ge2.trans hn0_ge_TK
    exact_mod_cast this
  exact ⟨hKT, hT, hlog_pos, h2log_pos, hsqrt2log_pos, hB12, hB_lt, hn0_ge_TK, hTK_ge2, hn0_ge2⟩

/-- On `goodEvent`, once `4 * K ≤ T`, `B * lilScale K T ≤ (1 / 12) * √(2 log T)`, and
`1 / √(T / (2 K)) + Δ_a / √(2 log T) ≤ 1 / (6 √M)`, every arm `a` is pulled at least `M`
times. -/
theorem armPull_ge_of_goodEvent {Ω : Type*} {K T : ℕ} (hK : 0 < K) (hKT4 : 4 * K ≤ T)
    {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ lam : Fin K → ℝ} {B M : ℝ} {ω : Ω}
    (hucb : IsUCBAllocation A X T ω) (hreal : IsRewardTableRealization A X Y T ω)
    (hgood : ω ∈ goodEvent Y μ lam T) (hlam_nn : ∀ b, 0 ≤ lam b) (hlam_le : ∀ b, lam b ≤ B)
    (hB : B * lilScale K T ≤ (1 / 12) * Real.sqrt (2 * Real.log T))
    (hΔ_nn : ∀ b, 0 ≤ μ ⟨0, hK⟩ - μ b) (hM : 2 ≤ M) (a : Fin K)
    (hsmall :
      1 / Real.sqrt ((T : ℝ) / (2 * (K : ℝ))) +
        (μ ⟨0, hK⟩ - μ a) / Real.sqrt (2 * Real.log T) ≤ 1 / (6 * Real.sqrt M)) :
    M ≤ (pullCount A a T ω : ℝ) := by
  obtain ⟨hKT, hT, _hlog_pos, h2log_pos, hsqrt2log_pos, hB12, hB_lt, hn0_ge_TK, hTK_ge2, hn0_ge2⟩ :=
    optimal_arm_pull_setup_of_goodEvent hK hKT4 hucb hreal hgood hlam_nn hlam_le hB hΔ_nn
  have hlb := armPull_lower_bound hK hKT hT hucb hreal hgood hlam_nn hB_lt hΔ_nn hn0_ge2 a
  have hna_ge1 : 1 ≤ pullCount A a T ω := by
    calc 1 = pullCount A a K ω := (hucb.1 a).symm
      _ ≤ pullCount A a T ω := pullCount_mono A a hKT ω
  have hna_pos : (0 : ℝ) < (pullCount A a T ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0_pos : (0 : ℝ) < (pullCount A ⟨0, hK⟩ T ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ratio_ge :
      (1 / 2 : ℝ) ≤
        Real.sqrt (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (div_nonneg (by
      have : (2 : ℝ) ≤ (pullCount A ⟨0, hK⟩ T ω : ℝ) := by exact_mod_cast hn0_ge2
      linarith) hn0_pos.le), le_div_iff₀ hn0_pos]
    have : (2 : ℝ) ≤ (pullCount A ⟨0, hK⟩ T ω : ℝ) := by exact_mod_cast hn0_ge2
    linarith
  have hlam_ratio_le :
      (Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
        (Real.sqrt (2 * Real.log T) - lam a * lilScale K T) ≤ 3 := by
    have hnum_le :
        Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T ≤
          (3 / 2) * Real.sqrt (2 * Real.log T) := by
      have := hB12 ⟨0, hK⟩
      linarith
    have hden_ge :
        (1 / 2) * Real.sqrt (2 * Real.log T) ≤
          Real.sqrt (2 * Real.log T) - lam a * lilScale K T := by
      have := hB12 a
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h0_term_le :
      Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) ≤
        Real.sqrt (2 * Real.log T) * (1 / Real.sqrt ((T : ℝ) / (2 * (K : ℝ)))) := by
    rw [Real.sqrt_div h2log_pos.le, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hsqrt2log_pos.le
    rw [one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hn0_ge_TK)
  have hbracket_le :
      Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a) ≤
        Real.sqrt (2 * Real.log T) *
          (1 / Real.sqrt ((T : ℝ) / (2 * (K : ℝ))) +
            (μ ⟨0, hK⟩ - μ a) / Real.sqrt (2 * Real.log T)) := by
    rw [mul_add, mul_div_cancel₀ _ hsqrt2log_pos.ne']
    linarith
  have hstep1 :
      (1 / 2 : ℝ) * Real.sqrt (2 * Real.log T / (pullCount A a T ω : ℝ)) ≤
        3 * (Real.sqrt (2 * Real.log T) * (1 / (6 * Real.sqrt M))) := by
    have h1 := mul_le_mul_of_nonneg_right hsqrt_ratio_ge
      (Real.sqrt_nonneg (2 * Real.log T / (pullCount A a T ω : ℝ)))
    have h2 :
        ((Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T) /
            (Real.sqrt (2 * Real.log T) - lam a * lilScale K T)) *
          (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a)) ≤
        3 * (Real.sqrt (2 * Real.log T / (pullCount A ⟨0, hK⟩ T ω : ℝ)) + (μ ⟨0, hK⟩ - μ a)) :=
      mul_le_mul_of_nonneg_right hlam_ratio_le
        (add_nonneg (Real.sqrt_nonneg _) (hΔ_nn a))
    have h3 := mul_le_mul_of_nonneg_left (hbracket_le.trans
      (mul_le_mul_of_nonneg_left hsmall hsqrt2log_pos.le)) (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  rw [Real.sqrt_div h2log_pos.le] at hstep1
  have hstep2 :
      Real.sqrt (2 * Real.log T) * (1 / (2 * Real.sqrt (pullCount A a T ω : ℝ))) ≤
        Real.sqrt (2 * Real.log T) * (1 / (2 * Real.sqrt M)) := by
    have hlhs :
        (1 / 2 : ℝ) * (Real.sqrt (2 * Real.log T) / Real.sqrt (pullCount A a T ω : ℝ)) =
          Real.sqrt (2 * Real.log T) * (1 / (2 * Real.sqrt (pullCount A a T ω : ℝ))) := by ring
    have hrhs :
        3 * (Real.sqrt (2 * Real.log T) * (1 / (6 * Real.sqrt M))) =
          Real.sqrt (2 * Real.log T) * (1 / (2 * Real.sqrt M)) := by ring
    linarith
  have hinv_le := le_of_mul_le_mul_left hstep2 hsqrt2log_pos
  have hM_pos : 0 < M := by linarith
  rw [one_div_le_one_div (by positivity) (by positivity)] at hinv_le
  have hsqrt_le : Real.sqrt M ≤ Real.sqrt (pullCount A a T ω : ℝ) := by linarith
  exact (Real.sqrt_le_sqrt_iff hna_pos.le).mp hsqrt_le

private lemma one_sub_delta1_le_ratio_sq {n0 T K ρ : ℝ} (hn0_pos : 0 < n0) (hT_pos : 0 < T)
    (hK_pos : 0 < K) (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ 1 / 4) (hn0_ge : T / (2 * K) ≤ n0)
    (h2K_le : 2 * K / T ≤ 1) :
    1 - (2 * K / T + 4 * ρ) ≤ ((n0 - 1) / n0) * ((1 - ρ) / (1 + ρ)) ^ 2 := by
  have hn0_fac : 1 - 2 * K / T ≤ (n0 - 1) / n0 := by
    have hid : (n0 - 1) / n0 = 1 - 1 / n0 := by field_simp [hn0_pos.ne']
    rw [hid]
    have hinv : 1 / n0 ≤ 2 * K / T := by
      rw [div_le_div_iff₀ hn0_pos hT_pos]
      have : T ≤ n0 * (2 * K) := (div_le_iff₀ (by positivity)).mp hn0_ge
      nlinarith
    linarith
  have hρ_fac : 1 - 4 * ρ ≤ ((1 - ρ) / (1 + ρ)) ^ 2 := by
    have h1 : 1 - 2 * ρ ≤ (1 - ρ) / (1 + ρ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg ρ]
    have h2 : (1 - 2 * ρ) ^ 2 ≤ ((1 - ρ) / (1 + ρ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    nlinarith [sq_nonneg ρ]
  have h2K_nn : 0 ≤ 2 * K / T := by positivity
  calc 1 - (2 * K / T + 4 * ρ)
      ≤ (1 - 2 * K / T) * (1 - 4 * ρ) := by nlinarith [mul_nonneg h2K_nn hρ_nn]
    _ ≤ ((n0 - 1) / n0) * ((1 - ρ) / (1 + ρ)) ^ 2 :=
        mul_le_mul hn0_fac hρ_fac (by linarith) (by linarith)

private lemma ratio_sq_mul_le_one_add_delta2 {ρ M : ℝ} (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ 1 / 4)
    (hM1_pos : 0 < M - 1) :
    ((1 + ρ) / (1 - ρ)) ^ 2 * (1 + 1 / (M - 1)) ≤
      1 + (1 / (M - 1) + 8 * ρ + 8 * ρ / (M - 1)) := by
  have hρ_fac : ((1 + ρ) / (1 - ρ)) ^ 2 ≤ 1 + 8 * ρ := by
    have h1 : (1 + ρ) / (1 - ρ) ≤ 1 + (8 / 3) * ρ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : ((1 + ρ) / (1 - ρ)) ^ 2 ≤ (1 + (8 / 3) * ρ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 2
    nlinarith [sq_nonneg ρ]
  calc ((1 + ρ) / (1 - ρ)) ^ 2 * (1 + 1 / (M - 1))
      ≤ (1 + 8 * ρ) * (1 + 1 / (M - 1)) := mul_le_mul_of_nonneg_right hρ_fac (by positivity)
    _ = 1 + (1 / (M - 1) + 8 * ρ + 8 * ρ / (M - 1)) := by
        field_simp [hM1_pos.ne']
        ring

/-- Summation of `armPull_sandwich` over `a : Fin K` bounds `|charEq K Δ T n_{0, T} - 1|` on
`goodEvent`. -/
theorem charEq_pullCount_close_of_goodEvent {Ω : Type*} {K T : ℕ} (hK : 0 < K) (hKT4 : 4 * K ≤ T)
    {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ lam : Fin K → ℝ} {B M ρ δ₁ δ₂ : ℝ} {ω : Ω}
    (hucb : IsUCBAllocation A X T ω) (hreal : IsRewardTableRealization A X Y T ω)
    (hgood : ω ∈ goodEvent Y μ lam T) (hlam_nn : ∀ b, 0 ≤ lam b) (hlam_le : ∀ b, lam b ≤ B)
    (hB : B * lilScale K T ≤ (1 / 12) * Real.sqrt (2 * Real.log T))
    (hΔ_nn : ∀ b, 0 ≤ μ ⟨0, hK⟩ - μ b) (hM : 3 ≤ M)
    (ha_ge : ∀ a : Fin K, M ≤ (pullCount A a T ω : ℝ))
    (hρ_def : ρ = B * lilScale K T / Real.sqrt (2 * Real.log T))
    (hδ₁_def : δ₁ = 2 * (K : ℝ) / (T : ℝ) + 4 * ρ)
    (hδ₂_def : δ₂ = 1 / (M - 1) + 8 * ρ + 8 * ρ / (M - 1))
    (hδ₁_le : δ₁ ≤ 1 / 2) :
    |charEq K (fun a ↦ μ ⟨0, hK⟩ - μ a) T (pullCount A ⟨0, hK⟩ T ω : ℝ) - 1| ≤
      max (2 * δ₁) δ₂ := by
  obtain ⟨hKT, hT, _hlog_pos, _h2log_pos, hsqrt2log_pos, _hB12, hB_lt, hn0_ge_TK, _hTK_ge2,
      hn0_ge2⟩ :=
    optimal_arm_pull_setup_of_goodEvent hK hKT4 hucb hreal hgood hlam_nn hlam_le hB hΔ_nn
  have hg_nn : 0 ≤ lilScale K T := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := (hlam_nn ⟨0, hK⟩).trans (hlam_le ⟨0, hK⟩)
  have hρ_nn : 0 ≤ ρ := by rw [hρ_def]; positivity
  have hρ_le12 : ρ ≤ 1 / 12 := by rw [hρ_def]; exact (div_le_iff₀ hsqrt2log_pos).mpr hB
  have hρ_le : ρ ≤ 1 / 4 := hρ_le12.trans (by norm_num)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0_pos : (0 : ℝ) < (pullCount A ⟨0, hK⟩ T ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn0_sub_nn : 0 ≤ (pullCount A ⟨0, hK⟩ T ω : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (pullCount A ⟨0, hK⟩ T ω : ℝ) := by exact_mod_cast hn0_ge2
    linarith
  have h2K_le1 : 2 * (K : ℝ) / (T : ℝ) ≤ 1 := by
    have : 2 * (K : ℝ) / (T : ℝ) + 4 * ρ ≤ 1 / 2 := hδ₁_def ▸ hδ₁_le
    linarith
  have hlow_fac :
      1 - δ₁ ≤
        (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
          ((1 - ρ) / (1 + ρ)) ^ 2 := by
    rw [hδ₁_def]
    exact one_sub_delta1_le_ratio_sq hn0_pos hT_pos (Nat.cast_pos.mpr hK) hρ_nn hρ_le hn0_ge_TK
      h2K_le1
  have hup_fac : ((1 + ρ) / (1 - ρ)) ^ 2 * (1 + 1 / (M - 1)) ≤ 1 + δ₂ := by
    rw [hδ₂_def]
    exact ratio_sq_mul_le_one_add_delta2 hρ_nn hρ_le (by linarith)
  obtain ⟨Δ, hΔ_def⟩ : ∃ Δ : Fin K → ℝ, ∀ b, Δ b = μ ⟨0, hK⟩ - μ b := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨f, hf_def⟩ :
      ∃ f : Fin K → ℝ, ∀ a,
        f a = 1 / (Real.sqrt ((T : ℝ) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) +
          Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))) ^ 2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hf_eq : ∀ a : Fin K,
      f a = (1 / (T : ℝ)) *
        (1 / (1 / Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
          Real.sqrt ((Δ a) ^ 2 / (2 * Real.log T))) ^ 2) := by
    intro a
    rw [hf_def a]
    have hsq :
        (Real.sqrt ((T : ℝ) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) +
          Real.sqrt ((T : ℝ) * (Δ a) ^ 2 / (2 * Real.log T))) ^ 2 =
        (T : ℝ) * (1 / Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
          Real.sqrt ((Δ a) ^ 2 / (2 * Real.log T))) ^ 2 := by
      rw [Real.sqrt_div hT_pos.le, div_eq_mul_inv, ← one_div, mul_div_assoc,
        Real.sqrt_mul hT_pos.le, ← mul_add, mul_pow, Real.sq_sqrt hT_pos.le]
    rw [hsq]
    field_simp [hT_pos.ne']
  have hterm_bounds :
      ∀ a : Fin K,
        (1 - δ₁) * f a ≤ (pullCount A a T ω : ℝ) / (T : ℝ) ∧
          (pullCount A a T ω : ℝ) / (T : ℝ) ≤ (1 + δ₂) * f a := by
    intro a
    have ha2 : 2 ≤ pullCount A a T ω := by
      have : (2 : ℝ) ≤ (pullCount A a T ω : ℝ) := (by linarith : (2 : ℝ) ≤ M).trans (ha_ge a)
      exact_mod_cast this
    have hsand := armPull_sandwich hK hKT hT hucb hreal hgood hlam_nn hB_lt hΔ_nn hn0_ge2 ha2
    have hlam_a_le : lam a * lilScale K T ≤ ρ * Real.sqrt (2 * Real.log T) := by
      rw [hρ_def, div_mul_cancel₀ _ hsqrt2log_pos.ne']
      exact mul_le_mul_of_nonneg_right (hlam_le a) hg_nn
    have hlam_0_le : lam ⟨0, hK⟩ * lilScale K T ≤ ρ * Real.sqrt (2 * Real.log T) := by
      rw [hρ_def, div_mul_cancel₀ _ hsqrt2log_pos.ne']
      exact mul_le_mul_of_nonneg_right (hlam_le ⟨0, hK⟩) hg_nn
    have hlam_a_nn : 0 ≤ lam a * lilScale K T := mul_nonneg (hlam_nn a) hg_nn
    have hlam_0_nn : 0 ≤ lam ⟨0, hK⟩ * lilScale K T := mul_nonneg (hlam_nn ⟨0, hK⟩) hg_nn
    have hden_0_pos : 0 < Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T :=
      sub_pos.mpr (hB_lt ⟨0, hK⟩)
    have hratio_lo :
        ((1 - ρ) / (1 + ρ)) ^ 2 ≤
          ((Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
            (Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T)) ^ 2 := by
      refine pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) ?_ 2
      have hrewrite :
          (1 - ρ) / (1 + ρ) =
            (Real.sqrt (2 * Real.log T) - ρ * Real.sqrt (2 * Real.log T)) /
              (Real.sqrt (2 * Real.log T) + ρ * Real.sqrt (2 * Real.log T)) := by
        field_simp [hsqrt2log_pos.ne']
      rw [hrewrite]
      exact (div_le_div_of_nonneg_left (by nlinarith only [hρ_le, hsqrt2log_pos]) (by positivity)
        (by linarith only [hlam_0_le])).trans
        (div_le_div_of_nonneg_right (by linarith only [hlam_a_le]) (by positivity))
    have hratio_hi :
        ((Real.sqrt (2 * Real.log T) + lam a * lilScale K T) /
          (Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T)) ^ 2 ≤
        ((1 + ρ) / (1 - ρ)) ^ 2 := by
      refine pow_le_pow_left₀ (div_nonneg (by linarith) hden_0_pos.le) ?_ 2
      have hrewrite :
          (1 + ρ) / (1 - ρ) =
            (Real.sqrt (2 * Real.log T) + ρ * Real.sqrt (2 * Real.log T)) /
              (Real.sqrt (2 * Real.log T) - ρ * Real.sqrt (2 * Real.log T)) := by
        field_simp [hsqrt2log_pos.ne']
      rw [hrewrite]
      exact (div_le_div_of_nonneg_right (by linarith only [hlam_a_le]) hden_0_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by nlinarith only [hρ_le, hsqrt2log_pos])
          (by linarith only [hlam_0_le]))
    have hna_ratio_hi :
        (pullCount A a T ω : ℝ) / ((pullCount A a T ω : ℝ) - 1) ≤ 1 + 1 / (M - 1) := by
      have hna_geM := ha_ge a
      have hna_sub_pos : 0 < (pullCount A a T ω : ℝ) - 1 := by linarith
      have hM_sub_pos : 0 < M - 1 := by linarith
      have hid :
          (pullCount A a T ω : ℝ) / ((pullCount A a T ω : ℝ) - 1) =
            1 + 1 / ((pullCount A a T ω : ℝ) - 1) := by
        field_simp [hna_sub_pos.ne']
        ring
      rw [hid]
      exact add_le_add_right (one_div_le_one_div_of_le hM_sub_pos (sub_le_sub_right hna_geM 1)) 1
    obtain ⟨t, ht_def⟩ :
        ∃ t : ℝ, t = 1 / Real.sqrt (pullCount A ⟨0, hK⟩ T ω : ℝ) +
          Real.sqrt ((Δ a) ^ 2 / (2 * Real.log T)) := ⟨_, rfl⟩
    have ht_pos : 0 < t := by rw [ht_def]; positivity
    have hfa_pos : 0 < f a := by rw [hf_eq]; positivity
    have hsand1' :
        (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
            ((Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
              (Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T)) ^ 2 ≤
          (pullCount A a T ω : ℝ) * t ^ 2 := by
      rw [ht_def, hΔ_def a]; exact hsand.1
    have hsand2' :
        (pullCount A a T ω : ℝ) * t ^ 2 ≤
          ((Real.sqrt (2 * Real.log T) + lam a * lilScale K T) /
              (Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T)) ^ 2 *
            ((pullCount A a T ω : ℝ) / ((pullCount A a T ω : ℝ) - 1)) := by
      rw [ht_def, hΔ_def a]; exact hsand.2
    constructor
    · have hL : 1 - δ₁ ≤ (pullCount A a T ω : ℝ) * t ^ 2 := by
        have hn0_fac_nn :
            0 ≤ ((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ) :=
          div_nonneg hn0_sub_nn hn0_pos.le
        have hmul := mul_le_mul_of_nonneg_left hratio_lo hn0_fac_nn
        exact hlow_fac.trans (hmul.trans hsand1')
      have hmul_f := mul_le_mul_of_nonneg_right hL hfa_pos.le
      have hrhs_eq :
          (pullCount A a T ω : ℝ) * t ^ 2 * f a = (pullCount A a T ω : ℝ) / (T : ℝ) := by
        rw [hf_eq, ht_def]
        field_simp [ht_pos.ne', hT_pos.ne']
      rwa [hrhs_eq] at hmul_f
    · have hU : (pullCount A a T ω : ℝ) * t ^ 2 ≤ 1 + δ₂ := by
        have hmul := mul_le_mul hratio_hi hna_ratio_hi
          (div_nonneg (Nat.cast_nonneg _) (by linarith [ha_ge a]))
          (sq_nonneg ((1 + ρ) / (1 - ρ)))
        exact hsand2'.trans (hmul.trans hup_fac)
      have hmul_f := mul_le_mul_of_nonneg_right hU hfa_pos.le
      have hlhs_eq :
          (pullCount A a T ω : ℝ) * t ^ 2 * f a = (pullCount A a T ω : ℝ) / (T : ℝ) := by
        rw [hf_eq, ht_def]
        field_simp [ht_pos.ne', hT_pos.ne']
      rwa [hlhs_eq] at hmul_f
  have hsum_one : ∑ a : Fin K, (pullCount A a T ω : ℝ) / (T : ℝ) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, sum_pullCount_eq A T ω, div_self hT_pos.ne']
  have hchar_eq : charEq K Δ T (pullCount A ⟨0, hK⟩ T ω : ℝ) = ∑ a : Fin K, f a := by
    rw [charEq_def]
    exact Finset.sum_congr rfl fun a _ ↦ (hf_def a).symm
  have hsum_lo : (1 - δ₁) * charEq K Δ T (pullCount A ⟨0, hK⟩ T ω : ℝ) ≤ 1 := by
    calc (1 - δ₁) * charEq K Δ T (pullCount A ⟨0, hK⟩ T ω : ℝ)
        = ∑ a : Fin K, (1 - δ₁) * f a := by rw [hchar_eq, Finset.mul_sum]
      _ ≤ ∑ a : Fin K, (pullCount A a T ω : ℝ) / (T : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ (hterm_bounds a).1
      _ = 1 := hsum_one
  have hsum_hi : 1 ≤ (1 + δ₂) * charEq K Δ T (pullCount A ⟨0, hK⟩ T ω : ℝ) := by
    calc (1 : ℝ) = ∑ a : Fin K, (pullCount A a T ω : ℝ) / (T : ℝ) := hsum_one.symm
      _ ≤ ∑ a : Fin K, (1 + δ₂) * f a :=
          Finset.sum_le_sum fun a _ ↦ (hterm_bounds a).2
      _ = (1 + δ₂) * charEq K Δ T (pullCount A ⟨0, hK⟩ T ω : ℝ) := by
          rw [hchar_eq, Finset.mul_sum]
  have hδ₁_nn : 0 ≤ δ₁ := by rw [hδ₁_def]; positivity
  have hδ₂_nn : 0 ≤ δ₂ := by
    rw [hδ₂_def]
    have : 0 < M - 1 := by linarith
    positivity
  have hupper : charEq K Δ T (pullCount A ⟨0, hK⟩ T ω : ℝ) - 1 ≤ 2 * δ₁ := by
    have h1 : charEq K Δ T (pullCount A ⟨0, hK⟩ T ω : ℝ) ≤ 1 / (1 - δ₁) :=
      (le_div_iff₀' (by linarith)).mpr hsum_lo
    have h2 : 1 / (1 - δ₁) ≤ 1 + 2 * δ₁ := by
      rw [div_le_iff₀ (by linarith)]
      have hquad : 0 ≤ δ₁ * (1 - 2 * δ₁) := mul_nonneg hδ₁_nn (by linarith only [hδ₁_le])
      linarith only [hquad]
    linarith only [h1, h2]
  have hlower : -δ₂ ≤ charEq K Δ T (pullCount A ⟨0, hK⟩ T ω : ℝ) - 1 := by
    have h1 : 1 / (1 + δ₂) ≤ charEq K Δ T (pullCount A ⟨0, hK⟩ T ω : ℝ) :=
      (div_le_iff₀' (by linarith)).mpr hsum_hi
    have h2 : 1 - δ₂ ≤ 1 / (1 + δ₂) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [sq_nonneg δ₂, hδ₂_nn]
    linarith only [h1, h2]
  have hΔ_fun : Δ = fun a ↦ μ ⟨0, hK⟩ - μ a := funext hΔ_def
  rw [← hΔ_fun, abs_le]
  constructor
  · linarith only [hlower, le_max_right (2 * δ₁) δ₂]
  · linarith only [hupper, le_max_left (2 * δ₁) δ₂]

/-- Uniform deterministic pathwise stability on `goodEvent`: under explicit finite-sample
thresholds on `4 * K ≤ T`, `B * lilScale K T / √(2 log T)`, `Δ_a / √(2 log T)`, and `M`, every arm
`a : Fin K` satisfies `|n_{a, T} / armTargetPulls K Δ T a - 1| ≤ ε`. -/
theorem armPull_ratio_sub_one_le_on_goodEvent {Ω : Type*} {K T : ℕ} (hK : 0 < K) (hKT4 : 4 * K ≤ T)
    {A : ℕ → Ω → Fin K} {X : ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ lam : Fin K → ℝ} {B M B₀ δ₀ ε ρ η : ℝ} {ω : Ω}
    (hucb : IsUCBAllocation A X T ω) (hreal : IsRewardTableRealization A X Y T ω)
    (hgood : ω ∈ goodEvent Y μ lam T) (hlam_nn : ∀ b, 0 ≤ lam b) (hlam_le : ∀ b, lam b ≤ B)
    (hΔ_nn : ∀ b, 0 ≤ μ ⟨0, hK⟩ - μ b)
    (hB₀ : 0 ≤ B₀) (hδ₀_pos : 0 < δ₀)
    (hδ₀_le : δ₀ ≤ ((nearOptimalArms K (fun a ↦ μ ⟨0, hK⟩ - μ a) T B₀).card : ℝ) / (K : ℝ))
    (hε_pos : 0 < ε) (hM : 3 ≤ M)
    (hρ_def : ρ = B * lilScale K T / Real.sqrt (2 * Real.log T))
    (hη_def : η = min (ε / 32) (1 / 2))
    (hB_twelve : B * lilScale K T ≤ (1 / 12) * Real.sqrt (2 * Real.log T))
    (hsmall_all : ∀ a : Fin K,
      1 / Real.sqrt ((T : ℝ) / (2 * (K : ℝ))) +
        (μ ⟨0, hK⟩ - μ a) / Real.sqrt (2 * Real.log T) ≤ 1 / (6 * Real.sqrt M))
    (hγ_lt :
      max (2 * (2 * (K : ℝ) / (T : ℝ) + 4 * ρ)) (1 / (M - 1) + 8 * ρ + 8 * ρ / (M - 1)) <
        δ₀ * (η / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)))
    (hη_sand :
      1 - η ≤ (1 - 2 * (K : ℝ) / (T : ℝ)) * ((1 - ρ) / (1 + ρ)) ^ 2 ∧
        ((1 + ρ) / (1 - ρ)) ^ 2 * (1 + 1 / (M - 1)) ≤ 1 + η) :
    ∀ a : Fin K,
      |((pullCount A a T ω : ℝ) / armTargetPulls K (fun b ↦ μ ⟨0, hK⟩ - μ b) T a) - 1| ≤ ε := by
  obtain ⟨hKT, hT, _hlog_pos, _h2log_pos, hsqrt2log_pos, _hB12, hB_lt, hn0_ge_TK, _hTK_ge2,
      hn0_ge2⟩ :=
    optimal_arm_pull_setup_of_goodEvent hK hKT4 hucb hreal hgood hlam_nn hlam_le hB_twelve hΔ_nn
  have hg_nn : 0 ≤ lilScale K T := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ B := (hlam_nn ⟨0, hK⟩).trans (hlam_le ⟨0, hK⟩)
  obtain ⟨Δ, hΔ_def⟩ : ∃ Δ : Fin K → ℝ, ∀ b, Δ b = μ ⟨0, hK⟩ - μ b := ⟨_, fun _ ↦ rfl⟩
  have hΔ_fun : Δ = fun b ↦ μ ⟨0, hK⟩ - μ b := funext hΔ_def
  have hΔ₀ : Δ ⟨0, hK⟩ = 0 := by rw [hΔ_def, sub_self]
  have hη_pos : 0 < η := by rw [hη_def]; exact lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 2 := by rw [hη_def]; exact min_le_right _ _
  have hρ_nn : 0 ≤ ρ := by rw [hρ_def]; positivity
  have hρ_le12 : ρ ≤ 1 / 12 := by rw [hρ_def]; exact (div_le_iff₀ hsqrt2log_pos).mpr hB_twelve
  have ha_ge : ∀ a : Fin K, M ≤ (pullCount A a T ω : ℝ) := fun a ↦
    armPull_ge_of_goodEvent hK hKT4 hucb hreal hgood hlam_nn hlam_le hB_twelve hΔ_nn
      (by linarith) a (hsmall_all a)
  have hn0_pos : (0 : ℝ) < (pullCount A ⟨0, hK⟩ T ω : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨δ₁, hδ₁_def⟩ : ∃ δ₁ : ℝ, δ₁ = 2 * (K : ℝ) / (T : ℝ) + 4 * ρ := ⟨_, rfl⟩
  obtain ⟨δ₂, hδ₂_def⟩ : ∃ δ₂ : ℝ, δ₂ = 1 / (M - 1) + 8 * ρ + 8 * ρ / (M - 1) := ⟨_, rfl⟩
  have hδ₁_le : δ₁ ≤ 1 / 2 := by
    have h1 : 2 * δ₁ ≤
        max (2 * (2 * (K : ℝ) / (T : ℝ) + 4 * ρ)) (1 / (M - 1) + 8 * ρ + 8 * ρ / (M - 1)) := by
      rw [hδ₁_def]; exact le_max_left _ _
    have h2 : δ₀ * (η / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) ≤ 1 / 2 := by
      have hδ₀_le1 : δ₀ ≤ 1 := hδ₀_le.trans (by
        rw [div_le_one (Nat.cast_pos.mpr hK)]
        exact Nat.cast_le.mpr (le_trans (Finset.card_le_univ _) (by simp)))
      have hden_ge6 : 6 ≤ 6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2 := by
        have h1 : 1 ≤ (1 + 2 * B₀) ^ 2 := by nlinarith
        have h2 : 1 ≤ (1 + B₀) ^ 2 := by nlinarith
        nlinarith
      have hquot : η / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2) ≤ 1 / 2 := by
        calc η / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)
            ≤ (1 / 2) / 6 := div_le_div₀ (by norm_num) hη_le (by norm_num) hden_ge6
          _ ≤ 1 / 2 := by norm_num
      nlinarith
    linarith [hγ_lt]
  have hchar_close :
      |charEq K (fun a ↦ μ ⟨0, hK⟩ - μ a) T (pullCount A ⟨0, hK⟩ T ω : ℝ) - 1| ≤
        max (2 * δ₁) δ₂ :=
    charEq_pullCount_close_of_goodEvent hK hKT4 hucb hreal hgood hlam_nn hlam_le hB_twelve
      hΔ_nn hM ha_ge hρ_def hδ₁_def hδ₂_def hδ₁_le
  have hmax_lt :
      max (2 * δ₁) δ₂ < δ₀ * (η / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) := by
    rw [hδ₁_def, hδ₂_def]; exact hγ_lt
  have hδ₀_le' : δ₀ ≤ ((nearOptimalArms K Δ T B₀).card : ℝ) / (K : ℝ) := hΔ_fun ▸ hδ₀_le
  have hclose' :
      |charEq K Δ T (pullCount A ⟨0, hK⟩ T ω : ℝ) - 1| <
        δ₀ * (η / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) := by
    rw [hΔ_fun]; exact lt_of_le_of_lt hchar_close hmax_lt
  have hn0_close :
      |(pullCount A ⟨0, hK⟩ T ω : ℝ) / nStarOpt K Δ T - 1| ≤ η :=
    (ratio_sub_one_le_of_charEq_close hK hT hΔ₀ hB₀ hδ₀_le' hη_pos hη_le hn0_pos hclose').le
  intro a
  have ha2 : 2 ≤ pullCount A a T ω := by
    have : (2 : ℝ) ≤ (pullCount A a T ω : ℝ) := (by linarith : (2 : ℝ) ≤ M).trans (ha_ge a)
    exact_mod_cast this
  have hsand := armPull_sandwich hK hKT hT hucb hreal hgood hlam_nn hB_lt hΔ_nn hn0_ge2 ha2
  have hlam_a_le : lam a * lilScale K T ≤ ρ * Real.sqrt (2 * Real.log T) := by
    rw [hρ_def, div_mul_cancel₀ _ hsqrt2log_pos.ne']
    exact mul_le_mul_of_nonneg_right (hlam_le a) hg_nn
  have hlam_0_le : lam ⟨0, hK⟩ * lilScale K T ≤ ρ * Real.sqrt (2 * Real.log T) := by
    rw [hρ_def, div_mul_cancel₀ _ hsqrt2log_pos.ne']
    exact mul_le_mul_of_nonneg_right (hlam_le ⟨0, hK⟩) hg_nn
  have hlam_a_nn : 0 ≤ lam a * lilScale K T := mul_nonneg (hlam_nn a) hg_nn
  have hlam_0_nn : 0 ≤ lam ⟨0, hK⟩ * lilScale K T := mul_nonneg (hlam_nn ⟨0, hK⟩) hg_nn
  have hden_0_pos : 0 < Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T :=
    sub_pos.mpr (hB_lt ⟨0, hK⟩)
  have hlo_ge :
      1 - η ≤
        (((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ)) *
          ((Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
            (Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T)) ^ 2 := by
    have hn0_fac : 1 - 2 * (K : ℝ) / (T : ℝ) ≤
        ((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ) := by
      have hid :
          ((pullCount A ⟨0, hK⟩ T ω : ℝ) - 1) / (pullCount A ⟨0, hK⟩ T ω : ℝ) =
            1 - 1 / (pullCount A ⟨0, hK⟩ T ω : ℝ) := by
        field_simp [hn0_pos.ne']
      rw [hid]
      have hinv : 1 / (pullCount A ⟨0, hK⟩ T ω : ℝ) ≤ 2 * (K : ℝ) / (T : ℝ) := by
        rw [div_le_div_iff₀ hn0_pos hT_pos]
        have hTK_mul : (T : ℝ) ≤ (pullCount A ⟨0, hK⟩ T ω : ℝ) * (2 * (K : ℝ)) :=
          (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K : ℝ))).mp hn0_ge_TK
        linarith only [hTK_mul]
      linarith only [hinv]
    have hratio_lo :
        ((1 - ρ) / (1 + ρ)) ^ 2 ≤
          ((Real.sqrt (2 * Real.log T) - lam a * lilScale K T) /
            (Real.sqrt (2 * Real.log T) + lam ⟨0, hK⟩ * lilScale K T)) ^ 2 := by
      refine pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) ?_ 2
      have hrewrite :
          (1 - ρ) / (1 + ρ) =
            (Real.sqrt (2 * Real.log T) - ρ * Real.sqrt (2 * Real.log T)) /
              (Real.sqrt (2 * Real.log T) + ρ * Real.sqrt (2 * Real.log T)) := by
        field_simp [hsqrt2log_pos.ne']
      rw [hrewrite]
      exact (div_le_div_of_nonneg_left (by nlinarith only [hρ_le12, hsqrt2log_pos]) (by positivity)
        (by linarith only [hlam_0_le])).trans
        (div_le_div_of_nonneg_right (by linarith only [hlam_a_le]) (by positivity))
    have h2K_le1 : 2 * (K : ℝ) / (T : ℝ) ≤ 1 := by
      rw [hδ₁_def] at hδ₁_le; linarith
    exact hη_sand.1.trans (mul_le_mul hn0_fac hratio_lo
      (sq_nonneg ((1 - ρ) / (1 + ρ))) (by linarith))
  have hhi_le :
      ((Real.sqrt (2 * Real.log T) + lam a * lilScale K T) /
        (Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T)) ^ 2 *
        ((pullCount A a T ω : ℝ) / ((pullCount A a T ω : ℝ) - 1)) ≤ 1 + η := by
    have hratio_hi :
        ((Real.sqrt (2 * Real.log T) + lam a * lilScale K T) /
          (Real.sqrt (2 * Real.log T) - lam ⟨0, hK⟩ * lilScale K T)) ^ 2 ≤
        ((1 + ρ) / (1 - ρ)) ^ 2 := by
      refine pow_le_pow_left₀ (div_nonneg (by linarith) hden_0_pos.le) ?_ 2
      have hrewrite :
          (1 + ρ) / (1 - ρ) =
            (Real.sqrt (2 * Real.log T) + ρ * Real.sqrt (2 * Real.log T)) /
              (Real.sqrt (2 * Real.log T) - ρ * Real.sqrt (2 * Real.log T)) := by
        field_simp [hsqrt2log_pos.ne']
      rw [hrewrite]
      exact (div_le_div_of_nonneg_right (by linarith only [hlam_a_le]) hden_0_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by nlinarith only [hρ_le12, hsqrt2log_pos])
          (by linarith only [hlam_0_le]))
    have hna_ratio_hi :
        (pullCount A a T ω : ℝ) / ((pullCount A a T ω : ℝ) - 1) ≤ 1 + 1 / (M - 1) := by
      have hna_geM := ha_ge a
      have hna_sub_pos : 0 < (pullCount A a T ω : ℝ) - 1 := by linarith
      have hM_sub_pos : 0 < M - 1 := by linarith
      have hid :
          (pullCount A a T ω : ℝ) / ((pullCount A a T ω : ℝ) - 1) =
            1 + 1 / ((pullCount A a T ω : ℝ) - 1) := by
        field_simp [hna_sub_pos.ne']
        ring
      rw [hid]
      exact add_le_add_right (one_div_le_one_div_of_le hM_sub_pos (sub_le_sub_right hna_geM 1)) 1
    exact (mul_le_mul hratio_hi hna_ratio_hi
      (div_nonneg (Nat.cast_nonneg _) (by linarith [ha_ge a]))
      (sq_nonneg ((1 + ρ) / (1 - ρ)))).trans hη_sand.2
  have h32 :
      |((pullCount A a T ω : ℝ) / armTargetPulls K Δ T a) - 1| ≤ 32 * η :=
    armTargetPulls_ratio_sub_one_le hK hT hΔ₀ a hn0_pos hη_pos.le hη_le hn0_close hlo_ge hhi_le
      (hΔ_fun ▸ hsand.1) (hΔ_fun ▸ hsand.2)
  have h32η : 32 * η ≤ ε := by
    have : η ≤ ε / 32 := by rw [hη_def]; exact min_le_left _ _
    linarith only [this]
  rw [← hΔ_fun]
  exact h32.trans h32η

/-- Helper checking the small-perturbation inequalities `hγ_lt` and `hη_sand` from individual
upper bounds on `ρ`, `2 * K / T`, and `1 / (M - 1)`. -/
lemma small_perturbation_bounds {B₀ δ₀ η M ρ twoKT thresh : ℝ} (hB₀ : 0 ≤ B₀)
    (hδ₀_pos : 0 < δ₀) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 2) (hM1_pos : 0 < M - 1)
    (hρ_nn : 0 ≤ ρ) (hρ_q : ρ ≤ 1 / 4) (h2KT_nn : 0 ≤ twoKT)
    (hthresh_def : thresh = δ₀ * (η / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)))
    (hinvM1_th : 1 / (M - 1) ≤ thresh / 4)
    (hinvM1_η : 1 / (M - 1) ≤ η / 4)
    (hρ_th : ρ ≤ thresh / 32)
    (hρ_η : ρ ≤ η / 32)
    (h2KT_th : twoKT ≤ thresh / 4)
    (h2KT_η : twoKT ≤ η / 4) :
    max (2 * (twoKT + 4 * ρ)) (1 / (M - 1) + 8 * ρ + 8 * ρ / (M - 1)) <
        δ₀ * (η / (6 * (1 + 2 * B₀) ^ 2 * (1 + B₀) ^ 2)) ∧
      1 - η ≤ (1 - twoKT) * ((1 - ρ) / (1 + ρ)) ^ 2 ∧
        ((1 + ρ) / (1 - ρ)) ^ 2 * (1 + 1 / (M - 1)) ≤ 1 + η := by
  have hthresh_pos : 0 < thresh := by rw [hthresh_def]; positivity
  have hM1_ge4 : 4 ≤ M - 1 := by
    have h4 : 1 / (M - 1) ≤ 1 / 4 := hinvM1_η.trans (by linarith only [hη_le])
    rw [one_div_le_one_div hM1_pos (by norm_num)] at h4
    exact h4
  have h8M : 8 * ρ / (M - 1) ≤ 8 * ρ := div_le_self (by positivity) (by linarith only [hM1_ge4])
  rw [← hthresh_def]
  refine ⟨max_lt (by linarith only [h2KT_th, hρ_th, hthresh_pos])
    (by linarith only [hinvM1_th, hρ_th, h8M, hthresh_pos]), ?_, ?_⟩
  · have h1 : 1 - 4 * ρ ≤ ((1 - ρ) / (1 + ρ)) ^ 2 := by
      have h : 1 - 2 * ρ ≤ (1 - ρ) / (1 + ρ) := by
        rw [le_div_iff₀ (by linarith only [hρ_nn])]
        nlinarith only [sq_nonneg ρ, hρ_nn]
      have hp := pow_le_pow_left₀ (by linarith only [hρ_q]) h 2
      nlinarith only [sq_nonneg ρ, hp]
    calc 1 - η ≤ 1 - (twoKT + 4 * ρ) := by linarith only [h2KT_η, hρ_η, hη_pos]
      _ ≤ (1 - twoKT) * (1 - 4 * ρ) := by nlinarith only [mul_nonneg h2KT_nn hρ_nn]
      _ ≤ (1 - twoKT) * ((1 - ρ) / (1 + ρ)) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by linarith only [h2KT_η, hη_le])
  · have h1 : ((1 + ρ) / (1 - ρ)) ^ 2 ≤ 1 + 8 * ρ := by
      have h : (1 + ρ) / (1 - ρ) ≤ 1 + (8 / 3) * ρ := by
        rw [div_le_iff₀ (by linarith only [hρ_q])]
        nlinarith only [hρ_q, hρ_nn]
      have hp := pow_le_pow_left₀
        (div_nonneg (by linarith only [hρ_nn]) (by linarith only [hρ_q])) h 2
      have hquad : 0 ≤ (8 / 3) * ρ * (1 - (8 / 3) * ρ) :=
        mul_nonneg (by positivity) (by linarith only [hρ_q])
      linarith only [hp, hquad]
    calc ((1 + ρ) / (1 - ρ)) ^ 2 * (1 + 1 / (M - 1))
        ≤ (1 + 8 * ρ) * (1 + 1 / (M - 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 + (1 / (M - 1) + 8 * ρ + 8 * ρ / (M - 1)) := by
          field_simp [hM1_pos.ne']
          ring
      _ ≤ 1 + η := by linarith only [hinvM1_η, hρ_η, h8M, hη_pos]

end PathwiseStability

section MainStabilityTheorem

/-- **Theorem 3.1**: for a fixed number of arms `K > 0`,
if arm `0` is optimal (`μ a ≤ μ 0`), reward distributions are `lam a`-sub-Gaussian with
`0 ≤ lam a ≤ B`, `Δ_a / √(2 log T) → 0` for every arm `a : Fin K`, and `A T` follows the UCB
algorithm for all `T ≥ K`, then every arm `a : Fin K` is asymptotically stable with deterministic
pull-count scaling `(1 / √n^\star + √(Δ_a^2 / (2 log T)))^{-2}`. -/
theorem bandit_stability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 0 < K)
    {A : ℕ → ℕ → Ω → Fin K} {X : ℕ → ℕ → Ω → ℝ} {Y : Fin K → ℕ → Ω → ℝ}
    {μ σSq lam : Fin K → ℝ} {B : ℝ}
    (henv : IsSubgaussianBanditEnv P μ σSq lam Y)
    (hreal : ∀ T, K ≤ T → ∀ ω, IsRewardTableRealization (A T) (X T) Y T ω)
    (hucb : ∀ T, K ≤ T → ∀ ω, IsUCBAllocation (A T) (X T) T ω)
    (hopt : ∀ a : Fin K, μ a ≤ μ ⟨0, hK⟩)
    (hlam_nn : ∀ a : Fin K, 0 ≤ lam a) (hlam_le : ∀ a : Fin K, lam a ≤ B)
    (hgap : ∀ a : Fin K,
      Tendsto (fun T : ℕ ↦ (μ ⟨0, hK⟩ - μ a) / Real.sqrt (2 * Real.log T)) atTop (𝓝 0)) :
    ∀ a : Fin K,
      IsArmStable P (K := fun _ ↦ K) A (fun _ ↦ a)
        (fun T ↦ armTargetPulls K (fun b ↦ μ ⟨0, hK⟩ - μ b) T a) := by
  obtain ⟨Δ, hΔ_def⟩ : ∃ Δ : Fin K → ℝ, ∀ b, Δ b = μ ⟨0, hK⟩ - μ b := ⟨_, fun _ ↦ rfl⟩
  have hΔ_fun : Δ = fun b ↦ μ ⟨0, hK⟩ - μ b := funext hΔ_def
  have hΔ₀ : Δ ⟨0, hK⟩ = 0 := by rw [hΔ_def, sub_self]
  have hΔ_nn : ∀ b : Fin K, 0 ≤ Δ b := fun b ↦ by rw [hΔ_def]; exact sub_nonneg.mpr (hopt b)
  have hB_nn : 0 ≤ B := (hlam_nn ⟨0, hK⟩).trans (hlam_le ⟨0, hK⟩)
  have hTK_lim : Tendsto (fun T : ℕ ↦ (T : ℝ) / (K : ℝ)) atTop atTop :=
    Tendsto.atTop_div_const (Nat.cast_pos.mpr hK) tendsto_natCast_atTop_atTop
  have hTK2_lim : Tendsto (fun T : ℕ ↦ (T : ℝ) / (2 * (K : ℝ))) atTop atTop :=
    Tendsto.atTop_div_const (by positivity : (0 : ℝ) < 2 * (K : ℝ)) tendsto_natCast_atTop_atTop
  have h2KT_lim : Tendsto (fun T : ℕ ↦ 2 * (K : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hρ_lim :
      Tendsto (fun T : ℕ ↦ B * lilScale K T / Real.sqrt (2 * Real.log T)) atTop (𝓝 0) := by
    have h1 := tendsto_lilScale_div_sqrt_two_log (K := fun _ ↦ K)
      (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    simpa [mul_div_assoc] using h1.const_mul B
  intro a
  refine ⟨?_, by
    rw [← hΔ_fun]
    exact tendsto_armTargetPulls_atTop (fun _ ↦ hK) (fun _ ↦ hΔ₀) hTK_lim
      (by simpa only [hΔ_def] using hgap a)⟩
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = min ((ε / 2) / 32) (1 / 2) := ⟨_, rfl⟩
  have hη_pos : 0 < η := by rw [hη_def]; exact lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 2 := by rw [hη_def]; exact min_le_right _ _
  obtain ⟨δ₀, hδ₀_def⟩ : ∃ δ₀ : ℝ, δ₀ = 1 / (K : ℝ) := ⟨_, rfl⟩
  have hδ₀_pos : 0 < δ₀ := by rw [hδ₀_def]; exact one_div_pos.mpr (Nat.cast_pos.mpr hK)
  have hδ₀_le : ∀ T : ℕ, δ₀ ≤ ((nearOptimalArms K Δ T 0).card : ℝ) / (K : ℝ) := by
    intro T
    have hmem : (⟨0, hK⟩ : Fin K) ∈ nearOptimalArms K Δ T 0 := by
      rw [nearOptimalArms_def]
      simp [hΔ₀]
    have hcard : (1 : ℝ) ≤ ((nearOptimalArms K Δ T 0).card : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨⟨0, hK⟩, hmem⟩)
    rw [hδ₀_def]
    exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
  obtain ⟨thresh, hthresh_def⟩ :
      ∃ thresh : ℝ, thresh = δ₀ * (η / (6 * (1 + 2 * (0 : ℝ)) ^ 2 * (1 + 0) ^ 2)) :=
    ⟨_, rfl⟩
  have hthresh_pos : 0 < thresh := by rw [hthresh_def]; positivity
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = max 3 (1 / (thresh / 4) + 1 / (η / 4) + 1) := ⟨_, rfl⟩
  have hM_ge3 : 3 ≤ M := by rw [hM_def]; exact le_max_left _ _
  have hM1_pos : 0 < M - 1 := by linarith
  have hinvM1_thresh : 1 / (M - 1) ≤ thresh / 4 := by
    rw [one_div_le hM1_pos (by positivity)]
    have : 1 / (thresh / 4) + 1 / (η / 4) + 1 ≤ M := by rw [hM_def]; exact le_max_right _ _
    have : 0 < 1 / (η / 4) := by positivity
    linarith
  have hinvM1_η : 1 / (M - 1) ≤ η / 4 := by
    rw [one_div_le hM1_pos (by positivity)]
    have : 1 / (thresh / 4) + 1 / (η / 4) + 1 ≤ M := by rw [hM_def]; exact le_max_right _ _
    have : 0 < 1 / (thresh / 4) := by positivity
    linarith
  have hev_small : ∀ᶠ T : ℕ in atTop, ∀ b : Fin K,
      1 / Real.sqrt ((T : ℝ) / (2 * (K : ℝ))) + Δ b / Real.sqrt (2 * Real.log T) ≤
        1 / (6 * Real.sqrt M) := by
    rw [eventually_all]
    intro b
    have hinv_sqrt :
        Tendsto (fun T : ℕ ↦ 1 / Real.sqrt ((T : ℝ) / (2 * (K : ℝ)))) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp
        (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hTK2_lim).congr
          fun T ↦ (Real.sqrt_eq_rpow _).symm)).congr fun T ↦ (one_div _).symm
    have hsum_lim :
        Tendsto (fun T : ℕ ↦
          1 / Real.sqrt ((T : ℝ) / (2 * (K : ℝ))) + Δ b / Real.sqrt (2 * Real.log T))
          atTop (𝓝 0) := by
      simpa only [hΔ_def, add_zero] using hinv_sqrt.add (hgap b)
    exact hsum_lim.eventually (eventually_le_nhds (by positivity))
  have hev_ρ : ∀ᶠ T : ℕ in atTop,
      B * lilScale K T / Real.sqrt (2 * Real.log T) ≤
        min (1 / 12) (min (thresh / 32) (η / 32)) :=
    hρ_lim.eventually (eventually_le_nhds (by positivity))
  have hev_2KT : ∀ᶠ T : ℕ in atTop,
      2 * (K : ℝ) / (T : ℝ) ≤ min (thresh / 4) (η / 4) :=
    h2KT_lim.eventually (eventually_le_nhds (by positivity))
  have hev_prob : ∀ᶠ T : ℕ in atTop, 6 / Real.log T < δ := by
    have hlim : Tendsto (fun T : ℕ ↦ 6 / Real.log T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact hlim.eventually (eventually_lt_nhds hδ)
  filter_upwards [eventually_ge_atTop (max (4 * K) 2), hev_small, hev_ρ, hev_2KT, hev_prob] with
    T hT_ge hsmall_all hρ_small h2KT_small hprob_lt
  have hKT4 : 4 * K ≤ T := le_trans (le_max_left _ _) hT_ge
  have hKT : K ≤ T := by omega
  have hT2 : 2 ≤ T := le_trans (le_max_right _ _) hT_ge
  have hlog_pos : 0 < Real.log T := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hsqrt2log_pos : 0 < Real.sqrt (2 * Real.log T) := Real.sqrt_pos.mpr (by positivity)
  have hg_nn : 0 ≤ lilScale K T := Real.sqrt_nonneg _
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = B * lilScale K T / Real.sqrt (2 * Real.log T) := ⟨_, rfl⟩
  have hρ_nn : 0 ≤ ρ := by rw [hρ_def]; positivity
  have hρ_12 : ρ ≤ 1 / 12 := (hρ_def ▸ hρ_small).trans (min_le_left _ _)
  have hρ_th : ρ ≤ thresh / 32 :=
    (hρ_def ▸ hρ_small).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_η : ρ ≤ η / 32 :=
    (hρ_def ▸ hρ_small).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2KT_th : 2 * (K : ℝ) / (T : ℝ) ≤ thresh / 4 := h2KT_small.trans (min_le_left _ _)
  have h2KT_η : 2 * (K : ℝ) / (T : ℝ) ≤ η / 4 := h2KT_small.trans (min_le_right _ _)
  have hB_twelve : B * lilScale K T ≤ (1 / 12) * Real.sqrt (2 * Real.log T) :=
    (div_le_iff₀ hsqrt2log_pos).mp (hρ_def ▸ hρ_12)
  have h2KT_nn : 0 ≤ 2 * (K : ℝ) / (T : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg K)) (Nat.cast_nonneg T)
  have hρ_q : ρ ≤ 1 / 4 := hρ_12.trans (by norm_num)
  have hpert :=
    small_perturbation_bounds le_rfl hδ₀_pos hη_pos hη_le hM1_pos hρ_nn
      hρ_q h2KT_nn hthresh_def hinvM1_thresh hinvM1_η hρ_th hρ_η h2KT_th h2KT_η
  have hsub :
      {ω | ε ≤ ‖(pullCount (A T) a T ω : ℝ) /
        armTargetPulls K (fun b ↦ μ ⟨0, hK⟩ - μ b) T a - 1‖} ⊆
        (goodEvent Y μ lam T)ᶜ := by
    intro ω hω hgood
    have hbound :=
      armPull_ratio_sub_one_le_on_goodEvent hK hKT4 (hucb T hKT ω) (hreal T hKT ω) hgood
        hlam_nn hlam_le (fun b ↦ sub_nonneg.mpr (hopt b)) le_rfl hδ₀_pos (hΔ_fun ▸ hδ₀_le T)
        (by positivity : 0 < ε / 2) hM_ge3 hρ_def hη_def hB_twelve
        (by simpa only [hΔ_def] using hsmall_all) hpert.1 hpert.2 a
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
    linarith only [hω, hbound, hε]
  have hmeas_le :
      P.real {ω | ε ≤ ‖(pullCount (A T) a T ω : ℝ) /
        armTargetPulls K (fun b ↦ μ ⟨0, hK⟩ - μ b) T a - 1‖} ≤
        P.real (goodEvent Y μ lam T)ᶜ :=
    measureReal_mono hsub
  have hgood_compl := measureReal_compl_goodEvent_le hK hT2 hlam_nn henv
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith only [hmeas_le, hgood_compl, hprob_lt]

end MainStabilityTheorem

end

end Papers.arxiv_2408_04595

end
