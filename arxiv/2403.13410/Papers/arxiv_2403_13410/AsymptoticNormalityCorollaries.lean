module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Trong Dang, Van Ha Hoang, Phuc Hung
   Thai, "Nonparametric density estimation for stationary processes under multiplicative
   measurement errors", arXiv:2403.13410, https://arxiv.org/abs/2403.13410. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13410.AsymptoticNormality
public import Papers.arxiv_2403_13410.Bias

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Quantile

/-!
# Bandwidth Selection, Gap Sequences, and True-Density Asymptotic Normality

This module formalizes Remark 4.1 (`\label{ly}`) and Corollary 4.1
(`\label{coro:asymptotic-normality}`) of `main.tex` (`arXiv:2403.13410`), together with the
clarifying convergence criterion for log-power bandwidth sequences:

1. Constructive existence of gap sequences $(s_n)$ under algebraic $\alpha$-mixing decay
   $\alpha(k) \le C_\alpha k^{-(2+\delta)}$ and geometric $\alpha$-mixing decay
   $\alpha(k) \le a \rho^k$ (`exists_gapSeq_of_algebraicMixing`, `exists_gapSeq_of_geomMixing`),
   along with the induced mixing-gap negligibility statements
   (`tendsto_sqrt_div_mul_alphaMixing_of_algebraic`, `tendsto_sqrt_div_mul_alphaMixing_of_geom`).
2. Characterization of when $b_n = C_b n^{-\omega_1} (\log n)^{\omega_2} \to 0$
   (`tendsto_bandwidth_zero_of_log_power` and `not_tendsto_bandwidth_zero_of_nonpos_omega1`).
3. Asymptotic normality centered at the true target density $f_X(x)$ under the undersmoothing
   condition $n b_n^{1 + 2\kappa + 2s} \to 0$ (`asymptotic_normality_centered_true`).

## Main declarations

- `Papers.«arxiv-2403.13410».exists_gapSeq_of_algebraicMixing`
- `Papers.«arxiv-2403.13410».exists_gapSeq_of_geomMixing`
- `Papers.«arxiv-2403.13410».tendsto_sqrt_div_mul_alphaMixing_of_algebraic`
- `Papers.«arxiv-2403.13410».tendsto_sqrt_div_mul_alphaMixing_of_geom`
- `Papers.«arxiv-2403.13410».tendsto_bandwidth_zero_of_log_power`
- `Papers.«arxiv-2403.13410».not_tendsto_bandwidth_zero_of_nonpos_omega1`
- `Papers.«arxiv-2403.13410».asymptotic_normality_centered_true`

## Source correspondence

- `main.tex` (`arXiv:2403.13410`): Section 4.1 (Remark 4.1
  `\label{ly}`, Corollary 4.1 `\label{coro:asymptotic-normality}`) and Section 5.3.

## Formalization notes

- Remark 4.1 (`\label{ly}`) permits $\omega_1 < \min\{1/(1+2\kappa), (1+\delta)/(3+\delta)\}$
  without explicitly requiring $\omega_1 > 0$ (or $\omega_1 = 0$ with $\omega_2 < 0$), which is
  needed for $b_n \to 0$ in Theorem 4.1 (`tendsto_bandwidth_zero_of_log_power`,
  `not_tendsto_bandwidth_zero_of_nonpos_omega1`). Corollary 4.1 inherits the sharpened Theorem 4.1
  hypotheses (`b_n \to 0` and `(n / b_n)^{1/2} \alpha_X(s_n) \to 0`). See
  `Papers/arxiv-2403.13410/README.md`.
-/

public section

namespace Papers.arxiv_2403_13410

open MeasureTheory Complex Filter ProbabilityTheory
open PaperLib PaperLib.ProbabilityTheory
open scoped Topology ENNReal

section BandwidthAndGapSequences

private lemma tendsto_const_mul_rpow_mul_log_rpow_atTop {C α β : ℝ} (hC : 0 < C)
    (hαβ : 0 < α ∨ (α = 0 ∧ 0 < β)) :
    Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ α * (Real.log (n : ℝ)) ^ β) atTop atTop := by
  have hreal : Tendsto (fun x : ℝ ↦ x ^ α * (Real.log x) ^ β) atTop atTop := by
    rcases hαβ with hα | ⟨rfl, hβ⟩
    · have hhalf : 0 < α / 2 := half_pos hα
      have hlo := (isLittleO_log_rpow_rpow_atTop (-β) hhalf).bound zero_lt_one
      refine tendsto_atTop_mono' atTop ?_ (tendsto_rpow_atTop hhalf)
      filter_upwards [eventually_gt_atTop (Real.exp 1), hlo] with x hx hbd
      have hx1 : 1 < x := lt_trans (by norm_num : (1 : ℝ) < Real.exp 1)
        (by exact_mod_cast hx)
      have hlog_pos : 0 < Real.log x := Real.log_pos hx1
      have hlog_nn : 0 ≤ Real.log x ^ (-β) := (Real.rpow_pos_of_pos hlog_pos _).le
      have hrpow_pos : 0 < x ^ (α / 2) := Real.rpow_pos_of_pos (zero_lt_one.trans hx1) _
      rw [Real.norm_of_nonneg hlog_nn, one_mul, Real.norm_of_nonneg hrpow_pos.le] at hbd
      have hinv : (x ^ (α / 2))⁻¹ ≤ (Real.log x ^ (-β))⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hlog_pos _) hbd
      have hx_pos : 0 < x := zero_lt_one.trans hx1
      rw [← Real.rpow_neg hx_pos.le, Real.rpow_neg hlog_pos.le, inv_inv] at hinv
      calc x ^ (α / 2) = x ^ α * x ^ (-(α / 2)) := by
            rw [← Real.rpow_add hx_pos]; congr 1; ring
        _ ≤ x ^ α * Real.log x ^ β :=
            mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hx_pos.le _)
    · have hpow_log : Tendsto (fun x : ℝ ↦ (Real.log x) ^ β) atTop atTop :=
        (tendsto_rpow_atTop hβ).comp Real.tendsto_log_atTop
      refine hpow_log.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      rw [Real.rpow_zero, one_mul]
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α * (Real.log (n : ℝ)) ^ β) atTop atTop :=
    hreal.comp tendsto_natCast_atTop_atTop
  simpa only [mul_assoc] using hnat.const_mul_atTop hC

private lemma tendsto_const_mul_rpow_mul_log_rpow_zero {C α β : ℝ} (hC : 0 < C)
    (hαβ : α < 0 ∨ (α = 0 ∧ β < 0)) :
    Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ α * (Real.log (n : ℝ)) ^ β) atTop (𝓝 0) := by
  have hαβ' : 0 < -α ∨ (-α = 0 ∧ 0 < -β) := by
    rcases hαβ with hα | ⟨rfl, hβ⟩
    · exact Or.inl (neg_pos.mpr hα)
    · exact Or.inr ⟨neg_zero, neg_pos.mpr hβ⟩
  have hden := (tendsto_const_mul_rpow_mul_log_rpow_atTop (inv_pos.mpr hC) hαβ').inv_tendsto_atTop
  refine hden.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans hn1
  rw [Pi.inv_apply, mul_inv, mul_inv, inv_inv, ← Real.rpow_neg hn_pos.le, neg_neg,
    ← Real.rpow_neg hlog_pos.le, neg_neg]

private lemma tendsto_n_mul_bandwidth_atTop {κ C_b ω₁ ω₂ : ℝ} (hκ : 0 < κ) (hCb : 0 < C_b)
    (hω : ω₁ < 1 / (1 + 2 * κ) ∨ (ω₁ = 1 / (1 + 2 * κ) ∧ 0 < ω₂)) {b : ℕ → ℝ}
    (hb_eq : ∀ᶠ n : ℕ in atTop, b n = C_b * (n : ℝ) ^ (-ω₁) * (Real.log (n : ℝ)) ^ ω₂) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ)) atTop atTop := by
  have h12k : 0 < 1 + 2 * κ := by positivity
  have hαβ : 0 < 1 - ω₁ * (1 + 2 * κ) ∨
      (1 - ω₁ * (1 + 2 * κ) = 0 ∧ 0 < ω₂ * (1 + 2 * κ)) := by
    rcases hω with hlt | ⟨rfl, hω2⟩
    · left; rw [lt_div_iff₀ h12k] at hlt; linarith
    · right; exact ⟨by field_simp [h12k.ne']; ring, mul_pos hω2 h12k⟩
  have hlim := tendsto_const_mul_rpow_mul_log_rpow_atTop
    (Real.rpow_pos_of_pos hCb (1 + 2 * κ)) hαβ
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2, hb_eq] with n hn hbn
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := (Real.log_pos hn1).le
  rw [hbn, Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog_nn _),
    Real.mul_rpow hCb.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le,
    ← Real.rpow_mul hlog_nn]
  have hn_comb : (n : ℝ) * (n : ℝ) ^ (-ω₁ * (1 + 2 * κ)) =
      (n : ℝ) ^ (1 - ω₁ * (1 + 2 * κ)) := by
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc C_b ^ (1 + 2 * κ) * (n : ℝ) ^ (1 - ω₁ * (1 + 2 * κ)) *
        Real.log (n : ℝ) ^ (ω₂ * (1 + 2 * κ))
      = C_b ^ (1 + 2 * κ) * ((n : ℝ) * (n : ℝ) ^ (-ω₁ * (1 + 2 * κ))) *
          Real.log (n : ℝ) ^ (ω₂ * (1 + 2 * κ)) := by rw [hn_comb]
    _ = _ := by ring

/-- **Remark 4.1** (`\label{ly}`, algebraic $\alpha$-mixing case): for any bandwidth
$b_n = C_b n^{-\omega_1} (\log n)^{\omega_2}$ satisfying the parameter regime
$\omega_1 < \min\{1/(1 + 2\kappa), (1 + \delta)/(3 + \delta)\}$ (or equality with $\omega_2 > 0$),
there exists an integer gap sequence $(s_n)$ such that $n b_n^{1 + 2\kappa} \to \infty$,
$s_n \to \infty$, $s_n / \sqrt{n b_n} \to 0$, and $\sqrt{n / b_n} \cdot C_\alpha s_n^{-(2+\delta)}
\to 0$. -/
theorem exists_gapSeq_of_algebraicMixing
    {κ δ C_α C_b ω₁ ω₂ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hCα : 0 < C_α) (hCb : 0 < C_b)
    (hω : ω₁ < min (1 / (1 + 2 * κ)) ((1 + δ) / (3 + δ)) ∨
      (ω₁ = min (1 / (1 + 2 * κ)) ((1 + δ) / (3 + δ)) ∧ 0 < ω₂))
    {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n)
    (hb_eq : ∀ᶠ n : ℕ in atTop, b n = C_b * (n : ℝ) ^ (-ω₁) * (Real.log (n : ℝ)) ^ ω₂) :
    ∃ s : ℕ → ℕ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ)) atTop atTop ∧
      Tendsto s atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (s n : ℝ) / Real.sqrt ((n : ℝ) * b n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / b n) * (C_α * (s n : ℝ) ^ (-(2 + δ))))
        atTop (𝓝 0) := by
  let L : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * b n)
  let R : ℕ → ℝ := fun n ↦ ((n : ℝ) / b n) ^ (1 / (4 + 2 * δ))
  let s : ℕ → ℕ := fun n ↦ max 1 ⌊Real.sqrt (L n * R n)⌋₊
  have hω_k : ω₁ < 1 / (1 + 2 * κ) ∨ (ω₁ = 1 / (1 + 2 * κ) ∧ 0 < ω₂) := by
    rcases hω with hlt | ⟨heq, hω2⟩
    · exact Or.inl (lt_of_lt_of_le hlt (min_le_left _ _))
    · rcases lt_or_eq_of_le (heq.le.trans (min_le_left _ _)) with hlt | heq1
      · exact Or.inl hlt
      · exact Or.inr ⟨heq1, hω2⟩
  have hω_d : ω₁ < (1 + δ) / (3 + δ) ∨ (ω₁ = (1 + δ) / (3 + δ) ∧ 0 < ω₂) := by
    rcases hω with hlt | ⟨heq, hω2⟩
    · exact Or.inl (lt_of_lt_of_le hlt (min_le_right _ _))
    · rcases lt_or_eq_of_le (heq.le.trans (min_le_right _ _)) with hlt | heq2
      · exact Or.inl hlt
      · exact Or.inr ⟨heq2, hω2⟩
  have hnb_inf : Tendsto (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ)) atTop atTop :=
    tendsto_n_mul_bandwidth_atTop hκ hCb hω_k hb_eq
  have hpow_LR : ∀ (n : ℕ), 1 ≤ n →
      (L n) ^ (4 + 2 * δ) = ((n : ℝ) * b n) ^ (2 + δ) ∧
      (R n) ^ (4 + 2 * δ) = (n : ℝ) / b n := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbn := hb_pos n
    have h42d_ne : (4 + 2 * δ : ℝ) ≠ 0 := by positivity
    refine ⟨?_, ?_⟩
    · dsimp only [L]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    · dsimp only [R]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h42d_ne, Real.rpow_one]
  have hLR_div_pow : Tendsto (fun n : ℕ ↦ (L n / R n) ^ (4 + 2 * δ)) atTop atTop := by
    have h3d : 0 < 3 + δ := by positivity
    have hαβ : 0 < (1 + δ) - ω₁ * (3 + δ) ∨
        ((1 + δ) - ω₁ * (3 + δ) = 0 ∧ 0 < ω₂ * (3 + δ)) := by
      rcases hω_d with hlt | ⟨rfl, hω2⟩
      · left; rw [lt_div_iff₀ h3d] at hlt; linarith
      · right; exact ⟨by field_simp [h3d.ne']; ring, mul_pos hω2 h3d⟩
    have hlim := tendsto_const_mul_rpow_mul_log_rpow_atTop
      (Real.rpow_pos_of_pos hCb (3 + δ)) hαβ
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hb_eq] with n hn hbn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := (Real.log_pos hn1).le
    have hbn_pos := hb_pos n
    obtain ⟨hL_p, hR_p⟩ := hpow_LR n (by omega)
    have hL_nn : 0 ≤ L n := Real.sqrt_nonneg _
    have hR_nn : 0 ≤ R n := Real.rpow_nonneg (by positivity) _
    have hb_pow : b n ^ (2 + δ) * b n = b n ^ (3 + δ) := by
      rw [← Real.rpow_add_one hbn_pos.ne']; congr 1; ring
    have h1 : (L n / R n) ^ (4 + 2 * δ) = (n : ℝ) ^ (1 + δ) * b n ^ (3 + δ) := by
      rw [Real.div_rpow hL_nn hR_nn, hL_p, hR_p, Real.mul_rpow hn_pos.le hbn_pos.le,
        div_div_eq_mul_div, mul_assoc, hb_pow]
      have hn_div : (n : ℝ) ^ (2 + δ) * b n ^ (3 + δ) / (n : ℝ) =
          ((n : ℝ) ^ (2 + δ) * (n : ℝ) ^ (-1 : ℝ)) * b n ^ (3 + δ) := by
        rw [Real.rpow_neg_one]; ring
      have hn_c : (n : ℝ) ^ (2 + δ) * (n : ℝ) ^ (-1 : ℝ) = (n : ℝ) ^ (1 + δ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      rw [hn_div, hn_c]
    rw [h1, hbn, Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog_nn _),
      Real.mul_rpow hCb.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hlog_nn]
    have hn_comb : (n : ℝ) ^ (1 + δ) * (n : ℝ) ^ (-ω₁ * (3 + δ)) =
        (n : ℝ) ^ ((1 + δ) - ω₁ * (3 + δ)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc C_b ^ (3 + δ) * (n : ℝ) ^ ((1 + δ) - ω₁ * (3 + δ)) *
          Real.log (n : ℝ) ^ (ω₂ * (3 + δ))
        = C_b ^ (3 + δ) * ((n : ℝ) ^ (1 + δ) * (n : ℝ) ^ (-ω₁ * (3 + δ))) *
            Real.log (n : ℝ) ^ (ω₂ * (3 + δ)) := by rw [hn_comb]
      _ = _ := by ring
  have hLR_div : Tendsto (fun n : ℕ ↦ L n / R n) atTop atTop := by
    have hexp_pos : 0 < 1 / (4 + 2 * δ) := by positivity
    have hlim := (tendsto_rpow_atTop hexp_pos).comp hLR_div_pow
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbn := hb_pos n
    have hL_pos : 0 < L n := Real.sqrt_pos.mpr (mul_pos hn_pos hbn)
    have hR_pos : 0 < R n := Real.rpow_pos_of_pos (div_pos hn_pos hbn) _
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (div_pos hL_pos hR_pos).le,
      mul_one_div_cancel (by positivity : (4 + 2 * δ : ℝ) ≠ 0), Real.rpow_one]
  have hLR_mul_pow : Tendsto (fun n : ℕ ↦ (L n * R n) ^ (4 + 2 * δ)) atTop atTop := by
    have h3d : 0 < 3 + δ := by positivity
    have hω_le : ω₁ ≤ (1 + δ) / (3 + δ) := by
      rcases hω_d with hlt | ⟨rfl, _⟩ <;> [exact hlt.le; exact le_rfl]
    have hω_mul : ω₁ * (3 + δ) ≤ 1 + δ := (le_div_iff₀ h3d).mp hω_le
    have h_num : 0 < (3 + δ) * ((3 + δ) - ω₁ * (1 + δ)) := by nlinarith
    have hexp_pos : 0 < (3 + δ) - ω₁ * (1 + δ) := by nlinarith
    have hlim := tendsto_const_mul_rpow_mul_log_rpow_atTop (β := ω₂ * (1 + δ))
      (Real.rpow_pos_of_pos hCb (1 + δ)) (Or.inl hexp_pos)
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2, hb_eq] with n hn hbn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := (Real.log_pos hn1).le
    have hbn_pos := hb_pos n
    obtain ⟨hL_p, hR_p⟩ := hpow_LR n (by omega)
    have hL_nn : 0 ≤ L n := Real.sqrt_nonneg _
    have hR_nn : 0 ≤ R n := Real.rpow_nonneg (by positivity) _
    rw [Real.mul_rpow hL_nn hR_nn, hL_p, hR_p, Real.mul_rpow hn_pos.le hbn_pos.le]
    have hsimp : (n : ℝ) ^ (2 + δ) * b n ^ (2 + δ) * ((n : ℝ) / b n) =
        (n : ℝ) ^ (3 + δ) * b n ^ (1 + δ) := by
      have hn_eq : (n : ℝ) ^ (2 + δ) * (n : ℝ) = (n : ℝ) ^ (3 + δ) := by
        rw [← Real.rpow_add_one hn_pos.ne']; congr 1; ring
      have hb_eq' : b n ^ (2 + δ) / b n = b n ^ (1 + δ) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hbn_pos]; congr 1; ring
      calc (n : ℝ) ^ (2 + δ) * b n ^ (2 + δ) * ((n : ℝ) / b n)
          = ((n : ℝ) ^ (2 + δ) * (n : ℝ)) * (b n ^ (2 + δ) / b n) := by ring
        _ = (n : ℝ) ^ (3 + δ) * b n ^ (1 + δ) := by rw [hn_eq, hb_eq']
    rw [hsimp, hbn, Real.mul_rpow (by positivity) (Real.rpow_nonneg hlog_nn _),
      Real.mul_rpow hCb.le (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hlog_nn]
    have hn_comb : (n : ℝ) ^ (3 + δ) * (n : ℝ) ^ (-ω₁ * (1 + δ)) =
        (n : ℝ) ^ ((3 + δ) - ω₁ * (1 + δ)) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc C_b ^ (1 + δ) * (n : ℝ) ^ ((3 + δ) - ω₁ * (1 + δ)) *
          Real.log (n : ℝ) ^ (ω₂ * (1 + δ))
        = C_b ^ (1 + δ) * ((n : ℝ) ^ (3 + δ) * (n : ℝ) ^ (-ω₁ * (1 + δ))) *
            Real.log (n : ℝ) ^ (ω₂ * (1 + δ)) := by rw [hn_comb]
      _ = _ := by ring
  have hLR_mul : Tendsto (fun n : ℕ ↦ L n * R n) atTop atTop := by
    have hexp_pos : 0 < 1 / (4 + 2 * δ) := by positivity
    have hlim := (tendsto_rpow_atTop hexp_pos).comp hLR_mul_pow
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbn := hb_pos n
    have hL_pos : 0 < L n := Real.sqrt_pos.mpr (mul_pos hn_pos hbn)
    have hR_pos : 0 < R n := Real.rpow_pos_of_pos (div_pos hn_pos hbn) _
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul (mul_pos hL_pos hR_pos).le,
      mul_one_div_cancel (by positivity : (4 + 2 * δ : ℝ) ≠ 0), Real.rpow_one]
  have hsqrt_LR_mul : Tendsto (fun n : ℕ ↦ Real.sqrt (L n * R n)) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hLR_mul).congr fun n ↦
      (Real.sqrt_eq_rpow _).symm
  have hsqrt_LR_div_inv :
      Tendsto (fun n : ℕ ↦ (Real.sqrt (L n / R n))⁻¹) atTop (𝓝 0) :=
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hLR_div).congr fun n ↦
      (Real.sqrt_eq_rpow _).symm).inv_tendsto_atTop
  have hs_inf : Tendsto s atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    have hsub := hsqrt_LR_mul.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    refine tendsto_atTop_mono' atTop (.of_forall fun n ↦ ?_) hsub
    have hfl : Real.sqrt (L n * R n) - 1 ≤ (⌊Real.sqrt (L n * R n)⌋₊ : ℝ) :=
      (Nat.sub_one_lt_floor _).le
    have hmax : ⌊Real.sqrt (L n * R n)⌋₊ ≤ s n := le_max_right 1 _
    exact hfl.trans (Nat.cast_le.mpr hmax)
  have hs_le_sqrt : ∀ᶠ n : ℕ in atTop, (s n : ℝ) ≤ Real.sqrt (L n * R n) := by
    filter_upwards [hsqrt_LR_mul.eventually_ge_atTop 1] with n hn
    have h1 : 1 ≤ ⌊Real.sqrt (L n * R n)⌋₊ := (Nat.one_le_floor_iff _).mpr hn
    have hs_eq : s n = ⌊Real.sqrt (L n * R n)⌋₊ := max_eq_right h1
    rw [hs_eq]
    exact Nat.floor_le (Real.sqrt_nonneg _)
  have hs_ge_half : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) * Real.sqrt (L n * R n) ≤ (s n : ℝ) := by
    filter_upwards [hsqrt_LR_mul.eventually_ge_atTop 2] with n hn
    have hfl : Real.sqrt (L n * R n) - 1 ≤ (⌊Real.sqrt (L n * R n)⌋₊ : ℝ) :=
      (Nat.sub_one_lt_floor _).le
    have hmax : (⌊Real.sqrt (L n * R n)⌋₊ : ℝ) ≤ (s n : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 _)
    linarith
  have hs_o : Tendsto (fun n : ℕ ↦ (s n : ℝ) / Real.sqrt ((n : ℝ) * b n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_LR_div_inv
      (.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1, hs_le_sqrt] with n hn hs_le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbn := hb_pos n
    have hL_pos : 0 < L n := Real.sqrt_pos.mpr (mul_pos hn_pos hbn)
    have hR_pos : 0 < R n := Real.rpow_pos_of_pos (div_pos hn_pos hbn) _
    have hratio_eq : Real.sqrt (L n * R n) / L n = (Real.sqrt (L n / R n))⁻¹ := by
      rw [Real.sqrt_mul hL_pos.le, Real.sqrt_div hL_pos.le, inv_div]
      nth_rw 2 [← Real.mul_self_sqrt hL_pos.le]
      field_simp [(Real.sqrt_pos.mpr hL_pos).ne', (Real.sqrt_pos.mpr hR_pos).ne']
    calc (s n : ℝ) / Real.sqrt ((n : ℝ) * b n)
        = (s n : ℝ) / L n := rfl
      _ ≤ Real.sqrt (L n * R n) / L n := div_le_div_of_nonneg_right hs_le hL_pos.le
      _ = (Real.sqrt (L n / R n))⁻¹ := hratio_eq
  have hmix_o :
      Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / b n) * (C_α * (s n : ℝ) ^ (-(2 + δ))))
        atTop (𝓝 0) := by
    have hRs_zero : Tendsto (fun n : ℕ ↦ R n / (s n : ℝ)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero] using hsqrt_LR_div_inv.const_mul 2)
        (.of_forall fun n ↦ div_nonneg
          (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) (hb_pos n).le) _)
          (Nat.cast_nonneg _)) ?_
      filter_upwards [eventually_ge_atTop 1, hs_ge_half] with n hn hs_ge
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hbn := hb_pos n
      have hL_pos : 0 < L n := Real.sqrt_pos.mpr (mul_pos hn_pos hbn)
      have hR_pos : 0 < R n := Real.rpow_pos_of_pos (div_pos hn_pos hbn) _
      have hratio_eq : R n / ((1 / 2 : ℝ) * Real.sqrt (L n * R n)) =
          2 * (Real.sqrt (L n / R n))⁻¹ := by
        rw [Real.sqrt_mul hL_pos.le, Real.sqrt_div hL_pos.le, inv_div]
        nth_rw 1 [← Real.mul_self_sqrt hR_pos.le]
        field_simp [(Real.sqrt_pos.mpr hL_pos).ne', (Real.sqrt_pos.mpr hR_pos).ne']
      calc R n / (s n : ℝ)
          ≤ R n / ((1 / 2 : ℝ) * Real.sqrt (L n * R n)) :=
            div_le_div_of_nonneg_left hR_pos.le (by positivity) hs_ge
        _ = 2 * (Real.sqrt (L n / R n))⁻¹ := hratio_eq
    have hpow_zero : Tendsto (fun n : ℕ ↦ C_α * (R n / (s n : ℝ)) ^ (2 + δ)) atTop (𝓝 0) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (2 + δ)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by positivity : (0 : ℝ) < 2 + δ).le)
      have h1 : Tendsto (fun n : ℕ ↦ (R n / (s n : ℝ)) ^ (2 + δ)) atTop (𝓝 ((0 : ℝ) ^ (2 + δ))) :=
        hcont.tendsto.comp hRs_zero
      rw [Real.zero_rpow (by positivity : (2 + δ : ℝ) ≠ 0)] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [mul_zero] using h1.const_mul C_α)
        (.of_forall fun n ↦ mul_nonneg hCα.le (Real.rpow_nonneg
          (div_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) (hb_pos n).le) _)
            (Nat.cast_nonneg _)) _))
        (.of_forall fun _ ↦ le_rfl)
    refine hpow_zero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hbn := hb_pos n
    have hs_pos : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one
      (le_max_left 1 _))
    have hR_pow : R n ^ (2 + δ) = Real.sqrt ((n : ℝ) / b n) := by
      dsimp only [R]
      rw [← Real.rpow_mul (div_pos hn_pos hbn).le, Real.sqrt_eq_rpow]
      congr 1; field_simp [(by positivity : (4 + 2 * δ : ℝ) ≠ 0)]; ring
    rw [Real.div_rpow (Real.rpow_nonneg (div_pos hn_pos hbn).le _) hs_pos.le,
      hR_pow, div_eq_mul_inv, ← Real.rpow_neg hs_pos.le]
    ring
  exact ⟨s, hnb_inf, hs_inf, hs_o, hmix_o⟩

/-- **Remark 4.1** (`\label{ly}`, geometric $\alpha$-mixing case): for any bandwidth
$b_n = C_b n^{-\omega_1} (\log n)^{\omega_2}$ satisfying $\omega_1 < 1 / (1 + 2\kappa)$ (or
$\omega_1 = 1 / (1 + 2\kappa)$ with $\omega_2 > 0$), there exists an integer gap sequence $(s_n)$
such that $n b_n^{1 + 2\kappa} \to \infty$, $s_n \to \infty$, $s_n / \sqrt{n b_n} \to 0$, and
$\sqrt{n / b_n} \cdot a \rho^{s_n} \to 0$. -/
theorem exists_gapSeq_of_geomMixing
    {κ a ρ C_b ω₁ ω₂ : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hCb : 0 < C_b) (hω : ω₁ < 1 / (1 + 2 * κ) ∨ (ω₁ = 1 / (1 + 2 * κ) ∧ 0 < ω₂))
    {b : ℕ → ℝ}
    (hb_eq : ∀ᶠ n : ℕ in atTop, b n = C_b * (n : ℝ) ^ (-ω₁) * (Real.log (n : ℝ)) ^ ω₂) :
    ∃ s : ℕ → ℕ,
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ)) atTop atTop ∧
      Tendsto s atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (s n : ℝ) / Real.sqrt ((n : ℝ) * b n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / b n) * (a * ρ ^ (s n))) atTop (𝓝 0) := by
  have hlogρ_neg : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hneg_logρ_pos : 0 < -Real.log ρ := neg_pos.mpr hlogρ_neg
  let c_s : ℝ := (2 + |ω₁|) / (2 * (-Real.log ρ)) + 1 / (-Real.log ρ)
  have hcs_pos : 0 < c_s := by dsimp only [c_s]; positivity
  let s : ℕ → ℕ := fun n ↦ max 1 ⌈c_s * Real.log ((n : ℝ) + 2)⌉₊
  have hnb_inf : Tendsto (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ)) atTop atTop :=
    tendsto_n_mul_bandwidth_atTop hκ hCb hω hb_eq
  have hlog_n2 : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hs_inf : Tendsto s atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine tendsto_atTop_mono' atTop (.of_forall fun n ↦ ?_) (hlog_n2.const_mul_atTop hcs_pos)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hs_o : Tendsto (fun n : ℕ ↦ (s n : ℝ) / Real.sqrt ((n : ℝ) * b n)) atTop (𝓝 0) := by
    have h12k : 0 < 1 + 2 * κ := by positivity
    have hω_lt1 : ω₁ < 1 := by
      have hinv_lt : 1 / (1 + 2 * κ) < 1 := (div_lt_one h12k).mpr (by linarith)
      rcases hω with hlt | ⟨rfl, _⟩ <;> linarith
    have hexp_neg : -((1 - ω₁) / 2) < 0 := by linarith
    have hdom := tendsto_const_mul_rpow_mul_log_rpow_zero (β := 1 - ω₂ / 2)
      (div_pos (by positivity : 0 < 2 * c_s + 1) (Real.sqrt_pos.mpr hCb))
      (Or.inl hexp_neg)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 2,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
      (hlog_n2.const_mul_atTop hcs_pos).eventually_ge_atTop 1,
      hb_eq] with n hn hlog_ge1 hcs1 hbn
    dsimp only [Function.comp_apply] at hlog_ge1
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hlog_n2_le : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
      have h2le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hsq : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      calc Real.log ((n : ℝ) + 2) ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by positivity) hsq
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow, Nat.cast_ofNat]
    have hs_le : (s n : ℝ) ≤ (2 * c_s + 1) * Real.log (n : ℝ) := by
      have hceil1 : 1 ≤ ⌈c_s * Real.log ((n : ℝ) + 2)⌉₊ := Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr (by linarith)).ne'
      have hs_eq : s n = ⌈c_s * Real.log ((n : ℝ) + 2)⌉₊ := max_eq_right hceil1
      rw [hs_eq]
      have hceil_lt := Nat.ceil_lt_add_one (by linarith : 0 ≤ c_s * Real.log ((n : ℝ) + 2))
      nlinarith [hcs_pos.le, hlog_ge1]
    have hsqrt_eq : Real.sqrt ((n : ℝ) * b n) =
        Real.sqrt C_b * (n : ℝ) ^ ((1 - ω₁) / 2) * (Real.log (n : ℝ)) ^ (ω₂ / 2) := by
      rw [hbn, show (n : ℝ) * (C_b * (n : ℝ) ^ (-ω₁) * Real.log (n : ℝ) ^ ω₂) =
          C_b * (n : ℝ) ^ (1 - ω₁) * Real.log (n : ℝ) ^ ω₂ by
        conv_lhs => rhs; rw [mul_comm C_b, mul_assoc]
        conv_lhs =>
          rw [← mul_assoc, mul_comm (n : ℝ) ((n : ℝ) ^ (-ω₁))]
        have hn_comb : (n : ℝ) ^ (-ω₁) * (n : ℝ) = (n : ℝ) ^ (1 - ω₁) := by
          rw [← Real.rpow_add_one hn_pos.ne']; congr 1; ring
        rw [hn_comb]; ring]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow ((n : ℝ) ^ (1 - ω₁)),
        Real.sqrt_eq_rpow (Real.log (n : ℝ) ^ ω₂),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hlog_pos.le]
      congr 2
      · congr 1; ring
      · congr 1; ring
    rw [hsqrt_eq]
    have hrhs_eq : (2 * c_s + 1) * Real.log (n : ℝ) /
          (Real.sqrt C_b * (n : ℝ) ^ ((1 - ω₁) / 2) * Real.log (n : ℝ) ^ (ω₂ / 2)) =
        (2 * c_s + 1) / Real.sqrt C_b * (n : ℝ) ^ (-((1 - ω₁) / 2)) *
          Real.log (n : ℝ) ^ (1 - ω₂ / 2) := by
      rw [div_eq_mul_inv, mul_inv, mul_inv, ← Real.rpow_neg hn_pos.le,
        ← Real.rpow_neg hlog_pos.le]
      have hl_comb : Real.log (n : ℝ) * Real.log (n : ℝ) ^ (-(ω₂ / 2)) =
          Real.log (n : ℝ) ^ (1 - ω₂ / 2) := by
        conv_lhs => lhs; rw [← Real.rpow_one (Real.log (n : ℝ))]
        rw [← Real.rpow_add hlog_pos]
        rfl
      calc (2 * c_s + 1) * Real.log (n : ℝ) *
            ((Real.sqrt C_b)⁻¹ * (n : ℝ) ^ (-((1 - ω₁) / 2)) * Real.log (n : ℝ) ^ (-(ω₂ / 2)))
          = (2 * c_s + 1) / Real.sqrt C_b * (n : ℝ) ^ (-((1 - ω₁) / 2)) *
              (Real.log (n : ℝ) * Real.log (n : ℝ) ^ (-(ω₂ / 2))) := by
            rw [div_eq_mul_inv]; ring
        _ = _ := by rw [hl_comb]
    calc (s n : ℝ) / (Real.sqrt C_b * (n : ℝ) ^ ((1 - ω₁) / 2) * Real.log (n : ℝ) ^ (ω₂ / 2))
        ≤ (2 * c_s + 1) * Real.log (n : ℝ) /
            (Real.sqrt C_b * (n : ℝ) ^ ((1 - ω₁) / 2) * Real.log (n : ℝ) ^ (ω₂ / 2)) :=
          div_le_div_of_nonneg_right hs_le (by positivity)
      _ = _ := hrhs_eq
  have hmix_o :
      Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / b n) * (a * ρ ^ (s n))) atTop (𝓝 0) := by
    have hexp_neg : (1 + ω₁) / 2 - (2 + |ω₁| / 2) < 0 := by
      have h1 : ω₁ ≤ |ω₁| := le_abs_self ω₁
      linarith
    have hdom := tendsto_const_mul_rpow_mul_log_rpow_zero (β := -ω₂ / 2)
      (mul_pos ha (inv_pos.mpr (Real.sqrt_pos.mpr hCb))) (Or.inl hexp_neg)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 2, hb_eq] with n hn hbn
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans hn1
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hcs_mul : c_s * (-Real.log ρ) = 2 + |ω₁| / 2 := by
      dsimp only [c_s]
      have hne : -Real.log ρ ≠ 0 := hneg_logρ_pos.ne'
      calc ((2 + |ω₁|) / (2 * -Real.log ρ) + 1 / -Real.log ρ) * (-Real.log ρ)
          = (2 + |ω₁|) / 2 * (-Real.log ρ / -Real.log ρ) + (-Real.log ρ / -Real.log ρ) := by
            ring
        _ = 2 + |ω₁| / 2 := by rw [div_self hne]; ring
    have hρ_le : ρ ^ (s n) ≤ (n : ℝ) ^ (-(2 + |ω₁| / 2)) := by
      have hs_ge : c_s * Real.log ((n : ℝ) + 2) ≤ (s n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have h1 : ρ ^ (s n) ≤ ρ ^ (c_s * Real.log ((n : ℝ) + 2)) := by
        rw [← Real.rpow_natCast ρ (s n)]
        exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hs_ge
      have h2 : ρ ^ (c_s * Real.log ((n : ℝ) + 2)) =
          ((n : ℝ) + 2) ^ (-(2 + |ω₁| / 2)) := by
        rw [Real.rpow_def_of_pos hρ0]
        have harg : Real.log ρ * (c_s * Real.log ((n : ℝ) + 2)) =
            Real.log ((n : ℝ) + 2) * (-(2 + |ω₁| / 2)) := by
          rw [← hcs_mul]; ring
        rw [harg, ← Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ) + 2)]
      have h3 : ((n : ℝ) + 2) ^ (-(2 + |ω₁| / 2)) ≤ (n : ℝ) ^ (-(2 + |ω₁| / 2)) := by
        refine Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) ?_
        have h_abs_nn : 0 ≤ |ω₁| := abs_nonneg ω₁
        linarith
      exact h1.trans (h2.trans_le h3)
    have hsqrt_eq : Real.sqrt ((n : ℝ) / b n) =
        (Real.sqrt C_b)⁻¹ * (n : ℝ) ^ ((1 + ω₁) / 2) * (Real.log (n : ℝ)) ^ (-ω₂ / 2) := by
      rw [hbn, show (n : ℝ) / (C_b * (n : ℝ) ^ (-ω₁) * Real.log (n : ℝ) ^ ω₂) =
          C_b⁻¹ * (n : ℝ) ^ (1 + ω₁) * Real.log (n : ℝ) ^ (-ω₂) by
        rw [div_eq_mul_inv, mul_inv, mul_inv, ← Real.rpow_neg hn_pos.le, neg_neg,
          ← Real.rpow_neg hlog_pos.le]
        have hn_comb : (n : ℝ) * (n : ℝ) ^ ω₁ = (n : ℝ) ^ (1 + ω₁) := by
          conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn_pos]
        calc (n : ℝ) * (C_b⁻¹ * (n : ℝ) ^ ω₁ * Real.log (n : ℝ) ^ (-ω₂))
            = C_b⁻¹ * ((n : ℝ) * (n : ℝ) ^ ω₁) * Real.log (n : ℝ) ^ (-ω₂) := by ring
          _ = _ := by rw [hn_comb]]
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_inv,
        Real.sqrt_eq_rpow ((n : ℝ) ^ (1 + ω₁)), Real.sqrt_eq_rpow (Real.log (n : ℝ) ^ (-ω₂)),
        ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hlog_pos.le]
      congr 2
      · congr 1; ring
      · congr 1; ring
    rw [hsqrt_eq]
    calc (Real.sqrt C_b)⁻¹ * (n : ℝ) ^ ((1 + ω₁) / 2) * Real.log (n : ℝ) ^ (-ω₂ / 2) *
          (a * ρ ^ s n)
        ≤ (Real.sqrt C_b)⁻¹ * (n : ℝ) ^ ((1 + ω₁) / 2) * Real.log (n : ℝ) ^ (-ω₂ / 2) *
            (a * (n : ℝ) ^ (-(2 + |ω₁| / 2))) := by
          gcongr
      _ = a * (Real.sqrt C_b)⁻¹ * ((n : ℝ) ^ ((1 + ω₁) / 2) * (n : ℝ) ^ (-(2 + |ω₁| / 2))) *
            Real.log (n : ℝ) ^ (-ω₂ / 2) := by ring
      _ = a * (Real.sqrt C_b)⁻¹ * (n : ℝ) ^ ((1 + ω₁) / 2 - (2 + |ω₁| / 2)) *
            Real.log (n : ℝ) ^ (-ω₂ / 2) := by
          rw [← Real.rpow_add hn_pos, sub_eq_add_neg]
  exact ⟨s, hnb_inf, hs_inf, hs_o, hmix_o⟩

/-- Direct mixing-gap transfer for algebraic $\alpha$-mixing processes: any process $Z$ with
$\alpha_Z(k) \le C_\alpha k^{-(2+\delta)}$ satisfies $\sqrt{n / b_n}\,\alpha_Z(s_n) \to 0$
along any gap sequence $(s_n)$ constructed by `exists_gapSeq_of_algebraicMixing`. -/
theorem tendsto_sqrt_div_mul_alphaMixing_of_algebraic {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {Z : ℕ → Ω → E} {b : ℕ → ℝ} {s : ℕ → ℕ}
    {δ C_α : ℝ} (hs_inf : Tendsto s atTop atTop)
    (hZ_mix : ∀ k : ℕ, 1 ≤ k → natProcessAlphaMixing Z P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    (h_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / b n) * (C_α * (s n : ℝ) ^ (-(2 + δ)))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / b n) * natProcessAlphaMixing Z P (s n))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
    (.of_forall fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (natProcessAlphaMixing_nonneg Z P (s n)))
    ?_
  filter_upwards [hs_inf (eventually_ge_atTop 1)] with n hsn
  exact mul_le_mul_of_nonneg_left (hZ_mix (s n) hsn) (Real.sqrt_nonneg _)

/-- Direct mixing-gap transfer for geometric $\alpha$-mixing processes: any process $Z$ with
$\alpha_Z(k) \le a \rho^k$ satisfies $\sqrt{n / b_n}\,\alpha_Z(s_n) \to 0$ along any gap
sequence $(s_n)$ constructed by `exists_gapSeq_of_geomMixing`. -/
theorem tendsto_sqrt_div_mul_alphaMixing_of_geom {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {Z : ℕ → Ω → E} {b : ℕ → ℝ} {s : ℕ → ℕ}
    {a ρ : ℝ} (hs_inf : Tendsto s atTop atTop)
    (hZ_mix : ∀ k : ℕ, 1 ≤ k → natProcessAlphaMixing Z P k ≤ a * ρ ^ k)
    (h_lim : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / b n) * (a * ρ ^ (s n)))
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) / b n) * natProcessAlphaMixing Z P (s n))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
    (.of_forall fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (natProcessAlphaMixing_nonneg Z P (s n)))
    ?_
  filter_upwards [hs_inf (eventually_ge_atTop 1)] with n hsn
  exact mul_le_mul_of_nonneg_left (hZ_mix (s n) hsn) (Real.sqrt_nonneg _)

/-- Sufficient and sharp condition for $b_n = C_b n^{-\omega_1} (\log n)^{\omega_2} \to 0$:
$b_n \to 0$ whenever $\omega_1 > 0$, or $\omega_1 = 0$ with $\omega_2 < 0$. -/
theorem tendsto_bandwidth_zero_of_log_power
    {C_b ω₁ ω₂ : ℝ} (hCb : 0 < C_b)
    {b : ℕ → ℝ}
    (hb_eq : ∀ᶠ n : ℕ in atTop, b n = C_b * (n : ℝ) ^ (-ω₁) * (Real.log (n : ℝ)) ^ ω₂)
    (hω : 0 < ω₁ ∨ (ω₁ = 0 ∧ ω₂ < 0)) :
    Tendsto b atTop (𝓝 0) := by
  have hαβ : -ω₁ < 0 ∨ (-ω₁ = 0 ∧ ω₂ < 0) := by
    rcases hω with h1 | ⟨rfl, h2⟩
    · exact Or.inl (neg_lt_zero.mpr h1)
    · exact Or.inr ⟨neg_zero, h2⟩
  exact (tendsto_const_mul_rpow_mul_log_rpow_zero hCb hαβ).congr'
    (hb_eq.mono fun _ h ↦ h.symm)

/-- Remark 4.1's literal parameter range $\omega_1 < \min\{1/(1+2\kappa), (1+\delta)/(3+\delta)\}$
permits $\omega_1 \le 0$ (with $\omega_2 \ge 0$ when $\omega_1 = 0$), for which the bandwidth
$b_n = C_b n^{-\omega_1} (\log n)^{\omega_2}$ fails to converge to $0$, violating the hypothesis
$b_n \to 0$ of Theorem 4.1. -/
theorem not_tendsto_bandwidth_zero_of_nonpos_omega1
    {C_b ω₁ ω₂ : ℝ} (hCb : 0 < C_b)
    {b : ℕ → ℝ}
    (hb_eq : ∀ᶠ n : ℕ in atTop, b n = C_b * (n : ℝ) ^ (-ω₁) * (Real.log (n : ℝ)) ^ ω₂)
    (hω : ω₁ < 0 ∨ (ω₁ = 0 ∧ 0 ≤ ω₂)) :
    ¬ Tendsto b atTop (𝓝 0) := by
  intro hb0
  rcases hω with h1 | ⟨rfl, h2⟩
  · have hinf : Tendsto b atTop atTop :=
      (tendsto_const_mul_rpow_mul_log_rpow_atTop hCb (Or.inl (neg_pos.mpr h1))).congr'
        (hb_eq.mono fun _ h ↦ h.symm)
    obtain ⟨n, hn1, hn2⟩ := ((hinf.eventually_ge_atTop 1).and
      (hb0.eventually (Iio_mem_nhds zero_lt_one))).exists
    linarith
  · rcases eq_or_lt_of_le h2 with rfl | h2pos
    · have hconst : Tendsto b atTop (𝓝 C_b) :=
        tendsto_const_nhds.congr' <| by
          filter_upwards [eventually_ge_atTop 2, hb_eq] with n hn hbn
          have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
          rw [hbn, neg_zero, Real.rpow_zero, Real.rpow_zero, mul_one, mul_one]
      exact hCb.ne' (tendsto_nhds_unique hconst hb0)
    · have hinf : Tendsto b atTop atTop :=
        (tendsto_const_mul_rpow_mul_log_rpow_atTop hCb (Or.inr ⟨neg_zero, h2pos⟩)).congr'
          (hb_eq.mono fun _ h ↦ h.symm)
      obtain ⟨n, hn1, hn2⟩ := ((hinf.eventually_ge_atTop 1).and
        (hb0.eventually (Iio_mem_nhds zero_lt_one))).exists
      linarith

end BandwidthAndGapSequences

section AsymptoticNormalityCenteredTrue

private lemma localHolderDensityClass_uniform_bound_local {x r A s : ℝ}
    (hx : 0 < x) (hr : 1 < r) (hA : 0 < A) (hs : 0 < s) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ fX ∈ localHolderDensityClass x r A s,
      ∀ y ∈ Set.Icc (r⁻¹ * x) (r * x), fX y ≤ M₀ := by
  let I_r : Set ℝ := Set.Icc (r⁻¹ * x) (r * x)
  have hrinv_lt : r⁻¹ * x < r * x :=
    mul_lt_mul_of_pos_right (by linarith [inv_lt_one_of_one_lt₀ hr]) hx
  have hx_mem : x ∈ I_r :=
    ⟨mul_le_of_le_one_left hx.le (inv_le_one_of_one_le₀ hr.le), le_mul_of_one_le_left hx.le hr.le⟩
  let L : ℝ := r * x - r⁻¹ * x
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  let B₀ : ℝ := A * max ((r * x) ^ s) (r * x) + 1
  have hB₀_1 : A * (r * x) ^ s ≤ B₀ := by
    dsimp only [B₀]; nlinarith [le_max_left ((r * x) ^ s) (r * x)]
  have hB₀_2 : A * (r * x) ≤ B₀ := by
    dsimp only [B₀]; nlinarith [le_max_right ((r * x) ^ s) (r * x)]
  refine ⟨L⁻¹ + 2 * B₀ + 1, by dsimp only [B₀]; positivity, fun fX hfX y hy ↦ ?_⟩
  obtain ⟨_, hfX_nn, hfX_int, hfX_smooth, hfX_der, hfX_hol⟩ :=
    mem_localHolderDensityClass_iff.mp hfX
  have h_fX_diff : ∀ z ∈ I_r, |fX z - fX x| ≤ B₀ := by
    intro z hz
    let l : ℕ := strictFloor s
    rcases Nat.eq_zero_or_pos l with hl0 | hlpos
    · have hzx : |z - x| ≤ r * x := by
        rw [abs_le]; have : 0 < r⁻¹ * x := by positivity
        exact ⟨by linarith [hz.1, hx_mem.2], by linarith [hz.2, hx_mem.1]⟩
      have hh := hfX_hol z hz x hx_mem
      have hl0' : strictFloor s = 0 := hl0
      rw [hl0', iteratedDeriv_zero, Nat.cast_zero, sub_zero] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hzx hs.le) hA.le).trans hB₀_1)
    · have hmvt_ioo : ∀ w ∈ Set.Ioo (r⁻¹ * x) (r * x), |fX w - fX x| ≤ B₀ := by
        intro w hw
        have hwx : |w - x| ≤ r * x := by
          rw [abs_le]; have : 0 < r⁻¹ * x := by positivity
          exact ⟨by linarith [hw.1, hx_mem.2], by linarith [hw.2, hx_mem.1]⟩
        have hx_ioo : x ∈ Set.Ioo (r⁻¹ * x) (r * x) :=
          ⟨mul_lt_of_lt_one_left hx (inv_lt_one_of_one_lt₀ hr), lt_mul_of_one_lt_left hx hr⟩
        have hmvt := (convex_Ioo (r⁻¹ * x) (r * x)).norm_image_sub_le_of_norm_deriv_le
          (fun u hu ↦ ((hfX_smooth.mono Set.Ioo_subset_Icc_self).differentiableOn
            (Nat.cast_ne_zero.mpr hlpos.ne')).differentiableAt (isOpen_Ioo.mem_nhds hu))
          (fun u hu ↦ by
            rw [Real.norm_eq_abs, ← iteratedDeriv_one]
            exact hfX_der 1 (Finset.mem_Icc.mpr ⟨le_rfl, hlpos⟩) u (Set.Ioo_subset_Icc_self hu))
          hx_ioo hw
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
        exact hmvt.trans ((mul_le_mul_of_nonneg_left hwx hA.le).trans hB₀_2)
      have hz_cl : z ∈ closure (Set.Ioo (r⁻¹ * x) (r * x)) := by
        rw [closure_Ioo hrinv_lt.ne]; exact hz
      obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hz_cl
      have hcont_diff : ContinuousWithinAt (fun w : ℝ ↦ |fX w - fX x|) I_r z :=
        ((hfX_smooth.continuousOn z hz).sub continuousWithinAt_const).norm
      exact le_of_tendsto'
        (hcont_diff.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          _ hu_lim (Filter.Eventually.of_forall fun k ↦ Set.Ioo_subset_Icc_self (hu_mem k))))
        fun k ↦ hmvt_ioo (u k) (hu_mem k)
  have hfX_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hfX_int
  have hsub_Ioi : I_r ⊆ Set.Ioi (0 : ℝ) := fun w hw ↦ lt_of_lt_of_le (by positivity) hw.1
  have hint_Ir : (∫ w in I_r, fX w) ≤ 1 :=
    hfX_int ▸ setIntegral_mono_set hfX_intOn
      (Filter.Eventually.of_forall hfX_nn) (Filter.Eventually.of_forall hsub_Ioi)
  have h_meas_Ir : (∫ _w in I_r, (fX x - B₀)) ≤ ∫ w in I_r, fX w :=
    setIntegral_mono_on (integrableOn_const (hs := by simp [I_r]))
      (hfX_intOn.mono_set hsub_Ioi) measurableSet_Icc
      fun w hw ↦ by linarith [(abs_le.mp (h_fX_diff w hw)).1]
  rw [setIntegral_const, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at h_meas_Ir
  have hdiv : fX x - B₀ ≤ L⁻¹ :=
    le_of_mul_le_mul_left (by rw [mul_inv_cancel₀ hL_pos.ne']; exact h_meas_Ir.trans hint_Ir) hL_pos
  linarith [(abs_le.mp (h_fX_diff y hy)).2]

private lemma bddAbove_bias_set_local {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {K g : ℝ → ℝ} {m : ℕ} {κ c C D x r A s b : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hx : 0 < x) (hr : 1 < r) (hA_pos : 0 < A) (hs : 0 < s)
    (hb : 0 < b) (hbr : b ≤ Real.log r) :
    BddAbove {e : ℝ | ∃ (fX' : ℝ → ℝ) (Y' : ℕ → Ω → ℝ),
      fX' ∈ localHolderDensityClass x r A s ∧
      (∀ j < 1, Measurable (Y' j)) ∧
      (∀ j < 1, P.map (Y' j) =
        (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦
          ENNReal.ofReal (multConv fX' g y)) ∧
      e = |∫ ω, realMellinDeconvEstimator K g b Y' 1 x ω ∂P - fX' x|} := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := localHolderDensityClass_uniform_bound_local hx hr hA_pos hs
  obtain ⟨M_K, hMK⟩ := hA.hK_bdd
  have hMK_nn : 0 ≤ M_K := (abs_nonneg _).trans (hMK 0)
  refine ⟨2 * (r * M₀ * M_K) + M₀, ?_⟩
  rintro e ⟨fX', Y', hfX', hYm', hYl', rfl⟩
  obtain ⟨hfXm', hfXnn', hfXi', _, _, _⟩ := mem_localHolderDensityClass_iff.mp hfX'
  rw [expectation_mellinDeconvEstimator_eq hA hB1 hfXm' hfXnn' hfXi' hb le_rfl hYm' hYl' hx,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hr_pos : 0 < r := by positivity
  have hnorm_le :
      ‖∫ u in Set.Ioc (-1 : ℝ) 1, Real.exp (-b * u) * fX' (x * Real.exp (-b * u)) * K u‖ ≤
        (r * M₀ * M_K) * volume.real (Set.Ioc (-1 : ℝ) 1) := by
    refine MeasureTheory.norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun u hu ↦ ?_
    have hexp_ge : r⁻¹ ≤ Real.exp (-b * u) :=
      (by rw [Real.exp_neg, Real.exp_log hr_pos] : r⁻¹ = Real.exp (-Real.log r)) ▸
        Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])
    have hexp_le : Real.exp (-b * u) ≤ r :=
      (Real.exp_le_exp.mpr (by nlinarith [hu.1, hu.2])).trans_eq (Real.exp_log hr_pos)
    have hmem : x * Real.exp (-b * u) ∈ Set.Icc (r⁻¹ * x) (r * x) :=
      ⟨by nlinarith, by nlinarith⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (hfXnn' _)]
    exact mul_le_mul (mul_le_mul hexp_le (hM₀ fX' hfX' _ hmem) (hfXnn' _) (by positivity))
      (hMK u) (abs_nonneg _) (by positivity)
  have hvol : volume.real (Set.Ioc (-1 : ℝ) 1) = 2 := by
    rw [Real.volume_real_Ioc_of_le (by norm_num)]; norm_num
  rw [hvol, Real.norm_eq_abs] at hnorm_le
  have hx_mem : x ∈ Set.Icc (r⁻¹ * x) (r * x) :=
    ⟨mul_le_of_le_one_left hx.le (inv_le_one_of_one_le₀ hr.le), le_mul_of_one_le_left hx.le hr.le⟩
  have hfx_le : |fX' x| ≤ M₀ := (abs_of_nonneg (hfXnn' x)).trans_le (hM₀ fX' hfX' x hx_mem)
  calc |(∫ u in Set.Ioc (-1 : ℝ) 1,
          Real.exp (-b * u) * fX' (x * Real.exp (-b * u)) * K u) - fX' x|
      ≤ |∫ u in Set.Ioc (-1 : ℝ) 1,
            Real.exp (-b * u) * fX' (x * Real.exp (-b * u)) * K u| + |fX' x| := abs_sub _ _
    _ ≤ (r * M₀ * M_K) * 2 + M₀ := add_le_add hnorm_le hfx_le
    _ = 2 * (r * M₀ * M_K) + M₀ := by ring

private lemma bias_bound_eventually_of_localHolder {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K g fX : ℝ → ℝ} {m : ℕ}
    {κ c C D x r A s_hol : ℝ} (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hx : 0 < x) (hr : 1 < r) (hA_pos : 0 < A) (hs_hol : 0 < s_hol)
    (hm_ord : strictFloor s_hol + 1 ≤ m)
    (hfX_cls : fX ∈ localHolderDensityClass x r A s_hol)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ j : ℕ, Measurable (Y j))
    (hY_law : ∀ j : ℕ, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦
        ENNReal.ofReal (multConv fX g y))
    {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n) (hb_tendsto : Tendsto b atTop (𝓝 0)) :
    ∃ C_bias : ℝ, 0 < C_bias ∧
      ∀ᶠ n : ℕ in atTop,
        |∫ ω, realMellinDeconvEstimator K g (b n) Y n x ω ∂P - fX x| ≤
          C_bias * (b n) ^ s_hol := by
  let P₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by simp [P₀]⟩
  obtain ⟨C_bias, hCbias_pos, hbias_all⟩ :=
    @bias_upper_bound K g m κ c C D hA hB1 x r A s_hol hx hr hA_pos hs_hol hm_ord
      ℝ inferInstance P₀ hP₀ 1 le_rfl
  obtain ⟨hfX_meas, hfX_nn, hfX_int, _, _, _⟩ := mem_localHolderDensityClass_iff.mp hfX_cls
  let μ : Measure ℝ :=
    (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (multConv fX g y)
  have hfX_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hfX_int
  have hg_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hB1.hg_int_one
  have hconv_one : (∫ y in Set.Ioi (0 : ℝ), multConv fX g y) = 1 :=
    integral_multConv_eq_one hfX_intOn hg_intOn hfX_int hB1.hg_int_one
  have hconv_intOn := integrableOn_Ioi_of_nonneg_of_integral_one hconv_one
  have hconv_nn : ∀ y ∈ Set.Ioi (0 : ℝ), 0 ≤ multConv fX g y := fun y hy ↦
    multConv_nonneg (fun z _ ↦ hfX_nn z) (fun z _ ↦ hB1.hg_nonneg z) hy
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hconv_intOn
        (ae_restrict_of_forall_mem measurableSet_Ioi hconv_nn),
      hconv_one, ENNReal.ofReal_one]
  let Y₀ : ℕ → ℝ → ℝ := fun _ u ↦ μ.quantile u
  have hY₀_meas : ∀ j < 1, Measurable (Y₀ j) := fun _ _ ↦ Measure.measurable_quantile μ
  have hY₀_law : ∀ j < 1, P₀.map (Y₀ j) = μ := fun _ _ ↦ by
    dsimp only [P₀, Y₀]
    exact @Measure.map_quantile_volume_Ioo μ hμ_prob
  refine ⟨C_bias, hCbias_pos, ?_⟩
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  filter_upwards [eventually_ge_atTop 1, hb_tendsto.eventually (Iic_mem_nhds hlogr_pos)]
    with n hn hbr
  have h_exp_eq : (∫ ω, realMellinDeconvEstimator K g (b n) Y n x ω ∂P) =
      ∫ u, realMellinDeconvEstimator K g (b n) Y₀ 1 x u ∂P₀ := by
    rw [expectation_mellinDeconvEstimator_eq hA hB1 hfX_meas hfX_nn hfX_int (hb_pos n) hn
        (fun j _ ↦ hY_meas j) (fun j _ ↦ hY_law j) hx,
      @expectation_mellinDeconvEstimator_eq ℝ inferInstance P₀ hP₀ K g fX m κ c C D hA hB1
        hfX_meas hfX_nn hfX_int (b n) (hb_pos n) Y₀ 1 le_rfl hY₀_meas hY₀_law x hx]
  rw [h_exp_eq]
  exact (le_csSup (bddAbove_bias_set_local P₀ hA hB1 hx hr hA_pos hs_hol (hb_pos n) hbr)
    ⟨fX, Y₀, hfX_cls, hY₀_meas, hY₀_law, rfl⟩).trans (hbias_all (b n) (hb_pos n) hbr)

private lemma tendstoInMeasure_const_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0)) :
    TendstoInMeasure P (fun n _ ↦ c n) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc.eventually (Metric.ball_mem_nhds 0 hε)] with n hn
  have hnorm : ‖c n - 0‖ < ε := by simpa [Real.dist_eq] using hn
  have hempty : {ω : Ω | ε ≤ ‖c n - (0 : Ω → ℝ) ω‖} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.zero_apply, Set.mem_empty_iff_false, iff_false, not_le]
    exact hnorm
  rw [hempty, measure_empty]

/-- **Corollary 4.1** (`\label{coro:asymptotic-normality}`): under the hypotheses of Theorem 4.1
together with $f_X \in \mathcal{F}_{x,r}(A, s)$, $m \ge \lfloor s \rfloor + 1$,
$f_Y = f_X * g$ on $(0, \infty)$, and the undersmoothing condition
$n b_n^{1 + 2\kappa + 2s} \to 0$, the estimator centered at the true target density
$T_n^{\mathrm{true}} = \sqrt{n}\,b_n^{1/2 + \kappa}(\widehat{f}_n(x) - f_X(x))$ has the same
$\limsup$/$\liminf$ characteristic-function envelopes and weak Gaussian subsequence limits as
the mean-centered statistic $T_n$. -/
theorem asymptotic_normality_centered_true {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {K g fY : ℝ → ℝ} {fY2 : ℕ → ℕ → ℝ → ℝ → ℝ}
    {m : ℕ} {κ c C D M_1 M_2 δ C_α : ℝ}
    (hA : AssumptionA K m κ) (hB1 : AssumptionB1 g κ c C D)
    (hKft_deriv_L2 : Integrable (fun p : ℝ ↦ |p| ^ (2 * κ) * ‖deriv (kernelFourier K) p‖ ^ 2)
      volume)
    (hκ_half : 1 / 2 < κ)
    {X U : ℕ → Ω → ℝ}
    (hX_meas : ∀ j : ℕ, Measurable (X j)) (hU_meas : ∀ j : ℕ, Measurable (U j))
    (hX_stat : IsStationaryProcess X P) (hU_stat : IsStationaryProcess U P)
    (hXU_indep : IndepFun (fun ω (j : ℕ) ↦ X j ω) (fun ω (j : ℕ) ↦ U j ω) P)
    (hB2 : AssumptionB2 (fun j ω ↦ X j ω * U j ω) P fY2 M_2)
    (hfY_meas : Measurable fY) (hfY_nonneg : ∀ y : ℝ, 0 ≤ fY y)
    (hfY_int : (∫ y in Set.Ioi (0 : ℝ), fY y) = 1)
    (hfY_log_bdd : ∀ y : ℝ, 0 < y → y * fY y ≤ M_1)
    (hfY2_log_bdd : ∀ j k : ℕ, ∀ u v : ℝ, 0 < u → 0 < v → u * v * fY2 j k u v ≤ M_2)
    (hY0_law : P.map (fun ω ↦ X 0 ω * U 0 ω) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y))
    (hδ : 0 < δ) (hCα : 0 < C_α)
    (hX_mix : ∀ k : ℕ, 1 ≤ k → natProcessAlphaMixing X P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    (hU_mix : ∀ k : ℕ, 1 ≤ k → natProcessAlphaMixing U P k ≤ C_α * (k : ℝ) ^ (-(2 + δ)))
    {b : ℕ → ℝ} (hb_pos : ∀ n : ℕ, 0 < b n) (hb_tendsto : Tendsto b atTop (𝓝 0))
    (hnb_inf : Tendsto (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ)) atTop atTop)
    {s : ℕ → ℕ} (hs_inf : Tendsto s atTop atTop)
    (hs_o : Tendsto (fun n : ℕ ↦ (s n : ℝ) / Real.sqrt ((n : ℝ) * b n)) atTop (𝓝 0))
    (hU_mix_s : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / b n) * natProcessAlphaMixing U P (s n)) atTop (𝓝 0))
    (hX_mix_s : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) / b n) * natProcessAlphaMixing X P (s n)) atTop (𝓝 0))
    {x : ℝ} (hx : 0 < x) (hfY_cont : ContinuousAt fY x)
    {fX : ℝ → ℝ} {r A s_hol : ℝ} (hr : 1 < r) (hA_pos : 0 < A) (hs_hol : 0 < s_hol)
    (hm_ord : strictFloor s_hol + 1 ≤ m)
    (hfX_cls : fX ∈ localHolderDensityClass x r A s_hol)
    (hfY_eq : ∀ y : ℝ, 0 < y → fY y = multConv fX g y)
    (hnb_bias : Tendsto (fun n : ℕ ↦ (n : ℝ) * (b n) ^ (1 + 2 * κ + 2 * s_hol)) atTop (𝓝 0)) :
    let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω * U j ω
    let I_spec : ℕ → ℝ := fun n ↦
      ∫ p : ℝ, ‖(b n : ℂ) ^ (κ : ℂ) * kernelFourier K p /
        starRingEnd ℂ (mellinOne g (p / b n))‖ ^ 2
    let σ₁_sq : ℝ := (fY x / (2 * Real.pi * x)) * liminf I_spec atTop
    let σ₂_sq : ℝ := (fY x / (2 * Real.pi * x)) * limsup I_spec atTop
    let T_true : ℕ → Ω → ℝ := fun n ω ↦
      Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ) *
        (realMellinDeconvEstimator K g (b n) Y n x ω - fX x)
    0 ≤ σ₁_sq ∧ σ₁_sq ≤ σ₂_sq ∧
    (∀ t : ℝ,
      limsup (fun n ↦ (charFun (P.map (T_true n)) t).re) atTop = Real.exp (-t ^ 2 * σ₁_sq / 2) ∧
      liminf (fun n ↦ (charFun (P.map (T_true n)) t).re) atTop = Real.exp (-t ^ 2 * σ₂_sq / 2)) ∧
    (∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (v : ℝ), 0 ≤ v →
      Tendsto (fun k ↦ (φ k : ℝ) * (b (φ k)) ^ (1 + 2 * κ) *
        Var[realMellinDeconvEstimator K g (b (φ k)) Y (φ k) x; P]) atTop (𝓝 v) →
      TendstoInDistribution (fun k ↦ T_true (φ k)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal 0 v.toNNReal)) ∧
    (∃ φ₁ φ₂ : ℕ → ℕ, StrictMono φ₁ ∧ StrictMono φ₂ ∧
      TendstoInDistribution (fun k ↦ T_true (φ₁ k)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal 0 σ₁_sq.toNNReal) ∧
      TendstoInDistribution (fun k ↦ T_true (φ₂ k)) atTop (id : ℝ → ℝ) (fun _ ↦ P)
        (gaussianReal 0 σ₂_sq.toNNReal)) := by
  intro Y I_spec σ₁_sq σ₂_sq T_true
  let T : ℕ → Ω → ℝ := fun n ω ↦
    Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ) *
      (realMellinDeconvEstimator K g (b n) Y n x ω -
        ∫ ω', realMellinDeconvEstimator K g (b n) Y n x ω' ∂P)
  let c_bias : ℕ → ℝ := fun n ↦
    Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ) *
      (∫ ω', realMellinDeconvEstimator K g (b n) Y n x ω' ∂P - fX x)
  have hY_meas : ∀ j : ℕ, Measurable (Y j) := fun j ↦ (hX_meas j).mul (hU_meas j)
  have hY_stat : IsStationaryProcess Y P :=
    isStationaryProcess_mul_of_indepFun hX_meas hU_meas hX_stat hU_stat hXU_indep
  have hY_law_fY : ∀ j : ℕ, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦ ENNReal.ofReal (fY y) := fun j ↦ by
    rw [(hY_stat.identDistrib_coord j).map_eq]; exact hY0_law
  have hconv_ae : (fun y : ℝ ↦ ENNReal.ofReal (fY y)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))]
      fun y : ℝ ↦ ENNReal.ofReal (multConv fX g y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [hfY_eq y hy]
  have hY_law_conv : ∀ j : ℕ, P.map (Y j) =
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun y ↦
        ENNReal.ofReal (multConv fX g y) :=
    fun j ↦ (hY_law_fY j).trans (withDensity_congr_ae hconv_ae)
  obtain ⟨C_bias, hCbias_pos, hbias_ev⟩ := bias_bound_eventually_of_localHolder hA hB1 hx hr
    hA_pos hs_hol hm_ord hfX_cls hY_meas hY_law_conv hb_pos hb_tendsto
  have hc_bias_zero : Tendsto c_bias atTop (𝓝 0) := by
    have hsqrt_bias :
        Tendsto (fun n : ℕ ↦ C_bias * Real.sqrt ((n : ℝ) * (b n) ^ (1 + 2 * κ + 2 * s_hol)))
          atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) * (b n) ^ (1 + 2 * κ + 2 * s_hol)))
          atTop (𝓝 0) := by
        simpa only [Real.sqrt_zero, Function.comp_def] using
          (Real.continuous_sqrt.tendsto 0).comp hnb_bias
      simpa only [mul_zero] using h1.const_mul C_bias
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_bias
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hbias_ev] with n hbn_bias
    have hbn := hb_pos n
    have hpow_comb : Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ) * (b n) ^ s_hol =
        Real.sqrt ((n : ℝ) * (b n) ^ (1 + 2 * κ + 2 * s_hol)) := by
      have hb_sq : (b n) ^ (1 / 2 + κ) * (b n) ^ s_hol =
          Real.sqrt ((b n) ^ (1 + 2 * κ + 2 * s_hol)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hbn, ← Real.rpow_mul hbn.le]
        congr 1; ring
      rw [mul_assoc, hb_sq, ← Real.sqrt_mul (Nat.cast_nonneg n)]
    dsimp only [c_bias]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (Real.rpow_nonneg hbn.le _))]
    calc Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ) *
          |∫ ω', realMellinDeconvEstimator K g (b n) Y n x ω' ∂P - fX x|
        ≤ Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ) * (C_bias * (b n) ^ s_hol) := by gcongr
      _ = C_bias * (Real.sqrt (n : ℝ) * (b n) ^ (1 / 2 + κ) * (b n) ^ s_hol) := by ring
      _ = C_bias * Real.sqrt ((n : ℝ) * (b n) ^ (1 + 2 * κ + 2 * s_hol)) := by rw [hpow_comb]
  have hT_split : ∀ n ω, T_true n ω = T n ω + c_bias n := fun n ω ↦ by
    dsimp only [T_true, T, c_bias]; ring
  have hT_aemeas : ∀ n, AEMeasurable (T n) P := fun n ↦
    aemeasurable_scaled_est hA hB1 hY_meas hY_law_fY hb_pos hx
      (fun k ↦ Real.sqrt (k : ℝ) * (b k) ^ (1 / 2 + κ))
      (fun k ↦ ∫ ω', realMellinDeconvEstimator K g (b k) Y k x ω' ∂P) n
  have hTtrue_aemeas : ∀ n, AEMeasurable (T_true n) P := fun n ↦
    aemeasurable_scaled_est hA hB1 hY_meas hY_law_fY hb_pos hx
      (fun k ↦ Real.sqrt (k : ℝ) * (b k) ^ (1 / 2 + κ)) (fun _ ↦ fX x) n
  have hcf_mul : ∀ (t : ℝ) (n : ℕ),
      charFun (P.map (T_true n)) t =
        Complex.exp (I * (t : ℂ) * (c_bias n : ℂ)) * charFun (P.map (T n)) t := by
    intro t n
    rw [charFun_apply_real, integral_map (hTtrue_aemeas n) (by fun_prop),
      charFun_apply_real, integral_map (hT_aemeas n) (by fun_prop), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hT_split n ω, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add,
      mul_comm (Complex.exp ((t : ℂ) * (T n ω : ℂ) * I))]
    congr 1; congr 1; ring
  have hcf_diff : ∀ t : ℝ,
      Tendsto (fun n : ℕ ↦ charFun (P.map (T_true n)) t - charFun (P.map (T n)) t)
        atTop (𝓝 0) := by
    intro t
    have hexp_lim :
        Tendsto (fun n : ℕ ↦ ‖Complex.exp (I * (t : ℂ) * (c_bias n : ℂ)) - 1‖) atTop (𝓝 0) := by
      have harg : Tendsto (fun n : ℕ ↦ I * (t : ℂ) * (c_bias n : ℂ)) atTop (𝓝 0) := by
        simpa only [Complex.ofReal_zero, mul_zero, Function.comp_def] using
          (Complex.continuous_ofReal.tendsto 0 |>.comp hc_bias_zero).const_mul (I * (t : ℂ))
      have hsub : Tendsto (fun n : ℕ ↦ Complex.exp (I * (t : ℂ) * (c_bias n : ℂ)) - 1)
          atTop (𝓝 0) := by
        simpa only [Complex.exp_zero, sub_self, Function.comp_def] using
          (Complex.continuous_exp.tendsto 0 |>.comp harg).sub (tendsto_const_nhds (x := (1 : ℂ)))
      simpa only [norm_zero, Function.comp_def] using continuous_norm.tendsto 0 |>.comp hsub
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun n ↦ ?_)
    rw [hcf_mul t n,
      show Complex.exp (I * (t : ℂ) * (c_bias n : ℂ)) * charFun (P.map (T n)) t -
          charFun (P.map (T n)) t =
        (Complex.exp (I * (t : ℂ) * (c_bias n : ℂ)) - 1) * charFun (P.map (T n)) t by ring,
      norm_mul]
    have hprob : IsProbabilityMeasure (P.map (T n)) :=
      (Measure.isProbabilityMeasure_map_iff (hT_aemeas n)).mpr inferInstance
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one t)
  obtain ⟨hσ1_nn, hσ_le, hT_env, hT_subseq, φ₁, φ₂, hφ₁, hφ₂, hT_φ₁, hT_φ₂⟩ :=
    asymptotic_normality_estimator hA hB1 hKft_deriv_L2 hκ_half hX_meas hU_meas hX_stat hU_stat
      hXU_indep hB2 hfY_meas hfY_nonneg hfY_int hfY_log_bdd hfY2_log_bdd hY0_law hδ hCα hX_mix
      hU_mix hb_pos hb_tendsto hnb_inf hs_inf hs_o hU_mix_s hX_mix_s hx hfY_cont
  refine ⟨hσ1_nn, hσ_le, ?_, ?_, φ₁, φ₂, hφ₁, hφ₂, ?_, ?_⟩
  · intro t
    let e_re : ℕ → ℝ := fun n ↦ (charFun (P.map (T_true n)) t).re - (charFun (P.map (T n)) t).re
    have he_zero : Tendsto e_re atTop (𝓝 0) := by
      have hre0 := (Complex.continuous_re.tendsto 0).comp (hcf_diff t)
      rw [Complex.zero_re] at hre0
      exact hre0.congr fun n ↦ by dsimp only [e_re, Function.comp_apply]; rw [Complex.sub_re]
    have hcf_Icc : ∀ᶠ n : ℕ in atTop, (charFun (P.map (T n)) t).re ∈ Set.Icc (-1 : ℝ) 1 :=
      .of_forall fun n ↦ abs_le.mp <| by
        have hprob : IsProbabilityMeasure (P.map (T n)) :=
          (Measure.isProbabilityMeasure_map_iff (hT_aemeas n)).mpr inferInstance
        exact (Complex.abs_re_le_norm _).trans (norm_charFun_le_one t)
    have hsplit_eq : (fun n ↦ (charFun (P.map (T_true n)) t).re) =
        fun n ↦ (charFun (P.map (T n)) t).re + e_re n := funext fun n ↦ by
      dsimp only [e_re]; ring
    have hlim_eq := liminf_limsup_add_tendsto_zero hcf_Icc he_zero
    rw [hsplit_eq, hlim_eq.2, hlim_eq.1]
    exact hT_env t
  · intro φ hφ v hv hV_lim
    have hsub_meas : TendstoInMeasure P
        ((fun k ↦ T_true (φ k)) - (fun k ↦ T (φ k))) atTop 0 := by
      have hdiff_fn : ((fun k ↦ T_true (φ k)) - (fun k ↦ T (φ k))) = fun k _ ↦ c_bias (φ k) := by
        ext k ω; simp [hT_split]
      rw [hdiff_fn]
      exact tendstoInMeasure_const_zero (hc_bias_zero.comp hφ.tendsto_atTop)
    exact tendstoInDistribution_of_tendstoInMeasure_sub (fun k ↦ T_true (φ k)) (id : ℝ → ℝ)
      (hT_subseq φ hφ v hv hV_lim) hsub_meas fun k ↦ hTtrue_aemeas (φ k)
  · have hsub_meas₁ : TendstoInMeasure P
        ((fun k ↦ T_true (φ₁ k)) - (fun k ↦ T (φ₁ k))) atTop 0 := by
      have hdiff_fn :
          ((fun k ↦ T_true (φ₁ k)) - (fun k ↦ T (φ₁ k))) = fun k _ ↦ c_bias (φ₁ k) := by
        ext k ω; simp [hT_split]
      rw [hdiff_fn]
      exact tendstoInMeasure_const_zero (hc_bias_zero.comp hφ₁.tendsto_atTop)
    exact tendstoInDistribution_of_tendstoInMeasure_sub (fun k ↦ T_true (φ₁ k)) (id : ℝ → ℝ)
      hT_φ₁ hsub_meas₁ fun k ↦ hTtrue_aemeas (φ₁ k)
  · have hsub_meas₂ : TendstoInMeasure P
        ((fun k ↦ T_true (φ₂ k)) - (fun k ↦ T (φ₂ k))) atTop 0 := by
      have hdiff_fn :
          ((fun k ↦ T_true (φ₂ k)) - (fun k ↦ T (φ₂ k))) = fun k _ ↦ c_bias (φ₂ k) := by
        ext k ω; simp [hT_split]
      rw [hdiff_fn]
      exact tendstoInMeasure_const_zero (hc_bias_zero.comp hφ₂.tendsto_atTop)
    exact tendstoInDistribution_of_tendstoInMeasure_sub (fun k ↦ T_true (φ₂ k)) (id : ℝ → ℝ)
      hT_φ₂ hsub_meas₂ fun k ↦ hTtrue_aemeas (φ₂ k)

end AsymptoticNormalityCenteredTrue

end Papers.arxiv_2403_13410
