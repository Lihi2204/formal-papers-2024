module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, "Explicit estimates for the
   Stirling numbers of the second kind", arXiv:2407.08246v1, https://arxiv.org/abs/2407.08246v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08246.Representations

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub

/-!
# Estimates in the Non-Central Regions for Stirling Numbers of the Second Kind

This module formalizes Section 3 of José A. Adell's preprint *Explicit estimates for the Stirling
numbers of the second kind* (`arXiv:2407.08246`), establishing explicit bounds for $S(n, m)$ in the
two non-central regimes ($n - m$ small and $m$ small relative to $n$), in Lean with standard Lean
axioms.

## Main declarations

- Mean, variance, standard deviation, and standardization of $S_m = \sum_{j=1}^m j T_j$:
  `nu`, `tauSq`, `tau`, `standardizedExpWeightedSum`, `integral_expWeightedSum_eq_nu`,
  `variance_expWeightedSum_eq_tauSq`, `integral_standardizedExpWeightedSum`,
  `variance_standardizedExpWeightedSum`, `integral_sq_standardizedExpWeightedSum`.
- Exponential moment bounds and binomial expansion of $S_m^{n-m}$:
  `integral_exp_half_standardizedExpWeightedSum_le`,
  `integral_exp_neg_half_standardizedExpWeightedSum_le`,
  `integral_exp_half_abs_standardizedExpWeightedSum_le`,
  `abs_integral_pow_standardizedExpWeightedSum_le`,
  `factorial_mul_stirlingSecond_div_nu_pow_eq_sum`,
  `factorial_mul_stirlingSecond_div_nu_pow_sub_eq_sum`.
- Non-central estimate for small $n - m$ and boundary identities $n - m \in \{1, 2\}$:
  `stirlingSecond_noncentral_small_estimate`, `stirlingSecond_div_nu_eq_one`,
  `stirlingSecond_sub_one_div_nu`, `stirlingSecond_add_one_div_nu`,
  `two_div_nu_sq_mul_stirlingSecond_eq`, `two_div_nu_sq_mul_stirlingSecond_sub_two`,
  `two_div_nu_sq_mul_stirlingSecond_add_two`.
- Moments of $V_{m-1}$ and non-central estimate for small $m$:
  `stirlingSecond_le_pow_div_factorial`, `integral_cast_adellVProdMeasure`,
  `integral_cast_adellVProdMeasure_eq`, `variance_cast_adellVProdMeasure`,
  `adellVProdMeasure_real_geomSum_ge_le`, `stirlingSecond_noncentral_large_estimate`.

## Source correspondence

Source file: `AdellARXIV2024.tex`:
- Equation `(3.9)`: `nu`, `tauSq`, `tau`, `integral_expWeightedSum_eq_nu`,
  `variance_expWeightedSum_eq_tauSq`.
- Equations `(3.10)`–`(3.13)` and Theorem `\label{th3}`:
  `standardizedExpWeightedSum`, `integral_standardizedExpWeightedSum`,
  `variance_standardizedExpWeightedSum`, `integral_sq_standardizedExpWeightedSum`,
  `integral_exp_half_standardizedExpWeightedSum_le`,
  `integral_exp_neg_half_standardizedExpWeightedSum_le`,
  `integral_exp_half_abs_standardizedExpWeightedSum_le`,
  `abs_integral_pow_standardizedExpWeightedSum_le`,
  `factorial_mul_stirlingSecond_div_nu_pow_eq_sum`,
  `factorial_mul_stirlingSecond_div_nu_pow_sub_eq_sum`,
  `stirlingSecond_noncentral_small_estimate`.
- Identities for $n - m = 1$ and $n - m = 2$ (lines 334–337):
  `stirlingSecond_div_nu_eq_one`, `stirlingSecond_sub_one_div_nu`,
  `stirlingSecond_add_one_div_nu`, `two_div_nu_sq_mul_stirlingSecond_eq`,
  `two_div_nu_sq_mul_stirlingSecond_sub_two`, `two_div_nu_sq_mul_stirlingSecond_add_two`.
- Equations `(3.13*)`, `(3.14)`, `(3.14*)` and Theorem `\label{th4}`:
  `stirlingSecond_le_pow_div_factorial`, `integral_cast_adellVProdMeasure`,
  `integral_cast_adellVProdMeasure_eq`, `variance_cast_adellVProdMeasure`,
  `adellVProdMeasure_real_geomSum_ge_le`, `stirlingSecond_noncentral_large_estimate`.
-/

@[expose] public section

namespace Papers.arxiv_2407_08246

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Moments and Standardization of the Exponential Weighted Sum -/

section ExponentialMoments

/-- Mean $\nu_m = \sum_{j=1}^m j = \frac{m(m+1)}{2}$ of the exponential weighted sum $S_m$. -/
def nu (m : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) + 1) / 2

/-- Definitional unfolding of `nu`. -/
theorem nu_def (m : ℕ) : nu m = (m : ℝ) * ((m : ℝ) + 1) / 2 :=
  rfl

/-- At $m = 0$, $\nu_0 = 0$. -/
@[simp, grind =]
theorem nu_zero : nu 0 = 0 := by
  simp [nu_def]

/-- Nonnegativity of $\nu_m$ for every $m \in \mathbb{N}$. -/
theorem nu_nonneg (m : ℕ) : 0 ≤ nu m := by
  rw [nu_def]
  positivity

/-- Positivity of $\nu_m$ for $m \ge 1$. -/
theorem nu_pos {m : ℕ} (hm : 1 ≤ m) : 0 < nu m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  rw [nu_def]
  positivity

/-- Finite-sum form $\nu_m = \sum_{j=1}^m j$. -/
theorem nu_eq_sum (m : ℕ) : nu m = ∑ j : Fin m, ((j : ℕ) + 1 : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [← ih, nu_def, nu_def]
    push_cast
    ring

/-- Expectation of `expWeightedSum m` equals `nu m`. -/
theorem integral_expWeightedSum_eq_nu (m : ℕ) :
    ∫ ω, expWeightedSum m ω ∂expProdMeasure m = nu m := by
  rw [integral_expWeightedSum, nu_def]

/-- Variance $\tau_m^2 = \sum_{j=1}^m j^2 = \frac{m(m+1)(2m+1)}{6}$ of $S_m$. -/
def tauSq (m : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6

/-- Definitional unfolding of `tauSq`. -/
theorem tauSq_def (m : ℕ) : tauSq m = (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 :=
  rfl

/-- At $m = 0$, $\tau_0^2 = 0$. -/
@[simp, grind =]
theorem tauSq_zero : tauSq 0 = 0 := by
  simp [tauSq_def]

/-- Nonnegativity of $\tau_m^2$ for every $m \in \mathbb{N}$. -/
theorem tauSq_nonneg (m : ℕ) : 0 ≤ tauSq m := by
  rw [tauSq_def]
  positivity

/-- Positivity of $\tau_m^2$ for $m \ge 1$. -/
theorem tauSq_pos {m : ℕ} (hm : 1 ≤ m) : 0 < tauSq m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  rw [tauSq_def]
  positivity

/-- Finite-sum form $\tau_m^2 = \sum_{j=1}^m j^2$. -/
theorem tauSq_eq_sum (m : ℕ) : tauSq m = ∑ j : Fin m, ((j : ℕ) + 1 : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [← ih, tauSq_def, tauSq_def]
    push_cast
    ring

/-- Variance of `expWeightedSum m` equals `tauSq m`. -/
theorem variance_expWeightedSum_eq_tauSq (m : ℕ) :
    variance (expWeightedSum m) (expProdMeasure m) = tauSq m := by
  rw [variance_expWeightedSum, tauSq_def]

/-- Standard deviation $\tau_m = \sqrt{\tau_m^2}$ of the exponential weighted sum $S_m$. -/
def tau (m : ℕ) : ℝ :=
  Real.sqrt (tauSq m)

/-- Definitional unfolding of `tau`. -/
theorem tau_def (m : ℕ) : tau m = Real.sqrt (tauSq m) :=
  rfl

/-- At $m = 0$, $\tau_0 = 0$. -/
@[simp, grind =]
theorem tau_zero : tau 0 = 0 := by
  simp [tau_def]

/-- Nonnegativity of $\tau_m$ for every $m \in \mathbb{N}$. -/
theorem tau_nonneg (m : ℕ) : 0 ≤ tau m :=
  Real.sqrt_nonneg _

/-- Positivity of $\tau_m$ for $m \ge 1$. -/
theorem tau_pos {m : ℕ} (hm : 1 ≤ m) : 0 < tau m :=
  Real.sqrt_pos.2 (tauSq_pos hm)

/-- Square identity $\tau_m^2 = \mathrm{tauSq}\, m$. -/
@[simp]
theorem tau_sq (m : ℕ) : tau m ^ 2 = tauSq m :=
  Real.sq_sqrt (tauSq_nonneg m)

/-- Comparison $(m : \mathbb{R}) \le \tau_m$ for all $m \in \mathbb{N}$. -/
theorem natCast_le_tau (m : ℕ) : (m : ℝ) ≤ tau m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [tau_def]
    refine Real.le_sqrt_of_sq_le ?_
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hdiff : tauSq m - (m : ℝ) ^ 2 =
        (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
      rw [tauSq_def]
      ring
    have hnonneg : 0 ≤ tauSq m - (m : ℝ) ^ 2 := by
      rw [hdiff]
      have h1 : 0 ≤ (m : ℝ) - 1 := sub_nonneg.2 hm1
      have h2 : 0 ≤ 2 * (m : ℝ) - 1 := by linarith
      positivity
    linarith

/-- For $m \ge 1$ and $j \in \{0, \dots, m - 1\}$, $\frac{j + 1}{2\tau_m} \le \frac{1}{2}$. -/
theorem coeff_div_two_mul_tau_le_half {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    ((j : ℕ) + 1 : ℝ) / (2 * tau m) ≤ 1 / 2 := by
  have htau_pos : 0 < tau m := tau_pos hm
  have hj_le : ((j : ℕ) + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hle_tau : ((j : ℕ) + 1 : ℝ) ≤ tau m := hj_le.trans (natCast_le_tau m)
  rw [div_le_div_iff₀ (by positivity) two_pos]
  linarith

/-- Standardized exponential weighted sum $Z_m = (S_m - \nu_m) / \tau_m$. -/
def standardizedExpWeightedSum (m : ℕ) (ω : expWeightedSpace m) : ℝ :=
  (expWeightedSum m ω - nu m) / tau m

/-- Definitional unfolding of `standardizedExpWeightedSum`. -/
theorem standardizedExpWeightedSum_def (m : ℕ) (ω : expWeightedSpace m) :
    standardizedExpWeightedSum m ω = (expWeightedSum m ω - nu m) / tau m :=
  rfl

/-- At $m = 0$, the standardized exponential weighted sum vanishes identically. -/
@[simp, grind =]
theorem standardizedExpWeightedSum_zero (ω : expWeightedSpace 0) :
    standardizedExpWeightedSum 0 ω = 0 := by
  simp [standardizedExpWeightedSum_def]

/-- Measurability of `standardizedExpWeightedSum m`. -/
@[fun_prop]
theorem measurable_standardizedExpWeightedSum (m : ℕ) :
    Measurable (standardizedExpWeightedSum m) := by
  have hfun : standardizedExpWeightedSum m =
      fun ω ↦ (expWeightedSum m ω - nu m) / tau m :=
    funext (standardizedExpWeightedSum_def m)
  rw [hfun]
  fun_prop

/-- Almost everywhere measurability of `standardizedExpWeightedSum m`. -/
@[fun_prop]
theorem aemeasurable_standardizedExpWeightedSum (m : ℕ) (μ : Measure (expWeightedSpace m)) :
    AEMeasurable (standardizedExpWeightedSum m) μ :=
  (measurable_standardizedExpWeightedSum m).aemeasurable

/-- Linear recovery identity $S_m = \tau_m Z_m + \nu_m$ for $m \ge 1$. -/
theorem expWeightedSum_eq_tau_mul_standardized_add_nu {m : ℕ} (hm : 1 ≤ m)
    (ω : expWeightedSpace m) :
    expWeightedSum m ω = tau m * standardizedExpWeightedSum m ω + nu m := by
  have htau_ne : tau m ≠ 0 := (tau_pos hm).ne'
  rw [standardizedExpWeightedSum_def]
  field_simp [htau_ne]
  ring

/-- `standardizedExpWeightedSum m` belongs to $L^p$ of `expProdMeasure m` for every finite $p$. -/
theorem memLp_standardizedExpWeightedSum (m : ℕ) (p : ℝ≥0) :
    MemLp (standardizedExpWeightedSum m) p (expProdMeasure m) := by
  have hfun : standardizedExpWeightedSum m =
      fun ω ↦ (tau m)⁻¹ * (expWeightedSum m ω - nu m) := by
    ext ω
    rw [standardizedExpWeightedSum_def, div_eq_inv_mul]
  rw [hfun]
  exact ((memLp_expWeightedSum m p).sub (memLp_const (nu m))).const_mul (tau m)⁻¹

/-- Integrability of `standardizedExpWeightedSum m` under `expProdMeasure m`. -/
theorem integrable_standardizedExpWeightedSum (m : ℕ) :
    Integrable (standardizedExpWeightedSum m) (expProdMeasure m) :=
  memLp_one_iff_integrable.mp (memLp_standardizedExpWeightedSum m 1)

/-- Integrability of $|Z_m|^k$ under `expProdMeasure m` for every $k \in \mathbb{N}$. -/
theorem integrable_abs_pow_standardizedExpWeightedSum (m k : ℕ) :
    Integrable (fun ω ↦ |standardizedExpWeightedSum m ω| ^ k) (expProdMeasure m) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hmem := memLp_standardizedExpWeightedSum m (k : ℝ≥0)
    have hpow := (hmem.norm_rpow (by exact_mod_cast Nat.cast_ne_zero.2 hk)
      ENNReal.coe_ne_top).integrable le_rfl
    refine hpow.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, ENNReal.coe_toReal, NNReal.coe_natCast, Real.rpow_natCast]

/-- Integrability of $Z_m^k$ under `expProdMeasure m` for every $k \in \mathbb{N}$. -/
theorem integrable_pow_standardizedExpWeightedSum (m k : ℕ) :
    Integrable (fun ω ↦ standardizedExpWeightedSum m ω ^ k) (expProdMeasure m) := by
  refine (integrable_abs_pow_standardizedExpWeightedSum m k).mono' (by fun_prop)
    (ae_of_all _ fun ω ↦ ?_)
  simp [Real.norm_eq_abs]

/-- Mean-zero property $\mathbb{E}[Z_m] = 0$. -/
theorem integral_standardizedExpWeightedSum (m : ℕ) :
    ∫ ω, standardizedExpWeightedSum m ω ∂expProdMeasure m = 0 := by
  have hfun : standardizedExpWeightedSum m =
      fun ω ↦ (tau m)⁻¹ * (expWeightedSum m ω - nu m) := by
    ext ω
    rw [standardizedExpWeightedSum_def, div_eq_inv_mul]
  rw [hfun, integral_const_mul, integral_sub (integrable_expWeightedSum m) (integrable_const _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_expWeightedSum_eq_nu, sub_self,
    mul_zero]

/-- Unit-variance property $\mathrm{Var}(Z_m) = 1$ for $m \ge 1$. -/
theorem variance_standardizedExpWeightedSum {m : ℕ} (hm : 1 ≤ m) :
    variance (standardizedExpWeightedSum m) (expProdMeasure m) = 1 := by
  have hfun : standardizedExpWeightedSum m =
      fun ω ↦ (tau m)⁻¹ * (expWeightedSum m ω - nu m) := by
    ext ω
    rw [standardizedExpWeightedSum_def, div_eq_inv_mul]
  have haes : AEStronglyMeasurable (expWeightedSum m) (expProdMeasure m) :=
    (measurable_expWeightedSum m).aestronglyMeasurable
  rw [hfun, variance_const_mul, variance_sub_const haes, variance_expWeightedSum_eq_tauSq,
    inv_pow, tau_sq, inv_mul_cancel₀ (tauSq_pos hm).ne']

/-- Second-moment property $\mathbb{E}[Z_m^2] = 1$ for $m \ge 1$. -/
theorem integral_sq_standardizedExpWeightedSum {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, standardizedExpWeightedSum m ω ^ 2 ∂expProdMeasure m = 1 := by
  rw [← variance_of_integral_eq_zero (aemeasurable_standardizedExpWeightedSum m _)
    (integral_standardizedExpWeightedSum m), variance_standardizedExpWeightedSum hm]

end ExponentialMoments

/-! ### Exponential Moment Bounds and Theorem 3 -/

section NonCentralSmall

/-- Integrability of $\exp(Z_m / 2)$ under `expProdMeasure m`. -/
theorem integrable_exp_half_standardizedExpWeightedSum (m : ℕ) :
    Integrable (fun ω ↦ Real.exp (standardizedExpWeightedSum m ω / 2)) (expProdMeasure m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hfun : (fun ω : expWeightedSpace m ↦ Real.exp (standardizedExpWeightedSum m ω / 2)) =
        fun ω ↦ Real.exp (-(nu m / (2 * tau m))) *
          Real.exp ((1 / (2 * tau m)) * expWeightedSum m ω) := by
      ext ω
      rw [standardizedExpWeightedSum_def, ← Real.exp_add]
      congr 1
      ring
    have hm_lt : (m : ℝ) * (1 / (2 * tau m)) < 1 := by
      have htau_pos : 0 < tau m := tau_pos hm
      calc
        (m : ℝ) * (1 / (2 * tau m)) = (m : ℝ) / (2 * tau m) := by ring
        _ ≤ tau m / (2 * tau m) :=
          div_le_div_of_nonneg_right (natCast_le_tau m) (by positivity)
        _ = 1 / 2 := by
          field_simp [htau_pos.ne']
        _ < 1 := by norm_num
    rw [hfun]
    exact ((integrable_exp_mul_expWeightedSum_iff m _).2 hm_lt).const_mul _

/-- Integrability of $\exp(-Z_m / 2)$ under `expProdMeasure m`. -/
theorem integrable_exp_neg_half_standardizedExpWeightedSum (m : ℕ) :
    Integrable (fun ω ↦ Real.exp (-standardizedExpWeightedSum m ω / 2)) (expProdMeasure m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hfun : (fun ω : expWeightedSpace m ↦ Real.exp (-standardizedExpWeightedSum m ω / 2)) =
        fun ω ↦ Real.exp (nu m / (2 * tau m)) *
          Real.exp ((-(1 / (2 * tau m))) * expWeightedSum m ω) := by
      ext ω
      rw [standardizedExpWeightedSum_def, ← Real.exp_add]
      congr 1
      ring
    have hm_lt : (m : ℝ) * (-(1 / (2 * tau m))) < 1 := by
      have htau_pos : 0 < tau m := tau_pos hm
      have hnonpos : (m : ℝ) * (-(1 / (2 * tau m))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (neg_nonpos.mpr (by positivity))
      exact hnonpos.trans_lt one_pos
    rw [hfun]
    exact ((integrable_exp_mul_expWeightedSum_iff m _).2 hm_lt).const_mul _

/-- Integrability of $\exp(|Z_m| / 2)$ under `expProdMeasure m`. -/
theorem integrable_exp_half_abs_standardizedExpWeightedSum (m : ℕ) :
    Integrable (fun ω ↦ Real.exp (|standardizedExpWeightedSum m ω| / 2)) (expProdMeasure m) := by
  refine ((integrable_exp_half_standardizedExpWeightedSum m).add
    (integrable_exp_neg_half_standardizedExpWeightedSum m)).mono' (by fun_prop)
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  rcases abs_choice (standardizedExpWeightedSum m ω) with h | h
  · rw [h]
    linarith [Real.exp_nonneg (-standardizedExpWeightedSum m ω / 2)]
  · rw [h]
    linarith [Real.exp_nonneg (standardizedExpWeightedSum m ω / 2)]

private lemma sub_log_one_add_le_sq {x : ℝ} (hx : 0 ≤ x) :
    x - Real.log (1 + x) ≤ x ^ 2 := by
  have h1x_ge : 1 ≤ 1 + x := by linarith
  have h1x_pos : 0 < 1 + x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 h1x_pos)
  rw [Real.log_inv] at hlog
  have hle1 : x - Real.log (1 + x) ≤ x ^ 2 / (1 + x) := by
    have heq : x + ((1 + x)⁻¹ - 1) = x ^ 2 / (1 + x) := by
      field_simp [h1x_pos.ne']
      ring
    linarith
  exact hle1.trans (div_le_self (sq_nonneg x) h1x_ge)

private lemma sum_coeff_div_two_mul_tau_sq {m : ℕ} (hm : 1 ≤ m) :
    (∑ j : Fin m, (((j : ℕ) + 1 : ℝ) / (2 * tau m)) ^ 2) = 1 / 4 := by
  have hterm_sq (j : Fin m) :
      (((j : ℕ) + 1 : ℝ) / (2 * tau m)) ^ 2 = ((j : ℕ) + 1 : ℝ) ^ 2 / (4 * tauSq m) := by
    rw [div_pow, mul_pow, tau_sq]
    norm_num
  simp_rw [hterm_sq, ← Finset.sum_div, ← tauSq_eq_sum]
  have htauSq_ne : tauSq m ≠ 0 := (tauSq_pos hm).ne'
  field_simp [htauSq_ne]

/-- Exponential moment bound $\mathbb{E}[e^{Z_m / 2}] \le e^{1/4}$. -/
theorem integral_exp_half_standardizedExpWeightedSum_le (m : ℕ) :
    ∫ ω, Real.exp (standardizedExpWeightedSum m ω / 2) ∂expProdMeasure m ≤ Real.exp (1 / 4) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have htau_pos : 0 < tau m := tau_pos hm
    have hfun : (fun ω : expWeightedSpace m ↦ Real.exp (standardizedExpWeightedSum m ω / 2)) =
        fun ω ↦ Real.exp (-(nu m / (2 * tau m))) *
          Real.exp ((1 / (2 * tau m)) * expWeightedSum m ω) := by
      ext ω
      rw [standardizedExpWeightedSum_def, ← Real.exp_add]
      congr 1
      ring
    have hm_lt : (m : ℝ) * (1 / (2 * tau m)) < 1 := by
      calc
        (m : ℝ) * (1 / (2 * tau m)) = (m : ℝ) / (2 * tau m) := by ring
        _ ≤ tau m / (2 * tau m) :=
          div_le_div_of_nonneg_right (natCast_le_tau m) (by positivity)
        _ = 1 / 2 := by field_simp [htau_pos.ne']
        _ < 1 := by norm_num
    have hmgf := mgf_expWeightedSum m hm_lt
    rw [mgf] at hmgf
    have hexp_nu : Real.exp (-(nu m / (2 * tau m))) =
        ∏ j : Fin m, Real.exp (-(((j : ℕ) + 1 : ℝ) / (2 * tau m))) := by
      rw [← Real.exp_sum, nu_eq_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    have hprod_eq :
        Real.exp (-(nu m / (2 * tau m))) *
            ∏ j : Fin m, (1 - ((j : ℕ) + 1 : ℝ) * (1 / (2 * tau m)))⁻¹ =
          ∏ j : Fin m,
            Real.exp (-Real.log (1 - ((j : ℕ) + 1 : ℝ) / (2 * tau m)) -
              ((j : ℕ) + 1 : ℝ) / (2 * tau m)) := by
      rw [hexp_nu, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hx_le : ((j : ℕ) + 1 : ℝ) / (2 * tau m) ≤ 1 / 2 :=
        coeff_div_two_mul_tau_le_half hm j
      have h1x_pos : 0 < 1 - ((j : ℕ) + 1 : ℝ) / (2 * tau m) := by linarith
      have hinv : (1 - ((j : ℕ) + 1 : ℝ) * (1 / (2 * tau m)))⁻¹ =
          Real.exp (-Real.log (1 - ((j : ℕ) + 1 : ℝ) / (2 * tau m))) := by
        have hmul : ((j : ℕ) + 1 : ℝ) * (1 / (2 * tau m)) =
            ((j : ℕ) + 1 : ℝ) / (2 * tau m) := by ring
        rw [hmul, Real.exp_neg, Real.exp_log h1x_pos]
      rw [hinv, ← Real.exp_add]
      congr 1
      ring
    have hterm_le (j : Fin m) :
        Real.exp (-Real.log (1 - ((j : ℕ) + 1 : ℝ) / (2 * tau m)) -
            ((j : ℕ) + 1 : ℝ) / (2 * tau m)) ≤
          Real.exp ((((j : ℕ) + 1 : ℝ) / (2 * tau m)) ^ 2) := by
      rw [Real.exp_le_exp]
      have hx0 : 0 ≤ ((j : ℕ) + 1 : ℝ) / (2 * tau m) := by positivity
      have hx_half : ((j : ℕ) + 1 : ℝ) / (2 * tau m) ≤ 1 / 2 :=
        coeff_div_two_mul_tau_le_half hm j
      have h1x_ge : 1 ≤ 2 * (1 - ((j : ℕ) + 1 : ℝ) / (2 * tau m)) := by linarith
      exact (Real.neg_log_one_sub_sub_le hx0 (by linarith)).trans
        (div_le_self (sq_nonneg _) h1x_ge)
    rw [hfun, integral_const_mul, hmgf, hprod_eq]
    calc
      ∏ j : Fin m,
          Real.exp (-Real.log (1 - ((j : ℕ) + 1 : ℝ) / (2 * tau m)) -
            ((j : ℕ) + 1 : ℝ) / (2 * tau m))
          ≤ ∏ j : Fin m, Real.exp ((((j : ℕ) + 1 : ℝ) / (2 * tau m)) ^ 2) :=
        Finset.prod_le_prod₀ (fun j _ ↦ Real.exp_nonneg _) fun j _ ↦ hterm_le j
      _ = Real.exp (∑ j : Fin m, (((j : ℕ) + 1 : ℝ) / (2 * tau m)) ^ 2) :=
        (Real.exp_sum _ _).symm
      _ = Real.exp (1 / 4) := by rw [sum_coeff_div_two_mul_tau_sq hm]

/-- Exponential moment bound $\mathbb{E}[e^{-Z_m / 2}] \le e^{1/4}$. -/
theorem integral_exp_neg_half_standardizedExpWeightedSum_le (m : ℕ) :
    ∫ ω, Real.exp (-standardizedExpWeightedSum m ω / 2) ∂expProdMeasure m ≤ Real.exp (1 / 4) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have htau_pos : 0 < tau m := tau_pos hm
    have hfun : (fun ω : expWeightedSpace m ↦ Real.exp (-standardizedExpWeightedSum m ω / 2)) =
        fun ω ↦ Real.exp (nu m / (2 * tau m)) *
          Real.exp ((-(1 / (2 * tau m))) * expWeightedSum m ω) := by
      ext ω
      rw [standardizedExpWeightedSum_def, ← Real.exp_add]
      congr 1
      ring
    have hm_lt : (m : ℝ) * (-(1 / (2 * tau m))) < 1 := by
      have hnonpos : (m : ℝ) * (-(1 / (2 * tau m))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (neg_nonpos.mpr (by positivity))
      exact hnonpos.trans_lt one_pos
    have hmgf := mgf_expWeightedSum m hm_lt
    rw [mgf] at hmgf
    have hexp_nu : Real.exp (nu m / (2 * tau m)) =
        ∏ j : Fin m, Real.exp (((j : ℕ) + 1 : ℝ) / (2 * tau m)) := by
      rw [← Real.exp_sum, nu_eq_sum, Finset.sum_div]
    have hprod_eq :
        Real.exp (nu m / (2 * tau m)) *
            ∏ j : Fin m, (1 - ((j : ℕ) + 1 : ℝ) * (-(1 / (2 * tau m))))⁻¹ =
          ∏ j : Fin m,
            Real.exp (((j : ℕ) + 1 : ℝ) / (2 * tau m) -
              Real.log (1 + ((j : ℕ) + 1 : ℝ) / (2 * tau m))) := by
      rw [hexp_nu, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hx0 : 0 ≤ ((j : ℕ) + 1 : ℝ) / (2 * tau m) := by positivity
      have h1x_pos : 0 < 1 + ((j : ℕ) + 1 : ℝ) / (2 * tau m) := by linarith
      have hinv : (1 - ((j : ℕ) + 1 : ℝ) * (-(1 / (2 * tau m))))⁻¹ =
          Real.exp (-Real.log (1 + ((j : ℕ) + 1 : ℝ) / (2 * tau m))) := by
        have hmul : 1 - ((j : ℕ) + 1 : ℝ) * (-(1 / (2 * tau m))) =
            1 + ((j : ℕ) + 1 : ℝ) / (2 * tau m) := by ring
        rw [hmul, Real.exp_neg, Real.exp_log h1x_pos]
      rw [hinv, ← Real.exp_add]
      congr 1
    have hterm_le (j : Fin m) :
        Real.exp (((j : ℕ) + 1 : ℝ) / (2 * tau m) -
            Real.log (1 + ((j : ℕ) + 1 : ℝ) / (2 * tau m))) ≤
          Real.exp ((((j : ℕ) + 1 : ℝ) / (2 * tau m)) ^ 2) := by
      rw [Real.exp_le_exp]
      exact sub_log_one_add_le_sq (by positivity)
    rw [hfun, integral_const_mul, hmgf, hprod_eq]
    calc
      ∏ j : Fin m,
          Real.exp (((j : ℕ) + 1 : ℝ) / (2 * tau m) -
            Real.log (1 + ((j : ℕ) + 1 : ℝ) / (2 * tau m)))
          ≤ ∏ j : Fin m, Real.exp ((((j : ℕ) + 1 : ℝ) / (2 * tau m)) ^ 2) :=
        Finset.prod_le_prod₀ (fun j _ ↦ Real.exp_nonneg _) fun j _ ↦ hterm_le j
      _ = Real.exp (∑ j : Fin m, (((j : ℕ) + 1 : ℝ) / (2 * tau m)) ^ 2) :=
        (Real.exp_sum _ _).symm
      _ = Real.exp (1 / 4) := by rw [sum_coeff_div_two_mul_tau_sq hm]

/-- Symmetric exponential moment bound $\mathbb{E}[e^{|Z_m| / 2}] \le 2 e^{1/4}$. -/
theorem integral_exp_half_abs_standardizedExpWeightedSum_le (m : ℕ) :
    ∫ ω, Real.exp (|standardizedExpWeightedSum m ω| / 2) ∂expProdMeasure m ≤
      2 * Real.exp (1 / 4) := by
  have hint1 := integrable_exp_half_standardizedExpWeightedSum m
  have hint2 := integrable_exp_neg_half_standardizedExpWeightedSum m
  have hint_abs := integrable_exp_half_abs_standardizedExpWeightedSum m
  have hmono :
      ∫ ω, Real.exp (|standardizedExpWeightedSum m ω| / 2) ∂expProdMeasure m ≤
        ∫ ω, (Real.exp (standardizedExpWeightedSum m ω / 2) +
          Real.exp (-standardizedExpWeightedSum m ω / 2)) ∂expProdMeasure m := by
    refine integral_mono hint_abs (hint1.add hint2) fun ω ↦ ?_
    dsimp only
    rcases abs_choice (standardizedExpWeightedSum m ω) with h | h
    · rw [h]
      linarith [Real.exp_nonneg (-standardizedExpWeightedSum m ω / 2)]
    · rw [h]
      linarith [Real.exp_nonneg (standardizedExpWeightedSum m ω / 2)]
  calc
    ∫ ω, Real.exp (|standardizedExpWeightedSum m ω| / 2) ∂expProdMeasure m
        ≤ ∫ ω, (Real.exp (standardizedExpWeightedSum m ω / 2) +
            Real.exp (-standardizedExpWeightedSum m ω / 2)) ∂expProdMeasure m := hmono
    _ = (∫ ω, Real.exp (standardizedExpWeightedSum m ω / 2) ∂expProdMeasure m) +
          ∫ ω, Real.exp (-standardizedExpWeightedSum m ω / 2) ∂expProdMeasure m :=
        integral_add hint1 hint2
    _ ≤ Real.exp (1 / 4) + Real.exp (1 / 4) :=
        add_le_add (integral_exp_half_standardizedExpWeightedSum_le m)
          (integral_exp_neg_half_standardizedExpWeightedSum_le m)
    _ = 2 * Real.exp (1 / 4) := by ring

/-- Uniform moment bound $\left|\mathbb{E}[Z_m^j]\right| \le j!\, 2^{j+1} e^{1/4}$ for all
$m, j \in \mathbb{N}$. -/
theorem abs_integral_pow_standardizedExpWeightedSum_le (m j : ℕ) :
    |∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m| ≤
      (j.factorial : ℝ) * 2 ^ (j + 1) * Real.exp (1 / 4) := by
  have hint_abs :
      |∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m| ≤
        ∫ ω, |standardizedExpWeightedSum m ω| ^ j ∂expProdMeasure m := by
    calc
      |∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m|
          = ‖∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖standardizedExpWeightedSum m ω ^ j‖ ∂expProdMeasure m :=
        norm_integral_le_integral_norm _
      _ = ∫ ω, |standardizedExpWeightedSum m ω| ^ j ∂expProdMeasure m := by
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_pow]
  have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.2 j.factorial_pos
  have hpt :
      ∫ ω, |standardizedExpWeightedSum m ω| ^ j ∂expProdMeasure m ≤
        (j.factorial : ℝ) * 2 ^ j *
          ∫ ω, Real.exp (|standardizedExpWeightedSum m ω| / 2) ∂expProdMeasure m := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_abs_pow_standardizedExpWeightedSum m j)
      ((integrable_exp_half_abs_standardizedExpWeightedSum m).const_mul _) fun ω ↦ ?_
    have hpow := Real.pow_div_factorial_le_exp (|standardizedExpWeightedSum m ω| / 2)
      (by positivity) j
    have hmul := mul_le_mul_of_nonneg_left hpow
      (show (0 : ℝ) ≤ (j.factorial : ℝ) * 2 ^ j by positivity)
    have h_eq :
        (j.factorial : ℝ) * 2 ^ j *
            ((|standardizedExpWeightedSum m ω| / 2) ^ j / (j.factorial : ℝ)) =
          |standardizedExpWeightedSum m ω| ^ j := by
      rw [div_pow]
      field_simp [hfac_pos.ne']
    linarith [h_eq]
  calc
    |∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m|
        ≤ ∫ ω, |standardizedExpWeightedSum m ω| ^ j ∂expProdMeasure m := hint_abs
    _ ≤ (j.factorial : ℝ) * 2 ^ j *
          ∫ ω, Real.exp (|standardizedExpWeightedSum m ω| / 2) ∂expProdMeasure m := hpt
    _ ≤ (j.factorial : ℝ) * 2 ^ j * (2 * Real.exp (1 / 4)) :=
          mul_le_mul_of_nonneg_left (integral_exp_half_abs_standardizedExpWeightedSum_le m)
            (by positivity)
    _ = (j.factorial : ℝ) * 2 ^ (j + 1) * Real.exp (1 / 4) := by
          rw [pow_succ]
          ring

/-- Binomial moment expansion of $\frac{(n - m)!}{\nu_m^{n - m}} S(n, m)$ in powers of $Z_m$ for
$1 \le m \le n$. -/
theorem factorial_mul_stirlingSecond_div_nu_pow_eq_sum {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((n - m).factorial : ℝ) / nu m ^ (n - m) * (n.stirlingSecond m : ℝ) =
      ∑ j ∈ Finset.range (n - m + 1),
        ((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
          ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m := by
  have hnu_pos : 0 < nu m := nu_pos hm
  have hnu_pow_ne : nu m ^ (n - m) ≠ 0 := (pow_pos hnu_pos (n - m)).ne'
  have hfac_ne : ((n - m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n - m))
  have hrep := stirlingSecond_eq_integral_expWeightedSum_div_factorial hmn
  have hbin :
      (fun ω : expWeightedSpace m ↦ expWeightedSum m ω ^ (n - m)) =
        fun ω ↦ ∑ j ∈ Finset.range (n - m + 1),
          (((Nat.choose (n - m) j : ℕ) : ℝ) * tau m ^ j * nu m ^ (n - m - j)) *
            standardizedExpWeightedSum m ω ^ j := by
    ext ω
    rw [expWeightedSum_eq_tau_mul_standardized_add_nu hm ω, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow]
    ring
  have hint_j (j : ℕ) :
      Integrable
        (fun ω : expWeightedSpace m ↦
          (((Nat.choose (n - m) j : ℕ) : ℝ) * tau m ^ j * nu m ^ (n - m - j)) *
            standardizedExpWeightedSum m ω ^ j)
        (expProdMeasure m) :=
    (integrable_pow_standardizedExpWeightedSum m j).const_mul _
  have hint_sum :
      ∫ ω, expWeightedSum m ω ^ (n - m) ∂expProdMeasure m =
        ∑ j ∈ Finset.range (n - m + 1),
          (((Nat.choose (n - m) j : ℕ) : ℝ) * tau m ^ j * nu m ^ (n - m - j)) *
            ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m := by
    rw [hbin, integral_finsetSum (Finset.range (n - m + 1)) fun j _ ↦ hint_j j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
  calc
    ((n - m).factorial : ℝ) / nu m ^ (n - m) * (n.stirlingSecond m : ℝ)
        = (∫ ω, expWeightedSum m ω ^ (n - m) ∂expProdMeasure m) / nu m ^ (n - m) := by
          rw [hrep]
          field_simp [hfac_ne, hnu_pow_ne]
    _ = (∑ j ∈ Finset.range (n - m + 1),
          (((Nat.choose (n - m) j : ℕ) : ℝ) * tau m ^ j * nu m ^ (n - m - j)) *
            ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m) / nu m ^ (n - m) := by
          rw [hint_sum]
    _ = ∑ j ∈ Finset.range (n - m + 1),
          ((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
            ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ n - m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hpow_split : nu m ^ (n - m) = nu m ^ j * nu m ^ (n - m - j) := by
            rw [← pow_add, Nat.add_sub_of_le hj_le]
          rw [div_pow, hpow_split]
          have hnu_j_ne : nu m ^ j ≠ 0 := (pow_pos hnu_pos j).ne'
          have hnu_rem_ne : nu m ^ (n - m - j) ≠ 0 := (pow_pos hnu_pos (n - m - j)).ne'
          field_simp [hnu_j_ne, hnu_rem_ne]

/-- Peeled binomial expansion separating the leading $j = 0, 1, 2$ moments for $1 \le m$ and
$2 \le n - m$. -/
theorem factorial_mul_stirlingSecond_div_nu_pow_sub_eq_sum {m n : ℕ} (hm : 1 ≤ m)
    (hnm : 2 ≤ n - m) :
    ((n - m).factorial : ℝ) / nu m ^ (n - m) * (n.stirlingSecond m : ℝ) - 1 -
        ((Nat.choose (n - m) 2 : ℕ) : ℝ) * (tauSq m / nu m ^ 2) =
      ∑ j ∈ Finset.Icc 3 (n - m),
        ((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
          ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m := by
  have hmn : m ≤ n := by omega
  have hsum := factorial_mul_stirlingSecond_div_nu_pow_eq_sum hm hmn
  have hsplit :
      (∑ j ∈ Finset.range (n - m + 1),
          ((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
            ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m) =
        1 + 0 + ((Nat.choose (n - m) 2 : ℕ) : ℝ) * (tauSq m / nu m ^ 2) +
          ∑ j ∈ Finset.Icc 3 (n - m),
            ((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
              ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m := by
    have hrange : Finset.range (n - m + 1) = Finset.range 3 ∪ Finset.Icc 3 (n - m) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range 3) (Finset.Icc 3 (n - m)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_range] at hj1
      simp only [Finset.mem_Icc] at hj2
      omega
    rw [hrange, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, integral_const, probReal_univ,
      smul_eq_mul, mul_one, pow_one, integral_standardizedExpWeightedSum, mul_zero,
      integral_sq_standardizedExpWeightedSum hm, div_pow, tau_sq]
  rw [hsum, hsplit]
  ring

/-- Non-central estimate for small $n - m$: under $3 \le n - m \le \frac{\nu_m}{2\tau_m}$,
$$\left|\frac{(n-m)!}{\nu_m^{n-m}} S(n, m) - 1 - \binom{n-m}{2} \frac{\tau_m^2}{\nu_m^2}\right|
  \le 2 e^{1/4} \left(\frac{2 (n - m) \tau_m}{\nu_m}\right)^3.$$ -/
theorem stirlingSecond_noncentral_small_estimate {m n : ℕ}
    (hnm_lo : 3 ≤ n - m) (hnm_hi : (n - m : ℝ) ≤ nu m / (2 * tau m)) :
    |((n - m).factorial : ℝ) / nu m ^ (n - m) * (n.stirlingSecond m : ℝ) - 1 -
        ((Nat.choose (n - m) 2 : ℕ) : ℝ) * (tauSq m / nu m ^ 2)| ≤
      2 * Real.exp (1 / 4) * (2 * (n - m : ℝ) * tau m / nu m) ^ 3 := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, nu_zero, tau_zero, mul_zero, div_zero] at hnm_hi
    have h3 : (3 : ℝ) ≤ (n : ℝ) - ((0 : ℕ) : ℝ) := by
      rw [Nat.cast_zero, sub_zero]
      exact_mod_cast (by omega : 3 ≤ n)
    linarith
  have hmn : m ≤ n := by omega
  have hnu_pos : 0 < nu m := nu_pos hm
  have htau_pos : 0 < tau m := tau_pos hm
  have h2 : 2 ≤ n - m := by omega
  have hpeel := factorial_mul_stirlingSecond_div_nu_pow_sub_eq_sum hm h2
  set r : ℝ := 2 * (n - m : ℝ) * tau m / nu m
  have hr_nonneg : 0 ≤ r := by
    dsimp only [r]
    have hle : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hsub : 0 ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.2 hle
    positivity
  have hr_le_one : r ≤ 1 := by
    dsimp only [r]
    rw [div_le_one hnu_pos]
    have hmul := mul_le_mul_of_nonneg_right hnm_hi (by positivity : 0 ≤ 2 * tau m)
    rw [div_mul_cancel₀ _ (by positivity : 2 * tau m ≠ 0)] at hmul
    linarith
  have hterm_bd (j : ℕ) (hj : j ∈ Finset.Icc 3 (n - m)) :
      |((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
          ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m| ≤
        r ^ 3 * ((∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m) /
          (j.factorial : ℝ)) := by
    have hj_ge3 : 3 ≤ j := (Finset.mem_Icc.1 hj).1
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.2 j.factorial_pos
    have hchoose_le : ((Nat.choose (n - m) j : ℕ) : ℝ) ≤ (n - m : ℝ) ^ j / (j.factorial : ℝ) := by
      have hnat : ((Nat.choose (n - m) j : ℕ) : ℝ) ≤ ((n - m : ℕ) : ℝ) ^ j / (j.factorial : ℝ) := by
        exact_mod_cast Nat.choose_le_pow_div j (n - m)
      rwa [Nat.cast_sub hmn] at hnat
    have hint_abs :
        |∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m| ≤
          ∫ ω, |standardizedExpWeightedSum m ω| ^ j ∂expProdMeasure m := by
      calc
        |∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m|
            = ‖∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ∫ ω, ‖standardizedExpWeightedSum m ω ^ j‖ ∂expProdMeasure m :=
          norm_integral_le_integral_norm _
        _ = ∫ ω, |standardizedExpWeightedSum m ω| ^ j ∂expProdMeasure m := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_pow]
    have hpow_abs :
        ∫ ω, |standardizedExpWeightedSum m ω| ^ j ∂expProdMeasure m =
          (2 : ℝ) ^ j * ∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [div_pow, ← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero j two_ne_zero)]
    have hr_pow : r ^ j ≤ r ^ 3 := pow_le_pow_of_le_one hr_nonneg hr_le_one hj_ge3
    have hcoeff_nonneg : 0 ≤ ((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j := by
      positivity
    have hnm_nonneg : 0 ≤ (n : ℝ) - (m : ℝ) := sub_nonneg.2 (by exact_mod_cast hmn)
    have hint_half_nonneg :
        0 ≤ ∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m :=
      integral_nonneg fun ω ↦ by positivity
    calc
      |((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
            ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m|
          = (((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j) *
              |∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m| := by
            rw [abs_mul, abs_of_nonneg hcoeff_nonneg]
      _ ≤ ((n - m : ℝ) ^ j / (j.factorial : ℝ) * (tau m / nu m) ^ j) *
            ∫ ω, |standardizedExpWeightedSum m ω| ^ j ∂expProdMeasure m := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hchoose_le (by positivity)) hint_abs
              (abs_nonneg _) (by positivity)
      _ = r ^ j * ((∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m) /
            (j.factorial : ℝ)) := by
            rw [hpow_abs]
            dsimp only [r]
            simp only [div_pow, mul_pow]
            ring
      _ ≤ r ^ 3 * ((∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m) /
            (j.factorial : ℝ)) := by
            exact mul_le_mul_of_nonneg_right hr_pow (div_nonneg hint_half_nonneg hfac_pos.le)
  have hsum_bd :
      |∑ j ∈ Finset.Icc 3 (n - m),
          ((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
            ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m| ≤
        r ^ 3 * ∑ j ∈ Finset.Icc 3 (n - m),
          (∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m) /
            (j.factorial : ℝ) := by
    calc
      |∑ j ∈ Finset.Icc 3 (n - m),
          ((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
            ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m|
          ≤ ∑ j ∈ Finset.Icc 3 (n - m),
              |((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
                ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 3 (n - m),
            r ^ 3 * ((∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m) /
              (j.factorial : ℝ)) :=
            Finset.sum_le_sum fun j hj ↦ hterm_bd j hj
      _ = r ^ 3 * ∑ j ∈ Finset.Icc 3 (n - m),
            (∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m) /
              (j.factorial : ℝ) := by
            rw [← Finset.mul_sum]
  have hIcc_le_range :
      (∑ j ∈ Finset.Icc 3 (n - m),
          (∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m) /
            (j.factorial : ℝ)) ≤
        ∑ j ∈ Finset.range (n - m + 1),
          (∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m) /
            (j.factorial : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ ?_)
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_range]
      omega
    · refine div_nonneg (integral_nonneg fun ω ↦ by positivity) (Nat.cast_nonneg _)
  have hint_series (j : ℕ) :
      Integrable (fun ω ↦ (|standardizedExpWeightedSum m ω| / 2) ^ j / (j.factorial : ℝ))
        (expProdMeasure m) := by
    have hfun :
        (fun ω : expWeightedSpace m ↦
          (|standardizedExpWeightedSum m ω| / 2) ^ j / (j.factorial : ℝ)) =
          fun ω ↦ ((1 / 2 : ℝ) ^ j / (j.factorial : ℝ)) *
            |standardizedExpWeightedSum m ω| ^ j := by
      ext ω
      rw [div_pow, one_div, inv_pow]
      ring
    rw [hfun]
    exact (integrable_abs_pow_standardizedExpWeightedSum m j).const_mul _
  have hrange_le_exp :
      (∑ j ∈ Finset.range (n - m + 1),
          (∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m) /
            (j.factorial : ℝ)) ≤
        ∫ ω, Real.exp (|standardizedExpWeightedSum m ω| / 2) ∂expProdMeasure m := by
    have hswap :
        (∑ j ∈ Finset.range (n - m + 1),
            (∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m) /
              (j.factorial : ℝ)) =
          ∫ ω, (∑ j ∈ Finset.range (n - m + 1),
            (|standardizedExpWeightedSum m ω| / 2) ^ j / (j.factorial : ℝ))
            ∂expProdMeasure m := by
      have hint_eq :
          (∑ j ∈ Finset.range (n - m + 1),
              (∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m) /
                (j.factorial : ℝ)) =
            ∑ j ∈ Finset.range (n - m + 1),
              ∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j / (j.factorial : ℝ)
                ∂expProdMeasure m := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [div_eq_mul_inv, ← integral_mul_const]
        simp_rw [← div_eq_mul_inv]
      rw [hint_eq, ← integral_finsetSum _ fun j _ ↦ hint_series j]
    rw [hswap]
    refine integral_mono (integrable_finsetSum _ fun j _ ↦ hint_series j)
      (integrable_exp_half_abs_standardizedExpWeightedSum m) fun ω ↦ ?_
    exact Real.sum_le_exp_of_nonneg (by positivity) (n - m + 1)
  calc
    |((n - m).factorial : ℝ) / nu m ^ (n - m) * (n.stirlingSecond m : ℝ) - 1 -
          ((Nat.choose (n - m) 2 : ℕ) : ℝ) * (tauSq m / nu m ^ 2)|
        = |∑ j ∈ Finset.Icc 3 (n - m),
            ((Nat.choose (n - m) j : ℕ) : ℝ) * (tau m / nu m) ^ j *
              ∫ ω, standardizedExpWeightedSum m ω ^ j ∂expProdMeasure m| := by
            rw [hpeel]
    _ ≤ r ^ 3 * ∑ j ∈ Finset.Icc 3 (n - m),
          (∫ ω, (|standardizedExpWeightedSum m ω| / 2) ^ j ∂expProdMeasure m) /
            (j.factorial : ℝ) := hsum_bd
    _ ≤ r ^ 3 * ∫ ω, Real.exp (|standardizedExpWeightedSum m ω| / 2) ∂expProdMeasure m :=
          mul_le_mul_of_nonneg_left (hIcc_le_range.trans hrange_le_exp) (pow_nonneg hr_nonneg 3)
    _ ≤ r ^ 3 * (2 * Real.exp (1 / 4)) :=
          mul_le_mul_of_nonneg_left (integral_exp_half_abs_standardizedExpWeightedSum_le m)
            (pow_nonneg hr_nonneg 3)
    _ = 2 * Real.exp (1 / 4) * (2 * (n - m : ℝ) * tau m / nu m) ^ 3 := by
          dsimp only [r]
          ring

/-- Exact evaluation for $n - m = 1$: $S(n, m) / \nu_m = 1$ when $m \ge 1$ and $n - m = 1$. -/
theorem stirlingSecond_div_nu_eq_one {m n : ℕ} (hm : 1 ≤ m) (hnm : n - m = 1) :
    (n.stirlingSecond m : ℝ) / nu m = 1 := by
  have hmn : m ≤ n := by omega
  have hsum := factorial_mul_stirlingSecond_div_nu_pow_eq_sum hm hmn
  rw [hnm] at hsum
  simp only [Nat.factorial_one, Nat.cast_one, pow_one, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, Nat.choose_zero_right, pow_zero, one_mul, integral_const,
    probReal_univ, smul_eq_mul, mul_one, Nat.choose_self, integral_standardizedExpWeightedSum,
    mul_zero, add_zero] at hsum
  simpa only [one_div, mul_comm (nu m)⁻¹, ← div_eq_mul_inv] using hsum

/-- Exact evaluation for $m = n - 1$ ($n \ge 2$): $S(n, n - 1) / \nu_{n - 1} = 1$. -/
theorem stirlingSecond_sub_one_div_nu {n : ℕ} (hn : 2 ≤ n) :
    (n.stirlingSecond (n - 1) : ℝ) / nu (n - 1) = 1 :=
  stirlingSecond_div_nu_eq_one (by omega) (by omega)

/-- Exact evaluation for $n = m + 1$ ($m \ge 1$): $S(m + 1, m) / \nu_m = 1$. -/
theorem stirlingSecond_add_one_div_nu {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1).stirlingSecond m : ℝ) / nu m = 1 :=
  stirlingSecond_div_nu_eq_one hm (by omega)

/-- Exact evaluation for $n - m = 2$:
$\frac{2}{\nu_m^2} S(n, m) = 1 + \frac{\tau_m^2}{\nu_m^2}$ when $m \ge 1$ and $n - m = 2$. -/
theorem two_div_nu_sq_mul_stirlingSecond_eq {m n : ℕ} (hm : 1 ≤ m) (hnm : n - m = 2) :
    (2 / nu m ^ 2) * (n.stirlingSecond m : ℝ) = 1 + tauSq m / nu m ^ 2 := by
  have hpeel := factorial_mul_stirlingSecond_div_nu_pow_sub_eq_sum hm (by omega : 2 ≤ n - m)
  rw [hnm] at hpeel
  simp only [Nat.factorial_two, Nat.cast_ofNat, Nat.choose_self, Nat.cast_one, one_mul,
    show Finset.Icc 3 2 = ∅ by decide, Finset.sum_empty] at hpeel
  linarith

/-- Exact evaluation for $m = n - 2$ ($n \ge 3$):
$\frac{2}{\nu_{n-2}^2} S(n, n - 2) = 1 + \frac{\tau_{n-2}^2}{\nu_{n-2}^2}$. -/
theorem two_div_nu_sq_mul_stirlingSecond_sub_two {n : ℕ} (hn : 3 ≤ n) :
    (2 / nu (n - 2) ^ 2) * (n.stirlingSecond (n - 2) : ℝ) =
      1 + tauSq (n - 2) / nu (n - 2) ^ 2 :=
  two_div_nu_sq_mul_stirlingSecond_eq (by omega) (by omega)

/-- Exact evaluation for $n = m + 2$ ($m \ge 1$):
$\frac{2}{\nu_m^2} S(m + 2, m) = 1 + \frac{\tau_m^2}{\nu_m^2}$. -/
theorem two_div_nu_sq_mul_stirlingSecond_add_two {m : ℕ} (hm : 1 ≤ m) :
    (2 / nu m ^ 2) * ((m + 2).stirlingSecond m : ℝ) = 1 + tauSq m / nu m ^ 2 :=
  two_div_nu_sq_mul_stirlingSecond_eq hm (by omega)

end NonCentralSmall

/-! ### Moments of $V_{m-1}$ and Theorem 4 -/

section NonCentralLarge

/-- Universal upper bound $S(n, m) \le \frac{m^n}{m!}$ for all $n, m \in \mathbb{N}$. -/
theorem stirlingSecond_le_pow_div_factorial (n m : ℕ) :
    (n.stirlingSecond m : ℝ) ≤ (m : ℝ) ^ n / (m.factorial : ℝ) := by
  rcases lt_or_ge n m with hlt | hmn
  · rw [Nat.stirlingSecond_eq_zero_of_lt hlt, Nat.cast_zero]
    positivity
  · rcases lt_or_ge m 2 with hm2 | hm2
    · interval_cases m
      · cases n <;> simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
        simp [Nat.stirlingSecond_one_right]
    · rw [stirlingSecond_eq_prob_le hm2 hmn]
      calc
        ((m : ℝ) ^ n / (m.factorial : ℝ)) *
            (adellVProdMeasure m).real {ω | geomSum ω ≤ n - m}
            ≤ ((m : ℝ) ^ n / (m.factorial : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)
        _ = (m : ℝ) ^ n / (m.factorial : ℝ) := mul_one _

private lemma rev_fin_sub_succ_add_one {m : ℕ} (hm : 1 ≤ m) (j : Fin (m - 1)) :
    (m : ℝ) - (((Fin.revPerm j : ℕ) : ℝ) + 1) = ((j : ℕ) + 1 : ℝ) := by
  have hj : (j : ℕ) < m - 1 := j.isLt
  change (m : ℝ) - (((Fin.rev j : ℕ) : ℝ) + 1) = ((j : ℕ) + 1 : ℝ)
  rw [Fin.val_rev]
  have h1 : (m - 1 - ((j : ℕ) + 1) : ℕ) + 1 = m - 1 - (j : ℕ) := by omega
  have h2 : m - (m - 1 - (j : ℕ)) = (j : ℕ) + 1 := by omega
  have hc1 : (((m - 1 - ((j : ℕ) + 1) : ℕ) : ℝ) + 1) = ((m - 1 - (j : ℕ) : ℕ) : ℝ) := by
    exact_mod_cast h1
  rw [hc1, ← Nat.cast_sub (by omega : m - 1 - (j : ℕ) ≤ m), h2]
  push_cast
  ring

private lemma sum_fin_harmonic_inv {m : ℕ} (hm : 1 ≤ m) :
    (∑ j : Fin (m - 1), (1 : ℝ) / ((m : ℝ) - ((j : ℕ) + 1 : ℝ))) = (harmonic (m - 1) : ℝ) := by
  have hrev :
      (∑ j : Fin (m - 1), (1 : ℝ) / ((m : ℝ) - ((j : ℕ) + 1 : ℝ))) =
        ∑ j : Fin (m - 1), (1 : ℝ) / ((j : ℕ) + 1 : ℝ) := by
    refine (Equiv.sum_comp Fin.revPerm (fun j : Fin (m - 1) ↦
      (1 : ℝ) / ((m : ℝ) - ((j : ℕ) + 1 : ℝ)))).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rev_fin_sub_succ_add_one hm j]
  rw [hrev, Fin.sum_univ_eq_sum_range (fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)), harmonic]
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

private lemma sum_fin_genHarmonic_two {m : ℕ} (hm : 1 ≤ m) :
    (∑ j : Fin (m - 1), (1 : ℝ) / ((m : ℝ) - ((j : ℕ) + 1 : ℝ)) ^ 2) =
      Harmonic.genHarmonic (m - 1) 2 := by
  have hrev :
      (∑ j : Fin (m - 1), (1 : ℝ) / ((m : ℝ) - ((j : ℕ) + 1 : ℝ)) ^ 2) =
        ∑ j : Fin (m - 1), (1 : ℝ) / ((j : ℕ) + 1 : ℝ) ^ 2 := by
    refine (Equiv.sum_comp Fin.revPerm (fun j : Fin (m - 1) ↦
      (1 : ℝ) / ((m : ℝ) - ((j : ℕ) + 1 : ℝ)) ^ 2)).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rev_fin_sub_succ_add_one hm j]
  have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [hrev, Fin.sum_univ_eq_sum_range (fun k ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2), h2,
    Harmonic.genHarmonic_natCast_eq_sum_range]

/-- Expectation $\mathbb{E}[V_{m-1}] = m H_{m-1} - m + 1$ for $m \ge 1$. -/
theorem integral_cast_adellVProdMeasure {m : ℕ} (hm : 1 ≤ m) :
    ∫ ω, (geomSum ω : ℝ) ∂adellVProdMeasure m =
      (m : ℝ) * (harmonic (m - 1) : ℝ) - (m : ℝ) + 1 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [adellVProdMeasure_def, integral_cast_geomSum (adellVQ_mem_Ico m)]
  have hterm (j : Fin (m - 1)) :
      adellVQ m j / (1 - adellVQ m j) =
        (m : ℝ) * ((1 : ℝ) / ((m : ℝ) - ((j : ℕ) + 1 : ℝ))) - 1 := by
    have hdiff_ne : (m : ℝ) - ((j : ℕ) + 1 : ℝ) ≠ 0 := by
      have hj : (j : ℕ) + 1 < m := by omega
      have hj_lt : ((j : ℕ) + 1 : ℝ) < (m : ℝ) := by exact_mod_cast hj
      linarith
    rw [adellVQ_def]
    field_simp [hm_ne, hdiff_ne]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_fin_harmonic_inv hm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hm, Nat.cast_one]
  ring

/-- Expectation $\mathbb{E}[V_{m-1}] = m H_m - m$ for all $m \in \mathbb{N}$. -/
theorem integral_cast_adellVProdMeasure_eq (m : ℕ) :
    ∫ ω, (geomSum ω : ℝ) ∂adellVProdMeasure m = (m : ℝ) * (harmonic m : ℝ) - (m : ℝ) := by
  rcases m with _ | k
  · simp
  · rw [integral_cast_adellVProdMeasure (Nat.le_add_left 1 k), Nat.add_sub_cancel,
      harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_add, mul_inv_cancel₀ hk1_ne]
    ring

/-- Variance identity $\mathrm{Var}(V_{m-1}) = m^2 H_{m, 2} - m H_m$ for all $m \in \mathbb{N}$. -/
theorem variance_cast_adellVProdMeasure (m : ℕ) :
    variance (fun ω : Fin (m - 1) → ℕ ↦ (geomSum ω : ℝ)) (adellVProdMeasure m) =
      (m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - (m : ℝ) * (harmonic m : ℝ) := by
  rcases m with _ | k
  · have hzero : (fun ω : Fin (0 - 1) → ℕ ↦ (geomSum ω : ℝ)) = 0 := by
      ext ω
      simp
    rw [hzero, variance_zero]
    simp
  · have hm_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [adellVProdMeasure_def, variance_cast_geomSum (adellVQ_mem_Ico (k + 1))]
    have hterm (j : Fin (k + 1 - 1)) :
        adellVQ (k + 1) j / (1 - adellVQ (k + 1) j) ^ 2 =
          ((k + 1 : ℕ) : ℝ) ^ 2 *
              ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) - ((j : ℕ) + 1 : ℝ)) ^ 2) -
            ((k + 1 : ℕ) : ℝ) * ((1 : ℝ) / (((k + 1 : ℕ) : ℝ) - ((j : ℕ) + 1 : ℝ))) := by
      have hdiff_ne : ((k + 1 : ℕ) : ℝ) - ((j : ℕ) + 1 : ℝ) ≠ 0 := by
        have hj : (j : ℕ) + 1 < k + 1 := by omega
        have hj_lt : ((j : ℕ) + 1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hj
        linarith
      rw [adellVQ_def]
      field_simp [hm_ne, hdiff_ne]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_fin_genHarmonic_two (Nat.le_add_left 1 k), sum_fin_harmonic_inv (Nat.le_add_left 1 k),
      Nat.add_sub_cancel]
    have h2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
    rw [Harmonic.genHarmonic_succ k 2, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, h2, Real.rpow_neg (by positivity), Real.rpow_natCast]
    field_simp [hm_ne]
    ring

/-- Upper tail Chebyshev bound
$\mathbb{P}(V_{m-1} \ge n - m + 1) \le \frac{m^2 H_{m,2} - m H_m}{(n - m H_m + 1)^2}$
for $m \ge 2$ and $n \ge m H_m$. -/
theorem adellVProdMeasure_real_geomSum_ge_le {m n : ℕ} (hm : 2 ≤ m)
    (hn : (m : ℝ) * (harmonic m : ℝ) ≤ (n : ℝ)) :
    (adellVProdMeasure m).real {ω | n - m + 1 ≤ geomSum ω} ≤
      ((m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - (m : ℝ) * (harmonic m : ℝ)) /
        ((n : ℝ) - (m : ℝ) * (harmonic m : ℝ) + 1) ^ 2 := by
  have h1_lt_hm : (1 : ℝ) < (harmonic m : ℝ) := by
    rw [← Harmonic.genHarmonic_one]
    have h2 : (3 / 2 : ℝ) = Harmonic.genHarmonic 2 1 := by
      rw [Harmonic.genHarmonic_one, harmonic_succ, harmonic_succ, harmonic_zero]
      norm_num
    have hle := Harmonic.genHarmonic_mono_left hm 1
    linarith
  have hm_lt_n : (m : ℝ) < (n : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    nlinarith
  have hmn : m ≤ n := by
    exact_mod_cast hm_lt_n.le
  let X : (Fin (m - 1) → ℕ) → ℝ := fun ω ↦ (geomSum ω : ℝ)
  have hX_mem : MemLp X 2 (adellVProdMeasure m) := by
    rw [adellVProdMeasure_def]
    exact memLp_cast_geomSum (adellVQ m) 2
  set c : ℝ := (n : ℝ) - (m : ℝ) * (harmonic m : ℝ) + 1
  have hc_pos : 0 < c := by
    dsimp only [c]
    linarith
  have hEX : (adellVProdMeasure m)[X] = (m : ℝ) * (harmonic m : ℝ) - (m : ℝ) :=
    integral_cast_adellVProdMeasure_eq m
  have hsub :
      {ω : Fin (m - 1) → ℕ | n - m + 1 ≤ geomSum ω} ⊆
        {ω : Fin (m - 1) → ℕ | c ≤ |X ω - (adellVProdMeasure m)[X]|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hω_real : ((n - m : ℕ) : ℝ) + 1 ≤ X ω := by
      dsimp only [X]
      exact_mod_cast hω
    rw [Nat.cast_sub hmn] at hω_real
    have hc_le : c ≤ X ω - (adellVProdMeasure m)[X] := by
      rw [hEX]
      dsimp only [c]
      linarith
    exact hc_le.trans (le_abs_self _)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hX_mem hc_pos
  have hcheb_real :
      (adellVProdMeasure m).real {ω | c ≤ |X ω - (adellVProdMeasure m)[X]|} ≤
        variance X (adellVProdMeasure m) / c ^ 2 := by
    have hvar_nonneg : 0 ≤ variance X (adellVProdMeasure m) / c ^ 2 :=
      div_nonneg (variance_nonneg _ _) (sq_nonneg _)
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hvar_nonneg hcheb
  calc
    (adellVProdMeasure m).real {ω | n - m + 1 ≤ geomSum ω}
        ≤ (adellVProdMeasure m).real {ω | c ≤ |X ω - (adellVProdMeasure m)[X]|} :=
      measureReal_mono hsub
    _ ≤ variance X (adellVProdMeasure m) / c ^ 2 := hcheb_real
    _ = ((m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - (m : ℝ) * (harmonic m : ℝ)) /
          ((n : ℝ) - (m : ℝ) * (harmonic m : ℝ) + 1) ^ 2 := by
      rw [variance_cast_adellVProdMeasure]

/-- Non-central estimate for small $m$: for $m \ge 2$ and $n \ge m H_m$,
$$\frac{m^n}{m!} \left(1 - \frac{m^2 H_{m,2} - m H_m}{(n - m H_m + 1)^2}\right) \le S(n, m)
  \le \frac{m^n}{m!}.$$ -/
theorem stirlingSecond_noncentral_large_estimate {m n : ℕ} (hm : 2 ≤ m)
    (hn : (m : ℝ) * (harmonic m : ℝ) ≤ (n : ℝ)) :
    ((m : ℝ) ^ n / (m.factorial : ℝ)) *
        (1 - ((m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - (m : ℝ) * (harmonic m : ℝ)) /
          ((n : ℝ) - (m : ℝ) * (harmonic m : ℝ) + 1) ^ 2) ≤
      (n.stirlingSecond m : ℝ) ∧
    (n.stirlingSecond m : ℝ) ≤ (m : ℝ) ^ n / (m.factorial : ℝ) := by
  have h1_lt_hm : (1 : ℝ) < (harmonic m : ℝ) := by
    rw [← Harmonic.genHarmonic_one]
    have h2 : (3 / 2 : ℝ) = Harmonic.genHarmonic 2 1 := by
      rw [Harmonic.genHarmonic_one, harmonic_succ, harmonic_succ, harmonic_zero]
      norm_num
    have hle := Harmonic.genHarmonic_mono_left hm 1
    linarith
  have hm_lt_n : (m : ℝ) < (n : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    nlinarith
  have hmn : m ≤ n := by exact_mod_cast hm_lt_n.le
  refine ⟨?_, stirlingSecond_le_pow_div_factorial n m⟩
  rw [stirlingSecond_eq_prob_le hm hmn]
  have hcompl_eq :
      {ω : Fin (m - 1) → ℕ | geomSum ω ≤ n - m}ᶜ =
        {ω : Fin (m - 1) → ℕ | n - m + 1 ≤ geomSum ω} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    omega
  have hprob_eq :
      (adellVProdMeasure m).real {ω | geomSum ω ≤ n - m} =
        1 - (adellVProdMeasure m).real {ω | n - m + 1 ≤ geomSum ω} := by
    have h1 := probReal_compl_eq_one_sub (μ := adellVProdMeasure m)
      (s := {ω : Fin (m - 1) → ℕ | geomSum ω ≤ n - m}) MeasurableSet.of_discrete
    rw [hcompl_eq] at h1
    linarith
  have hprob_ge :
      1 - ((m : ℝ) ^ 2 * Harmonic.genHarmonic m 2 - (m : ℝ) * (harmonic m : ℝ)) /
          ((n : ℝ) - (m : ℝ) * (harmonic m : ℝ) + 1) ^ 2 ≤
        (adellVProdMeasure m).real {ω | geomSum ω ≤ n - m} := by
    rw [hprob_eq]
    linarith [adellVProdMeasure_real_geomSum_ge_le hm hn]
  exact mul_le_mul_of_nonneg_left hprob_ge (by positivity)

end NonCentralLarge

end

end Papers.arxiv_2407_08246
