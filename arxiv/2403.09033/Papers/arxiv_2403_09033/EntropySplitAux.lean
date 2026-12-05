module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Du Trinh, Nengkun Yu, "Adaptivity is
   not helpful for Pauli channel learning", arXiv:2403.09033, https://arxiv.org/abs/2403.09033,
   DOI: https://doi.org/10.22331/q-2025-09-24-1864. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09033.BinomialEstimators
public import Papers.arxiv_2403_09033.Defs
public import Papers.arxiv_2403_09033.EntropyBase
public import Papers.arxiv_2403_09033.PolynomialApprox
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.IID.Occurrence
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sublinear Entropy Estimation (`O(k / (ε² log k))` Upper Bound for All `ε ∈ (0, 1)`)

This module proves the entropy upper bound of Lemma 6 (`main.tex:605-610`) from Trinh and Yu
(`arXiv:2403.09033`):

## Main definitions

- `entropySmoothRamp`: Piecewise-linear ramp `max 0 (min 1 (2 - 2 * u / τ))` interpolating smoothly
  between `1` on `u ≤ τ / 2` and `0` on `u ≥ τ`.
- `entropySplitNat`: Sample-split smooth-ramp Chebyshev–falling-factorial natural-logarithm entropy
  estimator on paired independent samples `(x₁, x₂ : Fin M → Fin k)`.
- `entropyEstimator`: Universal `ε`-independent base-2 entropy estimator on `N` samples switching
  at `ε_eff = √(γ k / (N log k)) < k^{-1/4}` between `medianPluginEntropy` (Regime A) and
  `entropySplitNat / log 2` on the first `2 * (N / 2)` samples (Regime B).

## Main results

- `lemma6_entropy_upper`: For `k ≥ 2 ^ 400`, `α = 1 / 8`, `γ = 2 ^ 31`, and every `ε ∈ (0, 1)`,
  using `N = ⌈(γ / ε²) * (k / log k)⌉` samples, `entropyEstimator k N` estimates `shannonEntropy P`
  to within additive error `< ε` with failure probability at most `exp (-k ^ α)`.
-/

open scoped BigOperators Polynomial
open Cslib.Probability Cslib.Probability.PMF

namespace Papers.arxiv_2403_09033

public section

/-! ### Part 1: Elementary helpers, Lipschitz bound on `negMulLog`, and binomial shift -/

theorem half_le_log_two_ent : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma thirtyFive_le_exp_four : (35 : ℝ) ≤ Real.exp 4 := by
  have he : (2.7 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  calc (35 : ℝ) ≤ (2.7 : ℝ) ^ 4 := by norm_num
    _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4

theorem log_le_mul_rpow_ent {x a : ℝ} (hx : 1 ≤ x) (ha : 0 < a) :
    Real.log x ≤ a * x ^ (1 / a) := by
  have hx0 : 0 < x := by linarith
  have hu : 0 < x ^ (1 / a) := Real.rpow_pos_of_pos hx0 _
  have hlog : Real.log (x ^ (1 / a)) = (1 / a) * Real.log x := Real.log_rpow hx0 _
  have hle : (1 / a) * Real.log x ≤ x ^ (1 / a) := by linarith [Real.log_le_sub_one_of_pos hu]
  have hmul := mul_le_mul_of_nonneg_left hle ha.le
  rwa [← mul_assoc, mul_one_div_cancel ha.ne', one_mul] at hmul

theorem rpow_ge_of_pow_two_le_ent {k m n : ℕ} {r : ℝ}
    (hk : 2 ^ m ≤ k) (hr : 0 ≤ r) (hmn : (n : ℝ) ≤ (m : ℝ) * r) :
    (2 : ℝ) ^ n ≤ (k : ℝ) ^ r := by
  have hk_r : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hk
  calc (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * r) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmn
    _ = ((2 : ℝ) ^ (m : ℝ)) ^ r := Real.rpow_mul (by norm_num) (m : ℝ) r
    _ = ((2 : ℝ) ^ m) ^ r := by rw [Real.rpow_natCast]
    _ ≤ (k : ℝ) ^ r := Real.rpow_le_rpow (by positivity) hk_r hr

theorem two_mul_exp_neg_add_one_le_ent (x : ℝ) :
    2 * Real.exp (-(x + 1)) ≤ Real.exp (-x) := by
  rw [show -(x + 1) = -x + -1 by ring, Real.exp_add, Real.exp_neg 1]
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hinv : 2 * (Real.exp 1)⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (Real.exp_pos 1)]; linarith
  nlinarith [Real.exp_pos (-x)]

theorem sum_iid_indicator_eq_toOuterMeasure_ent {α : Type*} [Fintype α] {N : ℕ}
    (P : PMF α) (A : (Fin N → α) → Prop) [DecidablePred A] :
    ∑ x : Fin N → α, (iid P N x).toReal * (if A x then (1 : ℝ) else 0) =
      ((iid P N).toOuterMeasure {x | A x}).toReal := by
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun x _ => by
    by_cases hx : A x
    · rw [Set.indicator_of_mem hx]; exact PMF.apply_ne_top _ _
    · rw [Set.indicator_of_notMem hx]; exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : A x <;> simp [Set.indicator, hx]

private lemma negMulLog_nonneg_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ Real.negMulLog t ∧ Real.negMulLog t ≤ 1 := by
  rw [Real.negMulLog]
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · simp
  · constructor
    · rw [neg_mul]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht0 (Real.log_nonpos ht0 ht1))
    · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr htp)
      rw [Real.log_inv] at h
      have hmul := mul_le_mul_of_nonneg_left h htp.le
      have halg : t * (t⁻¹ - 1) = 1 - t := by field_simp [htp.ne']
      linarith

private lemma negMulLog_le_of_le {t u : ℝ} (ht0 : 0 ≤ t) (htu : t ≤ u) (hu : u ≤ 1 / 3) :
    Real.negMulLog t ≤ Real.negMulLog u := by
  rw [Real.negMulLog, Real.negMulLog]
  rcases eq_or_lt_of_le ht0 with rfl | htp
  · simp only [neg_zero, zero_mul]
    rw [neg_mul, neg_nonneg]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
  · have hup : 0 < u := by linarith
    have hlog_u : Real.log u ≤ -1 := by
      have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      have hu_inv : u ≤ (Real.exp 1)⁻¹ := hu.trans (by
        rw [one_div]; exact inv_anti₀ (Real.exp_pos 1) he3)
      calc Real.log u ≤ Real.log ((Real.exp 1)⁻¹) := Real.log_le_log hup hu_inv
        _ = -1 := by rw [Real.log_inv, Real.log_exp]
    have h1 : Real.log (u / t) ≤ u / t - 1 := Real.log_le_sub_one_of_pos (div_pos hup htp)
    rw [Real.log_div hup.ne' htp.ne'] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 htp.le
    have hcancel : t * (u / t - 1) = u - t := by field_simp [htp.ne']
    have hstep : t * Real.log u - t * Real.log t ≤ u - t := by linarith
    nlinarith

/-- Uniform step bound on `Real.negMulLog` for increment `δ = 1 / N` on `[0, 1]`:
`|Real.negMulLog (t + δ) - Real.negMulLog t| ≤ δ * (Real.log N + 1)`. -/
private lemma abs_negMulLog_add_sub_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t + 1 / (N : ℝ) ≤ 1) :
    |Real.negMulLog (t + 1 / (N : ℝ)) - Real.negMulLog t| ≤
      (1 / (N : ℝ)) * (Real.log (N : ℝ) + 1) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set δ : ℝ := 1 / (N : ℝ)
  have hδ_pos : 0 < δ := by positivity
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  rw [abs_le, Real.negMulLog, Real.negMulLog]
  constructor
  · -- Lower bound: `-(t + δ) log (t + δ) - (-t log t) ≥ -δ * (log N + 1)`, i.e.
    -- `(t + δ) log (t + δ) - t log t ≤ δ`.
    rcases eq_or_lt_of_le ht0 with rfl | htp
    · simp only [zero_add, neg_zero, zero_mul, sub_zero]
      have hnonneg : 0 ≤ -(δ * Real.log δ) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hδ_pos.le
          (Real.log_nonpos hδ_pos.le (by linarith)))
      linarith [mul_nonneg hδ_pos.le (by linarith : 0 ≤ Real.log (N : ℝ) + 1)]
    · have h1 : Real.log ((t + δ) / t) ≤ (t + δ) / t - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith) htp)
      rw [Real.log_div (by linarith) htp.ne'] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 htp.le
      have hcancel : t * ((t + δ) / t - 1) = δ := by field_simp [htp.ne']; ring
      have hlog_np : Real.log (t + δ) ≤ 0 := Real.log_nonpos (by linarith) ht1
      have hstep : (t + δ) * Real.log (t + δ) - t * Real.log t ≤ δ := by nlinarith
      nlinarith
  · -- Upper bound: `-(t + δ) log (t + δ) + t log t ≤ δ * (log N + 1)`.
    rcases eq_or_lt_of_le ht0 with rfl | htp
    · simp only [zero_add, neg_zero, zero_mul, sub_zero]
      have hlogδ : Real.log δ = -Real.log (N : ℝ) := by
        dsimp only [δ]; rw [one_div, Real.log_inv]
      rw [hlogδ]; nlinarith
    · have hlt : Real.log t ≤ Real.log (t + δ) := Real.log_le_log htp (by linarith)
      have hlog_ge : -Real.log (N : ℝ) ≤ Real.log (t + δ) := by
        have hδ_le : δ ≤ t + δ := by linarith
        calc -Real.log (N : ℝ) = Real.log δ := by dsimp only [δ]; rw [one_div, Real.log_inv]
          _ ≤ Real.log (t + δ) := Real.log_le_log hδ_pos hδ_le
      nlinarith

/-- Exact bias bound for empirical `negMulLog (r / N)` under `r ~ Bin(N, p)`:
`0 ≤ negMulLog p - E[negMulLog (r / N)] ≤ 1 / N`. -/
private lemma binomialProb_negMulLog_bias {N : ℕ} (hN : 1 ≤ N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ Real.negMulLog p -
        ∑ r ∈ Finset.range (N + 1), binomialProb N r p * Real.negMulLog ((r : ℝ) / (N : ℝ)) ∧
      Real.negMulLog p -
        ∑ r ∈ Finset.range (N + 1), binomialProb N r p * Real.negMulLog ((r : ℝ) / (N : ℝ)) ≤
        1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have hsum0 : ∑ r ∈ Finset.range (N + 1),
        binomialProb N r 0 * Real.negMulLog ((r : ℝ) / (N : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp [Real.negMulLog]
      · simp [binomialProb_of_prob_zero N hr]
    rw [hsum0, Real.negMulLog_zero, sub_zero]
    exact ⟨le_rfl, by positivity⟩
  · have hmean : ∑ r ∈ Finset.range (N + 1), binomialProb N r p * ((r : ℝ) / (N : ℝ) - p) = 0 := by
      have h1 : ∀ r : ℕ, binomialProb N r p * ((r : ℝ) / (N : ℝ) - p) =
          (1 / (N : ℝ)) * (binomialProb N r p * (r : ℝ)) - p * binomialProb N r p := fun r => by
        ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, binomialProb_mean,
        sum_binomialProb_eq_one]
      field_simp [hN_pos.ne']; ring
    have hvar : ∑ r ∈ Finset.range (N + 1),
        binomialProb N r p * (((r : ℝ) / (N : ℝ) - p) ^ 2 / p) = (1 - p) / (N : ℝ) := by
      have hdesc2 : ∀ n : ℕ, (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := fun n => by
        rcases n with _ | n
        · simp
        · rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast; ring
      have h2 := binomialProb_sum_descFactorial N 2 p
      simp_rw [hdesc2] at h2
      have hcent : ∑ r ∈ Finset.range (N + 1), binomialProb N r p * ((r : ℝ) - (N : ℝ) * p) ^ 2 =
          (N : ℝ) * p * (1 - p) := by
        have hsq : ∑ r ∈ Finset.range (N + 1), binomialProb N r p * ((r : ℝ) - (N : ℝ) * p) ^ 2 =
            (∑ r ∈ Finset.range (N + 1), binomialProb N r p * ((r : ℝ) * ((r : ℝ) - 1))) +
              (1 - 2 * (N : ℝ) * p) * (∑ r ∈ Finset.range (N + 1), binomialProb N r p * (r : ℝ)) +
              ((N : ℝ) * p) ^ 2 * (∑ r ∈ Finset.range (N + 1), binomialProb N r p) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => by ring
        rw [hsq, h2, binomialProb_mean, sum_binomialProb_eq_one]; ring
      have hscale : ∀ r : ℕ, binomialProb N r p * (((r : ℝ) / (N : ℝ) - p) ^ 2 / p) =
          (1 / ((N : ℝ) ^ 2 * p)) * (binomialProb N r p * ((r : ℝ) - (N : ℝ) * p) ^ 2) :=
        fun r => by field_simp [hN_pos.ne', hp_pos.ne']
      simp_rw [hscale, ← Finset.mul_sum, hcent]
      field_simp [hN_pos.ne', hp_pos.ne']
    have hdiff_eq : Real.negMulLog p -
        ∑ r ∈ Finset.range (N + 1), binomialProb N r p * Real.negMulLog ((r : ℝ) / (N : ℝ)) =
        ∑ r ∈ Finset.range (N + 1), binomialProb N r p *
          (((r : ℝ) / (N : ℝ)) * Real.log (((r : ℝ) / (N : ℝ)) / p) +
            ((r : ℝ) / (N : ℝ) - p) * Real.log p) := by
      have hpt : ∀ r : ℕ, ((r : ℝ) / (N : ℝ)) * Real.log (((r : ℝ) / (N : ℝ)) / p) +
            ((r : ℝ) / (N : ℝ) - p) * Real.log p =
          Real.negMulLog p - Real.negMulLog ((r : ℝ) / (N : ℝ)) := fun r => by
        rw [Real.negMulLog, Real.negMulLog]
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp
        · rw [Real.log_div (div_pos (Nat.cast_pos.mpr hr) hN_pos).ne' hp_pos.ne']; ring
      simp_rw [hpt, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_binomialProb_eq_one,
        one_mul]
    rw [hdiff_eq]
    have hkl_split : ∑ r ∈ Finset.range (N + 1), binomialProb N r p *
          (((r : ℝ) / (N : ℝ)) * Real.log (((r : ℝ) / (N : ℝ)) / p) +
            ((r : ℝ) / (N : ℝ) - p) * Real.log p) =
        ∑ r ∈ Finset.range (N + 1), binomialProb N r p *
          (((r : ℝ) / (N : ℝ)) * Real.log (((r : ℝ) / (N : ℝ)) / p)) := by
      have hpt : ∀ r, binomialProb N r p *
            (((r : ℝ) / (N : ℝ)) * Real.log (((r : ℝ) / (N : ℝ)) / p) +
              ((r : ℝ) / (N : ℝ) - p) * Real.log p) =
          binomialProb N r p * (((r : ℝ) / (N : ℝ)) * Real.log (((r : ℝ) / (N : ℝ)) / p)) +
            Real.log p * (binomialProb N r p * ((r : ℝ) / (N : ℝ) - p)) := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hmean, mul_zero, add_zero]
    rw [hkl_split]
    constructor
    · have hlb : ∀ r : ℕ, (r : ℝ) / (N : ℝ) - p ≤
          ((r : ℝ) / (N : ℝ)) * Real.log (((r : ℝ) / (N : ℝ)) / p) := fun r => by
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp; linarith
        · have hq : 0 < (r : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hr) hN_pos
          have h1 := Real.log_le_sub_one_of_pos (div_pos hp_pos hq)
          rw [show Real.log (((r : ℝ) / (N : ℝ)) / p) = -Real.log (p / ((r : ℝ) / (N : ℝ))) by
            rw [← Real.log_inv, inv_div]]
          have hmul := mul_le_mul_of_nonneg_left (neg_le_neg h1) hq.le
          have hc : ((r : ℝ) / (N : ℝ)) * -(p / ((r : ℝ) / (N : ℝ)) - 1) =
              (r : ℝ) / (N : ℝ) - p := by field_simp [hq.ne']; ring
          linarith
      calc (0 : ℝ) = ∑ r ∈ Finset.range (N + 1), binomialProb N r p * ((r : ℝ) / (N : ℝ) - p) :=
            hmean.symm
        _ ≤ _ := Finset.sum_le_sum fun r _ =>
            mul_le_mul_of_nonneg_left (hlb r) (binomialProb_nonneg N r hp0 hp1)
    · have hub : ∀ r : ℕ, ((r : ℝ) / (N : ℝ)) * Real.log (((r : ℝ) / (N : ℝ)) / p) ≤
          (((r : ℝ) / (N : ℝ) - p) ^ 2 / p) + ((r : ℝ) / (N : ℝ) - p) := fun r => by
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp only [Nat.cast_zero, zero_div, zero_mul, zero_sub, neg_sq]
          rw [sq, mul_div_cancel_right₀ _ hp_pos.ne', add_neg_cancel]
        · have hq : 0 < (r : ℝ) / (N : ℝ) := div_pos (Nat.cast_pos.mpr hr) hN_pos
          have h1 := Real.log_le_sub_one_of_pos (div_pos hq hp_pos)
          have hmul := mul_le_mul_of_nonneg_left h1 hq.le
          have hc : ((r : ℝ) / (N : ℝ)) * (((r : ℝ) / (N : ℝ)) / p - 1) =
              (((r : ℝ) / (N : ℝ) - p) ^ 2 / p) + ((r : ℝ) / (N : ℝ) - p) := by
            field_simp [hp_pos.ne']; ring
          linarith
      calc ∑ r ∈ Finset.range (N + 1), binomialProb N r p *
              (((r : ℝ) / (N : ℝ)) * Real.log (((r : ℝ) / (N : ℝ)) / p))
          ≤ ∑ r ∈ Finset.range (N + 1), binomialProb N r p *
              ((((r : ℝ) / (N : ℝ) - p) ^ 2 / p) + ((r : ℝ) / (N : ℝ) - p)) :=
            Finset.sum_le_sum fun r _ =>
              mul_le_mul_of_nonneg_left (hub r) (binomialProb_nonneg N r hp0 hp1)
        _ = (1 - p) / (N : ℝ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, hvar, hmean, add_zero]
        _ ≤ 1 / (N : ℝ) := div_le_div_of_nonneg_right (by linarith) hN_pos.le

/-! ### Part 2: Smooth-ramp sample-split polynomial estimator and universal `entropyEstimator` -/

/-- Piecewise-linear smooth ramp `max 0 (min 1 (2 - 2 * u / τ))`: equals `1` for `u ≤ τ / 2`,
`0` for `u ≥ τ`, takes values in `[0, 1]`, and is `(2 / τ)`-Lipschitz. -/
noncomputable def entropySmoothRamp (τ u : ℝ) : ℝ :=
  max 0 (min 1 (2 - 2 * u / τ))

theorem entropySmoothRamp_bounds (τ u : ℝ) :
    0 ≤ entropySmoothRamp τ u ∧ entropySmoothRamp τ u ≤ 1 := by
  unfold entropySmoothRamp
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem entropySmoothRamp_eq_one {τ u : ℝ} (hτ : 0 < τ) (hu : u ≤ τ / 2) :
    entropySmoothRamp τ u = 1 := by
  unfold entropySmoothRamp
  have h1 : 1 ≤ 2 - 2 * u / τ := by
    have : 2 * u / τ ≤ 1 := (div_le_one hτ).mpr (by linarith)
    linarith
  rw [min_eq_left h1, max_eq_right (by norm_num)]

theorem entropySmoothRamp_eq_zero {τ u : ℝ} (hτ : 0 < τ) (hu : τ ≤ u) :
    entropySmoothRamp τ u = 0 := by
  unfold entropySmoothRamp
  have h0 : 2 - 2 * u / τ ≤ 0 := by
    have : 1 ≤ u / τ := (one_le_div hτ).mpr hu
    have : 2 * u / τ = 2 * (u / τ) := by ring
    linarith
  rw [min_eq_right (by linarith), max_eq_left h0]

theorem abs_entropySmoothRamp_sub_le {τ u v : ℝ} (hτ : 0 < τ) :
    |entropySmoothRamp τ u - entropySmoothRamp τ v| ≤ (2 / τ) * |u - v| := by
  unfold entropySmoothRamp
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b => by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := fun a b => by
    rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
    · rw [min_eq_right ha, min_eq_right hb]
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  refine (hmax _ _).trans ((hmin _ _).trans ?_)
  have hdiff : (2 - 2 * u / τ) - (2 - 2 * v / τ) = -(2 / τ) * (u - v) := by ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity)]

/-- Shifted Chebyshev polynomial for `u * log u` on `[0, 1]` vanishing at `u = 0`. -/
noncomputable def xLogXPolyZero (L : ℕ) : ℝ[X] :=
  xLogXPoly L - Polynomial.C ((xLogXPoly L).eval 0)

private lemma xLogXPolyZero_natDegree_le {L : ℕ} (hL : 1 ≤ L) :
    (xLogXPolyZero L).natDegree ≤ L :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le (xLogXPoly_natDegree_le hL) (by simp))

private lemma xLogXPolyZero_coeff_zero (L : ℕ) : (xLogXPolyZero L).coeff 0 = 0 := by
  simp [xLogXPolyZero, Polynomial.coeff_zero_eq_eval_zero]

private lemma abs_xLogX_sub_zero_eval_le {L : ℕ} (hL : 1 ≤ L) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |u * Real.log u - (xLogXPolyZero L).eval u| ≤ 1 / (L : ℝ) ^ 2 := by
  have h1 := abs_xLogX_sub_eval_le hL hu0 hu1
  have h0 := abs_xLogX_sub_eval_le hL (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1)
  simp only [zero_mul, zero_sub, abs_neg] at h0
  rw [xLogXPolyZero, Polynomial.eval_sub, Polynomial.eval_C]
  have htri := abs_add_le (u * Real.log u - (xLogXPoly L).eval u) ((xLogXPoly L).eval 0)
  have heq : u * Real.log u - ((xLogXPoly L).eval u - (xLogXPoly L).eval 0) =
      (u * Real.log u - (xLogXPoly L).eval u) + (xLogXPoly L).eval 0 := by ring
  have hsum : 1 / (2 * (L : ℝ) ^ 2) + 1 / (2 * (L : ℝ) ^ 2) = 1 / (L : ℝ) ^ 2 := by ring
  rw [heq]; linarith

private lemma polyNorm_xLogXPolyZero_le {L : ℕ} (hL : 1 ≤ L) {R : ℝ} (hR : 1 ≤ R) :
    polyNorm (xLogXPolyZero L) R ≤ 4 * (4 * R + 3) ^ L := by
  have hR0 : 0 ≤ R := by linarith
  have h0 := abs_xLogX_sub_eval_le hL (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1)
  simp only [zero_mul, zero_sub, abs_neg] at h0
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h0le : |(xLogXPoly L).eval 0| ≤ 1 := h0.trans (by
    rw [div_le_one (by positivity)]; nlinarith)
  have h1pow : (1 : ℝ) ≤ (4 * R + 3) ^ L := one_le_pow₀ (by linarith)
  calc polyNorm (xLogXPolyZero L) R
      ≤ polyNorm (xLogXPoly L) R + polyNorm (Polynomial.C ((xLogXPoly L).eval 0)) R :=
        polyNorm_sub_le _ _ hR0
    _ = polyNorm (xLogXPoly L) R + |(xLogXPoly L).eval 0| := by rw [polyNorm_C]
    _ ≤ 3 * (4 * R + 3) ^ L + 1 := add_le_add (polyNorm_xLogXPoly_le hL hR) h0le
    _ ≤ 4 * (4 * R + 3) ^ L := by linarith

/-- Per-symbol polynomial natural-entropy contribution on sample count `r₂` out of `M` trials
with scale `b` and degree `L`. -/
noncomputable def entropyPolySym (M L : ℕ) (b : ℝ) (r₂ : ℕ) : ℝ :=
  -(b * (∑ j ∈ Finset.range (L + 1),
      ((xLogXPolyZero L).coeff j / b ^ j) * fallingEst M j r₂) +
    Real.log b * ((r₂ : ℝ) / (M : ℝ)))

/-- Per-symbol smooth-ramp sample-split natural-entropy term on counts `(r₁, r₂)`. -/
noncomputable def entropySplitSym (M L : ℕ) (b : ℝ) (r₁ r₂ : ℕ) : ℝ :=
  if r₂ ≤ Nat.floor (4 * (M : ℝ) * b) then
    entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ)) * entropyPolySym M L b r₂ +
      (1 - entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ))) * Real.negMulLog ((r₂ : ℝ) / (M : ℝ))
  else
    Real.negMulLog ((r₂ : ℝ) / (M : ℝ))

/-- Sample-split smooth-ramp natural-logarithm entropy estimator on paired samples `(x₁, x₂)`. -/
noncomputable def entropySplitNat {k M : ℕ} (L : ℕ) (b : ℝ)
    (x₁ x₂ : Fin M → Fin k) : ℝ :=
  ∑ a : Fin k, entropySplitSym M L b (occurrenceCount x₁ a) (occurrenceCount x₂ a)

theorem entropySplitNat_eq {k M : ℕ} (L : ℕ) (b : ℝ) (x₁ x₂ : Fin M → Fin k) :
    entropySplitNat L b x₁ x₂ =
      ∑ a : Fin k, entropySplitSym M L b (occurrenceCount x₁ a) (occurrenceCount x₂ a) := by
  unfold entropySplitNat; rfl

/-- Universal `ε`-independent base-2 entropy estimator on `N` i.i.d. samples from `Fin k`
(`main.tex:606-608`). Uses `ε_eff = √(2 ^ 31 * k / (N * log k))` to switch between
`medianPluginEntropy` (`ε_eff < k ^ (-1/4)`) and `entropySplitNat / log 2` (`k ^ (-1/4) ≤ ε_eff`)
on the two disjoint halves of size `M = N / 2`. -/
noncomputable def entropyEstimator (k N : ℕ) (x : Fin N → Fin k) : ℝ :=
  let ε_eff : ℝ := Real.sqrt (((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / ((N : ℝ) * Real.log (k : ℝ)))
  if ε_eff < (k : ℝ) ^ (-(1 / 4 : ℝ)) then
    let N₀ : ℕ := Nat.ceil
      ((512 * (Real.log (k : ℝ)) ^ 2 + 2048) / ε_eff ^ 2 + 32 * (k : ℝ) / ε_eff)
    medianPluginEntropy N₀ (N / N₀) N (Nat.div_mul_le_self N N₀) x
  else
    let M : ℕ := N / 2
    let L : ℕ := Nat.floor (Real.log (k : ℝ) / 100)
    let b : ℝ := (1 / ((2 : ℝ) ^ (21 : ℕ))) * ε_eff * (Real.log (k : ℝ)) ^ 2 / (k : ℝ)
    let x₁ : Fin M → Fin k := fun i => x ⟨i.1, by omega⟩
    let x₂ : Fin M → Fin k := fun i => x ⟨M + i.1, by omega⟩
    entropySplitNat L b x₁ x₂ / Real.log 2

theorem entropyEstimator_eq_median {k N : ℕ}
    (h : Real.sqrt (((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / ((N : ℝ) * Real.log (k : ℝ))) <
      (k : ℝ) ^ (-(1 / 4 : ℝ))) (x : Fin N → Fin k) :
    let ε_eff : ℝ := Real.sqrt (((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / ((N : ℝ) * Real.log (k : ℝ)))
    let N₀ : ℕ := Nat.ceil
      ((512 * (Real.log (k : ℝ)) ^ 2 + 2048) / ε_eff ^ 2 + 32 * (k : ℝ) / ε_eff)
    entropyEstimator k N x = medianPluginEntropy N₀ (N / N₀) N (Nat.div_mul_le_self N N₀) x := by
  unfold entropyEstimator; simp only [h, ↓reduceIte]

theorem entropyEstimator_eq_split {k N : ℕ}
    (h : ¬ Real.sqrt (((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / ((N : ℝ) * Real.log (k : ℝ))) <
      (k : ℝ) ^ (-(1 / 4 : ℝ))) (x : Fin N → Fin k) :
    let ε_eff : ℝ := Real.sqrt (((2 : ℝ) ^ (31 : ℕ)) * (k : ℝ) / ((N : ℝ) * Real.log (k : ℝ)))
    let M : ℕ := N / 2
    let L : ℕ := Nat.floor (Real.log (k : ℝ) / 100)
    let b : ℝ := (1 / ((2 : ℝ) ^ (21 : ℕ))) * ε_eff * (Real.log (k : ℝ)) ^ 2 / (k : ℝ)
    entropyEstimator k N x =
      entropySplitNat L b (fun i : Fin M => x ⟨i.1, by omega⟩)
        (fun i : Fin M => x ⟨M + i.1, by omega⟩) / Real.log 2 := by
  unfold entropyEstimator; simp only [h, ↓reduceIte]

/-! ### Part 3: Bias and bounded-differences analysis for `entropySplitNat` -/

private lemma entropyPolySym_mean {M L : ℕ} (hL : 1 ≤ L) (hLM : L ≤ M) (b p : ℝ) :
    ∑ r ∈ Finset.range (M + 1), binomialProb M r p * entropyPolySym M L b r =
      -(b * (xLogXPolyZero L).eval (p / b) + Real.log b * p) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hpoly : ∑ r ∈ Finset.range (M + 1), binomialProb M r p *
        (∑ j ∈ Finset.range (L + 1), ((xLogXPolyZero L).coeff j / b ^ j) * fallingEst M j r) =
      (xLogXPolyZero L).eval (p / b) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ j ∈ Finset.range (L + 1),
        ∑ r ∈ Finset.range (M + 1),
            binomialProb M r p * (((xLogXPolyZero L).coeff j / b ^ j) * fallingEst M j r) =
          (xLogXPolyZero L).coeff j * (p / b) ^ j := fun j hj => by
      rw [Finset.mem_range] at hj
      have hrew : ∀ r, binomialProb M r p *
            (((xLogXPolyZero L).coeff j / b ^ j) * fallingEst M j r) =
          ((xLogXPolyZero L).coeff j / b ^ j) * (binomialProb M r p * fallingEst M j r) :=
        fun _ => by ring
      simp_rw [hrew, ← Finset.mul_sum, sum_binomialProb_mul_fallingEst (by omega : j ≤ M) p]
      rw [div_pow]; ring
    rw [Finset.sum_congr rfl hterm,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (xLogXPolyZero_natDegree_le hL))]
  have hlin : ∑ r ∈ Finset.range (M + 1), binomialProb M r p * ((r : ℝ) / (M : ℝ)) = p := by
    have hrew : ∀ r : ℕ, binomialProb M r p * ((r : ℝ) / (M : ℝ)) =
        (1 / (M : ℝ)) * (binomialProb M r p * (r : ℝ)) := fun _ => by ring
    simp_rw [hrew, ← Finset.mul_sum, binomialProb_mean]
    field_simp [hM_pos.ne']
  have hpt : ∀ r : ℕ, binomialProb M r p * entropyPolySym M L b r =
      -(b * (binomialProb M r p * ∑ j ∈ Finset.range (L + 1),
          ((xLogXPolyZero L).coeff j / b ^ j) * fallingEst M j r) +
        Real.log b * (binomialProb M r p * ((r : ℝ) / (M : ℝ)))) := fun _ => by
    unfold entropyPolySym; ring
  simp_rw [hpt, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hpoly, hlin]

private lemma abs_entropyPolySym_le_of_le {k M L : ℕ} (hL : 1 ≤ L) (h2LM : 2 * L ≤ M)
    {b : ℝ} (hb0 : 0 < b) (hb_lo : (k : ℝ) ^ (-2 : ℤ) ≤ b) (hk_ge1 : (1 : ℝ) ≤ (k : ℝ))
    (hb1 : b ≤ 1) {r₂ : ℕ} (hr₂ : r₂ ≤ Nat.floor (4 * (M : ℝ) * b)) :
    |entropyPolySym M L b r₂| ≤ b * (4 * (35 : ℝ) ^ L) + 8 * b * Real.log (k : ℝ) := by
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hr₂_le : (r₂ : ℝ) ≤ 4 * (M : ℝ) * b :=
    (show (r₂ : ℝ) ≤ (Nat.floor (4 * (M : ℝ) * b) : ℝ) by exact_mod_cast hr₂).trans
      (Nat.floor_le (by positivity))
  have hratio : 2 * (r₂ : ℝ) / (M : ℝ) ≤ 8 * b := by
    rw [div_le_iff₀ hM_pos]; linarith
  have hsum_bd : |∑ j ∈ Finset.range (L + 1),
        ((xLogXPolyZero L).coeff j / b ^ j) * fallingEst M j r₂| ≤ 4 * (35 : ℝ) ^ L := by
    calc |∑ j ∈ Finset.range (L + 1),
            ((xLogXPolyZero L).coeff j / b ^ j) * fallingEst M j r₂|
        ≤ ∑ j ∈ Finset.range (L + 1),
            |((xLogXPolyZero L).coeff j / b ^ j) * fallingEst M j r₂| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (L + 1), |(xLogXPolyZero L).coeff j| * (8 : ℝ) ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [abs_mul, abs_div, abs_of_pos (pow_pos hb0 j),
            abs_of_nonneg (fallingEst_nonneg M j r₂)]
          have hfe : fallingEst M j r₂ ≤ (8 * b) ^ j :=
            (fallingEst_le_pow hM1 (by omega : 2 * j ≤ M) r₂).trans
              (pow_le_pow_left₀ (by positivity) hratio j)
          rw [mul_pow] at hfe
          have hmul := mul_le_mul_of_nonneg_left hfe
            (div_nonneg (abs_nonneg ((xLogXPolyZero L).coeff j)) (pow_pos hb0 j).le)
          have hcancel : |(xLogXPolyZero L).coeff j| / b ^ j * ((8 : ℝ) ^ j * b ^ j) =
              |(xLogXPolyZero L).coeff j| * (8 : ℝ) ^ j := by
            field_simp [(pow_pos hb0 j).ne']
          linarith
      _ = polyNorm (xLogXPolyZero L) 8 :=
          (polyNorm_eq_sum_of_natDegree_le (xLogXPolyZero_natDegree_le hL) 8).symm
      _ ≤ 4 * (35 : ℝ) ^ L := by
          simpa [show (4 * (8 : ℝ) + 3) = 35 by norm_num] using
            polyNorm_xLogXPolyZero_le hL (by norm_num : (1 : ℝ) ≤ 8)
  have hlog_bd : |Real.log b| ≤ 2 * Real.log (k : ℝ) := by
    rw [abs_of_nonpos (Real.log_nonpos hb0.le hb1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have h1 := Real.log_le_log (by positivity) hb_lo
    rw [Real.log_zpow] at h1; push_cast at h1; linarith
  have hlin_bd : |Real.log b * ((r₂ : ℝ) / (M : ℝ))| ≤ 8 * b * Real.log (k : ℝ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r₂ : ℝ) / (M : ℝ))]
    have hr_div : (r₂ : ℝ) / (M : ℝ) ≤ 4 * b := (div_le_iff₀ hM_pos).mpr (by linarith)
    calc |Real.log b| * ((r₂ : ℝ) / (M : ℝ))
        ≤ (2 * Real.log (k : ℝ)) * (4 * b) :=
          mul_le_mul hlog_bd hr_div (by positivity) (by
            have := Real.log_nonneg hk_ge1; linarith)
      _ = 8 * b * Real.log (k : ℝ) := by ring
  unfold entropyPolySym
  rw [abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hb0]
  have h1 := mul_le_mul_of_nonneg_left hsum_bd hb0.le
  linarith

private lemma ent_basic_bounds {k : ℕ} (hk : 2 ^ 400 ≤ k) {b : ℝ}
    (hb_lo : (k : ℝ) ^ (-2 : ℤ) ≤ b) :
    (0 : ℝ) < k ∧ (1 : ℝ) ≤ k ∧ 200 ≤ Real.log (k : ℝ) ∧ 0 < b := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hlog_ge : 200 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity)
      (show (2 : ℝ) ^ (400 : ℕ) ≤ (k : ℝ) by exact_mod_cast hk)
    rw [Real.log_pow] at h1; push_cast at h1; linarith [half_le_log_two_ent]
  exact ⟨hk_pos, hk_ge1, hlog_ge, lt_of_lt_of_le (by positivity) hb_lo⟩

private lemma abs_entropySplitSym_diff_le {k M L : ℕ} (hk : 2 ^ 400 ≤ k)
    (hL_ge : 2 ≤ L) (hL_le : (L : ℝ) ≤ Real.log (k : ℝ) / 100)
    (h2LM : 2 * L ≤ M) {b : ℝ} (hMb_ge : 100 * Real.log (k : ℝ) ≤ (M : ℝ) * b)
    (hb_lo : (k : ℝ) ^ (-2 : ℤ) ≤ b) (hb_hi : b ≤ 1 / 16)
    (hlogM_le : Real.log (M : ℝ) ≤ 2 * Real.log (k : ℝ)) :
    (∀ r₂, r₂ ≤ Nat.floor (4 * (M : ℝ) * b) →
      |entropyPolySym M L b r₂ - Real.negMulLog ((r₂ : ℝ) / (M : ℝ))| ≤
        404 * b * (k : ℝ) ^ (1 / 25 : ℝ)) ∧
    (∀ r₁ r₂, |entropySplitSym M L b (r₁ + 1) r₂ - entropySplitSym M L b r₁ r₂| ≤
      3232 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ∧
    (∀ r₁ r₂, r₂ + 1 ≤ M →
      |entropySplitSym M L b r₁ (r₂ + 1) - entropySplitSym M L b r₁ r₂| ≤
      809 * b * (k : ℝ) ^ (1 / 25 : ℝ)) := by
  obtain ⟨hk_pos, hk_ge1, hlog_ge, hb0⟩ := ent_basic_bounds hk hb_lo
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have h35L_le : (35 : ℝ) ^ L ≤ (k : ℝ) ^ (1 / 25 : ℝ) := by
    calc (35 : ℝ) ^ L ≤ (Real.exp 4) ^ L :=
          pow_le_pow_left₀ (by norm_num) thirtyFive_le_exp_four L
      _ = Real.exp (4 * (L : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp ((1 / 25 : ℝ) * Real.log (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (k : ℝ) ^ (1 / 25 : ℝ) := by rw [Real.rpow_def_of_pos hk_pos, mul_comm]
  have hlog_k25 : Real.log (k : ℝ) ≤ 25 * (k : ℝ) ^ (1 / 25 : ℝ) :=
    log_le_mul_rpow_ent hk_ge1 (a := 25) (by norm_num)
  have hpoly_diff : ∀ r₂, r₂ ≤ Nat.floor (4 * (M : ℝ) * b) →
      |entropyPolySym M L b r₂ - Real.negMulLog ((r₂ : ℝ) / (M : ℝ))| ≤
        404 * b * (k : ℝ) ^ (1 / 25 : ℝ) := fun r₂ hr₂ => by
    have h1 := abs_entropyPolySym_le_of_le (k := k) (by omega) h2LM hb0 hb_lo hk_ge1
      (by linarith) hr₂
    have hr₂_le : (r₂ : ℝ) / (M : ℝ) ≤ 4 * b := by
      rw [div_le_iff₀ hM_pos]
      exact ((show (r₂ : ℝ) ≤ (Nat.floor (4 * (M : ℝ) * b) : ℝ) by exact_mod_cast hr₂).trans
        (Nat.floor_le (by positivity))).trans_eq (by ring)
    have h2 : |Real.negMulLog ((r₂ : ℝ) / (M : ℝ))| ≤ 8 * b * Real.log (k : ℝ) := by
      have hnn := (negMulLog_nonneg_le_one (by positivity : 0 ≤ (r₂ : ℝ) / (M : ℝ))
        (by linarith)).1
      rw [abs_of_nonneg hnn]
      have hmono := negMulLog_le_of_le (by positivity) hr₂_le (by linarith : 4 * b ≤ 1 / 3)
      have hlog_b : -Real.log b ≤ 2 * Real.log (k : ℝ) := by
        have h := Real.log_le_log (by positivity) hb_lo
        rw [Real.log_zpow] at h; push_cast at h; linarith
      have hlog4 : Real.log b ≤ Real.log (4 * b) := Real.log_le_log hb0 (by linarith)
      refine hmono.trans ?_
      rw [Real.negMulLog]; nlinarith
    have hsum : b * (4 * (35 : ℝ) ^ L) + 8 * b * Real.log (k : ℝ) + 8 * b * Real.log (k : ℝ) ≤
        404 * b * (k : ℝ) ^ (1 / 25 : ℝ) := by nlinarith
    exact (abs_sub _ _).trans (by linarith)
  have hstep_h : ∀ r₂, r₂ + 1 ≤ M →
      |Real.negMulLog (((r₂ + 1 : ℕ) : ℝ) / (M : ℝ)) - Real.negMulLog ((r₂ : ℝ) / (M : ℝ))| ≤ b :=
    fun r₂ hr₂ => by
      have hrew : ((r₂ + 1 : ℕ) : ℝ) / (M : ℝ) = (r₂ : ℝ) / (M : ℝ) + 1 / (M : ℝ) := by
        push_cast; rw [add_div]
      rw [hrew]
      have ht1 : (r₂ : ℝ) / (M : ℝ) + 1 / (M : ℝ) ≤ 1 := by
        rw [← add_div, div_le_one hM_pos]; exact_mod_cast hr₂
      refine (abs_negMulLog_add_sub_le hM1 (by positivity) ht1).trans ?_
      rw [show (1 / (M : ℝ)) * (Real.log (M : ℝ) + 1) = (Real.log (M : ℝ) + 1) / (M : ℝ) by ring,
        div_le_iff₀ hM_pos]
      nlinarith
  refine ⟨hpoly_diff, fun r₁ r₂ => ?_, fun r₁ r₂ hr₂ => ?_⟩
  · unfold entropySplitSym
    by_cases hle : r₂ ≤ Nat.floor (4 * (M : ℝ) * b)
    · simp only [hle, ↓reduceIte]
      have heq : (entropySmoothRamp (b / 4) (((r₁ +
        1 : ℕ) : ℝ) / (M : ℝ)) * entropyPolySym M L b r₂ +
            (1 - entropySmoothRamp (b / 4) (((r₁ + 1 : ℕ) : ℝ) / (M : ℝ))) *
              Real.negMulLog ((r₂ : ℝ) / (M : ℝ))) -
          (entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ)) * entropyPolySym M L b r₂ +
            (1 - entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ))) *
              Real.negMulLog ((r₂ : ℝ) / (M : ℝ))) =
          (entropySmoothRamp (b / 4) (((r₁ + 1 : ℕ) : ℝ) / (M : ℝ)) -
            entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ))) *
          (entropyPolySym M L b r₂ - Real.negMulLog ((r₂ : ℝ) / (M : ℝ))) := by ring
      rw [heq, abs_mul]
      have hw_diff : |entropySmoothRamp (b / 4) (((r₁ + 1 : ℕ) : ℝ) / (M : ℝ)) -
            entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ))| ≤ 8 / ((M : ℝ) * b) := by
        refine (abs_entropySmoothRamp_sub_le (by positivity)).trans ?_
        have hsub : ((r₁ + 1 : ℕ) : ℝ) / (M : ℝ) - (r₁ : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
          push_cast; rw [add_div]; ring
        rw [hsub, abs_of_pos (by positivity)]
        have : 2 / (b / 4) * (1 / (M : ℝ)) = 8 / ((M : ℝ) * b) := by
          field_simp [hb0.ne', hM_pos.ne']; ring
        linarith
      calc |entropySmoothRamp (b / 4) (((r₁ + 1 : ℕ) : ℝ) / (M : ℝ)) -
              entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ))| *
            |entropyPolySym M L b r₂ - Real.negMulLog ((r₂ : ℝ) / (M : ℝ))|
          ≤ (8 / ((M : ℝ) * b)) * (404 * b * (k : ℝ) ^ (1 / 25 : ℝ)) :=
            mul_le_mul hw_diff (hpoly_diff r₂ hle) (abs_nonneg _) (by positivity)
        _ = 3232 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by
            field_simp [hb0.ne', hM_pos.ne']; ring
    · simp only [hle, ↓reduceIte, sub_self, abs_zero]; positivity
  · unfold entropySplitSym
    have hw_bd := entropySmoothRamp_bounds (b / 4) ((r₁ : ℝ) / (M : ℝ))
    have hk25_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ) := Real.one_le_rpow hk_ge1 (by norm_num)
    by_cases hle1 : r₂ + 1 ≤ Nat.floor (4 * (M : ℝ) * b)
    · have hle0 : r₂ ≤ Nat.floor (4 * (M : ℝ) * b) := by omega
      simp only [hle1, hle0, ↓reduceIte]
      set w := entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ))
      have heq : (w * entropyPolySym M L b (r₂ + 1) +
            (1 - w) * Real.negMulLog (((r₂ + 1 : ℕ) : ℝ) / (M : ℝ))) -
          (w * entropyPolySym M L b r₂ + (1 - w) * Real.negMulLog ((r₂ : ℝ) / (M : ℝ))) =
          w * (entropyPolySym M L b (r₂ + 1) - Real.negMulLog (((r₂ + 1 : ℕ) : ℝ) / (M : ℝ))) -
            w * (entropyPolySym M L b r₂ - Real.negMulLog ((r₂ : ℝ) / (M : ℝ))) +
            (Real.negMulLog (((r₂ + 1 : ℕ) : ℝ) / (M : ℝ)) -
              Real.negMulLog ((r₂ : ℝ) / (M : ℝ))) := by ring
      rw [heq]
      have ha1 : |w * (entropyPolySym M L b (r₂ + 1) -
            Real.negMulLog (((r₂ + 1 : ℕ) : ℝ) / (M : ℝ)))| ≤ 404 * b * (k : ℝ) ^ (1 / 25 : ℝ) := by
        rw [abs_mul, abs_of_nonneg hw_bd.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hw_bd.2).trans (hpoly_diff (r₂ + 1) hle1)
      have ha2 : |w * (entropyPolySym M L b r₂ -
            Real.negMulLog ((r₂ : ℝ) / (M : ℝ)))| ≤ 404 * b * (k : ℝ) ^ (1 / 25 : ℝ) := by
        rw [abs_mul, abs_of_nonneg hw_bd.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hw_bd.2).trans (hpoly_diff r₂ hle0)
      have ha3 := hstep_h r₂ hr₂
      have htri : |w * (entropyPolySym M L b (r₂ + 1) -
              Real.negMulLog (((r₂ + 1 : ℕ) : ℝ) / (M : ℝ))) -
            w * (entropyPolySym M L b r₂ - Real.negMulLog ((r₂ : ℝ) / (M : ℝ))) +
            (Real.negMulLog (((r₂ + 1 : ℕ) : ℝ) / (M : ℝ)) -
              Real.negMulLog ((r₂ : ℝ) / (M : ℝ)))| ≤
          |w * (entropyPolySym M L b (r₂ + 1) - Real.negMulLog (((r₂ + 1 : ℕ) : ℝ) / (M : ℝ)))| +
          |w * (entropyPolySym M L b r₂ - Real.negMulLog ((r₂ : ℝ) / (M : ℝ)))| +
          |Real.negMulLog (((r₂ + 1 : ℕ) : ℝ) / (M : ℝ)) - Real.negMulLog ((r₂ : ℝ) / (M : ℝ))| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      nlinarith
    · by_cases hle0 : r₂ ≤ Nat.floor (4 * (M : ℝ) * b)
      · simp only [hle1, hle0, ↓reduceIte]
        set w := entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ))
        have heq : Real.negMulLog (((r₂ + 1 : ℕ) : ℝ) / (M : ℝ)) -
            (w * entropyPolySym M L b r₂ + (1 - w) * Real.negMulLog ((r₂ : ℝ) / (M : ℝ))) =
            (Real.negMulLog (((r₂ + 1 : ℕ) : ℝ) / (M : ℝ)) - Real.negMulLog ((r₂ : ℝ) / (M : ℝ))) -
              w * (entropyPolySym M L b r₂ - Real.negMulLog ((r₂ : ℝ) / (M : ℝ))) := by ring
        rw [heq]
        have ha2 : |w * (entropyPolySym M L b r₂ -
              Real.negMulLog ((r₂ : ℝ) / (M : ℝ)))| ≤ 404 * b * (k : ℝ) ^ (1 / 25 : ℝ) := by
          rw [abs_mul, abs_of_nonneg hw_bd.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hw_bd.2).trans (hpoly_diff r₂ hle0)
        have ha3 := hstep_h r₂ hr₂
        have htri := abs_sub
          (Real.negMulLog (((r₂ + 1 : ℕ) : ℝ) / (M : ℝ)) - Real.negMulLog ((r₂ : ℝ) / (M : ℝ)))
          (w * (entropyPolySym M L b r₂ - Real.negMulLog ((r₂ : ℝ) / (M : ℝ))))
        nlinarith
      · simp only [hle1, hle0, ↓reduceIte]
        have ha3 := hstep_h r₂ hr₂
        nlinarith

theorem occurrenceCount_update_step {α : Type*} [DecidableEq α] {M : ℕ}
    (x : Fin M → α) (i : Fin M) (a c : α) :
    (c ≠ a ∧ c ≠ x i → occurrenceCount (Function.update x i a) c = occurrenceCount x c) ∧
    (occurrenceCount (Function.update x i a) c = occurrenceCount x c ∨
      occurrenceCount (Function.update x i a) c = occurrenceCount x c + 1 ∨
      occurrenceCount x c = occurrenceCount (Function.update x i a) c + 1) := by
  have hdiff : (occurrenceCount (Function.update x i a) c : ℝ) =
      (occurrenceCount x c : ℝ) + (if a = c then (1 : ℝ) else 0) -
        (if x i = c then (1 : ℝ) else 0) := by
    rw [occurrenceCount_eq_sum, occurrenceCount_eq_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (f := fun j => if x j = c then (1 : ℝ) else 0) _ (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, (if Function.update x i a j = c then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.univ.erase i, (if x j = c then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]; ring
  constructor
  · rintro ⟨hne1, hne2⟩
    have h1 : a ≠ c := Ne.symm hne1
    have h2 : x i ≠ c := Ne.symm hne2
    simp only [h1, h2, ↓reduceIte, add_zero, sub_zero] at hdiff
    exact_mod_cast hdiff
  · by_cases h1 : a = c
    · subst h1
      by_cases h2 : x i = a
      · left; simp only [h2, ↓reduceIte, add_sub_cancel_right] at hdiff; exact_mod_cast hdiff
      · right; left; simp only [h2, ↓reduceIte, sub_zero] at hdiff
        have hc : ((occurrenceCount x a + 1 : ℕ) : ℝ) = (occurrenceCount x a : ℝ) + 1 := by
          push_cast; rfl
        exact_mod_cast (hdiff.trans hc.symm)
    · by_cases h2 : x i = c
      · right; right; simp only [h1, h2, ↓reduceIte, add_zero] at hdiff
        have h : (occurrenceCount x c : ℝ) =
            ((occurrenceCount (Function.update x i a) c + 1 : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast h
      · left; simp only [h1, h2, ↓reduceIte, add_zero, sub_zero] at hdiff; exact_mod_cast hdiff

theorem occurrenceCount_le_len {α : Type*} [DecidableEq α] {M : ℕ}
    (x : Fin M → α) (c : α) : occurrenceCount x c ≤ M := by
  have h1 : (occurrenceCount x c : ℝ) ≤ (M : ℝ) := by
    rw [occurrenceCount_eq_sum]
    calc ∑ i : Fin M, (if x i = c then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin M, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
      _ = (M : ℝ) := by simp
  exact_mod_cast h1

theorem entropySplitNat_bounded_diffs {k M L : ℕ} (hk : 2 ^ 400 ≤ k)
    (hL_ge : 2 ≤ L) (hL_le : (L : ℝ) ≤ Real.log (k : ℝ) / 100)
    (h2LM : 2 * L ≤ M) {b : ℝ} (hMb_ge : 100 * Real.log (k : ℝ) ≤ (M : ℝ) * b)
    (hb_lo : (k : ℝ) ^ (-2 : ℤ) ≤ b) (hb_hi : b ≤ 1 / 16)
    (hlogM_le : Real.log (M : ℝ) ≤ 2 * Real.log (k : ℝ)) :
    (∀ (x₁ x₂ : Fin M → Fin k) (i : Fin M) (a : Fin k),
      |entropySplitNat L b (Function.update x₁ i a) x₂ - entropySplitNat L b x₁ x₂| ≤
        6464 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) ∧
    (∀ (x₁ x₂ : Fin M → Fin k) (i : Fin M) (a : Fin k),
      |entropySplitNat L b x₁ (Function.update x₂ i a) - entropySplitNat L b x₁ x₂| ≤
        1618 * b * (k : ℝ) ^ (1 / 25 : ℝ)) := by
  obtain ⟨_, hstep1, hstep2⟩ :=
    abs_entropySplitSym_diff_le hk hL_ge hL_le h2LM hMb_ge hb_lo hb_hi hlogM_le
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb_lo
  constructor
  · intro x₁ x₂ i a
    unfold entropySplitNat
    rw [← Finset.sum_sub_distrib]
    let S₂ : Finset (Fin k) := {a, x₁ i}
    have hsub : ∑ c : Fin k, (entropySplitSym M L b (occurrenceCount (Function.update x₁ i a) c)
            (occurrenceCount x₂ c) -
          entropySplitSym M L b (occurrenceCount x₁ c) (occurrenceCount x₂ c)) =
        ∑ c ∈ S₂, (entropySplitSym M L b (occurrenceCount (Function.update x₁ i a) c)
            (occurrenceCount x₂ c) -
          entropySplitSym M L b (occurrenceCount x₁ c) (occurrenceCount x₂ c)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S₂) fun c _ hnot => ?_
      have hne1 : c ≠ a := fun h => hnot (by simp [S₂, h])
      have hne2 : c ≠ x₁ i := fun h => hnot (by simp [S₂, h])
      rw [(occurrenceCount_update_step x₁ i a c).1 ⟨hne1, hne2⟩, sub_self]
    rw [hsub]
    have hcard : (S₂.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    calc |∑ c ∈ S₂, _|
        ≤ ∑ c ∈ S₂, |entropySplitSym M L b (occurrenceCount (Function.update x₁ i a) c)
              (occurrenceCount x₂ c) -
            entropySplitSym M L b (occurrenceCount x₁ c) (occurrenceCount x₂ c)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ S₂, (3232 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rcases (occurrenceCount_update_step x₁ i a c).2 with heq | hinc | hdec
          · rw [heq, sub_self, abs_zero]; positivity
          · rw [hinc]; exact hstep1 _ _
          · rw [hdec, abs_sub_comm]; exact hstep1 _ _
      _ = (S₂.card : ℝ) * (3232 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) := by simp
      _ ≤ 2 * (3232 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 6464 * (k : ℝ) ^ (1 / 25 : ℝ) / (M : ℝ) := by ring
  · intro x₁ x₂ i a
    unfold entropySplitNat
    rw [← Finset.sum_sub_distrib]
    let S₂ : Finset (Fin k) := {a, x₂ i}
    have hsub : ∑ c : Fin k, (entropySplitSym M L b (occurrenceCount x₁ c)
            (occurrenceCount (Function.update x₂ i a) c) -
          entropySplitSym M L b (occurrenceCount x₁ c) (occurrenceCount x₂ c)) =
        ∑ c ∈ S₂, (entropySplitSym M L b (occurrenceCount x₁ c)
            (occurrenceCount (Function.update x₂ i a) c) -
          entropySplitSym M L b (occurrenceCount x₁ c) (occurrenceCount x₂ c)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S₂) fun c _ hnot => ?_
      have hne1 : c ≠ a := fun h => hnot (by simp [S₂, h])
      have hne2 : c ≠ x₂ i := fun h => hnot (by simp [S₂, h])
      rw [(occurrenceCount_update_step x₂ i a c).1 ⟨hne1, hne2⟩, sub_self]
    rw [hsub]
    have hcard : (S₂.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    calc |∑ c ∈ S₂, _|
        ≤ ∑ c ∈ S₂, |entropySplitSym M L b (occurrenceCount x₁ c)
              (occurrenceCount (Function.update x₂ i a) c) -
            entropySplitSym M L b (occurrenceCount x₁ c) (occurrenceCount x₂ c)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _c ∈ S₂, (809 * b * (k : ℝ) ^ (1 / 25 : ℝ)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rcases (occurrenceCount_update_step x₂ i a c).2 with heq | hinc | hdec
          · rw [heq, sub_self, abs_zero]; positivity
          · have hle : occurrenceCount x₂ c + 1 ≤ M := by
              rw [← hinc]; exact occurrenceCount_le_len _ _
            rw [hinc]; exact hstep2 _ _ hle
          · have hle : occurrenceCount (Function.update x₂ i a) c + 1 ≤ M := by
              rw [← hdec]; exact occurrenceCount_le_len _ _
            rw [hdec, abs_sub_comm]; exact hstep2 _ _ hle
      _ = (S₂.card : ℝ) * (809 * b * (k : ℝ) ^ (1 / 25 : ℝ)) := by simp
      _ ≤ 2 * (809 * b * (k : ℝ) ^ (1 / 25 : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 1618 * b * (k : ℝ) ^ (1 / 25 : ℝ) := by ring

/-- Truncation tail of `entropyPolySym` for `r₂ > ⌊4 M b⌋` when `p ≤ b`. -/
private lemma entropyPolySym_tail_le {k M L : ℕ} (hk : 2 ^ 400 ≤ k)
    (hL_ge : 2 ≤ L) (hL_le : (L : ℝ) ≤ Real.log (k : ℝ) / 100)
    (h2LM : 2 * L ≤ M) {b : ℝ} (hMb_ge : 160 * Real.log (k : ℝ) ≤ (M : ℝ) * b)
    (hb_lo : (k : ℝ) ^ (-2 : ℤ) ≤ b) (hb_hi : b ≤ 1 / 16)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_le_b : p ≤ b) :
    |∑ r₂ ∈ Finset.range (M + 1),
        binomialProb M r₂ p *
          (if Nat.floor (4 * (M : ℝ) * b) < r₂ then entropyPolySym M L b r₂ else 0)| ≤
      (k : ℝ) ^ (-10 : ℤ) := by
  obtain ⟨hk_pos, hk_ge1, hlog_ge, hb0⟩ := ent_basic_bounds hk hb_lo
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  set rMax : ℕ := Nat.floor (4 * (M : ℝ) * b)
  have hrMax_ge : 3 * (M : ℝ) * b + (L : ℝ) ≤ (rMax : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (4 * (M : ℝ) * b)
    linarith
  have hL_le_rMax : L ≤ rMax := by
    have : (L : ℝ) ≤ (rMax : ℝ) := by linarith
    exact_mod_cast this
  have h35L_le : (35 : ℝ) ^ L ≤ (k : ℝ) ^ (1 / 25 : ℝ) := by
    calc (35 : ℝ) ^ L ≤ (Real.exp 4) ^ L :=
          pow_le_pow_left₀ (by norm_num) thirtyFive_le_exp_four L
      _ = Real.exp (4 * (L : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp ((1 / 25 : ℝ) * Real.log (k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (k : ℝ) ^ (1 / 25 : ℝ) := by rw [Real.rpow_def_of_pos hk_pos, mul_comm]
  have hlog_bd : |Real.log b| ≤ 2 * Real.log (k : ℝ) := by
    rw [abs_of_nonpos (Real.log_nonpos hb0.le (by linarith))]
    have h1 := Real.log_le_log (by positivity) hb_lo
    rw [Real.log_zpow] at h1; push_cast at h1; linarith
  have hpt_abs : ∀ r₂ : ℕ, |entropyPolySym M L b r₂| ≤
      b * (∑ j ∈ Finset.range (L + 1),
          (|(xLogXPolyZero L).coeff j| / b ^ j) * fallingEst M j r₂) +
        (2 * Real.log (k : ℝ)) * ((r₂ : ℝ) / (M : ℝ)) := fun r₂ => by
    unfold entropyPolySym; rw [abs_neg]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hb0]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => ?_)) hb0.le
      rw [abs_mul, abs_div, abs_of_pos (pow_pos hb0 j),
        abs_of_nonneg (fallingEst_nonneg M j r₂)]
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r₂ : ℝ) / (M : ℝ))]
      exact mul_le_mul_of_nonneg_right hlog_bd (by positivity)
  have htail_le : |∑ r₂ ∈ Finset.range (M + 1),
        binomialProb M r₂ p * (if rMax < r₂ then entropyPolySym M L b r₂ else 0)| ≤
      b * (∑ j ∈ Finset.range (L + 1), (|(xLogXPolyZero L).coeff j| / b ^ j) *
          ∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then fallingEst M j r₂ else 0)) +
      (2 * Real.log (k : ℝ)) * ∑ r₂ ∈ Finset.range (M + 1),
        binomialProb M r₂ p * (if rMax < r₂ then (1 : ℝ) else 0) := by
    calc |∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then entropyPolySym M L b r₂ else 0)|
        ≤ ∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then |entropyPolySym M L b r₂| else 0) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r₂ _ => ?_)
          rw [abs_mul, abs_of_nonneg (binomialProb_nonneg M r₂ hp0 hp1)]
          split_ifs <;> simp
      _ ≤ ∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then
              b * (∑ j ∈ Finset.range (L + 1),
                (|(xLogXPolyZero L).coeff j| / b ^ j) * fallingEst M j r₂) +
              (2 * Real.log (k : ℝ)) * 1 else 0) := by
          refine Finset.sum_le_sum fun r₂ hr₂ =>
            mul_le_mul_of_nonneg_left ?_ (binomialProb_nonneg M r₂ hp0 hp1)
          split_ifs
          · have hrM : (r₂ : ℝ) / (M : ℝ) ≤ 1 := by
              rw [Finset.mem_range] at hr₂; rw [div_le_one hM_pos]
              exact_mod_cast (by omega : r₂ ≤ M)
            exact (hpt_abs r₂).trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left hrM (by linarith : 0 ≤ 2 * Real.log (k : ℝ))))
          · exact le_rfl
      _ = _ := by
          have hsplit : ∀ r₂, binomialProb M r₂ p * (if rMax < r₂ then
                b * (∑ j ∈ Finset.range (L + 1),
                  (|(xLogXPolyZero L).coeff j| / b ^ j) * fallingEst M j r₂) +
                (2 * Real.log (k : ℝ)) * 1 else 0) =
              b * (∑ j ∈ Finset.range (L + 1), (|(xLogXPolyZero L).coeff j| / b ^ j) *
                (binomialProb M r₂ p * (if rMax < r₂ then fallingEst M j r₂ else 0))) +
              (2 * Real.log (k : ℝ)) *
                (binomialProb M r₂ p * (if rMax < r₂ then (1 : ℝ) else 0)) := fun r₂ => by
            by_cases hr : rMax < r₂
            · simp only [hr, ↓reduceIte, mul_one, mul_add, Finset.mul_sum]
              have h1 : ∀ j, binomialProb M r₂ p * (b *
                    (|(xLogXPolyZero L).coeff j| / b ^ j * fallingEst M j r₂)) =
                  b * (|(xLogXPolyZero L).coeff j| / b ^ j *
                    (binomialProb M r₂ p * fallingEst M j r₂)) := fun _ => by ring
              simp_rw [h1]; ring
            · simp [hr]
          simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; rw [Finset.sum_comm]
          refine congrArg (b * ·) (Finset.sum_congr rfl fun j _ => ?_)
          rw [← Finset.mul_sum]
  have hterm_j : ∀ j ∈ Finset.range (L + 1),
      (|(xLogXPolyZero L).coeff j| / b ^ j) *
        (∑ r₂ ∈ Finset.range (M + 1),
          binomialProb M r₂ p * (if rMax < r₂ then fallingEst M j r₂ else 0)) ≤
      |(xLogXPolyZero L).coeff j| * Real.exp (-((M : ℝ) * b)) := fun j hj => by
    rw [Finset.mem_range] at hj
    have h1 := sum_binomialProb_fallingEst_tail_le (N := M) (j := j) (R := rMax)
      (by omega) (by omega) hp0 hp1
    have hexp_le : Real.exp (2 * (M : ℝ) * p - ((rMax - j : ℕ) : ℝ)) ≤
        Real.exp (-((M : ℝ) * b)) := by
      apply Real.exp_le_exp.mpr
      rw [Nat.cast_sub (by omega : j ≤ rMax)]
      have hjL : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : j ≤ L)
      nlinarith
    have hpb : p ^ j / b ^ j ≤ 1 := by
      rw [div_le_one (pow_pos hb0 j)]; exact pow_le_pow_left₀ hp0 hp_le_b j
    calc (|(xLogXPolyZero L).coeff j| / b ^ j) * _
        ≤ (|(xLogXPolyZero L).coeff j| / b ^ j) * (p ^ j * Real.exp (-((M : ℝ) * b))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hexp_le
            (pow_nonneg hp0 j))) (by positivity)
      _ = |(xLogXPolyZero L).coeff j| * (p ^ j / b ^ j) * Real.exp (-((M : ℝ) * b)) := by ring
      _ ≤ |(xLogXPolyZero L).coeff j| * 1 * Real.exp (-((M : ℝ) * b)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpb (abs_nonneg _))
            (Real.exp_pos _).le
      _ = |(xLogXPolyZero L).coeff j| * Real.exp (-((M : ℝ) * b)) := by ring
  have htail_ind : ∑ r₂ ∈ Finset.range (M + 1),
        binomialProb M r₂ p * (if rMax < r₂ then (1 : ℝ) else 0) ≤
      Real.exp (-((M : ℝ) * b)) := by
    have hle1 : ∑ r₂ ∈ Finset.range (M + 1),
          binomialProb M r₂ p * (if rMax < r₂ then (1 : ℝ) else 0) ≤
        ∑ r₂ ∈ Finset.range (M + 1),
          binomialProb M r₂ p * (if (rMax : ℝ) ≤ (r₂ : ℝ) then (1 : ℝ) else 0) :=
      Finset.sum_le_sum fun r₂ _ => mul_le_mul_of_nonneg_left (by
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2; exact_mod_cast h1.le
        · norm_num
        · exact le_rfl) (binomialProb_nonneg M r₂ hp0 hp1)
    refine hle1.trans ((binomialProb_tail_ge_exp M hp0 hp1 (rMax : ℝ)).trans ?_)
    apply Real.exp_le_exp.mpr; nlinarith
  have hpoly1 : ∑ j ∈ Finset.range (L + 1), |(xLogXPolyZero L).coeff j| ≤
      4 * (35 : ℝ) ^ L := by
    calc ∑ j ∈ Finset.range (L + 1), |(xLogXPolyZero L).coeff j|
        = polyNorm (xLogXPolyZero L) 1 := by
          rw [polyNorm_eq_sum_of_natDegree_le (xLogXPolyZero_natDegree_le (by omega)) 1]
          simp
      _ ≤ 4 * (4 * (1 : ℝ) + 3) ^ L := polyNorm_xLogXPolyZero_le (by omega) le_rfl
      _ ≤ 4 * (35 : ℝ) ^ L :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) L)
            (by norm_num)
  have hcomb : |∑ r₂ ∈ Finset.range (M + 1),
        binomialProb M r₂ p * (if rMax < r₂ then entropyPolySym M L b r₂ else 0)| ≤
      (4 * (k : ℝ) ^ (1 / 25 : ℝ) + 2 * Real.log (k : ℝ)) * Real.exp (-((M : ℝ) * b)) := by
    refine htail_le.trans ?_
    have h1 : ∑ j ∈ Finset.range (L + 1), (|(xLogXPolyZero L).coeff j| / b ^ j) *
          ∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then fallingEst M j r₂ else 0) ≤
        (4 * (35 : ℝ) ^ L) * Real.exp (-((M : ℝ) * b)) :=
      (Finset.sum_le_sum hterm_j).trans <| by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right hpoly1 (Real.exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_left h1 hb0.le
    have hb35 : b * (4 * (35 : ℝ) ^ L) ≤ 4 * (k : ℝ) ^ (1 / 25 : ℝ) := by
      have hnn : 0 ≤ (35 : ℝ) ^ L := by positivity
      nlinarith [hb_hi, h35L_le]
    have h2' : b * (∑ j ∈ Finset.range (L + 1), (|(xLogXPolyZero L).coeff j| / b ^ j) *
          ∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then fallingEst M j r₂ else 0)) ≤
        4 * (k : ℝ) ^ (1 / 25 : ℝ) * Real.exp (-((M : ℝ) * b)) :=
      h2.trans (by
        have he := (Real.exp_pos (-((M : ℝ) * b))).le
        nlinarith)
    have h3 := mul_le_mul_of_nonneg_left htail_ind (by linarith : 0 ≤ 2 * Real.log (k : ℝ))
    linarith
  refine hcomb.trans ?_
  have hexp_k160 : Real.exp (-((M : ℝ) * b)) ≤ (k : ℝ) ^ (-160 : ℝ) := by
    have hk160 : Real.exp (-(160 * Real.log (k : ℝ))) = (k : ℝ) ^ (-160 : ℝ) := by
      rw [Real.rpow_def_of_pos hk_pos]; congr 1; ring
    rw [← hk160]; exact Real.exp_le_exp.mpr (by linarith)
  have hfac : 4 * (k : ℝ) ^ (1 / 25 : ℝ) + 2 * Real.log (k : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) := by
    have hlog25 := log_le_mul_rpow_ent hk_ge1 (a := 25) (by norm_num)
    have h54 : (54 : ℝ) ≤ (k : ℝ) ^ (24 / 25 : ℝ) := by
      have h1 : (54 : ℝ) ≤ (2 : ℝ) ^ (6 : ℕ) := by norm_num
      have h2 : (2 : ℝ) ^ (6 : ℕ) ≤ (2 : ℝ) ^ (384 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      exact h1.trans (h2.trans
        (rpow_ge_of_pow_two_le_ent (m := 400) (n := 384) hk (by norm_num) (by norm_num)))
    calc 4 * (k : ℝ) ^ (1 / 25 : ℝ) + 2 * Real.log (k : ℝ)
        ≤ 54 * (k : ℝ) ^ (1 / 25 : ℝ) := by linarith
      _ ≤ (k : ℝ) ^ (24 / 25 : ℝ) * (k : ℝ) ^ (1 / 25 : ℝ) :=
          mul_le_mul_of_nonneg_right h54 (by positivity)
      _ = (k : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
  calc (4 * (k : ℝ) ^ (1 / 25 : ℝ) + 2 * Real.log (k : ℝ)) * Real.exp (-((M : ℝ) * b))
      ≤ (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-160 : ℝ) :=
        mul_le_mul hfac hexp_k160 (Real.exp_pos _).le (by positivity)
    _ = (k : ℝ) ^ (-159 : ℝ) := by rw [← Real.rpow_add hk_pos]; norm_num
    _ ≤ (k : ℝ) ^ ((-10 : ℤ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
    _ = (k : ℝ) ^ (-10 : ℤ) := Real.rpow_intCast _ _

/-- Per-symbol expected bias of `entropySplitSym` over independent `(Bin(M, p), Bin(M, p))`. -/
theorem abs_entropySplitSym_bias_le {k M L : ℕ} (hk : 2 ^ 400 ≤ k)
    (hL_ge : 2 ≤ L) (hL_le : (L : ℝ) ≤ Real.log (k : ℝ) / 100)
    (h2LM : 2 * L ≤ M) {b : ℝ} (hMb_ge : 160 * Real.log (k : ℝ) ≤ (M : ℝ) * b)
    (hb_lo : (k : ℝ) ^ (-2 : ℤ) ≤ b) (hb_hi : b ≤ 1 / 16)
    (hlogM_le : Real.log (M : ℝ) ≤ 2 * Real.log (k : ℝ))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |(∑ r₁ ∈ Finset.range (M + 1), ∑ r₂ ∈ Finset.range (M + 1),
        binomialProb M r₁ p * binomialProb M r₂ p * entropySplitSym M L b r₁ r₂) -
      Real.negMulLog p| ≤
      b / (L : ℝ) ^ 2 + 3 * (k : ℝ) ^ (-10 : ℤ) + 32 * p / ((M : ℝ) * b) := by
  obtain ⟨hk_pos, hk_ge1, hlog_ge, hb0⟩ := ent_basic_bounds hk hb_lo
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  set rMax : ℕ := Nat.floor (4 * (M : ℝ) * b)
  set αp : ℝ := ∑ r₁ ∈ Finset.range (M + 1),
    binomialProb M r₁ p * entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ))
  have hαp_bounds : 0 ≤ αp ∧ αp ≤ 1 := ⟨
    Finset.sum_nonneg fun r₁ _ => mul_nonneg (binomialProb_nonneg M r₁ hp0 hp1)
      (entropySmoothRamp_bounds _ _).1,
    (Finset.sum_le_sum fun r₁ _ => mul_le_mul_of_nonneg_left
      (entropySmoothRamp_bounds _ _).2 (binomialProb_nonneg M r₁ hp0 hp1)).trans_eq
      (by simp [sum_binomialProb_eq_one])⟩
  set E_h : ℝ := ∑ r₂ ∈ Finset.range (M + 1),
    binomialProb M r₂ p * Real.negMulLog ((r₂ : ℝ) / (M : ℝ))
  set E_diff_in : ℝ := ∑ r₂ ∈ Finset.range (M + 1), binomialProb M r₂ p *
    (if r₂ ≤ rMax then entropyPolySym M L b r₂ - Real.negMulLog ((r₂ : ℝ) / (M : ℝ)) else 0)
  have hmean_eq :
      (∑ r₁ ∈ Finset.range (M + 1), ∑ r₂ ∈ Finset.range (M + 1),
        binomialProb M r₁ p * binomialProb M r₂ p * entropySplitSym M L b r₁ r₂) =
      αp * E_diff_in + E_h := by
    have hinner : ∀ r₁ : ℕ, ∑ r₂ ∈ Finset.range (M + 1),
          binomialProb M r₁ p * binomialProb M r₂ p * entropySplitSym M L b r₁ r₂ =
        (binomialProb M r₁ p * entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ))) * E_diff_in +
          binomialProb M r₁ p * E_h := fun r₁ => by
      have hpt : ∀ r₂ : ℕ,
          binomialProb M r₁ p * binomialProb M r₂ p * entropySplitSym M L b r₁ r₂ =
          (binomialProb M r₁ p * entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ))) *
            (binomialProb M r₂ p *
              (if r₂ ≤ rMax then entropyPolySym M L b r₂ - Real.negMulLog ((r₂ : ℝ) / (M : ℝ))
                else 0)) +
          binomialProb M r₁ p * (binomialProb M r₂ p * Real.negMulLog ((r₂ : ℝ) / (M : ℝ))) := by
        intro r₂; unfold entropySplitSym; split_ifs <;> ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    simp_rw [hinner, Finset.sum_add_distrib, ← Finset.sum_mul, sum_binomialProb_eq_one,
      one_mul]; rfl
  rw [hmean_eq]
  have hEh_bias : |E_h - Real.negMulLog p| ≤ 1 / (M : ℝ) := by
    obtain ⟨h0, h1⟩ := binomialProb_negMulLog_bias hM1 hp0 hp1
    rw [abs_sub_comm, abs_of_nonneg h0]; exact h1
  have hrMax_ge : 3 * (M : ℝ) * b + (L : ℝ) ≤ (rMax : ℝ) := by
    have hfl := Nat.sub_one_lt_floor (4 * (M : ℝ) * b)
    linarith
  have hexp_k : ∀ c : ℝ, Real.exp (-(c * Real.log (k : ℝ))) = (k : ℝ) ^ (-c) := fun c => by
    rw [Real.rpow_def_of_pos hk_pos]; congr 1; ring
  by_cases hp_le_b : p ≤ b
  · -- `p ≤ b`: both polynomial approximation and truncation tail hold!
    have hpoly_bias : |(∑ r₂ ∈ Finset.range (M + 1),
          binomialProb M r₂ p * entropyPolySym M L b r₂) - Real.negMulLog p| ≤ b / (L : ℝ) ^ 2 := by
      rw [entropyPolySym_mean (by omega) (by omega) b p, Real.negMulLog]
      have hrew : -(b * (xLogXPolyZero L).eval (p / b) + Real.log b * p) - -p * Real.log p =
          b * ((p / b) * Real.log (p / b) - (xLogXPolyZero L).eval (p / b)) := by
        rcases eq_or_lt_of_le hp0 with rfl | hpp
        · simp [xLogXPolyZero]
        · rw [Real.log_div hpp.ne' hb0.ne']; field_simp [hb0.ne']; ring
      rw [hrew, abs_mul, abs_of_pos hb0]
      have hdiv_le : p / b ≤ 1 := (div_le_one hb0).mpr hp_le_b
      have happrox := abs_xLogX_sub_zero_eval_le (by omega : 1 ≤ L) (div_nonneg hp0 hb0.le) hdiv_le
      calc b * |(p / b) * Real.log (p / b) - (xLogXPolyZero L).eval (p / b)|
          ≤ b * (1 / (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left happrox hb0.le
        _ = b / (L : ℝ) ^ 2 := by ring
    have htail_poly : |∑ r₂ ∈ Finset.range (M + 1),
          binomialProb M r₂ p * (if rMax < r₂ then entropyPolySym M L b r₂ else 0)| ≤
        (k : ℝ) ^ (-10 : ℤ) :=
      entropyPolySym_tail_le hk hL_ge hL_le h2LM hMb_ge hb_lo hb_hi hp0 hp1 hp_le_b
    have htail_h : |∑ r₂ ∈ Finset.range (M + 1),
          binomialProb M r₂ p * (if rMax < r₂ then Real.negMulLog ((r₂ : ℝ) / (M : ℝ)) else 0)| ≤
        (k : ℝ) ^ (-10 : ℤ) := by
      have hle1 : |∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then Real.negMulLog ((r₂ : ℝ) / (M : ℝ)) else 0)| ≤
          ∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if (rMax : ℝ) ≤ (r₂ : ℝ) then (1 : ℝ) else 0) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => ?_)
        rw [abs_mul, abs_of_nonneg (binomialProb_nonneg M r₂ hp0 hp1)]
        refine mul_le_mul_of_nonneg_left ?_ (binomialProb_nonneg M r₂ hp0 hp1)
        rw [Finset.mem_range] at hr₂
        have hrM : (r₂ : ℝ) / (M : ℝ) ≤ 1 := by
          rw [div_le_one hM_pos]; exact_mod_cast (by omega : r₂ ≤ M)
        have hnb := negMulLog_nonneg_le_one (by positivity) hrM
        split_ifs with h1 h2
        · rw [abs_of_nonneg hnb.1]; exact hnb.2
        · exfalso; apply h2; exact_mod_cast h1.le
        · simp
        · simp
      refine hle1.trans ((binomialProb_tail_ge_exp M hp0 hp1 (rMax : ℝ)).trans ?_)
      have hexp1 : Real.exp (2 * (M : ℝ) * p - (rMax : ℝ)) ≤ (k : ℝ) ^ (-160 : ℝ) := by
        rw [← hexp_k 160]; exact Real.exp_le_exp.mpr (by nlinarith)
      exact hexp1.trans <| (Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)).trans_eq
        (Real.rpow_intCast _ _)
    have hsplit_eq : αp * E_diff_in + E_h - Real.negMulLog p =
        αp * ((∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * entropyPolySym M L b r₂) - Real.negMulLog p) -
          αp * (∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then entropyPolySym M L b r₂ else 0)) +
          αp * (∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then Real.negMulLog ((r₂ : ℝ) / (M : ℝ)) else 0)) +
          (1 - αp) * (E_h - Real.negMulLog p) := by
      have hEd : E_diff_in =
          (∑ r₂ ∈ Finset.range (M + 1), binomialProb M r₂ p * entropyPolySym M L b r₂) -
          (∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then entropyPolySym M L b r₂ else 0)) - E_h +
          (∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then Real.negMulLog ((r₂ : ℝ) / (M : ℝ)) else 0))
              := by
        dsimp only [E_diff_in, E_h]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r₂ _ => ?_
        by_cases h : r₂ ≤ rMax
        · simp [h, not_lt.mpr h]; ring
        · simp [h, lt_of_not_ge h]
      rw [hEd]; ring
    rw [hsplit_eq]
    have htri : |αp * ((∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * entropyPolySym M L b r₂) - Real.negMulLog p) -
          αp * (∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then entropyPolySym M L b r₂ else 0)) +
          αp * (∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then Real.negMulLog ((r₂ : ℝ) / (M : ℝ)) else 0)) +
          (1 - αp) * (E_h - Real.negMulLog p)| ≤
        b / (L : ℝ) ^ 2 + 2 * (k : ℝ) ^ (-10 : ℤ) + (1 - αp) * (1 / (M : ℝ)) := by
      have h1 : |αp * ((∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * entropyPolySym M L b r₂) - Real.negMulLog p)| ≤
              b / (L : ℝ) ^ 2 := by
        rw [abs_mul, abs_of_nonneg hαp_bounds.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hαp_bounds.2).trans hpoly_bias
      have h2 : |αp * (∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then entropyPolySym M L b r₂ else 0))| ≤
          (k : ℝ) ^ (-10 : ℤ) := by
        rw [abs_mul, abs_of_nonneg hαp_bounds.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hαp_bounds.2).trans htail_poly
      have h3 : |αp * (∑ r₂ ∈ Finset.range (M + 1),
            binomialProb M r₂ p * (if rMax < r₂ then Real.negMulLog ((r₂ : ℝ) / (M : ℝ)) else 0))| ≤
          (k : ℝ) ^ (-10 : ℤ) := by
        rw [abs_mul, abs_of_nonneg hαp_bounds.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hαp_bounds.2).trans htail_h
      have h4 : |(1 - αp) * (E_h - Real.negMulLog p)| ≤ (1 - αp) * (1 / (M : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (by linarith [hαp_bounds.2])]
        exact mul_le_mul_of_nonneg_left hEh_bias (by linarith [hαp_bounds.2])
      refine (abs_add_le _ _).trans <| (add_le_add ((abs_add_le _ _).trans
        (add_le_add (abs_sub _ _) le_rfl)) le_rfl).trans ?_
      linarith only [h1, h2, h3, h4]
    refine htri.trans ?_
    by_cases hp_small : p ≤ b / 32
    · have h1mα : 1 - αp ≤ (k : ℝ) ^ (-10 : ℤ) := by
        have hsub : 1 - αp = ∑ r₁ ∈ Finset.range (M + 1),
            binomialProb M r₁ p * (1 - entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ))) := by
          dsimp only [αp]
          simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_binomialProb_eq_one]
        rw [hsub]
        have hle_ind : ∑ r₁ ∈ Finset.range (M + 1),
              binomialProb M r₁ p * (1 - entropySmoothRamp (b / 4) ((r₁ : ℝ) / (M : ℝ))) ≤
            ∑ r₁ ∈ Finset.range (M + 1),
              binomialProb M r₁ p * (if (M : ℝ) * b / 8 ≤ (r₁ : ℝ) then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun r₁ _ =>
            mul_le_mul_of_nonneg_left ?_ (binomialProb_nonneg M r₁ hp0 hp1)
          split_ifs with hr
          · linarith [(entropySmoothRamp_bounds (b / 4) ((r₁ : ℝ) / (M : ℝ))).1]
          · push Not at hr
            have hu : (r₁ : ℝ) / (M : ℝ) ≤ (b / 4) / 2 := by
              rw [div_le_iff₀ hM_pos]; linarith
            rw [entropySmoothRamp_eq_one (by positivity) hu, sub_self]
        refine hle_ind.trans ((binomialProb_tail_ge_exp M hp0 hp1 ((M : ℝ) * b / 8)).trans ?_)
        have h1 : Real.exp (2 * (M : ℝ) * p - (M : ℝ) * b / 8) ≤ (k : ℝ) ^ ((-10 : ℤ) : ℝ) := by
          have hk10 : (k : ℝ) ^ ((-10 : ℤ) : ℝ) = (k : ℝ) ^ (-10 : ℝ) := by norm_num
          rw [hk10, ← hexp_k 10]; exact Real.exp_le_exp.mpr (by nlinarith)
        exact h1.trans_eq (Real.rpow_intCast _ _)
      have h1M : (1 / (M : ℝ)) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hM1) hM_pos.le
      have hterm : (1 - αp) * (1 / (M : ℝ)) ≤ (k : ℝ) ^ (-10 : ℤ) :=
        (mul_le_of_le_one_right (by linarith [hαp_bounds.2]) h1M).trans h1mα
      have hnn : 0 ≤ 32 * p / ((M : ℝ) * b) := by positivity
      linarith only [hterm, hnn]
    · push Not at hp_small
      have hterm : (1 - αp) * (1 / (M : ℝ)) ≤ 32 * p / ((M : ℝ) * b) := by
        have h1 : (1 - αp) * (1 / (M : ℝ)) ≤ 1 / (M : ℝ) :=
          mul_le_of_le_one_left (by positivity) (by linarith [hαp_bounds.1])
        have h2 : 1 / (M : ℝ) ≤ 32 * p / ((M : ℝ) * b) := by
          rw [div_le_div_iff₀ hM_pos (by positivity)]
          nlinarith [hp_small, hM_pos]
        exact h1.trans h2
      have hnn : (0 : ℝ) ≤ (k : ℝ) ^ (-10 : ℤ) := by positivity
      linarith only [hterm, hnn]
  · -- `p > b`: `αp ≤ k^{-40}` kills `E_diff_in`, and `E_h` has bias `≤ 1 / M ≤ 32 * p / (M * b)`.
    push Not at hp_le_b
    obtain ⟨hpoly_diff, _, _⟩ :=
      abs_entropySplitSym_diff_le hk hL_ge hL_le h2LM (by linarith) hb_lo hb_hi hlogM_le
    have hEd_bd : |E_diff_in| ≤ 404 * (k : ℝ) ^ (1 / 25 : ℝ) := by
      calc |E_diff_in| ≤ ∑ r₂ ∈ Finset.range (M + 1),
              binomialProb M r₂ p * (if r₂ ≤ rMax then 404 * (k : ℝ) ^ (1 / 25 : ℝ) else 0) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r₂ _ => ?_)
            rw [abs_mul, abs_of_nonneg (binomialProb_nonneg M r₂ hp0 hp1)]
            refine mul_le_mul_of_nonneg_left ?_ (binomialProb_nonneg M r₂ hp0 hp1)
            split_ifs with hle
            · refine (hpoly_diff r₂ hle).trans ?_
              have : 404 * b * (k : ℝ) ^ (1 / 25 : ℝ) ≤ 404 * 1 * (k : ℝ) ^ (1 / 25 : ℝ) := by
                have : 0 ≤ (k : ℝ) ^ (1 / 25 : ℝ) := by positivity
                nlinarith
              linarith
            · simp
        _ ≤ ∑ r₂ ∈ Finset.range (M + 1),
              binomialProb M r₂ p * (404 * (k : ℝ) ^ (1 / 25 : ℝ)) :=
            Finset.sum_le_sum fun r₂ _ => mul_le_mul_of_nonneg_left
              (by
                by_cases h : r₂ ≤ rMax
                · simp only [h, ↓reduceIte, le_rfl]
                · simp only [h, ↓reduceIte]; positivity)
              (binomialProb_nonneg M r₂ hp0 hp1)
        _ = 404 * (k : ℝ) ^ (1 / 25 : ℝ) := by
            rw [← Finset.sum_mul, sum_binomialProb_eq_one, one_mul]
    have hα_le : αp ≤ (k : ℝ) ^ (-40 : ℝ) := by
      have hle_ind : αp ≤ ∑ r₁ ∈ Finset.range (M + 1),
            binomialProb M r₁ p * (if (r₁ : ℝ) ≤ (M : ℝ) * b / 4 then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun r₁ _ =>
          mul_le_mul_of_nonneg_left ?_ (binomialProb_nonneg M r₁ hp0 hp1)
        split_ifs with hr
        · exact (entropySmoothRamp_bounds _ _).2
        · push Not at hr
          have hu : b / 4 ≤ (r₁ : ℝ) / (M : ℝ) := by rw [le_div_iff₀ hM_pos]; linarith
          rw [entropySmoothRamp_eq_zero (by positivity) hu]
      refine hle_ind.trans ((binomialProb_tail_le_exp M hp0 hp1 ((M : ℝ) * b / 4)).trans ?_)
      rw [← hexp_k 40]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hprod_le : |αp * E_diff_in| ≤ (k : ℝ) ^ (-10 : ℤ) := by
      rw [abs_mul, abs_of_nonneg hαp_bounds.1]
      have h404 : (404 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ) :=
        (by norm_num : (404 : ℝ) ≤ (2 : ℝ) ^ (16 : ℕ)).trans
          (rpow_ge_of_pow_two_le_ent (m := 400) (n := 16) hk (by norm_num) (by norm_num))
      calc αp * |E_diff_in|
          ≤ (k : ℝ) ^ (-40 : ℝ) * (404 * (k : ℝ) ^ (1 / 25 : ℝ)) :=
            mul_le_mul hα_le hEd_bd (abs_nonneg _) (by positivity)
        _ ≤ (k : ℝ) ^ (-40 : ℝ) * ((k : ℝ) ^ (1 / 25 : ℝ) * (k : ℝ) ^ (1 / 25 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h404 (by positivity))
              (by positivity)
        _ = (k : ℝ) ^ (-40 + 1 / 25 + 1 / 25 : ℝ) := by
            rw [← mul_assoc, ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
        _ ≤ (k : ℝ) ^ ((-10 : ℤ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hk_ge1 (by norm_num)
        _ = (k : ℝ) ^ (-10 : ℤ) := Real.rpow_intCast _ _
    have hEh_32 : 1 / (M : ℝ) ≤ 32 * p / ((M : ℝ) * b) := by
      rw [div_le_div_iff₀ hM_pos (by positivity)]; nlinarith
    have htri := abs_add_le (αp * E_diff_in) (E_h - Real.negMulLog p)
    have halg : αp * E_diff_in + E_h - Real.negMulLog p =
        αp * E_diff_in + (E_h - Real.negMulLog p) := by ring
    rw [halg]
    have hnn1 : 0 ≤ b / (L : ℝ) ^ 2 := by positivity
    have hnn2 : (0 : ℝ) ≤ (k : ℝ) ^ (-10 : ℤ) := by positivity
    linarith only [htri, hprod_le, hEh_bias, hEh_32, hnn1, hnn2]


end

end Papers.arxiv_2403_09033
