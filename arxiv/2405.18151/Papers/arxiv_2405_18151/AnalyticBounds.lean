module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Frei, Matthias Gehnen, Dennis Komm,
   Rastislav Královič, Richard Královič, Peter Rossmanith, Moritz Stocker, "Tree Coloring:
   Random Order and Predictions", arXiv:2405.18151, https://arxiv.org/abs/2405.18151. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic and Factorial Bounds

Analytic inequalities used in the competitive-ratio analyses of *Tree Coloring: Random Order and
Predictions* (`arXiv:2405.18151`):

- `claim_factorial_tail` (Claim `claimfactorial`, `main.tex:267-270`):
  `∑' k, 1 / (s + k)! ≤ 2 / s!` for `s ≥ 1` (and finite-sum corollary).
- `lemma_stirling_factorial_lower` (Lemma `lem2`, `main.tex:235-239`):
  for `n ≥ 3`, `c ≥ e`, and `ℓ ≥ c * log₂ n / log₂ log₂ n`,
  `ℓ! ≥ n ^ (c * (1 - log₂ e / e)) ≥ n ^ (0.469 * c)`.
- Concrete numerical inequalities for `AdviceFirstFit`, `AdviceCBip` (`n ≥ 1500`), and `CBip`
  (`n ≥ 5770` and the asymptotic `2 log₂ n - 2 + ε` bound).
-/

public section

namespace Papers.arxiv_2405_18151

open Real Filter

/-! ### Factorial Tail Bounds (`claimfactorial`) -/

private theorem factorial_add_ge_mul_two_pow {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    s.factorial * 2 ^ k ≤ (s + k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show s + (k + 1) = (s + k) + 1 by omega, Nat.factorial_succ, pow_succ]
    have h2 : 2 ≤ s + k + 1 := by omega
    calc s.factorial * (2 ^ k * 2)
        = 2 * (s.factorial * 2 ^ k) := by ring
      _ ≤ (s + k + 1) * (s + k).factorial := Nat.mul_le_mul h2 ih

/-- Summability of the shifted reciprocal factorial tail `k ↦ 1 / (s + k)!`. -/
theorem summable_inv_factorial_shift (s : ℕ) :
    Summable (fun k : ℕ => (1 : ℝ) / ((s + k).factorial : ℝ)) := by
  have hgeo : Summable (fun k : ℕ => (2 : ℝ) * ((1 / 2 : ℝ) ^ k)) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hgeo
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · cases k with
    | zero => norm_num
    | succ k =>
      have hfac := factorial_add_ge_mul_two_pow (s := 1) le_rfl k
      have hfac' : ((2 : ℝ) ^ k) ≤ ((k + 1).factorial : ℝ) := by
        have : 1 * 2 ^ k ≤ (1 + k).factorial := hfac
        simpa [add_comm] using (Nat.cast_le (α := ℝ)).mpr this
      have h1 : (1 : ℝ) / ((0 + (k + 1)).factorial : ℝ) ≤ 1 / (2 : ℝ) ^ k := by
        simpa using one_div_le_one_div_of_le (by positivity) hfac'
      have h2 : (1 : ℝ) / (2 : ℝ) ^ k = 2 * ((1 / 2 : ℝ) ^ (k + 1)) := by
        rw [pow_succ, one_div_pow]
        ring
      linarith
  · have hfac := factorial_add_ge_mul_two_pow hpos k
    have hfac' : (1 : ℝ) * (2 : ℝ) ^ k ≤ ((s + k).factorial : ℝ) := by
      have h1 : 1 * 2 ^ k ≤ s.factorial * 2 ^ k :=
        Nat.mul_le_mul_right _ (Nat.factorial_pos s)
      exact_mod_cast h1.trans hfac
    calc (1 : ℝ) / ((s + k).factorial : ℝ)
        ≤ 1 / ((2 : ℝ) ^ k) := by
          simpa using one_div_le_one_div_of_le (by positivity) hfac'
      _ = (1 / 2 : ℝ) ^ k := by rw [one_div_pow]
      _ ≤ 2 * (1 / 2 : ℝ) ^ k := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) k]

/-- Claim `claimfactorial` (`main.tex:267-270`): for any `s ≥ 1`,
`∑_{ℓ ≥ s} 1 / ℓ! ≤ 2 / s!`. -/
theorem claim_factorial_tail {s : ℕ} (hs : 1 ≤ s) :
    ∑' k : ℕ, (1 : ℝ) / ((s + k).factorial : ℝ) ≤ 2 / (s.factorial : ℝ) := by
  have hgeo : HasSum (fun k : ℕ => (1 / (s.factorial : ℝ)) * (1 / 2 : ℝ) ^ k)
      ((1 / (s.factorial : ℝ)) * (1 - 1 / 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hle : ∀ k : ℕ, (1 : ℝ) / ((s + k).factorial : ℝ) ≤
      (1 / (s.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hfac : (s.factorial : ℝ) * (2 : ℝ) ^ k ≤ ((s + k).factorial : ℝ) := by
      exact_mod_cast factorial_add_ge_mul_two_pow hs k
    have hpos : (0 : ℝ) < (s.factorial : ℝ) * (2 : ℝ) ^ k := by positivity
    calc (1 : ℝ) / ((s + k).factorial : ℝ)
        ≤ 1 / ((s.factorial : ℝ) * (2 : ℝ) ^ k) := one_div_le_one_div_of_le hpos hfac
      _ = (1 / (s.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
        rw [one_div_pow, one_div_mul_one_div]
  have hsum_le : ∑' k : ℕ, (1 : ℝ) / ((s + k).factorial : ℝ) ≤
      (1 / (s.factorial : ℝ)) * (1 - 1 / 2)⁻¹ := by
    rw [← hgeo.tsum_eq]
    exact Summable.tsum_le_tsum hle (summable_inv_factorial_shift s) hgeo.summable
  have hrhs : (1 / (s.factorial : ℝ)) * (1 - 1 / 2)⁻¹ = 2 / (s.factorial : ℝ) := by ring
  linarith

/-- Finite-sum form of Claim `claimfactorial`: for `s ≥ 1` and any `N`,
`∑ ℓ ∈ Finset.Ico s N, 1 / ℓ! ≤ 2 / s!`. -/
theorem sum_inv_factorial_Ico_le {s N : ℕ} (hs : 1 ≤ s) :
    ∑ ℓ ∈ Finset.Ico s N, (1 : ℝ) / (ℓ.factorial : ℝ) ≤ 2 / (s.factorial : ℝ) := by
  have hshift : ∑ ℓ ∈ Finset.Ico s N, (1 : ℝ) / (ℓ.factorial : ℝ) =
      ∑ k ∈ Finset.range (N - s), (1 : ℝ) / ((s + k).factorial : ℝ) := by
    refine Finset.sum_bij (fun ℓ _ => ℓ - s) ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      rw [Finset.mem_Ico] at hℓ
      rw [Finset.mem_range]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Ico] at ha hb
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨s + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro ℓ hℓ
      rw [Finset.mem_Ico] at hℓ
      have hsub : s + (ℓ - s) = ℓ := by omega
      rw [hsub]
  rw [hshift]
  exact (Summable.sum_le_tsum (Finset.range (N - s)) (fun _ _ => by positivity)
    (summable_inv_factorial_shift s)).trans (claim_factorial_tail hs)

/-! ### Stirling Lower Bound (`lem2`) -/

/-- For every `n ≥ 3`, `0 < Real.logb 2 (Real.logb 2 n)`. -/
theorem logb_two_logb_two_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  have h1 : (1 : ℝ) < Real.logb 2 (n : ℝ) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    simpa using this
  exact Real.logb_pos (by norm_num) h1

/-- Constant `log₂ e / e < 0.531`, hence `1 - log₂ e / e ≥ 0.469`. -/
theorem one_sub_logb_exp_div_exp_ge :
    (469 / 1000 : ℝ) ≤ 1 - Real.logb 2 (Real.exp 1) / Real.exp 1 := by
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlogb : Real.logb 2 (Real.exp 1) = 1 / Real.log 2 := by
    rw [Real.logb, Real.log_exp]
  rw [hlogb, div_div]
  have hpos : (0 : ℝ) < Real.log 2 * Real.exp 1 := by positivity
  have hprod : (1 : ℝ) ≤ (531 / 1000 : ℝ) * (Real.log 2 * Real.exp 1) := by
    nlinarith
  have hdiv : 1 / (Real.log 2 * Real.exp 1) ≤ 531 / 1000 := by
    rw [div_le_iff₀ hpos]
    linarith
  linarith

/-- The constant `2e / (e - log₂ e)` is at least `e`. -/
theorem exp_le_threshold_const :
    Real.exp 1 ≤ 2 * Real.exp 1 / (Real.exp 1 - Real.logb 2 (Real.exp 1)) := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hdiff_pos : 0 < Real.exp 1 - Real.logb 2 (Real.exp 1) := by
    have hge := one_sub_logb_exp_div_exp_ge
    have h1 : (0 : ℝ) < 1 - Real.logb 2 (Real.exp 1) / Real.exp 1 := by linarith
    have h2 : (1 - Real.logb 2 (Real.exp 1) / Real.exp 1) * Real.exp 1 =
        Real.exp 1 - Real.logb 2 (Real.exp 1) := by field_simp
    nlinarith
  rw [le_div_iff₀ hdiff_pos]
  have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb_gt : (1.4 : ℝ) < Real.logb 2 (Real.exp 1) := by
    rw [Real.logb, Real.log_exp, lt_div_iff₀ hlog2_pos]
    linarith
  nlinarith

/-- Threshold equivalence: if `c ≥ 2e / (e - log₂ e)`, then `2 ≤ c * (1 - log₂ e / e)`. -/
theorem two_le_mul_one_sub_logb_exp {c : ℝ}
    (hc : 2 * Real.exp 1 / (Real.exp 1 - Real.logb 2 (Real.exp 1)) ≤ c) :
    2 ≤ c * (1 - Real.logb 2 (Real.exp 1) / Real.exp 1) := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hge := one_sub_logb_exp_div_exp_ge
  have h1 : (0 : ℝ) < 1 - Real.logb 2 (Real.exp 1) / Real.exp 1 := by linarith
  have hEq : 2 * Real.exp 1 / (Real.exp 1 - Real.logb 2 (Real.exp 1)) =
      2 / (1 - Real.logb 2 (Real.exp 1) / Real.exp 1) := by
    field_simp
  rw [hEq, div_le_iff₀ h1] at hc
  linarith

/-- For every `ℓ ≥ 1`, `(ℓ / e) ^ ℓ ≤ ℓ!`. -/
private theorem div_exp_pow_le_factorial {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((ℓ : ℝ) / Real.exp 1) ^ ℓ ≤ (ℓ.factorial : ℝ) := by
  have hst := Stirling.le_factorial_stirling ℓ
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (ℓ : ℝ)) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hℓr : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    nlinarith
  have hpow_nonneg : (0 : ℝ) ≤ ((ℓ : ℝ) / Real.exp 1) ^ ℓ := by positivity
  nlinarith

/-- For every `y > 0`, `log₂ y ≤ (log₂ e / e) * y`. -/
private theorem logb_two_le_mul {y : ℝ} (hy : 0 < y) :
    Real.logb 2 y ≤ (Real.logb 2 (Real.exp 1) / Real.exp 1) * y := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hln : Real.log y ≤ y / Real.exp 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy he)
    rw [Real.log_div hy.ne' he.ne', Real.log_exp] at h
    linarith
  rw [Real.logb, Real.logb, Real.log_exp]
  have hdiv : Real.log y / Real.log 2 ≤ (y / Real.exp 1) / Real.log 2 :=
    div_le_div_of_nonneg_right hln hlog2.le
  calc Real.log y / Real.log 2
      ≤ (y / Real.exp 1) / Real.log 2 := hdiv
    _ = 1 / Real.log 2 / Real.exp 1 * y := by ring

/-- Lemma `lem2` (`main.tex:235-239`): for `n ≥ 3`, `c ≥ e`, and
`ℓ ≥ c * log₂ n / log₂ log₂ n`,
`ℓ! ≥ n ^ (c * (1 - log₂ e / e)) ≥ n ^ (0.469 * c)`. -/
theorem lemma_stirling_factorial_lower {n ℓ : ℕ} {c : ℝ}
    (hn : 3 ≤ n) (hc : Real.exp 1 ≤ c)
    (hℓ : c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ (ℓ : ℝ)) :
    (n : ℝ) ^ (c * (1 - Real.logb 2 (Real.exp 1) / Real.exp 1)) ≤ (ℓ.factorial : ℝ) ∧
    (n : ℝ) ^ ((469 / 1000 : ℝ) * c) ≤
      (n : ℝ) ^ (c * (1 - Real.logb 2 (Real.exp 1) / Real.exp 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hc_pos : (0 : ℝ) < c := lt_of_lt_of_le he_pos hc
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hy_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := logb_two_logb_two_pos hn
  set y : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
  have hℓ_pos_real : (0 : ℝ) < (ℓ : ℝ) := lt_of_lt_of_le (by positivity) hℓ
  have hℓ_ge1 : 1 ≤ ℓ := by
    by_contra h0
    have hzero : ℓ = 0 := by omega
    subst hzero
    simp at hℓ_pos_real
  have hdiv_ge : Real.logb 2 (n : ℝ) / y ≤ (ℓ : ℝ) / Real.exp 1 := by
    have h1 : Real.exp 1 * (Real.logb 2 (n : ℝ) / y) ≤ c * (Real.logb 2 (n : ℝ) / y) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    rw [le_div_iff₀ he_pos]
    linarith
  have hlog_ge : y - Real.logb 2 y ≤ Real.logb 2 ((ℓ : ℝ) / Real.exp 1) := by
    have hmono := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hdiv_ge
    rw [Real.logb_div hlogn_pos.ne' hy_pos.ne'] at hmono
    exact hmono
  have hfactor : (1 - Real.logb 2 (Real.exp 1) / Real.exp 1) * y ≤ y - Real.logb 2 y := by
    have := logb_two_le_mul hy_pos
    linarith
  have hfactor_pos : 0 ≤ (1 - Real.logb 2 (Real.exp 1) / Real.exp 1) * y := by
    have := one_sub_logb_exp_div_exp_ge
    nlinarith
  have hexp_ge : c * Real.logb 2 (n : ℝ) * (1 - Real.logb 2 (Real.exp 1) / Real.exp 1) ≤
      (ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) / Real.exp 1) := by
    have hmul := mul_le_mul hℓ (hfactor.trans hlog_ge) hfactor_pos (by positivity)
    have hsimp : c * (Real.logb 2 (n : ℝ) / y) *
        ((1 - Real.logb 2 (Real.exp 1) / Real.exp 1) * y) =
        c * Real.logb 2 (n : ℝ) * (1 - Real.logb 2 (Real.exp 1) / Real.exp 1) := by
      field_simp
    linarith
  have hrpow1 : (n : ℝ) ^ (c * (1 - Real.logb 2 (Real.exp 1) / Real.exp 1)) =
      (2 : ℝ) ^ (c * Real.logb 2 (n : ℝ) * (1 - Real.logb 2 (Real.exp 1) / Real.exp 1)) := by
    have hn2 : (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
      (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
    conv_lhs => rw [hn2]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hrpow2 : ((ℓ : ℝ) / Real.exp 1) ^ ℓ =
      (2 : ℝ) ^ ((ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) / Real.exp 1)) := by
    have hbase : (ℓ : ℝ) / Real.exp 1 = (2 : ℝ) ^ Real.logb 2 ((ℓ : ℝ) / Real.exp 1) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    conv_lhs => rw [← Real.rpow_natCast, hbase]
    rw [← Real.rpow_mul (by norm_num), mul_comm]
  constructor
  · calc (n : ℝ) ^ (c * (1 - Real.logb 2 (Real.exp 1) / Real.exp 1))
        = (2 : ℝ) ^ (c * Real.logb 2 (n : ℝ) * (1 - Real.logb 2 (Real.exp 1) / Real.exp 1)) :=
          hrpow1
      _ ≤ (2 : ℝ) ^ ((ℓ : ℝ) * Real.logb 2 ((ℓ : ℝ) / Real.exp 1)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
      _ = ((ℓ : ℝ) / Real.exp 1) ^ ℓ := hrpow2.symm
      _ ≤ (ℓ.factorial : ℝ) := div_exp_pow_le_factorial hℓ_ge1
  · refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
    have := one_sub_logb_exp_div_exp_ge
    nlinarith

/-! ### Numerical Threshold Inequalities for Sections 3.1 and 3.2 -/

/-- `3 - log₂ 3 ≤ 1.4151` (`main.tex:420`). -/
theorem three_sub_logb_two_three_le :
    (3 : ℝ) - Real.logb 2 3 ≤ 14151 / 10000 := by
  have hlog : (84 / 53 : ℝ) ≤ Real.logb 2 3 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
    have hpow : ((2 : ℝ) ^ (84 / 53 : ℝ)) ^ (53 : ℕ) ≤ (3 : ℝ) ^ (53 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      have h84 : (84 / 53 : ℝ) * (53 : ℕ) = (84 : ℕ) := by norm_num
      rw [h84, Real.rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : (53 : ℕ) ≠ 0) (by positivity) hpow
  linarith

/-- For `n ≥ 1500`, `2 * log₂ (n + 2) + 3 - 2 * log₂ 5 ≤ 2 * log₂ n - 1.64` (`main.tex:588-589`). -/
theorem adviceCBip_num_bound {n : ℕ} (hn : 1500 ≤ n) :
    2 * Real.logb 2 ((n : ℝ) + 2) + 3 - 2 * Real.logb 2 5 ≤
      2 * Real.logb 2 (n : ℝ) - 164 / 100 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (1500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfrac : ((n : ℝ) + 2) / (n : ℝ) ≤ 751 / 750 := by
    rw [div_le_iff₀ hn_pos]
    linarith
  have hlog_step : Real.logb 2 ((n : ℝ) + 2) - Real.logb 2 (n : ℝ) ≤
      Real.logb 2 (751 / 750 : ℝ) := by
    rw [← Real.logb_div (by positivity) hn_pos.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hfrac
  have hkey : Real.logb 2 (751 / 750 : ℝ) + (232 / 100 : ℝ) ≤ Real.logb 2 5 := by
    have hrhs : (232 / 100 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (58 / 25 : ℝ)) := by
      rw [Real.logb_rpow (by norm_num) (by norm_num)]
      norm_num
    rw [hrhs, ← Real.logb_mul (by norm_num) (by positivity)]
    refine Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_
    have hpow : ((751 / 750 : ℝ) * (2 : ℝ) ^ (58 / 25 : ℝ)) ^ (25 : ℕ) ≤ (5 : ℝ) ^ (25 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      have h58 : (58 / 25 : ℝ) * (25 : ℕ) = (58 : ℕ) := by norm_num
      rw [h58, Real.rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : (25 : ℕ) ≠ 0) (by positivity) hpow
  linarith

/-- Second-order upper bound for the natural logarithm: for all `x ≥ 0`,
`Real.log (1 + x) ≤ x - x ^ 2 / (2 * (1 + x))`. -/
private theorem log_one_add_le_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / (2 * (1 + x)) := by
  let f : ℝ → ℝ := fun t => t - t ^ 2 / (2 * (1 + t)) - Real.log (1 + t)
  have hf0 : f 0 = 0 := by simp [f]
  suffices hmono : MonotoneOn f (Set.Ici 0) by
    have hle := hmono (Set.mem_Ici.mpr le_rfl) hx hx
    rw [hf0] at hle
    dsimp [f] at hle
    linarith
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · refine ContinuousOn.sub (ContinuousOn.sub continuousOn_id ?_) ?_
    · refine ContinuousOn.div (continuousOn_pow 2)
        (continuousOn_const.mul (continuousOn_const.add continuousOn_id)) ?_
      intro t ht
      have ht' : (0 : ℝ) ≤ t := ht
      positivity
    · refine ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_
      intro t ht
      have ht' : (0 : ℝ) ≤ t := ht
      positivity
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : (0 : ℝ) < t := ht
    have h1t : (1 : ℝ) + t ≠ 0 := by positivity
    have h2t : (2 : ℝ) * (1 + t) ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun u : ℝ => u - u ^ 2 / (2 * (1 + u)))
        (1 - ((2 * t) * (2 * (1 + t)) - t ^ 2 * 2) / (2 * (1 + t)) ^ 2) t := by
      refine (hasDerivAt_id t).sub ?_
      have hnum : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hden : HasDerivAt (fun u : ℝ => 2 * (1 + u)) 2 t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).const_mul 2
      exact hnum.div hden h2t
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1t
      simpa using this
    exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have ht' : (0 : ℝ) < t := ht
    have h1t : (1 : ℝ) + t ≠ 0 := by positivity
    have h2t : (2 : ℝ) * (1 + t) ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun u : ℝ => u - u ^ 2 / (2 * (1 + u)))
        (1 - ((2 * t) * (2 * (1 + t)) - t ^ 2 * 2) / (2 * (1 + t)) ^ 2) t := by
      refine (hasDerivAt_id t).sub ?_
      have hnum : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hden : HasDerivAt (fun u : ℝ => 2 * (1 + u)) 2 t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).const_mul 2
      exact hnum.div hden h2t
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log h1t
      simpa using this
    have hdf : HasDerivAt f
        (1 - ((2 * t) * (2 * (1 + t)) - t ^ 2 * 2) / (2 * (1 + t)) ^ 2 - 1 / (1 + t)) t :=
      hd1.sub hd2
    rw [hdf.deriv]
    have halg : 1 - ((2 * t) * (2 * (1 + t)) - t ^ 2 * 2) / (2 * (1 + t)) ^ 2 - 1 / (1 + t) =
        t ^ 2 / (2 * (1 + t) ^ 2) := by
      field_simp
      ring
    rw [halg]
    positivity

/-- For `n ≥ 5770`, `2 * log₂ (n + 2) - 2 ≤ 2 * log₂ n - 1.999` (`main.tex:618`). -/
theorem cbip_num_bound {n : ℕ} (hn : 5770 ≤ n) :
    2 * Real.logb 2 ((n : ℝ) + 2) - 2 ≤ 2 * Real.logb 2 (n : ℝ) - 1999 / 1000 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (5770 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfrac : ((n : ℝ) + 2) / (n : ℝ) ≤ 1 + 1 / 2885 := by
    rw [div_le_iff₀ hn_pos]
    linarith
  have hlog_step : Real.logb 2 ((n : ℝ) + 2) - Real.logb 2 (n : ℝ) ≤
      Real.logb 2 (1 + 1 / 2885 : ℝ) := by
    rw [← Real.logb_div (by positivity) hn_pos.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hfrac
  have hquad := log_one_add_le_quad (x := (1 / 2885 : ℝ)) (by norm_num)
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hbound : 2 * Real.logb 2 (1 + 1 / 2885 : ℝ) ≤ 1 / 1000 := by
    rw [Real.logb]
    rw [show 2 * (Real.log (1 + 1 / 2885) / Real.log 2) =
      (2 * Real.log (1 + 1 / 2885)) / Real.log 2 by ring]
    rw [div_le_iff₀ hlog2_pos]
    linarith
  linarith

/-- Asymptotic `CBip` bound (`main.tex:618-619`): for every `ε > 0`, there exists `N` such that
for all `n ≥ N`, `2 * log₂ (n + 2) - 2 ≤ 2 * log₂ n - 2 + ε`. -/
theorem cbip_asymptotic_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      2 * Real.logb 2 ((n : ℝ) + 2) - 2 ≤ 2 * Real.logb 2 (n : ℝ) - 2 + ε := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / (ε * Real.log 2))
  refine ⟨max N 1, le_max_right _ _, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := (le_max_right N 1).trans hn
    positivity
  have hN_le : (4 / (ε * Real.log 2)) < (n : ℝ) := by
    have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N 1).trans hn
    linarith
  have hlog_le : Real.log (((n : ℝ) + 2) / (n : ℝ)) ≤ 2 / (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2) hn_pos)
    have hsub : ((n : ℝ) + 2) / (n : ℝ) - 1 = 2 / (n : ℝ) := by field_simp; ring
    linarith
  have hstep : 2 * (Real.logb 2 ((n : ℝ) + 2) - Real.logb 2 (n : ℝ)) ≤ ε := by
    rw [← Real.logb_div (by positivity) hn_pos.ne', Real.logb]
    rw [show 2 * (Real.log (((n : ℝ) + 2) / (n : ℝ)) / Real.log 2) =
      (2 * Real.log (((n : ℝ) + 2) / (n : ℝ))) / Real.log 2 by ring]
    rw [div_le_iff₀ hlog2_pos]
    have h1 : 4 / (n : ℝ) ≤ ε * Real.log 2 := by
      rw [div_le_iff₀ hn_pos]
      rw [div_lt_iff₀ (by positivity)] at hN_le
      linarith
    have h2 : 2 * (2 / (n : ℝ)) = 4 / (n : ℝ) := by ring
    linarith
  linarith

end Papers.arxiv_2405_18151

end
