module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonjun Lee, Hyukjoon Kwon, Gil Young Cho,
   "Fast pseudothermalization", arXiv:2411.03974, https://arxiv.org/abs/2411.03974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Papers.arxiv_2411_03974.ConjunctionRank
public import Papers.arxiv_2411_03974.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Rank-Failure Decay and Negligibility for Algorithms 1–5 (`arXiv:2411.03974`)

This module derives explicit finite-sample exponential decay bounds and `Cslib.Crypto.Negligible`
rank-failure theorems from the master inequalities of `ConjunctionRank` across Theorems 1–4 and
Theorem 6:

* `rmc_ccx_fail_prob_iid_le_exp` & `rmc_ccx_fail_prob_distinct_le_exp`: CCX (`m = 2`,
  Theorems 1 & 3).
* `rmc_mcx_fail_prob_iid_le_exp` & `rmc_mcx_fail_prob_distinct_le_exp`: MCX (`m = ⌈log_2 t⌉`,
  Theorems 2 & 4).
* `prmc_mcx_fail_prob_distinct_le_exp` & `negligible_prmc_mcx_rank_failure`: parallel MCZ
  (`m = ⌈log_2 t⌉`, Theorem 6 for all `2 ≤ t = poly(n)`).
* `negligible_prmc_logn_rank_failure`: literal `m = ⌈log_2 n⌉` parallel MCZ
  (`n ≤ t ≤ n^2 / (400 ⌈log_2 n⌉)`).
-/

public section

namespace Papers.arxiv_2411_03974

open scoped BigOperators NNReal ENNReal
open Filter Cslib.Probability

/-! ### Universal Analytic Sum Bounds on `\sum_{w=1}^t \binom{t}{w} M_1(m, w, \lambda)^R` -/

private theorem pow_le_three_pow_mul_factorial (w : ℕ) :
    (w : ℝ) ^ w ≤ 3 ^ w * (w.factorial : ℝ) := by
  induction w with
  | zero => simp
  | succ w ih =>
    by_cases hw0 : w = 0
    · subst hw0; norm_num
    · have hwpos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
      have h1plus : (1 + 1 / (w : ℝ)) ^ w ≤ 3 := by
        have hexp : (1 + 1 / (w : ℝ)) ^ w ≤ Real.exp 1 := by
          calc
            (1 + 1 / (w : ℝ)) ^ w ≤ (Real.exp (1 / (w : ℝ))) ^ w :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (w : ℝ))]) w
            _ = Real.exp ((w : ℝ) * (1 / (w : ℝ))) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp 1 := by rw [mul_one_div_cancel hwpos.ne']
        have he3 : Real.exp 1 ≤ 3 := by
          have h1 := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) (n := 4)
            (by norm_num)
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            Nat.factorial] at h1
          norm_num at h1; linarith
        linarith
      have hratio : ((w + 1 : ℕ) : ℝ) ^ (w + 1) =
          ((w + 1 : ℕ) : ℝ) * ((1 + 1 / (w : ℝ)) ^ w * (w : ℝ) ^ w) := by
        rw [pow_succ']
        congr 1; rw [← mul_pow]; congr 1
        push_cast; field_simp [hwpos.ne']
      rw [hratio, Nat.factorial_succ, Nat.cast_mul, pow_succ']
      have hstep : (1 + 1 / (w : ℝ)) ^ w * (w : ℝ) ^ w ≤ 3 * (3 ^ w * (w.factorial : ℝ)) :=
        mul_le_mul h1plus ih (by positivity) (by positivity)
      calc
        ((w + 1 : ℕ) : ℝ) * ((1 + 1 / (w : ℝ)) ^ w * (w : ℝ) ^ w)
          ≤ ((w + 1 : ℕ) : ℝ) * (3 * (3 ^ w * (w.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = 3 * 3 ^ w * (((w + 1 : ℕ) : ℝ) * (w.factorial : ℝ)) := by ring

private theorem choose_le_three_mul_div_pow (t w : ℕ) (hw : 1 ≤ w) :
    (Nat.choose t w : ℝ) ≤ (3 * (t : ℝ) / (w : ℝ)) ^ w := by
  have hwpos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hdesc : (Nat.choose t w : ℝ) * (w.factorial : ℝ) ≤ (t : ℝ) ^ w := by
    have hnat : Nat.choose t w * w.factorial ≤ t ^ w := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow t w
    exact_mod_cast hnat
  have hstir := pow_le_three_pow_mul_factorial w
  rw [div_pow, mul_pow, le_div_iff₀ (by positivity)]
  calc
    (Nat.choose t w : ℝ) * (w : ℝ) ^ w
      ≤ (Nat.choose t w : ℝ) * (3 ^ w * (w.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hstir (by positivity)
    _ = 3 ^ w * ((Nat.choose t w : ℝ) * (w.factorial : ℝ)) := by ring
    _ ≤ 3 ^ w * (t : ℝ) ^ w := mul_le_mul_of_nonneg_left hdesc (by positivity)

private theorem sum_Icc_choose_le (t : ℕ) :
    ∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ) ≤ (2 : ℝ) ^ t := by
  have hsub : Finset.Icc 1 t ⊆ Finset.range (t + 1) := fun w hw =>
    Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hw; omega)
  calc
    ∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ)
      ≤ ∑ w ∈ Finset.range (t + 1), (Nat.choose t w : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (2 : ℝ) ^ t := by exact_mod_cast Nat.sum_range_choose t

private theorem sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 3
    · subst hk; norm_num
    · have hk4 : 4 ≤ k := by omega
      have hih := ih hk4
      rw [pow_succ' 2 k]
      nlinarith

private theorem mul_sq_le_two_pow_of_ge20 {m : ℕ} (hm : 20 ≤ m) : 1600 * m ^ 2 ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 19
    · subst hk; norm_num
    · have hk20 : 20 ≤ k := by omega
      have hih := ih hk20
      rw [pow_succ' 2 k]
      nlinarith

private theorem log_ge_three_of_ge25 {x : ℝ} (hx : 25 ≤ x) : 3 ≤ Real.log x := by
  have he3 : Real.exp 3 ≤ 25 := by
    have hb := Real.exp_bound' (x := (1 : ℝ)) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    have he1 : Real.exp 1 ≤ 275 / 100 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
      norm_num at hb; linarith
    have hp3 : (Real.exp 1) ^ 3 ≤ (275 / 100 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he1 3
    rw [← Real.exp_nat_mul] at hp3; norm_num at hp3 ⊢; linarith
  calc
    (3 : ℝ) = Real.log (Real.exp 3) := (Real.log_exp 3).symm
    _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 3) (he3.trans hx)

private theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have he : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hb := Real.exp_bound' (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb; linarith
  calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2 : ℝ)) := (Real.log_exp _).symm
    _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) he

private theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
    _ = 1 := Real.log_exp 1

private theorem log_ge_one_of_ge4 {n : ℕ} (hn : 4 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have h2 : (2 : ℝ) * 2 ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
  have hmul : Real.log 2 + Real.log 2 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_le_log (by norm_num) h2
  linarith [half_le_log_two]

private theorem le_div_four_pow_four {B w : ℝ} (hB : 10000 ≤ B) (hw : 0 < w)
    (hwsq : w ^ 2 ≤ B) : B ≤ (B / (4 * w)) ^ 4 := by
  rw [div_pow, le_div_iff₀ (by positivity)]
  have h1 : (w ^ 2) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hwsq 2
  have h2 : 256 * (w ^ 2) ^ 2 ≤ B ^ 3 := by
    have h3 : 256 * B ^ 2 ≤ B * B ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B)
    linarith [show B ^ 3 = B * B ^ 2 by ring]
  rw [show B * (4 * w) ^ 4 = B * (256 * (w ^ 2) ^ 2) by ring, show B ^ 4 = B * B ^ 3 by ring]
  exact mul_le_mul_of_nonneg_left h2 (by linarith)

private theorem sum_Icc_three_way_le {t : ℕ} (ht1 : 1 ≤ t) (E : ℝ) (f : ℕ → ℝ)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hterm : ∀ w ∈ Finset.Icc 1 t,
      f w ≤ (if w = 1 then (t : ℝ) * Real.exp (-E) else 0) +
        (if P w then Real.exp (-E) else 0) +
        (if Q w then (Nat.choose t w : ℝ) * ((2 : ℝ) ^ t)⁻¹ * Real.exp (-E) else 0)) :
    ∑ w ∈ Finset.Icc 1 t, f w ≤ 3 * (t : ℝ) * Real.exp (-E) := by
  have h1 : ∑ w ∈ Finset.Icc 1 t, (if w = 1 then (t : ℝ) * Real.exp (-E) else 0) ≤
      (t : ℝ) * Real.exp (-E) := by
    rw [Finset.sum_ite_eq']
    by_cases h : 1 ∈ Finset.Icc 1 t
    · simp only [h, ↓reduceIte, le_refl]
    · simp only [h, ↓reduceIte]; positivity
  have h2 : ∑ w ∈ Finset.Icc 1 t, (if P w then Real.exp (-E) else 0) ≤
      (t : ℝ) * Real.exp (-E) :=
    (Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]).trans
      (by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp)
  have h3 : ∑ w ∈ Finset.Icc 1 t,
      (if Q w then (Nat.choose t w : ℝ) * ((2 : ℝ) ^ t)⁻¹ * Real.exp (-E) else 0) ≤
      (t : ℝ) * Real.exp (-E) := by
    have ha : ∑ w ∈ Finset.Icc 1 t,
        (if Q w then (Nat.choose t w : ℝ) * ((2 : ℝ) ^ t)⁻¹ * Real.exp (-E) else 0) ≤
        (∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ)) * (((2 : ℝ) ^ t)⁻¹ * Real.exp (-E)) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      exact Finset.sum_le_sum fun _ _ => by split_ifs <;> [exact le_rfl; positivity]
    have hb : (∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ)) * (((2 : ℝ) ^ t)⁻¹ * Real.exp (-E)) ≤
        Real.exp (-E) := by
      calc
        (∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ)) * (((2 : ℝ) ^ t)⁻¹ * Real.exp (-E))
          ≤ (2 : ℝ) ^ t * (((2 : ℝ) ^ t)⁻¹ * Real.exp (-E)) :=
            mul_le_mul_of_nonneg_right (sum_Icc_choose_le t) (by positivity)
        _ = Real.exp (-E) := by
            rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ t ≠ 0), one_mul]
    exact (ha.trans hb).trans (le_mul_of_one_le_left (Real.exp_pos _).le (by exact_mod_cast ht1))
  have htot := Finset.sum_le_sum hterm
  simp_rw [Finset.sum_add_distrib] at htot
  linarith

/-- **Sum Bound 1 (CCX, `m = 2`)**: whenever `8 ≤ λ` and `t ≤ R`,
`\sum_{w=1}^t \binom{t}{w} M_1(2, w, \lambda)^R \le \exp(-R / 4)`. -/
theorem mgf_sum_ccx_le {t R : ℕ} {lam : ℝ} (htR : t ≤ R) (hlam : 8 ≤ lam) :
    (∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ) * (oddBinMGF 2 w lam) ^ R) ≤
      Real.exp (-(R : ℝ) / 4) := by
  have he2 : Real.exp (-2) ≤ 1 / 6 := by
    have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2
    norm_num at h2
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
    linarith
  have hM : ∀ w ∈ Finset.Icc 1 t, oddBinMGF 2 w lam ≤ 3 / 8 := by
    intro w hw
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have h1 := oddBinMGF_le_one_div_add (m := 2) hw1 (by linarith : 0 ≤ lam)
    have h2 : Real.exp (-lam / (2 : ℝ) ^ 2) ≤ Real.exp (-2) :=
      Real.exp_le_exp.mpr (by norm_num; linarith)
    norm_num at h1 ⊢
    linarith
  calc
    ∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ) * (oddBinMGF 2 w lam) ^ R
      ≤ ∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ) * ((3 / 8 : ℝ) ^ R) :=
        Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (oddBinMGF_nonneg _ _ _) (hM w hw) R) (by positivity)
    _ = (∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ)) * (3 / 8 : ℝ) ^ R := by rw [← Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ t * (3 / 8 : ℝ) ^ R :=
        mul_le_mul_of_nonneg_right (sum_Icc_choose_le t) (by positivity)
    _ ≤ (2 : ℝ) ^ R * (3 / 8 : ℝ) ^ R :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) htR) (by positivity)
    _ = (3 / 4 : ℝ) ^ R := by rw [← mul_pow]; norm_num
    _ ≤ (Real.exp (-1 / 4 : ℝ)) ^ R :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]) R
    _ = Real.exp (-(R : ℝ) / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Universal `m`-independent bound on `M_1(m, w, λ)^R` (used for `2 ≤ t < 10000`):
for all `1 ≤ m`, `1 ≤ w`, `0 ≤ lam`, `(oddBinMGF m w lam) ^ R ≤ exp(-min(R * lam / 2^m, R) / 4)`. -/
theorem oddBinMGF_pow_le_exp_min {m w R : ℕ} (hm : 1 ≤ m) (hw : 1 ≤ w) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    (oddBinMGF m w lam) ^ R ≤
      Real.exp (-min ((R : ℝ) * lam / (2 : ℝ) ^ m) (R : ℝ) / 4) := by
  let B : ℝ := (2 : ℝ) ^ m
  have hB2 : (2 : ℝ) ≤ B := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    change (2 : ℝ) ≤ (2 : ℝ) ^ m; exact_mod_cast this
  have hBpos : 0 < B := by linarith
  let u : ℝ := min (lam / B) 1
  have hu0 : 0 ≤ u := le_min (by positivity) (by norm_num)
  have hu1 : u ≤ 1 := min_le_right _ _
  have hu_le : u ≤ lam / B := min_le_left _ _
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
    norm_num at h1
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hcvx := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith : 0 ≤ 1 - u) hu0 (by ring)
  have harg : (1 - u) • (0 : ℝ) + u • (-1 : ℝ) = -u := by
    simp only [smul_eq_mul, mul_zero, zero_add]; ring
  rw [harg, Real.exp_zero, smul_eq_mul, smul_eq_mul, mul_one] at hcvx
  have h1sub : u / 2 ≤ 1 - Real.exp (-u) := by nlinarith
  have hexp_u : Real.exp (-lam / B) ≤ Real.exp (-u) :=
    Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  have h1B : (1 / 2 : ℝ) ≤ 1 - 1 / B := by
    have : 1 / B ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hB2
    linarith
  have hM1 : oddBinMGF m w lam ≤ Real.exp (-u / 4) := by
    have hbase := oddBinMGF_le_one_div_add (m := m) hw hlam
    have hstep : 1 / B + (1 - 1 / B) * Real.exp (-lam / B) ≤ 1 - u / 4 := by
      have hnonneg : 0 ≤ 1 - 1 / B := by linarith
      nlinarith
    have hexp4 := Real.add_one_le_exp (-u / 4)
    linarith
  calc
    (oddBinMGF m w lam) ^ R ≤ (Real.exp (-u / 4)) ^ R :=
      pow_le_pow_left₀ (oddBinMGF_nonneg _ _ _) hM1 R
    _ = Real.exp (-(R : ℝ) * u / 4) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ = Real.exp (-min ((R : ℝ) * lam / B) (R : ℝ) / 4) := by
      congr 1
      have hmul : (R : ℝ) * min (lam / B) 1 = min ((R : ℝ) * (lam / B)) ((R : ℝ) * 1) :=
        mul_min_of_nonneg _ _ (Nat.cast_nonneg R)
      rw [show -(R : ℝ) * u / 4 = -((R : ℝ) * min (lam / B) 1) / 4 by ring, hmul, mul_one,
        mul_div_assoc]

/-- **Sum Bound 2 (MCX/MCZ with `m = ⌈log_2 t⌉`, `t ≥ 10000`)**:
If `10000 ≤ t`, `m = Nat.clog 2 t`, `R ≥ 20000`, `α ≥ 8000`, `R * λ ≥ α * t`, and
`log(6 * t) ≤ (1 / 8) * α`, then
`\sum_{w=1}^t \binom{t}{w} M_1(m, w, \lambda)^R \le 3 t \exp(-\min(\alpha / 8000, R m / 20000))`. -/
theorem mgf_sum_mcx_large_t_le {t R : ℕ} {α lam : ℝ} (ht : 10000 ≤ t)
    (hR : 20000 ≤ R) (hα : 8000 ≤ α) (hlam0 : 0 ≤ lam)
    (hRlam : α * (t : ℝ) ≤ (R : ℝ) * lam)
    (hlog : Real.log (6 * (t : ℝ)) ≤ (1 / 8 : ℝ) * α) :
    (∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ) * (oddBinMGF (Nat.clog 2 t) w lam) ^ R) ≤
      3 * (t : ℝ) * Real.exp (-min (α / 8000) (((R : ℝ) * (Nat.clog 2 t : ℝ)) / 20000)) := by
  let m : ℕ := Nat.clog 2 t
  let B : ℝ := (2 : ℝ) ^ m
  have ht1 : 1 < t := by omega
  have hm14 : 14 ≤ m := by
    by_contra hlt
    have h1 : t ≤ 2 ^ 13 :=
      (Nat.le_pow_clog (by norm_num) t).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hm1 : 1 ≤ m := by omega
  have htB_nat : t ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) t
  have hB2t_nat : 2 ^ m < 2 * t := by
    have hpred : 2 ^ (m - 1) < t := Nat.pow_pred_clog_lt_self (b := 2) ht1
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
    omega
  have htB : (t : ℝ) ≤ B := by change (t : ℝ) ≤ (2 : ℝ) ^ m; exact_mod_cast htB_nat
  have hB2t : B ≤ 2 * (t : ℝ) := by change (2 : ℝ) ^ m ≤ 2 * (t : ℝ); exact_mod_cast hB2t_nat.le
  have hB10000 : (10000 : ℝ) ≤ B := by
    have : (10000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  have hBpos : 0 < B := by linarith
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hm_le_t : m ≤ t := by
    have h2 : m ^ 2 ≤ 2 ^ m := sq_le_two_pow (by omega)
    nlinarith
  let E : ℝ := min (α / 8000) (((R : ℝ) * (m : ℝ)) / 20000)
  have hE_le_a : E ≤ α / 8000 := min_le_left _ _
  have hE_le_Rm : E ≤ ((R : ℝ) * (m : ℝ)) / 20000 := min_le_right _ _
  have hterm_le : ∀ w ∈ Finset.Icc 1 t,
      (Nat.choose t w : ℝ) * (oddBinMGF m w lam) ^ R ≤
        (if w = 1 then (t : ℝ) * Real.exp (-E) else 0) +
        (if 2 ≤ w ∧ 100 * w ≤ 2 ^ m then Real.exp (-E) else 0) +
        (if 2 ^ m < 100 * w then
          (Nat.choose t w : ℝ) * ((2 : ℝ) ^ t)⁻¹ * Real.exp (-E) else 0) := by
    intro w hw
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have hwt : w ≤ t := (Finset.mem_Icc.mp hw).2
    by_cases h1 : w = 1
    · subst h1
      have hnot2 : ¬(2 ≤ 1 ∧ 100 * 1 ≤ 2 ^ m) := by omega
      have hnot3 : ¬(2 ^ m < 100 * 1) := by omega
      simp only [↓reduceIte, hnot2, hnot3, add_zero, Nat.choose_one_right, oddBinMGF_one]
      rw [← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hdiv : α / 2 ≤ (R : ℝ) * lam / B := by
        rw [div_le_div_iff₀ (by norm_num) hBpos]; nlinarith
      have hrew : (R : ℝ) * (-lam / B) = -((R : ℝ) * lam / B) := by ring
      rw [hrew]; linarith
    · by_cases h2 : 100 * w ≤ 2 ^ m
      · have hw2 : 2 ≤ w := by omega
        have hnot3 : ¬(2 ^ m < 100 * w) := by omega
        simp only [h1, hw2, h2, and_self, hnot3, ↓reduceIte, zero_add, add_zero]
        let θ : ℝ := min (lam / B) ((1 / 2 : ℝ) * Real.log (B / (4 * (w : ℝ))))
        have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
        have hB4w : (25 : ℝ) ≤ B / (4 * (w : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have : 100 * (w : ℝ) ≤ B := by change 100 * (w : ℝ) ≤ (2 : ℝ) ^ m; exact_mod_cast h2
          linarith
        have hlog_ge3 : (3 : ℝ) ≤ Real.log (B / (4 * (w : ℝ))) := log_ge_three_of_ge25 hB4w
        have hθ0 : 0 ≤ θ := le_min (by positivity) (by linarith)
        have hθmax : θ ≤ (1 / 2 : ℝ) * Real.log (B / (4 * (w : ℝ))) := min_le_right _ _
        have hθB : θ * B ≤ lam := by
          have hle := min_le_left (lam / B) ((1 / 2 : ℝ) * Real.log (B / (4 * (w : ℝ))))
          calc θ * B ≤ (lam / B) * B := mul_le_mul_of_nonneg_right hle hBpos.le
            _ = lam := div_mul_cancel₀ lam hBpos.ne'
        have hM1 : oddBinMGF m w lam ≤ Real.exp (-(3 / 4 : ℝ) * θ * (w : ℝ)) :=
          (oddBinMGF_anti hθB).trans (oddBinMGF_le_exp_small_w hw2 h2 hθ0 hθmax)
        have hch : (Nat.choose t w : ℝ) ≤ Real.exp ((w : ℝ) * Real.log (3 * B / (w : ℝ))) := by
          calc
            (Nat.choose t w : ℝ) ≤ (3 * (t : ℝ) / (w : ℝ)) ^ w :=
              choose_le_three_mul_div_pow t w hw1
            _ ≤ (3 * B / (w : ℝ)) ^ w :=
              pow_le_pow_left₀ (by positivity)
                (div_le_div_of_nonneg_right (by linarith) hw_pos.le) w
            _ = (Real.exp (Real.log (3 * B / (w : ℝ)))) ^ w := by
              rw [Real.exp_log (by positivity)]
            _ = Real.exp ((w : ℝ) * Real.log (3 * B / (w : ℝ))) := (Real.exp_nat_mul _ _).symm
        calc
          (Nat.choose t w : ℝ) * (oddBinMGF m w lam) ^ R
            ≤ Real.exp ((w : ℝ) * Real.log (3 * B / (w : ℝ))) *
                (Real.exp (-(3 / 4 : ℝ) * θ * (w : ℝ))) ^ R :=
              mul_le_mul hch (pow_le_pow_left₀ (oddBinMGF_nonneg _ _ _) hM1 R)
                (pow_nonneg (oddBinMGF_nonneg _ _ _) R) (Real.exp_pos _).le
          _ = Real.exp ((w : ℝ) * Real.log (3 * B / (w : ℝ)) -
                (3 / 4 : ℝ) * (R : ℝ) * θ * (w : ℝ)) := by
              rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-E) := by
              refine Real.exp_le_exp.mpr ?_
              by_cases hcase : lam / B ≤ (1 / 2 : ℝ) * Real.log (B / (4 * (w : ℝ)))
              · rw [show θ = lam / B from min_eq_left hcase]
                have hRlamB : α / 2 ≤ (R : ℝ) * (lam / B) := by
                  rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) hBpos]; nlinarith
                have hlog_le : Real.log (3 * B / (w : ℝ)) ≤ (1 / 8 : ℝ) * α := by
                  have h1 : 3 * B / (w : ℝ) ≤ 6 * (t : ℝ) := by
                    rw [div_le_iff₀ hw_pos]
                    have hw1r : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
                    nlinarith
                  exact (Real.log_le_log (by positivity) h1).trans hlog
                have hrew : (3 / 4 : ℝ) * (R : ℝ) * (lam / B) * (w : ℝ) =
                    (3 / 4 : ℝ) * ((R : ℝ) * (lam / B)) * (w : ℝ) := by ring
                rw [hrew]
                have hw2r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
                nlinarith
              · rw [show θ = (1 / 2 : ℝ) * Real.log (B / (4 * (w : ℝ)))
                  from min_eq_right (le_of_not_ge hcase)]
                have hlog2 : Real.log (3 * B / (w : ℝ)) ≤ 2 * Real.log (B / (4 * (w : ℝ))) := by
                  have hsq : 3 * B / (w : ℝ) ≤ (B / (4 * (w : ℝ))) ^ 2 := by
                    have h1 : 3 * B / (w : ℝ) = 12 * (B / (4 * (w : ℝ))) := by ring
                    rw [h1, sq]; nlinarith
                  calc
                    Real.log (3 * B / (w : ℝ)) ≤ Real.log ((B / (4 * (w : ℝ))) ^ 2) :=
                      Real.log_le_log (by positivity) hsq
                    _ = 2 * Real.log (B / (4 * (w : ℝ))) := by rw [Real.log_pow]; norm_num
                have hR_ge : (20000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
                have hdiff : (1 / 8 : ℝ) * (R : ℝ) * (w : ℝ) * Real.log (B / (4 * (w : ℝ))) ≤
                    (3 / 4 : ℝ) * (R : ℝ) * ((1 / 2 : ℝ) * Real.log (B / (4 * (w : ℝ)))) * (w : ℝ) -
                    (w : ℝ) * Real.log (3 * B / (w : ℝ)) := by
                  have h1 : (w : ℝ) * Real.log (3 * B / (w : ℝ)) ≤
                      2 * (w : ℝ) * Real.log (B / (4 * (w : ℝ))) := by
                    have := mul_le_mul_of_nonneg_left hlog2 hw_pos.le; linarith
                  have h2 : 2 * ((w : ℝ) * Real.log (B / (4 * (w : ℝ)))) ≤
                      (1 / 4 : ℝ) * (R : ℝ) * ((w : ℝ) * Real.log (B / (4 * (w : ℝ)))) :=
                    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                  linarith
                have hcancel_m : ((R : ℝ) * (m : ℝ)) / 20000 ≤
                    (1 / 8 : ℝ) * (R : ℝ) * (w : ℝ) * Real.log (B / (4 * (w : ℝ))) := by
                  by_cases hwsq : (w : ℝ) ^ 2 ≤ B
                  · have hpow4 : B ≤ (B / (4 * (w : ℝ))) ^ 4 :=
                      le_div_four_pow_four hB10000 hw_pos hwsq
                    have hlogB : (m : ℝ) * Real.log 2 ≤ 4 * Real.log (B / (4 * (w : ℝ))) := by
                      have h1 := Real.log_le_log hBpos hpow4
                      have h2 : Real.log B = (m : ℝ) * Real.log 2 := by
                        change Real.log ((2 : ℝ) ^ m) = _; rw [Real.log_pow]
                      rw [h2, Real.log_pow] at h1; norm_num at h1; linarith
                    have hlog_lb : (m : ℝ) / 8 ≤ Real.log (B / (4 * (w : ℝ))) := by
                      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                      have := mul_le_mul_of_nonneg_left half_le_log_two hm_nn
                      linarith
                    have hstep1 : (R : ℝ) * ((m : ℝ) / 8) ≤
                        (R : ℝ) * Real.log (B / (4 * (w : ℝ))) :=
                      mul_le_mul_of_nonneg_left hlog_lb hRpos.le
                    have hw2r : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw2
                    have hstep2 : (R : ℝ) * Real.log (B / (4 * (w : ℝ))) ≤
                        (R : ℝ) * (w : ℝ) * Real.log (B / (4 * (w : ℝ))) := by
                      have h1 := le_mul_of_one_le_left
                        (by positivity : 0 ≤ (R : ℝ) * Real.log (B / (4 * (w : ℝ))))
                        (by linarith : (1 : ℝ) ≤ (w : ℝ))
                      linarith [show (w : ℝ) * ((R : ℝ) * Real.log (B / (4 * (w : ℝ)))) =
                        (R : ℝ) * (w : ℝ) * Real.log (B / (4 * (w : ℝ))) by ring]
                    have hRm_nn : 0 ≤ (R : ℝ) * (m : ℝ) := by positivity
                    linarith [show (1 / 8 : ℝ) * (R : ℝ) * (w : ℝ) * Real.log (B / (4 * (w : ℝ))) =
                      (1 / 8 : ℝ) * ((R : ℝ) * (w : ℝ) * Real.log (B / (4 * (w : ℝ)))) by ring]
                  · push Not at hwsq
                    have hm_lt_w : (m : ℝ) ≤ (w : ℝ) := by
                      have hsq : (m : ℝ) ^ 2 ≤ B := by
                        change (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m
                        exact_mod_cast sq_le_two_pow (by omega)
                      nlinarith [hw_pos]
                    have h1 : (R : ℝ) * (m : ℝ) ≤ (R : ℝ) * (w : ℝ) :=
                      mul_le_mul_of_nonneg_left hm_lt_w hRpos.le
                    have h2 : 3 * ((R : ℝ) * (w : ℝ)) ≤
                        (R : ℝ) * (w : ℝ) * Real.log (B / (4 * (w : ℝ))) := by
                      have := mul_le_mul_of_nonneg_left hlog_ge3
                        (by positivity : 0 ≤ (R : ℝ) * (w : ℝ))
                      linarith
                    have hRm_nn : 0 ≤ (R : ℝ) * (m : ℝ) := by positivity
                    linarith [show (1 / 8 : ℝ) * (R : ℝ) * (w : ℝ) * Real.log (B / (4 * (w : ℝ))) =
                      (1 / 8 : ℝ) * ((R : ℝ) * (w : ℝ) * Real.log (B / (4 * (w : ℝ)))) by ring]
                linarith
      · push Not at h2
        have hw100 : 100 ≤ w := by have : 10000 ≤ 2 ^ m := ht.trans htB_nat; omega
        have hnot2 : ¬(2 ≤ w ∧ 100 * w ≤ 2 ^ m) := by omega
        simp only [h1, hnot2, h2, ↓reduceIte, zero_add]
        have hM1 := oddBinMGF_le_exp_large_w hm1 hw100 (hwt.trans htB_nat) hlam0
        have hpowR : (oddBinMGF m w lam) ^ R ≤
            Real.exp (-min ((R : ℝ) * (w : ℝ) / 100) ((R : ℝ) * lam * (w : ℝ) / (40 * B))) := by
          calc
            (oddBinMGF m w lam) ^ R
              ≤ (Real.exp (-min ((w : ℝ) / 100) (lam * (w : ℝ) / (40 * B)))) ^ R :=
                pow_le_pow_left₀ (oddBinMGF_nonneg _ _ _) hM1 R
            _ = Real.exp (-((R : ℝ) * min ((w : ℝ) / 100) (lam * (w : ℝ) / (40 * B)))) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
            _ = Real.exp (-min ((R : ℝ) * (w : ℝ) / 100)
                  ((R : ℝ) * lam * (w : ℝ) / (40 * B))) := by
                congr 2; rw [mul_min_of_nonneg _ _ hRpos.le]; congr 1 <;> ring
        have h2t_le : (2 : ℝ) ^ t ≤ Real.exp (t : ℝ) := by
          calc
            (2 : ℝ) ^ t ≤ (Real.exp 1) ^ t :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) t
            _ = Real.exp (t : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        have hwB_r : B / 100 ≤ (w : ℝ) := by
          have : B < 100 * (w : ℝ) := by change (2 : ℝ) ^ m < 100 * (w : ℝ); exact_mod_cast h2
          linarith
        have hmin_ge : (t : ℝ) + E ≤
            min ((R : ℝ) * (w : ℝ) / 100) ((R : ℝ) * lam * (w : ℝ) / (40 * B)) := by
          refine le_min ?_ ?_
          · have hR_ge : (20000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
            have hmt_r : (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast hm_le_t
            have htw : (t : ℝ) / 100 ≤ (w : ℝ) := by linarith
            have h1 : (R : ℝ) * ((t : ℝ) / 100) ≤ (R : ℝ) * (w : ℝ) :=
              mul_le_mul_of_nonneg_left htw hRpos.le
            have h2 : 20000 * (t : ℝ) ≤ (R : ℝ) * (t : ℝ) :=
              mul_le_mul_of_nonneg_right hR_ge (Nat.cast_nonneg t)
            have h3 : (R : ℝ) * (m : ℝ) ≤ (R : ℝ) * (t : ℝ) :=
              mul_le_mul_of_nonneg_left hmt_r hRpos.le
            linarith
          · have hnn : 0 ≤ (R : ℝ) * lam := by positivity
            have h1 : (R : ℝ) * lam / 4000 ≤ (R : ℝ) * lam * (w : ℝ) / (40 * B) := by
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              have := mul_le_mul_of_nonneg_left hwB_r hnn; linarith
            have h2 : 8000 * (t : ℝ) ≤ α * (t : ℝ) :=
              mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg t)
            have h3 : α ≤ α * (t : ℝ) :=
              le_mul_of_one_le_right (by linarith) (by exact_mod_cast (by omega : 1 ≤ t))
            linarith
        have hstep : (oddBinMGF m w lam) ^ R ≤ ((2 : ℝ) ^ t)⁻¹ * Real.exp (-E) := by
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
          calc
            (oddBinMGF m w lam) ^ R * (2 : ℝ) ^ t
              ≤ Real.exp (-min ((R : ℝ) * (w : ℝ) / 100)
                  ((R : ℝ) * lam * (w : ℝ) / (40 * B))) * Real.exp (t : ℝ) :=
                mul_le_mul hpowR h2t_le (by positivity) (Real.exp_pos _).le
            _ = Real.exp ((t : ℝ) - min ((R : ℝ) * (w : ℝ) / 100)
                  ((R : ℝ) * lam * (w : ℝ) / (40 * B))) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-E) := Real.exp_le_exp.mpr (by linarith)
        calc
          (Nat.choose t w : ℝ) * (oddBinMGF m w lam) ^ R
            ≤ (Nat.choose t w : ℝ) * (((2 : ℝ) ^ t)⁻¹ * Real.exp (-E)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (Nat.choose t w : ℝ) * ((2 : ℝ) ^ t)⁻¹ * Real.exp (-E) := by ring
  exact sum_Icc_three_way_le (by omega) E _ _ _ hterm_le

private theorem mgf_sum_logn_small_w_le {n t R w : ℕ} {α lam : ℝ} (hm20 : 20 ≤ Nat.clog 2 n)
    (ht_ub : 400 * t * Nat.clog 2 n ≤ n ^ 2) (hR : 20000 ≤ R)
    (hRm_r : (n : ℝ) / 2 ≤ (R : ℝ) * (Nat.clog 2 n : ℝ))
    (h400m_R : 400 * (Nat.clog 2 n : ℝ) ≤ (R : ℝ))
    (hnB : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n) (hB2t : (2 : ℝ) ^ Nat.clog 2 n ≤ 2 * (t : ℝ))
    (hB10000 : (10000 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n) (hα : 8000 ≤ α) (hlam0 : 0 ≤ lam)
    (hRlam : α * (t : ℝ) ≤ (R : ℝ) * lam) (hw2 : 2 ≤ w) (hsmall : 100 * w ≤ 2 ^ Nat.clog 2 n)
    (htpos : (0 : ℝ) < (t : ℝ))
    (hch : (Nat.choose t w : ℝ) ≤ Real.exp ((w : ℝ) * Real.log (3 * (t : ℝ) / (w : ℝ))))
    (hlog_3tw_le : Real.log (3 * (t : ℝ) / (w : ℝ)) ≤ α / 160) :
    (Nat.choose t w : ℝ) * (oddBinMGF (Nat.clog 2 n) w lam) ^ R ≤
      Real.exp (-min (α / 8000) ((n : ℝ) / 40000)) := by
  let m : ℕ := Nat.clog 2 n
  let B : ℝ := (2 : ℝ) ^ m
  let E : ℝ := min (α / 8000) ((n : ℝ) / 40000)
  have hm1 : 1 ≤ m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hBpos : 0 < B := by linarith
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hw1 : 1 ≤ w := by omega
  have hE_le_a : E ≤ α / 8000 := min_le_left _ _
  have hE_le_n : E ≤ (n : ℝ) / 40000 := min_le_right _ _
  let θ : ℝ := min (lam / B) ((1 / 2 : ℝ) * Real.log (B / (4 * (w : ℝ))))
  have hB4w : (25 : ℝ) ≤ B / (4 * (w : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have : 100 * (w : ℝ) ≤ B := by change 100 * (w : ℝ) ≤ (2 : ℝ) ^ m; exact_mod_cast hsmall
    linarith
  have hlog_ge3 : (3 : ℝ) ≤ Real.log (B / (4 * (w : ℝ))) := log_ge_three_of_ge25 hB4w
  have hθ0 : 0 ≤ θ := le_min (by positivity) (by linarith)
  have hθmax : θ ≤ (1 / 2 : ℝ) * Real.log (B / (4 * (w : ℝ))) := min_le_right _ _
  have hθB : θ * B ≤ lam := by
    have hle := min_le_left (lam / B) ((1 / 2 : ℝ) * Real.log (B / (4 * (w : ℝ))))
    calc θ * B ≤ (lam / B) * B := mul_le_mul_of_nonneg_right hle hBpos.le
      _ = lam := div_mul_cancel₀ lam hBpos.ne'
  have hM1 : oddBinMGF m w lam ≤ Real.exp (-(3 / 4 : ℝ) * θ * (w : ℝ)) :=
    (oddBinMGF_anti hθB).trans (oddBinMGF_le_exp_small_w hw2 hsmall hθ0 hθmax)
  calc
    (Nat.choose t w : ℝ) * (oddBinMGF m w lam) ^ R
      ≤ Real.exp ((w : ℝ) * Real.log (3 * (t : ℝ) / (w : ℝ))) *
          (Real.exp (-(3 / 4 : ℝ) * θ * (w : ℝ))) ^ R :=
        mul_le_mul hch (pow_le_pow_left₀ (oddBinMGF_nonneg _ _ _) hM1 R)
          (pow_nonneg (oddBinMGF_nonneg _ _ _) R) (Real.exp_pos _).le
    _ = Real.exp ((w : ℝ) * Real.log (3 * (t : ℝ) / (w : ℝ)) -
          (3 / 4 : ℝ) * (R : ℝ) * θ * (w : ℝ)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-E) := by
        refine Real.exp_le_exp.mpr ?_
        by_cases hcase : lam / B ≤ (1 / 2 : ℝ) * Real.log (B / (4 * (w : ℝ)))
        · rw [show θ = lam / B from min_eq_left hcase]
          have hRlamB : α / 2 ≤ (R : ℝ) * (lam / B) := by
            rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) hBpos]
            have := mul_le_mul_of_nonneg_left hB2t (by linarith : 0 ≤ α); linarith
          have h1 := mul_le_mul_of_nonneg_right hlog_3tw_le hw_pos.le
          have h2 := mul_le_mul_of_nonneg_right hRlamB hw_pos.le
          have h3 : α ≤ α * (w : ℝ) :=
            le_mul_of_one_le_right (by linarith) (by exact_mod_cast hw1)
          have hrew : (3 / 4 : ℝ) * (R : ℝ) * (lam / B) * (w : ℝ) =
              (3 / 4 : ℝ) * ((R : ℝ) * (lam / B) * (w : ℝ)) := by ring
          rw [hrew]; linarith
        · rw [show θ = (1 / 2 : ℝ) * Real.log (B / (4 * (w : ℝ)))
            from min_eq_right (le_of_not_ge hcase)]
          have hlog_3t : Real.log (3 * (t : ℝ) / (w : ℝ)) ≤ 3 * Real.log B := by
            have ht_le_B3 : 3 * (t : ℝ) / (w : ℝ) ≤ B ^ 3 := by
              have hub : (t : ℝ) ≤ (n : ℝ) ^ 2 := by
                have h1 : 400 * (t : ℝ) * (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast ht_ub
                have h2 : (t : ℝ) ≤ 400 * (t : ℝ) * (m : ℝ) := by
                  have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
                  have := mul_le_mul_of_nonneg_left hm1r (by positivity : (0 : ℝ) ≤ 400 * (t : ℝ))
                  linarith
                linarith
              have h1 : 3 * (t : ℝ) / (w : ℝ) ≤ 3 * (t : ℝ) := by
                rw [div_le_iff₀ hw_pos]
                exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hw1)
              have h2 : 3 * (n : ℝ) ^ 2 ≤ B ^ 3 := by
                have hnb2 : (n : ℝ) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) hnB 2
                have h3B : 3 * B ^ 2 ≤ B * B ^ 2 :=
                  mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B)
                linarith [show B ^ 3 = B * B ^ 2 by ring]
              linarith
            calc
              Real.log (3 * (t : ℝ) / (w : ℝ)) ≤ Real.log (B ^ 3) :=
                Real.log_le_log (by positivity) ht_le_B3
              _ = 3 * Real.log B := by rw [Real.log_pow]; norm_num
          have hR_ge : (20000 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
          have hkey : 3 * Real.log B + (n : ℝ) / (40000 * (w : ℝ)) ≤
              (3 / 8 : ℝ) * (R : ℝ) * Real.log (B / (4 * (w : ℝ))) := by
            by_cases hwsq : (w : ℝ) ^ 2 ≤ B
            · have hpow4 : B ≤ (B / (4 * (w : ℝ))) ^ 4 :=
                le_div_four_pow_four hB10000 hw_pos hwsq
              have hlogB4 : Real.log B ≤ 4 * Real.log (B / (4 * (w : ℝ))) := by
                have h1 := Real.log_le_log hBpos hpow4
                rw [Real.log_pow] at h1
                have h2 : Real.log B = (m : ℝ) * Real.log 2 := by
                  change Real.log ((2 : ℝ) ^ m) = _; rw [Real.log_pow]
                rw [h2]; norm_num at h1; exact h1
              have hlogB_m : (m : ℝ) / 2 ≤ Real.log B := by
                have h2 : Real.log B = (m : ℝ) * Real.log 2 := by
                  change Real.log ((2 : ℝ) ^ m) = _; rw [Real.log_pow]
                rw [h2]
                have := mul_le_mul_of_nonneg_left half_le_log_two hmpos.le; linarith
              have hRm_term : (n : ℝ) / (40000 * (w : ℝ)) ≤
                  (R : ℝ) * Real.log (B / (4 * (w : ℝ))) / 8 := by
                have hw1r : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
                have h1 : (n : ℝ) / (40000 * (w : ℝ)) ≤ (n : ℝ) / 40000 :=
                  div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
                have h2' : (n : ℝ) / 40000 ≤ (R : ℝ) * (m : ℝ) / 20000 := by linarith
                have h3' : (R : ℝ) * ((m : ℝ) / 8) ≤
                    (R : ℝ) * Real.log (B / (4 * (w : ℝ))) :=
                  mul_le_mul_of_nonneg_left (by linarith) hRpos.le
                linarith
              have h3logB : 3 * Real.log B ≤
                  (1 / 4 : ℝ) * (R : ℝ) * Real.log (B / (4 * (w : ℝ))) := by
                have h1 : 12 * Real.log (B / (4 * (w : ℝ))) ≤
                    (1 / 4 : ℝ) * (R : ℝ) * Real.log (B / (4 * (w : ℝ))) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by linarith)
                linarith
              have hassoc : (3 / 8 : ℝ) * (R : ℝ) * Real.log (B / (4 * (w : ℝ))) =
                  (3 / 8 : ℝ) * ((R : ℝ) * Real.log (B / (4 * (w : ℝ)))) := by ring
              have h14 : (1 / 4 : ℝ) * (R : ℝ) * Real.log (B / (4 * (w : ℝ))) =
                  (1 / 4 : ℝ) * ((R : ℝ) * Real.log (B / (4 * (w : ℝ)))) := by ring
              linarith
            · push Not at hwsq
              have hm_lt_w : (m : ℝ) ≤ (w : ℝ) := by
                have hsq : (m : ℝ) ^ 2 ≤ B := by
                  change (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m
                  exact_mod_cast sq_le_two_pow (by omega)
                nlinarith [hw_pos]
              have hlogB_le_m : Real.log B ≤ (m : ℝ) := by
                have h2 : Real.log B = (m : ℝ) * Real.log 2 := by
                  change Real.log ((2 : ℝ) ^ m) = _; rw [Real.log_pow]
                rw [h2]
                have := mul_le_mul_of_nonneg_left log_two_le_one hmpos.le; linarith
              have hRm_term : (n : ℝ) / (40000 * (w : ℝ)) ≤ (R : ℝ) / 100 := by
                rw [div_le_iff₀ (by positivity)]
                have h1 : (R : ℝ) * (m : ℝ) ≤ (R : ℝ) * (w : ℝ) :=
                  mul_le_mul_of_nonneg_left hm_lt_w hRpos.le
                have h2 : (R : ℝ) / 100 * (40000 * (w : ℝ)) = 400 * ((R : ℝ) * (w : ℝ)) := by ring
                linarith
              have h3logB : 3 * Real.log B ≤ (R : ℝ) / 100 := by linarith
              have hR3 : 3 * (R : ℝ) ≤ (R : ℝ) * Real.log (B / (4 * (w : ℝ))) := by
                have := mul_le_mul_of_nonneg_left hlog_ge3 hRpos.le; linarith
              have hassoc : (3 / 8 : ℝ) * (R : ℝ) * Real.log (B / (4 * (w : ℝ))) =
                  (3 / 8 : ℝ) * ((R : ℝ) * Real.log (B / (4 * (w : ℝ)))) := by ring
              linarith
          have hmul := mul_le_mul_of_nonneg_left hkey hw_pos.le
          have hcancel_w : (w : ℝ) * ((n : ℝ) / (40000 * (w : ℝ))) = (n : ℝ) / 40000 := by
            field_simp [hw_pos.ne']
          have h3log : (w : ℝ) * Real.log (3 * (t : ℝ) / (w : ℝ)) ≤
              (w : ℝ) * (3 * Real.log B) := mul_le_mul_of_nonneg_left hlog_3t hw_pos.le
          have hrew : (3 / 4 : ℝ) * (R : ℝ) * ((1 / 2 : ℝ) * Real.log (B / (4 * (w : ℝ)))) *
              (w : ℝ) = (w : ℝ) * ((3 / 8 : ℝ) * (R : ℝ) * Real.log (B / (4 * (w : ℝ)))) := by
            ring
          linarith

/-- **Sum Bound 3 (Literal `m = ⌈log_2 n⌉`, `n ≤ t ≤ n^2 / (400 m)`)** for Theorem 6:
covers all weights `w ∈ [1, t]` including `w > 2^m` via `oddBinMGF_le_exp_very_large_w`. -/
theorem mgf_sum_logn_le {n t R : ℕ} {α lam : ℝ} (hn : 2 ^ 20 ≤ n) (hnt : n ≤ t)
    (ht_ub : 400 * t * Nat.clog 2 n ≤ n ^ 2) (hR : 20000 ≤ R)
    (hRm : n ≤ 2 * R * Nat.clog 2 n) (hα : 8000 ≤ α) (hlam0 : 0 ≤ lam)
    (hRlam : α * (t : ℝ) ≤ (R : ℝ) * lam)
    (hlog : Real.log (3 * (t : ℝ)) ≤ α / 160) :
    (∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ) * (oddBinMGF (Nat.clog 2 n) w lam) ^ R) ≤
      4 * (t : ℝ) * Real.exp (-min (α / 8000) ((n : ℝ) / 40000)) := by
  let m : ℕ := Nat.clog 2 n
  let B : ℝ := (2 : ℝ) ^ m
  have hn1 : 1 < n := by omega
  have hm20 : 20 ≤ m := by
    by_contra hlt
    have h1 : n ≤ 2 ^ 19 :=
      (Nat.le_pow_clog (by norm_num) n).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hm1 : 1 ≤ m := by omega
  have hnB_nat : n ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) n
  have hB2n_nat : 2 ^ m < 2 * n := by
    have hpred : 2 ^ (m - 1) < n := Nat.pow_pred_clog_lt_self (b := 2) hn1
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
    omega
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hnB : (n : ℝ) ≤ B := by change (n : ℝ) ≤ (2 : ℝ) ^ m; exact_mod_cast hnB_nat
  have hB2n : B ≤ 2 * (n : ℝ) := by change (2 : ℝ) ^ m ≤ 2 * (n : ℝ); exact_mod_cast hB2n_nat.le
  have hB2t : B ≤ 2 * (t : ℝ) := by
    have : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast hnt
    linarith
  have hB10000 : (10000 : ℝ) ≤ B := by
    have : (10000 : ℝ) ≤ (n : ℝ) := by norm_num at hn; exact_mod_cast (by omega : 10000 ≤ n)
    linarith
  have hBpos : 0 < B := by linarith
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hRm_r : (n : ℝ) / 2 ≤ (R : ℝ) * (m : ℝ) := by
    have : (n : ℝ) ≤ 2 * (R : ℝ) * (m : ℝ) := by exact_mod_cast hRm
    linarith
  have h400m_R : 400 * (m : ℝ) ≤ (R : ℝ) := by
    have h1600 : 1600 * (m : ℝ) ^ 2 ≤ B := by
      change 1600 * (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ m
      exact_mod_cast mul_sq_le_two_pow_of_ge20 hm20
    have h1 : 400 * (m : ℝ) * (m : ℝ) ≤ (R : ℝ) * (m : ℝ) := by nlinarith
    exact le_of_mul_le_mul_right h1 hmpos
  let E : ℝ := min (α / 8000) ((n : ℝ) / 40000)
  have hE_le_a : E ≤ α / 8000 := min_le_left _ _
  have hE_le_n : E ≤ (n : ℝ) / 40000 := min_le_right _ _
  have hterm_le : ∀ w ∈ Finset.Icc 1 t,
      (Nat.choose t w : ℝ) * (oddBinMGF m w lam) ^ R ≤
        (if w = 1 then (t : ℝ) * Real.exp (-E) else 0) +
        (if 2 ≤ w ∧ w ≤ 2 ^ m then Real.exp (-E) else 0) +
        (if 2 ^ m < w then (Nat.choose t w : ℝ) * ((2 : ℝ) ^ t)⁻¹ * Real.exp (-E) else 0) := by
    intro w hw
    have hw1 : 1 ≤ w := (Finset.mem_Icc.mp hw).1
    have hwt : w ≤ t := (Finset.mem_Icc.mp hw).2
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hch : (Nat.choose t w : ℝ) ≤ Real.exp ((w : ℝ) * Real.log (3 * (t : ℝ) / (w : ℝ))) := by
      calc
        (Nat.choose t w : ℝ) ≤ (3 * (t : ℝ) / (w : ℝ)) ^ w :=
          choose_le_three_mul_div_pow t w hw1
        _ = (Real.exp (Real.log (3 * (t : ℝ) / (w : ℝ)))) ^ w := by
          rw [Real.exp_log (by positivity)]
        _ = Real.exp ((w : ℝ) * Real.log (3 * (t : ℝ) / (w : ℝ))) := (Real.exp_nat_mul _ _).symm
    have hlog_3tw_le : Real.log (3 * (t : ℝ) / (w : ℝ)) ≤ α / 160 := by
      have h1 : 3 * (t : ℝ) / (w : ℝ) ≤ 3 * (t : ℝ) := by
        rw [div_le_iff₀ hw_pos]
        have hw1r : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
        nlinarith
      exact (Real.log_le_log (by positivity) h1).trans hlog
    by_cases h1 : w = 1
    · subst h1
      have hnot2 : ¬(2 ≤ 1 ∧ 1 ≤ 2 ^ m) := by omega
      have hnot3 : ¬(2 ^ m < 1) := by omega
      simp only [↓reduceIte, hnot2, hnot3, add_zero, Nat.choose_one_right, oddBinMGF_one]
      rw [← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hdiv : α / 2 ≤ (R : ℝ) * lam / B := by
        rw [div_le_div_iff₀ (by norm_num) hBpos]; nlinarith
      have hrew : (R : ℝ) * (-lam / B) = -((R : ℝ) * lam / B) := by ring
      rw [hrew]; linarith
    · by_cases hleB : w ≤ 2 ^ m
      · have hw2 : 2 ≤ w := by omega
        have hnot3 : ¬(2 ^ m < w) := by omega
        simp only [h1, hw2, hleB, and_self, hnot3, ↓reduceIte, zero_add, add_zero]
        by_cases hsmall : 100 * w ≤ 2 ^ m
        · exact mgf_sum_logn_small_w_le hm20 ht_ub hR hRm_r h400m_R hnB hB2t hB10000 hα hlam0
            hRlam hw2 hsmall htpos hch hlog_3tw_le
        · -- `B / 100 < w ≤ B`: use `oddBinMGF_le_exp_large_w` + `C(t, w) ≤ (3 t / w)^w`.
          push Not at hsmall
          have hw100 : 100 ≤ w := by
            have : 10000 ≤ 2 ^ m := by norm_num at hn; omega
            omega
          have hM1 := oddBinMGF_le_exp_large_w hm1 hw100 hleB hlam0
          have hpowR : (oddBinMGF m w lam) ^ R ≤
              Real.exp (-min ((R : ℝ) * (w : ℝ) / 100) ((R : ℝ) * lam * (w : ℝ) / (40 * B))) := by
            calc
              (oddBinMGF m w lam) ^ R
                ≤ (Real.exp (-min ((w : ℝ) / 100) (lam * (w : ℝ) / (40 * B)))) ^ R :=
                  pow_le_pow_left₀ (oddBinMGF_nonneg _ _ _) hM1 R
              _ = Real.exp (-((R : ℝ) * min ((w : ℝ) / 100) (lam * (w : ℝ) / (40 * B)))) := by
                  rw [← Real.exp_nat_mul]; congr 1; ring
              _ = Real.exp (-min ((R : ℝ) * (w : ℝ) / 100)
                    ((R : ℝ) * lam * (w : ℝ) / (40 * B))) := by
                  congr 2; rw [mul_min_of_nonneg _ _ hRpos.le]; congr 1 <;> ring
          have hwB_r : B / 100 ≤ (w : ℝ) := by
            have : B < 100 * (w : ℝ) := by
              change (2 : ℝ) ^ m < 100 * (w : ℝ); exact_mod_cast hsmall
            linarith
          have hlog_le_2m : Real.log (3 * (t : ℝ) / (w : ℝ)) ≤ 2 * (m : ℝ) := by
            have h3tw : 3 * (t : ℝ) / (w : ℝ) ≤ B ^ 2 := by
              rw [div_le_iff₀ hw_pos]
              have hub : (t : ℝ) ≤ (n : ℝ) ^ 2 / 400 := by
                have h1 : 400 * (t : ℝ) * (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast ht_ub
                have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
                nlinarith
              nlinarith
            calc
              Real.log (3 * (t : ℝ) / (w : ℝ)) ≤ Real.log (B ^ 2) :=
                Real.log_le_log (by positivity) h3tw
              _ = 2 * Real.log B := by rw [Real.log_pow]; norm_num
              _ = 2 * ((m : ℝ) * Real.log 2) := by
                  congr 1; change Real.log ((2 : ℝ) ^ m) = _; rw [Real.log_pow]
              _ ≤ 2 * (m : ℝ) := by
                  have := mul_le_mul_of_nonneg_left log_two_le_one hmpos.le; linarith
          have hmin_ge : (w : ℝ) * Real.log (3 * (t : ℝ) / (w : ℝ)) + E ≤
              min ((R : ℝ) * (w : ℝ) / 100) ((R : ℝ) * lam * (w : ℝ) / (40 * B)) := by
            refine le_min ?_ ?_
            · have h1 : (w : ℝ) * Real.log (3 * (t : ℝ) / (w : ℝ)) ≤ (R : ℝ) * (w : ℝ) / 200 := by
                have ha := mul_le_mul_of_nonneg_left hlog_le_2m hw_pos.le
                have hb := mul_le_mul_of_nonneg_right h400m_R hw_pos.le; linarith
              have h2 : (n : ℝ) / 40000 ≤ (R : ℝ) * (w : ℝ) / 200 := by
                have ha : (n : ℝ) ≤ 100 * (w : ℝ) := by linarith
                have hb := mul_le_mul_of_nonneg_right (by exact_mod_cast hR : (20000 : ℝ) ≤ (R : ℝ))
                  hw_pos.le
                linarith
              linarith
            · have hRlamB : α / 80 ≤ (R : ℝ) * lam / (40 * B) := by
                rw [div_le_div_iff₀ (by norm_num) (by positivity)]
                have ha := mul_le_mul_of_nonneg_left hB2t (by linarith : 0 ≤ α); linarith
              have hrew : (R : ℝ) * lam * (w : ℝ) / (40 * B) =
                  ((R : ℝ) * lam / (40 * B)) * (w : ℝ) := by ring
              rw [hrew]
              have h1 := mul_le_mul_of_nonneg_right hlog_3tw_le hw_pos.le
              have h2 := mul_le_mul_of_nonneg_right hRlamB hw_pos.le
              have h3 : α ≤ α * (w : ℝ) :=
                le_mul_of_one_le_right (by linarith) (by exact_mod_cast hw1)
              linarith
          calc
            (Nat.choose t w : ℝ) * (oddBinMGF m w lam) ^ R
              ≤ Real.exp ((w : ℝ) * Real.log (3 * (t : ℝ) / (w : ℝ))) *
                  Real.exp (-min ((R : ℝ) * (w : ℝ) / 100)
                    ((R : ℝ) * lam * (w : ℝ) / (40 * B))) :=
                mul_le_mul hch hpowR (pow_nonneg (oddBinMGF_nonneg _ _ _) R) (Real.exp_pos _).le
            _ = Real.exp ((w : ℝ) * Real.log (3 * (t : ℝ) / (w : ℝ)) -
                  min ((R : ℝ) * (w : ℝ) / 100) ((R : ℝ) * lam * (w : ℝ) / (40 * B))) := by
                rw [← Real.exp_add]; congr 1
            _ ≤ Real.exp (-E) := Real.exp_le_exp.mpr (by linarith)
      · -- `2^m < w ≤ t`: use `oddBinMGF_le_exp_very_large_w`.
        push Not at hleB
        have hnot2 : ¬(2 ≤ w ∧ w ≤ 2 ^ m) := by omega
        simp only [h1, hnot2, hleB, ↓reduceIte, zero_add]
        have hM1 := oddBinMGF_le_exp_very_large_w (by omega : 7 ≤ m) hleB.le hlam0
        have hpowR : (oddBinMGF m w lam) ^ R ≤
            Real.exp (-min ((R : ℝ) * B / 100) ((R : ℝ) * lam / 40)) := by
          calc
            (oddBinMGF m w lam) ^ R
              ≤ (Real.exp (-min (B / 100) (lam / 40))) ^ R :=
                pow_le_pow_left₀ (oddBinMGF_nonneg _ _ _) hM1 R
            _ = Real.exp (-((R : ℝ) * min (B / 100) (lam / 40))) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
            _ = Real.exp (-min ((R : ℝ) * B / 100) ((R : ℝ) * lam / 40)) := by
                congr 2; rw [mul_min_of_nonneg _ _ hRpos.le]; congr 1 <;> ring
        have h2t_le : (2 : ℝ) ^ t ≤ Real.exp (t : ℝ) := by
          calc
            (2 : ℝ) ^ t ≤ (Real.exp 1) ^ t :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) t
            _ = Real.exp (t : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
        have hRB_ge : 2 * (t : ℝ) ≤ (R : ℝ) * B / 100 := by
          have hub : 400 * (t : ℝ) * (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast ht_ub
          have h1 : (n : ℝ) * (n : ℝ) ≤ (2 * (R : ℝ) * (m : ℝ)) * B :=
            mul_le_mul (by linarith) hnB (Nat.cast_nonneg n) (by positivity)
          have h2 : 2 * (t : ℝ) * (m : ℝ) ≤ ((R : ℝ) * B / 100) * (m : ℝ) := by
            linarith [show (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 by ring,
              show (2 * (R : ℝ) * (m : ℝ)) * B = 2 * ((R : ℝ) * B) * (m : ℝ) by ring]
          exact le_of_mul_le_mul_right h2 hmpos
        have hmin_ge : (t : ℝ) + E ≤ min ((R : ℝ) * B / 100) ((R : ℝ) * lam / 40) := by
          refine le_min ?_ ?_
          · have hnt_r : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast hnt
            linarith
          · have h1 : 8000 * (t : ℝ) ≤ α * (t : ℝ) :=
              mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg t)
            have h2 : α ≤ α * (t : ℝ) :=
              le_mul_of_one_le_right (by linarith) (by exact_mod_cast (by omega : 1 ≤ t))
            linarith
        have hstep : (oddBinMGF m w lam) ^ R ≤ ((2 : ℝ) ^ t)⁻¹ * Real.exp (-E) := by
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
          calc
            (oddBinMGF m w lam) ^ R * (2 : ℝ) ^ t
              ≤ Real.exp (-min ((R : ℝ) * B / 100) ((R : ℝ) * lam / 40)) * Real.exp (t : ℝ) :=
                mul_le_mul hpowR h2t_le (by positivity) (Real.exp_pos _).le
            _ = Real.exp ((t : ℝ) - min ((R : ℝ) * B / 100) ((R : ℝ) * lam / 40)) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-E) := Real.exp_le_exp.mpr (by linarith)
        calc
          (Nat.choose t w : ℝ) * (oddBinMGF m w lam) ^ R
            ≤ (Nat.choose t w : ℝ) * (((2 : ℝ) ^ t)⁻¹ * Real.exp (-E)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
          _ = (Nat.choose t w : ℝ) * ((2 : ℝ) ^ t)⁻¹ * Real.exp (-E) := by ring
  exact (sum_Icc_three_way_le (by omega) E _ _ _ hterm_le).trans (by
    change 3 * (t : ℝ) * Real.exp (-E) ≤ 4 * (t : ℝ) * Real.exp (-E)
    have : (0 : ℝ) ≤ (t : ℝ) * Real.exp (-E) := by positivity
    linarith)

/-! ### Unified Finite-Sample Exponential Bounds & `Negligible` Regime Theorems -/

/-- Constant `⌈exp 10000⌉₊` bounding `2 ^ t` for `2 ≤ t < 10000`. -/
noncomputable def mcxSmallTBound : ℕ := ⌈Real.exp 10000⌉₊

theorem pow_two_le_mcxSmallTBound {t : ℕ} (ht : t ≤ 10000) :
    (2 : ℝ) ^ t ≤ (mcxSmallTBound : ℝ) := by
  calc
    (2 : ℝ) ^ t ≤ (Real.exp 1) ^ t :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) t
    _ = Real.exp (t : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp 10000 := Real.exp_le_exp.mpr (by exact_mod_cast ht)
    _ ≤ (mcxSmallTBound : ℝ) := Nat.le_ceil _

/-- Unified `MCX`/`MCZ` MGF sum bound for all `2 ≤ t`, combining `t ≥ 10000`
(`mgf_sum_mcx_large_t_le`) and `2 ≤ t < 10000` (`oddBinMGF_pow_le_exp_min`). -/
theorem mgf_sum_mcx_le {s t R : ℕ} {α lam : ℝ} (ht2 : 2 ≤ t)
    (hR : 20000 ≤ R) (hRm_ge : (s : ℝ) / 2 ≤ (R : ℝ) * (Nat.clog 2 t : ℝ))
    (hα : 8000 ≤ α) (hlam0 : 0 ≤ lam) (hRlam : α * (t : ℝ) ≤ (R : ℝ) * lam)
    (hlog : Real.log (6 * (t : ℝ)) ≤ (1 / 8 : ℝ) * α) :
    (∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ) * (oddBinMGF (Nat.clog 2 t) w lam) ^ R) ≤
      ((mcxSmallTBound : ℝ) + 3 * (t : ℝ)) * Real.exp (-min (α / 8000) ((s : ℝ) / 40000)) := by
  let m := Nat.clog 2 t
  have hm1 : 1 ≤ m := Nat.clog_pos (by norm_num) (by omega : 1 < t)
  by_cases ht10 : 10000 ≤ t
  · have hsum := mgf_sum_mcx_large_t_le ht10 hR hα hlam0 hRlam hlog
    have hmin_mono : min (α / 8000) ((s : ℝ) / 40000) ≤
        min (α / 8000) (((R : ℝ) * (m : ℝ)) / 20000) :=
      le_min (min_le_left _ _) ((min_le_right _ _).trans (by linarith))
    have hexp := Real.exp_le_exp.mpr (neg_le_neg hmin_mono)
    have hcoeff : 3 * (t : ℝ) ≤ (mcxSmallTBound : ℝ) + 3 * (t : ℝ) :=
      le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact hsum.trans (mul_le_mul hcoeff hexp (Real.exp_pos _).le (by positivity))
  · push Not at ht10
    have hm14 : m ≤ 14 := Nat.clog_le_of_le_pow (by norm_num; omega : t ≤ 2 ^ 14)
    have hB2t_nat : 2 ^ m < 2 * t := by
      have hpred : 2 ^ (m - 1) < t := Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < t)
      have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']
      omega
    have hB2t : (2 : ℝ) ^ m ≤ 2 * (t : ℝ) := by exact_mod_cast hB2t_nat.le
    have hmin_ge : min (α / 8000) ((s : ℝ) / 40000) ≤
        min ((R : ℝ) * lam / (2 : ℝ) ^ m) (R : ℝ) / 4 := by
      rw [le_div_iff₀ (by norm_num)]
      refine le_min ?_ ?_
      · have h1 : α / 2 ≤ (R : ℝ) * lam / (2 : ℝ) ^ m := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
        linarith [min_le_left (α / 8000) ((s : ℝ) / 40000)]
      · have hm14r : (m : ℝ) ≤ 14 := by exact_mod_cast hm14
        have h1 : (s : ℝ) / 28 ≤ (R : ℝ) := by nlinarith
        linarith [min_le_right (α / 8000) ((s : ℝ) / 40000)]
    have hcoeff : (mcxSmallTBound : ℝ) ≤ (mcxSmallTBound : ℝ) + 3 * (t : ℝ) :=
      le_add_of_nonneg_right (by positivity)
    calc
      ∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ) * (oddBinMGF m w lam) ^ R
        ≤ ∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ) *
            Real.exp (-min (α / 8000) ((s : ℝ) / 40000)) :=
          Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
            ((oddBinMGF_pow_le_exp_min hm1 (Finset.mem_Icc.mp hw).1 hlam0).trans
              (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hmin_ge))) (by positivity)
      _ = (∑ w ∈ Finset.Icc 1 t, (Nat.choose t w : ℝ)) *
            Real.exp (-min (α / 8000) ((s : ℝ) / 40000)) := by rw [← Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ t * Real.exp (-min (α / 8000) ((s : ℝ) / 40000)) :=
          mul_le_mul_of_nonneg_right (sum_Icc_choose_le t) (Real.exp_pos _).le
      _ ≤ (mcxSmallTBound : ℝ) * Real.exp (-min (α / 8000) ((s : ℝ) / 40000)) :=
          mul_le_mul_of_nonneg_right (pow_two_le_mcxSmallTBound ht10.le) (Real.exp_pos _).le
      _ ≤ ((mcxSmallTBound : ℝ) + 3 * (t : ℝ)) * Real.exp (-min (α / 8000) ((s : ℝ) / 40000)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le

/-- **Unified Finite-Sample IID CCX Bound (`m = 2`)** (Theorems 1 & 3, Stage 2 & `s > k`). -/
theorem rmc_ccx_fail_prob_iid_le_exp {s t M : ℕ} (hs : 2 ≤ s)
    (hts : t ≤ s / 2) (hMt : 8 * t ≤ M) (hM8 : 8 ≤ M) :
    rmcRankFailProbIID s 2 t M hs ≤ Real.exp (-((min (s / 2) (M / 8) : ℕ) : ℝ) / 4) := by
  let R := min (s / 2) (M / 8)
  have hR1 : 1 ≤ R := le_min (by omega) (by omega)
  have hR2 : R * 2 ≤ s := by have : R ≤ s / 2 := min_le_left _ _; omega
  have htR : t ≤ R := le_min hts (by omega)
  have hlam : (8 : ℝ) ≤ (M : ℝ) / (R : ℝ) := by
    have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    rw [le_div_iff₀ hRpos]
    have hRM : 8 * R ≤ M := by have : R ≤ M / 8 := min_le_right _ _; omega
    exact_mod_cast hRM
  exact (rmc_rank_fail_prob_iid_le hs hR1 hR2).trans (mgf_sum_ccx_le htR hlam)

/-- **Unified Finite-Sample Distinct CCX Bound (`m = 2`)** (Theorems 1 & 3). -/
theorem rmc_ccx_fail_prob_distinct_le_exp {s t M : ℕ} (hs : 2 ≤ s)
    (ht2 : 2 * t ^ 2 ≤ 2 ^ s) (hts : t ≤ s / 2) (hMt : 8 * t ≤ M) (hM8 : 8 ≤ M) :
    rmcRankFailProbDistinct s 2 t M hs ≤
      2 * Real.exp (-((min (s / 2) (M / 8) : ℕ) : ℝ) / 4) :=
  (rmcRankFailProbDistinct_le_two_mul_iid hs ht2).trans
    (mul_le_mul_of_nonneg_left (rmc_ccx_fail_prob_iid_le_exp hs hts hMt hM8) (by norm_num))

/-- **Unified Finite-Sample IID MCX Bound (`m = ⌈log_2 t⌉`, all `t ≥ 2`)** (Theorems 2 & 4). -/
theorem rmc_mcx_fail_prob_iid_le_exp {s t α : ℕ} (ht2 : 2 ≤ t)
    (hs : 20000 * Nat.clog 2 t ≤ s) (hα : 8000 ≤ α)
    (hlog : Real.log (6 * (t : ℝ)) ≤ (1 / 8 : ℝ) * (α : ℝ)) :
    rmcRankFailProbIID s (Nat.clog 2 t) t (α * t) (by omega) ≤
      ((mcxSmallTBound : ℝ) + 3 * (t : ℝ)) *
        Real.exp (-min ((α : ℝ) / 8000) ((s : ℝ) / 40000)) := by
  let m := Nat.clog 2 t
  have hm1 : 1 ≤ m := Nat.clog_pos (by norm_num) (by omega : 1 < t)
  let R := s / m
  have hR20000 : 20000 ≤ R := (Nat.le_div_iff_mul_le (by omega)).mpr hs
  have hRm_le : R * m ≤ s := Nat.div_mul_le_self s m
  have hRm_ge : (s : ℝ) / 2 ≤ (R : ℝ) * (m : ℝ) := by
    have hdiv := Nat.div_add_mod s m; have hmod := Nat.mod_lt s (by omega : 0 < m)
    have h1 : s ≤ 2 * (R * m) := by dsimp only [R]; nlinarith
    have h1r : (s : ℝ) ≤ 2 * ((R : ℝ) * (m : ℝ)) := by exact_mod_cast h1
    linarith
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hRlam : (α : ℝ) * (t : ℝ) ≤ (R : ℝ) * (((α * t : ℕ) : ℝ) / (R : ℝ)) := by
    simp only [Nat.cast_mul, mul_div_cancel₀ _ hRpos.ne', le_refl]
  exact (rmc_rank_fail_prob_iid_le (by omega) (by omega) hRm_le).trans
    (mgf_sum_mcx_le ht2 hR20000 hRm_ge (by exact_mod_cast hα) (by positivity) hRlam hlog)

/-- **Unified Finite-Sample Distinct MCX Bound (`m = ⌈log_2 t⌉`, all `t ≥ 2`)** (Theorems 2 & 4). -/
theorem rmc_mcx_fail_prob_distinct_le_exp {s t α : ℕ} (ht2 : 2 ≤ t)
    (ht_inj : 2 * t ^ 2 ≤ 2 ^ s) (hs : 20000 * Nat.clog 2 t ≤ s) (hα : 8000 ≤ α)
    (hlog : Real.log (6 * (t : ℝ)) ≤ (1 / 8 : ℝ) * (α : ℝ)) :
    rmcRankFailProbDistinct s (Nat.clog 2 t) t (α * t) (by omega) ≤
      (2 * (mcxSmallTBound : ℝ) + 6 * (t : ℝ)) *
        Real.exp (-min ((α : ℝ) / 8000) ((s : ℝ) / 40000)) := by
  have h1 := (rmcRankFailProbDistinct_le_two_mul_iid (by omega) ht_inj).trans
    (mul_le_mul_of_nonneg_left (rmc_mcx_fail_prob_iid_le_exp ht2 hs hα hlog) (by norm_num))
  linarith

/-- **Unified Finite-Sample Parallel MCZ Bound (`m = ⌈log_2 t⌉`, all `t ≥ 2`)** (Theorem 6). -/
theorem prmc_mcx_fail_prob_distinct_le_exp {s t α L : ℕ} (ht2 : 2 ≤ t)
    (ht_inj : 2 * t ^ 2 ≤ 2 ^ s) (hs : 20000 * Nat.clog 2 t ≤ s) (hα : 8000 ≤ α)
    (hpL : α * t ≤ (s / Nat.clog 2 t) * L)
    (hlog : Real.log (6 * (t : ℝ)) ≤ (1 / 8 : ℝ) * (α : ℝ)) :
    prmcRankFailProbDistinct s (s / Nat.clog 2 t) (Nat.clog 2 t) t L
        (Nat.div_mul_le_self s (Nat.clog 2 t)) ≤
      (2 * (mcxSmallTBound : ℝ) + 6 * (t : ℝ)) *
        Real.exp (-min ((α : ℝ) / 8000) ((s : ℝ) / 40000)) := by
  let m := Nat.clog 2 t
  let p := s / m
  have hm1 : 1 ≤ m := Nat.clog_pos (by norm_num) (by omega : 1 < t)
  have hpm : p * m ≤ s := Nat.div_mul_le_self s m
  have hp20000 : 20000 ≤ p := (Nat.le_div_iff_mul_le (by omega)).mpr hs
  have hpm_ge : (s : ℝ) / 2 ≤ (p : ℝ) * (m : ℝ) := by
    have hdiv := Nat.div_add_mod s m; have hmod := Nat.mod_lt s (by omega : 0 < m)
    have h1 : s ≤ 2 * (p * m) := by dsimp only [p]; nlinarith
    have h1r : (s : ℝ) ≤ 2 * ((p : ℝ) * (m : ℝ)) := by exact_mod_cast h1
    linarith
  have h1 := (prmcRankFailProbDistinct_le_two_mul_iid hpm ht_inj).trans
    (mul_le_mul_of_nonneg_left ((prmc_rank_fail_prob_iid_le (L := L) hpm).trans
      (mgf_sum_mcx_le ht2 hp20000 hpm_ge (by exact_mod_cast hα) (by positivity)
        (by exact_mod_cast hpL) hlog)) (by norm_num))
  linarith

/-- **Asymptotic `Negligible` CCX Rank Failure** (Theorems 1 & 3). -/
theorem negligible_rmc_ccx_rank_failure {s t M : ℕ → ℕ}
    (hs : SuperLog s) (hM : SuperLog M)
    (hts : ∀ᶠ n in atTop, t n ≤ s n / 2) (hMt : ∀ᶠ n in atTop, 8 * t n ≤ M n) :
    Cslib.Crypto.Negligible (fun n =>
      Real.toNNReal (if h : 2 ≤ s n then
        rmcRankFailProbDistinct (s n) 2 (t n) (M n) h else 1)) := by
  have hsuper : SuperLogReal (fun n => ((min (s n / 2) (M n / 8) : ℕ) : ℝ) / 4) := by
    have h1 : SuperLogReal (fun n => ((s n / 2 : ℕ) : ℝ)) := by
      refine (hs.toSuperLogReal.const_mul (by norm_num : (0 : ℝ) < 1 / 4)).mono ?_
      filter_upwards [hs.tendsto_atTop.eventually_ge_atTop 4] with n hn
      have hcast : (s n : ℝ) ≤ 4 * ((s n / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : s n ≤ 4 * (s n / 2))
      linarith
    have h2 : SuperLogReal (fun n => ((M n / 8 : ℕ) : ℝ)) := by
      refine (hM.toSuperLogReal.const_mul (by norm_num : (0 : ℝ) < 1 / 16)).mono ?_
      filter_upwards [hM.tendsto_atTop.eventually_ge_atTop 16] with n hn
      have hcast : (M n : ℝ) ≤ 16 * ((M n / 8 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : M n ≤ 16 * (M n / 8))
      linarith
    refine ((h1.min h2).const_mul (by norm_num : (0 : ℝ) < 1 / 4)).mono
      (Eventually.of_forall fun n => ?_)
    rw [Nat.cast_min (s n / 2) (M n / 8)]; ring_nf; rfl
  refine negligible_of_le_const_mul_exp_neg 2 hsuper ?_
  filter_upwards [hs.tendsto_atTop.eventually_ge_atTop 16, hM.tendsto_atTop.eventually_ge_atTop 8,
    hts, hMt] with n hsn hMn htsn hMtn
  have hs2 : 2 ≤ s n := by omega
  have ht2 : 2 * (t n) ^ 2 ≤ 2 ^ (s n) := by
    have h1 : (s n) ^ 2 ≤ 2 ^ (s n) := sq_le_two_pow (by omega)
    have hts2 : 2 * t n ≤ s n := by omega
    nlinarith
  simp only [hs2, ↓reduceDIte]
  simpa [neg_div] using rmc_ccx_fail_prob_distinct_le_exp hs2 ht2 htsn hMtn hMn

/-- Helper: `2 * (t n)^2 ≤ 2 ^ (s n)` holds eventually whenever `t = poly(n)` and `s = ω(log n)`. -/
theorem eventually_two_mul_sq_le_two_pow {s t : ℕ → ℕ} (hs : SuperLog s)
    (ht : Cslib.PolynomiallyBounded t) :
    ∀ᶠ n in atTop, 2 * (t n) ^ 2 ≤ 2 ^ (s n) := by
  rcases eventually_clog_two_le_mul_log ht with ⟨C, hC, hclog⟩
  filter_upwards [hs.eventually_mul_log_le (2 * C + 4), hclog, eventually_ge_atTop 4] with
    n hsn hcl hn4
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := log_ge_one_of_ge4 hn4
  have hbound : 2 * Nat.clog 2 (t n) + 1 ≤ s n := by
    have h1 : 2 * (Nat.clog 2 (t n) : ℝ) + 1 ≤ (s n : ℝ) := by nlinarith
    exact_mod_cast h1
  have ht_pow : t n ≤ 2 ^ Nat.clog 2 (t n) := Nat.le_pow_clog (by norm_num) (t n)
  calc
    2 * (t n) ^ 2 ≤ 2 * (2 ^ Nat.clog 2 (t n)) ^ 2 := by nlinarith
    _ = 2 ^ (2 * Nat.clog 2 (t n) + 1) := by rw [← pow_mul, mul_comm (Nat.clog 2 (t n)), pow_succ']
    _ ≤ 2 ^ (s n) := Nat.pow_le_pow_right (by norm_num) hbound

/-- Helper: `Real.log (c * t n) ≤ ε * α n` holds eventually for `t = poly(n)`, `α = ω(log n)`. -/
theorem eventually_log_mul_le_mul_superLog {t α : ℕ → ℕ} (ht : Cslib.PolynomiallyBounded t)
    (hα : SuperLog α) {c ε : ℝ} (hc : 1 ≤ c) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Real.log (c * (t n : ℝ)) ≤ ε * (α n : ℝ) := by
  rcases eventually_clog_two_le_mul_log ht with ⟨C, hC, hclog⟩
  filter_upwards [hα.eventually_mul_log_le ((C + Real.log c + 2) / ε), hclog,
    eventually_ge_atTop 4] with n hαn hcl hn4
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := log_ge_one_of_ge4 hn4
  by_cases ht0 : t n = 0
  · rw [ht0, Nat.cast_zero, mul_zero, Real.log_zero]; positivity
  · have htpos : (0 : ℝ) < (t n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
    have htle : (t n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (t n) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) (t n)
    have hlogt : Real.log (t n : ℝ) ≤ (Nat.clog 2 (t n) : ℝ) := by
      calc
        Real.log (t n : ℝ) ≤ Real.log ((2 : ℝ) ^ Nat.clog 2 (t n)) :=
          Real.log_le_log htpos htle
        _ = (Nat.clog 2 (t n) : ℝ) * Real.log 2 := by rw [Real.log_pow]
        _ ≤ (Nat.clog 2 (t n) : ℝ) := by nlinarith [log_two_le_one]
    rw [Real.log_mul (by linarith) htpos.ne']
    have hmul := mul_le_mul_of_nonneg_left hαn hε.le
    have hrew : ε * ((C + Real.log c + 2) / ε * Real.log (n : ℝ)) =
        (C + Real.log c + 2) * Real.log (n : ℝ) := by field_simp [hε.ne']
    rw [hrew] at hmul
    have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg hc
    nlinarith

private theorem negligible_mcx_envelope {s t α : ℕ → ℕ}
    (hs : SuperLog s) (hα : SuperLog α) (ht : Cslib.PolynomiallyBounded t) :
    Cslib.Crypto.Negligible (fun n =>
      ((2 * mcxSmallTBound + 6 * t n : ℕ) : ℝ≥0) *
        Real.toNNReal (Real.exp (-min ((α n : ℝ) / 8000) ((s n : ℝ) / 40000)))) := by
  have hsuper : SuperLogReal (fun n => min ((α n : ℝ) / 8000) ((s n : ℝ) / 40000)) :=
    (hα.toSuperLogReal.const_mul (by norm_num : (0 : ℝ) < 1 / 8000)).min
      (hs.toSuperLogReal.const_mul (by norm_num : (0 : ℝ) < 1 / 40000)) |>.mono
      (Eventually.of_forall fun n => by ring_nf; rfl)
  have hpoly : Cslib.PolynomiallyBounded (fun n => 2 * mcxSmallTBound + 6 * t n) := by
    rw [Cslib.polynomiallyBounded_iff_le] at ht ⊢
    rcases ht with ⟨c, d, hcd⟩
    refine ⟨2 * mcxSmallTBound + 6 * c, d, fun n => ?_⟩
    have h1 : 1 ≤ (n + 1) ^ d := one_le_pow₀ (by omega)
    have h2 := hcd n
    have h3 : 2 * mcxSmallTBound ≤ 2 * mcxSmallTBound * (n + 1) ^ d :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h4 : 6 * t n ≤ 6 * c * (n + 1) ^ d := by nlinarith
    calc
      2 * mcxSmallTBound + 6 * t n ≤ 2 * mcxSmallTBound * (n + 1) ^ d + 6 * c * (n + 1) ^ d :=
        Nat.add_le_add h3 h4
      _ = (2 * mcxSmallTBound + 6 * c) * (n + 1) ^ d := by ring
  exact negligible_poly_mul_exp_neg hpoly hsuper

/-- **Asymptotic `Negligible` MCX Rank Failure** (Theorems 2 & 4). -/
theorem negligible_rmc_mcx_rank_failure {s t α : ℕ → ℕ}
    (hs : SuperLog s) (hα : SuperLog α) (ht : Cslib.PolynomiallyBounded t)
    (ht2 : ∀ᶠ n in atTop, 2 ≤ t n) :
    Cslib.Crypto.Negligible (fun n =>
      Real.toNNReal (if h : Nat.clog 2 (t n) ≤ s n then
        rmcRankFailProbDistinct (s n) (Nat.clog 2 (t n)) (t n) (α n * t n) h else 1)) := by
  refine negligible_toNNReal_of_eventually_le (negligible_mcx_envelope hs hα ht) ?_
  rcases eventually_clog_two_le_mul_log ht with ⟨C, hC, hclog⟩
  filter_upwards [ht2, eventually_two_mul_sq_le_two_pow hs ht,
    hs.eventually_mul_log_le (20000 * C + 1), hclog, hα.tendsto_atTop.eventually_ge_atTop 8000,
    eventually_log_mul_le_mul_superLog ht hα (c := 6) (ε := 1 / 8) (by norm_num) (by norm_num),
    eventually_ge_atTop 4] with n htn htinj hsn hcl hαn hlogn hn4
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := log_ge_one_of_ge4 hn4
  have hs_ge : 20000 * Nat.clog 2 (t n) ≤ s n := by
    have : 20000 * (Nat.clog 2 (t n) : ℝ) ≤ (s n : ℝ) := by nlinarith
    exact_mod_cast this
  have hm_le : Nat.clog 2 (t n) ≤ s n := by omega
  simp only [hm_le, ↓reduceDIte]
  have hbound := rmc_mcx_fail_prob_distinct_le_exp htn htinj hs_ge hαn hlogn
  rw [NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_ofNat, Real.coe_toNNReal _ (Real.exp_pos _).le]
  exact hbound

/-- **Asymptotic `Negligible` Parallel MCZ Rank Failure (`m = ⌈log_2 t⌉`, all `2 ≤ t = poly(n)`)**
(Theorem 6). -/
theorem negligible_prmc_mcx_rank_failure {s t α L : ℕ → ℕ}
    (hs : SuperLog s) (hα : SuperLog α) (ht : Cslib.PolynomiallyBounded t)
    (ht2 : ∀ᶠ n in atTop, 2 ≤ t n)
    (hpL : ∀ᶠ n in atTop, α n * t n ≤ (s n / Nat.clog 2 (t n)) * L n) :
    Cslib.Crypto.Negligible (fun n =>
      Real.toNNReal (prmcRankFailProbDistinct (s n) (s n / Nat.clog 2 (t n)) (Nat.clog 2 (t n))
        (t n) (L n) (Nat.div_mul_le_self (s n) (Nat.clog 2 (t n))))) := by
  refine negligible_toNNReal_of_eventually_le (negligible_mcx_envelope hs hα ht) ?_
  rcases eventually_clog_two_le_mul_log ht with ⟨C, hC, hclog⟩
  filter_upwards [ht2, eventually_two_mul_sq_le_two_pow hs ht,
    hs.eventually_mul_log_le (20000 * C + 1), hclog, hα.tendsto_atTop.eventually_ge_atTop 8000, hpL,
    eventually_log_mul_le_mul_superLog ht hα (c := 6) (ε := 1 / 8) (by norm_num) (by norm_num),
    eventually_ge_atTop 4] with n htn htinj hsn hcl hαn hpLn hlogn hn4
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := log_ge_one_of_ge4 hn4
  have hs_ge : 20000 * Nat.clog 2 (t n) ≤ s n := by
    have : 20000 * (Nat.clog 2 (t n) : ℝ) ≤ (s n : ℝ) := by nlinarith
    exact_mod_cast this
  have hbound := prmc_mcx_fail_prob_distinct_le_exp htn htinj hs_ge hαn hpLn hlogn
  rw [NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_ofNat, Real.coe_toNNReal _ (Real.exp_pos _).le]
  exact hbound

/-- **Asymptotic `Negligible` Parallel MCZ Rank Failure (Literal `m = ⌈log_2 n⌉`)** (Theorem 6):
holds unconditionally in the actual dependent `pRMC` circuit for `n ≤ t ≤ n^2 / (400 ⌈log_2 n⌉)`. -/
theorem negligible_prmc_logn_rank_failure {t α L : ℕ → ℕ}
    (hα : SuperLog α) (ht : Cslib.PolynomiallyBounded t)
    (hnt : ∀ᶠ n in atTop, n ≤ t n)
    (ht_ub : ∀ᶠ n in atTop, 400 * t n * Nat.clog 2 n ≤ n ^ 2)
    (hpL : ∀ᶠ n in atTop, α n * t n ≤ (n / Nat.clog 2 n) * L n) :
    Cslib.Crypto.Negligible (fun n =>
      Real.toNNReal (prmcRankFailProbDistinct n (n / Nat.clog 2 n) (Nat.clog 2 n)
        (t n) (L n) (Nat.div_mul_le_self n (Nat.clog 2 n)))) := by
  have hsuper : SuperLogReal (fun n => min ((α n : ℝ) / 8000) ((n : ℝ) / 40000)) :=
    (hα.toSuperLogReal.const_mul (by norm_num : (0 : ℝ) < 1 / 8000)).min
      (SuperLog.id.toSuperLogReal.const_mul (by norm_num : (0 : ℝ) < 1 / 40000)) |>.mono
      (Eventually.of_forall fun n => by ring_nf; rfl)
  have hpoly8 : Cslib.PolynomiallyBounded (fun n => 8 * t n) := by
    rw [Cslib.polynomiallyBounded_iff_le] at ht ⊢
    rcases ht with ⟨c, d, hcd⟩
    exact ⟨8 * c, d, fun n => by have := hcd n; nlinarith⟩
  refine negligible_toNNReal_of_eventually_le (negligible_poly_mul_exp_neg hpoly8 hsuper) ?_
  have hid_poly : Cslib.PolynomiallyBounded (fun n => n) := by
    rw [Cslib.polynomiallyBounded_iff_le]
    exact ⟨1, 1, fun n => by simp⟩
  rcases eventually_clog_two_le_mul_log hid_poly with ⟨Cn, hCn, hcln⟩
  filter_upwards [eventually_ge_atTop (2 ^ 20), hnt, ht_ub, hpL,
    eventually_two_mul_sq_le_two_pow SuperLog.id ht,
    SuperLog.id.eventually_mul_log_le (20000 * Cn + 1), hcln,
    hα.tendsto_atTop.eventually_ge_atTop 8000,
    eventually_log_mul_le_mul_superLog ht hα (c := 3) (ε := 1 / 160) (by norm_num) (by norm_num)]
    with n hn20 hntn htub hpLn htinj hnsuper hclnn hαn hlogn
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := log_ge_one_of_ge4 (by norm_num at hn20; omega)
  have hm_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) (by norm_num at hn20; omega)
  have h20000m : 20000 * Nat.clog 2 n ≤ n := by
    have : 20000 * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hp20000 : 20000 ≤ n / Nat.clog 2 n := (Nat.le_div_iff_mul_le hm_pos).mpr h20000m
  have hRm : n ≤ 2 * (n / Nat.clog 2 n) * Nat.clog 2 n := by
    have hdiv := Nat.div_add_mod n (Nat.clog 2 n); have hmod := Nat.mod_lt n hm_pos
    nlinarith
  have hpm : (n / Nat.clog 2 n) * Nat.clog 2 n ≤ n := Nat.div_mul_le_self n (Nat.clog 2 n)
  have hbound := mgf_sum_logn_le (α := (α n : ℝ)) (lam := (L n : ℝ)) hn20 hntn htub hp20000 hRm
    (by exact_mod_cast hαn) (by positivity) (by exact_mod_cast hpLn) (by linarith)
  have hmaster : prmcRankFailProbDistinct n (n / Nat.clog 2 n) (Nat.clog 2 n) (t n) (L n) hpm ≤
      2 * (4 * (t n : ℝ) * Real.exp (-min ((α n : ℝ) / 8000) ((n : ℝ) / 40000))) :=
    (prmcRankFailProbDistinct_le_two_mul_iid hpm htinj).trans
      ((mul_le_mul_of_nonneg_left (prmc_rank_fail_prob_iid_le (L := L n) hpm) (by norm_num)).trans
        (mul_le_mul_of_nonneg_left hbound (by norm_num)))
  push_cast
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  linarith

end Papers.arxiv_2411_03974

end
