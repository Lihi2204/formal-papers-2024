module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Alman, Alexandr Andoni, Hengjie Zhang,
   "Faster Algorithms for Average-Case Orthogonal Vectors and Closest Pair Problems",
   arXiv:2410.22477, https://arxiv.org/abs/2410.22477. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22477.PolyMethodKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Asymptotic Bounds for the Polynomial-Method Word-RAM Engine (`PolyAsymptotics`)

This module establishes the shared analytic inequalities used by both Theorem 1.3 (`OVWordRAM`) and
Theorem 1.5 (`CPWordRAM`) to instantiate `polyMethodCode_spec` / `cpPolyProgram_spec` at dimension
`d ∈ [c log₂ n - 1, c log₂ n]` and word width `W = Ω(log n · log log n)`.

## Main results

* `ovSavingExp_div_four_pos`, `ovSavingExp_div_four_ge_loglog`: universal `Ω(log log c / log c)`
  saving lower bound valid across all `c > 1`.
* `pascalTotalLen_le_exp_mul_div_pow`: elementary upper bound `∑_{t ≤ q} C(D, t) ≤ (e D / q)^q`.
* `polyMethod_M_tot_le_rpow`: `M_tot ≤ n^(0.06)` for all `c > 1` and large `n`.
* `polyMethod_asymptotic_ready`: unified large-`n` package giving `M_tot ^ 10 ≤ N`, `10^50 ≤ N`,
  budget dominance, subquadratic runtime `≤ n ^ (2 - ovSavingExp c / 4)`, and word-width `Fits W`
  for every `W ≥ 1000 * (Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 2) + 1)`.
-/

public section

namespace Papers.arxiv_2410_22477

open Cslib.WordRAM
open Cslib.Algorithms.WordRAM.MatrixMultiplication.Schonhage
open scoped BigOperators

/-! ### 1. Universal `Ω(log log c / log c)` Saving Lower Bound -/

/-- The runtime saving `ovSavingExp c / 4` is strictly positive for all `c > 1`. -/
theorem ovSavingExp_div_four_pos {c : ℝ} (hc : 1 < c) : 0 < ovSavingExp c / 4 :=
  div_pos (ovSavingExp_pos hc) (by norm_num)

/-- Universal `Ω(log log c / log c)` saving bound valid for all `c > e`:
`(1 / 200000) * (log (log c) / log c) ≤ ovSavingExp c / 4`. -/
theorem ovSavingExp_div_four_ge_loglog {c : ℝ} (hc : Real.exp 1 < c) :
    (1 / 200000 : ℝ) * (Real.log (Real.log c) / Real.log c) ≤ ovSavingExp c / 4 := by
  have hc_pos : 0 < c := lt_trans (Real.exp_pos 1) hc
  have hlogc_gt1 : 1 < Real.log c := by
    have := (Real.lt_log_iff_exp_lt hc_pos).mpr hc; exact this
  have hlogc_pos : 0 < Real.log c := by linarith
  have hll_pos : 0 < Real.log (Real.log c) := Real.log_pos hlogc_gt1
  by_cases hbig : Real.exp 500 ≤ c
  · rw [ovSavingExp_eq_large hbig]
    have hq : Real.log (Real.log c) / (1000 * Real.log c) / 4 =
        (1 / 4000 : ℝ) * (Real.log (Real.log c) / Real.log c) := by ring
    rw [hq]
    exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hll_pos.le hlogc_pos.le)
  · rw [ovSavingExp_eq_small hbig]
    have hle1 : Real.log (Real.log c) / Real.log c ≤ 1 := by
      rw [div_le_one hlogc_pos]
      have := Real.log_le_sub_one_of_pos hlogc_pos
      linarith
    have : (1 / 200000 : ℝ) * (Real.log (Real.log c) / Real.log c) ≤ 1 / 200000 := by
      nlinarith only [hle1]
    linarith

/-! ### 2. Binomial Prefix Sum Bound (`pascalTotalLen ≤ (e D / q)^q ≤ n^(0.06)`) -/

/-- Elementary binomial tail bound: for `0 < q ≤ D`,
`pascalTotalLen D q = ∑_{t ≤ q} C(D, t) ≤ (e * D / q)^q`. -/
theorem pascalTotalLen_le_exp_mul_div_pow {D q : ℕ} (hq : 0 < q) (hqD : q ≤ D) :
    (pascalTotalLen D q : ℝ) ≤ (Real.exp 1 * (D : ℝ) / (q : ℝ)) ^ q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  set r : ℝ := (q : ℝ) / (D : ℝ)
  have hr_pos : 0 < r := div_pos hq_pos hD_pos
  have hr_le1 : r ≤ 1 := (div_le_one hD_pos).mpr (by exact_mod_cast hqD)
  have hmul : r ^ q * (pascalTotalLen D q : ℝ) ≤ Real.exp (q : ℝ) := by
    rw [pascalTotalLen_eq, Nat.cast_sum, Finset.mul_sum]
    calc ∑ t ∈ Finset.range (q + 1), r ^ q * (D.choose t : ℝ)
        ≤ ∑ t ∈ Finset.range (q + 1), r ^ t * (D.choose t : ℝ) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htq : t ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr_pos.le hr_le1 htq)
            (Nat.cast_nonneg _)
      _ ≤ ∑ t ∈ Finset.range (D + 1), r ^ t * (D.choose t : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
          intro t _ _; positivity
      _ = (r + 1) ^ D := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun t _ => by simp
      _ ≤ (Real.exp r) ^ D :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp r) D
      _ = Real.exp ((D : ℝ) * r) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (q : ℝ) := by congr 1; dsimp only [r]; field_simp
  have hpow_pos : 0 < r ^ q := pow_pos hr_pos q
  have hexp_eq : Real.exp (q : ℝ) = (Real.exp 1) ^ q := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_eq] at hmul
  calc (pascalTotalLen D q : ℝ)
      ≤ (Real.exp 1) ^ q / r ^ q :=
        (le_div_iff₀ hpow_pos).mpr (by linarith [mul_comm (r ^ q) (pascalTotalLen D q : ℝ)])
    _ = (Real.exp 1 / r) ^ q := (div_pow _ _ _).symm
    _ = (Real.exp 1 * (D : ℝ) / (q : ℝ)) ^ q := by
        congr 1; dsimp only [r]; field_simp

/-- Helper: `log n` grows slower than any positive power `n^α`. -/
theorem logb_le_rpow_eventually {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → C * (Real.logb 2 (n : ℝ) + 1) ≤ (n : ℝ) ^ α := by
  have h1 : ∀ n : ℕ, 2 ≤ n → Real.log (n : ℝ) ≤ (2 / α) * (n : ℝ) ^ (α / 2) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (α / 2))
    rw [Real.log_rpow hn_pos] at hlog
    have hmul : (α / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (α / 2) := by linarith
    calc Real.log (n : ℝ) = (2 / α) * ((α / 2) * Real.log (n : ℝ)) := by field_simp
      _ ≤ (2 / α) * (n : ℝ) ^ (α / 2) := mul_le_mul_of_nonneg_left hmul (by positivity)
  set A : ℝ := max 1 (|C| * (4 / α + 1))
  have hA_pos : 0 < A := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set n₀ : ℕ := max 4 (Nat.ceil (A ^ (2 / α)) + 1)
  refine ⟨n₀, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog2_gt : (0.5 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hlogbn_le : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega))]
  have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (α / 2) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by positivity)
  have hA_le : A ≤ (n : ℝ) ^ (α / 2) := by
    have hceil : A ^ (2 / α) ≤ (n : ℝ) := by
      have : Nat.ceil (A ^ (2 / α)) ≤ n := le_trans (by omega) ((le_max_right _ _).trans hn)
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    calc A = (A ^ (2 / α)) ^ (α / 2) := by
          rw [← Real.rpow_mul hA_pos.le]; have : (2 / α) * (α / 2) = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ (n : ℝ) ^ (α / 2) := Real.rpow_le_rpow (by positivity) hceil (by positivity)
  have hlin : Real.logb 2 (n : ℝ) + 1 ≤ (4 / α + 1) * (n : ℝ) ^ (α / 2) := by
    have h4 : 2 * (2 / α * (n : ℝ) ^ (α / 2)) = (4 / α) * (n : ℝ) ^ (α / 2) := by ring
    have := h1 n hn2; nlinarith
  have hC_le : C * (Real.logb 2 (n : ℝ) + 1) ≤ A * (n : ℝ) ^ (α / 2) := by
    have hnn : 0 ≤ Real.logb 2 (n : ℝ) + 1 := by
      have := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
        (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega))
      linarith
    have hCabs : C ≤ |C| := le_abs_self C
    have hCA : |C| * (4 / α + 1) ≤ A := le_max_right _ _
    calc C * (Real.logb 2 (n : ℝ) + 1)
        ≤ |C| * (Real.logb 2 (n : ℝ) + 1) := mul_le_mul_of_nonneg_right hCabs hnn
      _ ≤ |C| * ((4 / α + 1) * (n : ℝ) ^ (α / 2)) := mul_le_mul_of_nonneg_left hlin (abs_nonneg C)
      _ = (|C| * (4 / α + 1)) * (n : ℝ) ^ (α / 2) := by ring
      _ ≤ A * (n : ℝ) ^ (α / 2) := mul_le_mul_of_nonneg_right hCA (by positivity)
  calc C * (Real.logb 2 (n : ℝ) + 1)
      ≤ A * (n : ℝ) ^ (α / 2) := hC_le
    _ ≤ (n : ℝ) ^ (α / 2) * (n : ℝ) ^ (α / 2) := mul_le_mul_of_nonneg_right hA_le (by positivity)
    _ = (n : ℝ) ^ α := by rw [← Real.rpow_add hn_pos]; ring_nf

/-- For every `c > 1` and sufficiently large `n`, whenever `d ≤ c log₂ n` and `D ≤ 2 d`,
`pascalTotalLen D (ovDegree c n) ≤ n ^ (0.06)`. -/
theorem polyMethod_M_tot_le_rpow {c : ℝ} (hc : 1 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d D : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      D ≤ 2 * d →
      (pascalTotalLen D (ovDegree c n) : ℝ) ≤ (n : ℝ) ^ (0.06 : ℝ) := by
  have hc_pos : 0 < c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (0.69 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans' (by norm_num)
  have hlog2_lt : Real.log 2 < (0.70 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  have hexp1_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  set n₀ : ℕ := max 16 (Nat.ceil (Real.exp (200000 * max 1 (Real.log c) + 200000)) + 1)
  refine ⟨n₀, fun n hn d D hd_lo hd_hi hD_le => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hln_ge : 200000 * max 1 (Real.log c) + 200000 ≤ Real.log (n : ℝ) := by
    have hceil : Real.exp (200000 * max 1 (Real.log c) + 200000) ≤ (n : ℝ) := by
      have : Nat.ceil (Real.exp (200000 * max 1 (Real.log c) + 200000)) ≤ n :=
        le_trans (by omega) ((le_max_right _ _).trans hn)
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    exact (Real.le_log_iff_exp_le hn_pos).mpr hceil
  have hln_pos : 0 < Real.log (n : ℝ) := by
    have := le_max_left (1 : ℝ) (Real.log c); linarith
  have hlogbn_ge : Real.log (n : ℝ) / 0.70 ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.logb]; exact div_le_div_of_nonneg_left hln_pos.le hlog2_pos hlog2_lt.le
  have hlogbn_le : Real.logb 2 (n : ℝ) ≤ Real.log (n : ℝ) / 0.69 := by
    rw [Real.logb]; exact div_le_div_of_nonneg_left hln_pos.le (by norm_num) hlog2_gt.le
  set q := ovDegree c n
  have hD_cast : (D : ℝ) ≤ 2 * c * Real.logb 2 (n : ℝ) := by
    have : (D : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hD_le
    linarith
  by_cases hD_lt_q : D < q
  · -- Even simpler: `pascalTotalLen D q ≤ 2^D ≤ 2^q`!
    have hle2 : pascalTotalLen D q ≤ 2 ^ D := by
      rw [pascalTotalLen_eq]
      refine le_of_eq ?_
      calc ∑ t ∈ Finset.range (q + 1), D.choose t
          = ∑ t ∈ Finset.range (D + 1), D.choose t := by
            symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun t _ ht => ?_
            exact Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range] at ht; omega)
        _ = 2 ^ D := Nat.sum_range_choose D
    have hq_le : (q : ℝ) ≤ Real.logb 2 (n : ℝ) / 50 := by
      by_cases hc512 : 512 ≤ c
      · have hqb := ovDegree_bounds_large (n := n) hc512 (by omega) (by
          have := le_max_right (1 : ℝ) (Real.log c); linarith)
        have hlc : 6 ≤ Real.log c := by
          refine (Real.le_log_iff_exp_le hc_pos).mpr ?_
          have h1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
          rw [show Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 by rw [← Real.exp_nat_mul]; norm_num]
          calc (Real.exp 1) ^ 6 ≤ (2.72 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 6
            _ ≤ 512 := by norm_num
            _ ≤ c := hc512
        have h1 : Real.log (n : ℝ) / (50 * Real.log c) ≤ Real.log (n : ℝ) / 300 :=
          div_le_div_of_nonneg_left hln_pos.le (by norm_num) (by linarith)
        have hq_hi' : (q : ℝ) ≤ Real.log (n : ℝ) / (50 * Real.log c) := hqb.2
        have h300 : Real.log (n : ℝ) / 300 ≤ (Real.log (n : ℝ) / 0.70) / 50 := by
          have hd : (Real.log (n : ℝ) / 0.70) / 50 - Real.log (n : ℝ) / 300 =
              (53 / 2100 : ℝ) * Real.log (n : ℝ) := by ring
          nlinarith only [hd, hln_pos]
        linarith only [hq_hi', h1, h300, hlogbn_ge]
      · have hq_hi' : (q : ℝ) ≤ Real.logb 2 (n : ℝ) / 5000 := ovDegree_le_small n hc512
        linarith [hq_hi', hlogbn_ge]
    have hD_le_lb : (D : ℝ) ≤ 0.06 * Real.logb 2 (n : ℝ) := by
      have : (D : ℝ) ≤ (q : ℝ) := by exact_mod_cast hD_lt_q.le
      linarith
    calc (pascalTotalLen D q : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast hle2
      _ = (2 : ℝ) ^ (D : ℝ) := (Real.rpow_natCast 2 D).symm
      _ ≤ (2 : ℝ) ^ (0.06 * Real.logb 2 (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hD_le_lb
      _ = (n : ℝ) ^ (0.06 : ℝ) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn_pos,
            Real.logb]
          congr 1; field_simp
  · push Not at hD_lt_q
    by_cases hc512 : 512 ≤ c
    · have hln_c : 200000 * Real.log c + 200000 ≤ Real.log (n : ℝ) := by
        have := le_max_right (1 : ℝ) (Real.log c); linarith
      obtain ⟨hq_lo, hq_hi⟩ := ovDegree_bounds_large hc512 (by omega) hln_c
      have hlc_pos : 0 < Real.log c := Real.log_pos hc
      have hq_pos_r : (0 : ℝ) < (q : ℝ) := by
        have : 0 < 0.99 * (Real.log (n : ℝ) / (50 * Real.log c)) := by positivity
        linarith
      have hq_pos : 0 < q := by exact_mod_cast hq_pos_r
      have hratio : Real.exp 1 * (D : ℝ) / (q : ℝ) ≤ c ^ 3 := by
        have hnum : Real.exp 1 * (D : ℝ) ≤ 9 * c * Real.log (n : ℝ) := by
          have h1 : Real.exp 1 * (D : ℝ) ≤ 3 * (2 * c * (Real.log (n : ℝ) / 0.69)) := by
            have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
            nlinarith [hD_cast, hlogbn_le]
          have h6 : 3 * (2 * c * (Real.log (n : ℝ) / 0.69)) =
              (6 / 0.69 : ℝ) * (c * Real.log (n : ℝ)) := by ring
          have h69 : (6 / 0.69 : ℝ) ≤ 9 := by norm_num
          have hcln : 0 ≤ c * Real.log (n : ℝ) := mul_nonneg hc_pos.le hln_pos.le
          nlinarith [h1, h6, h69, hcln]
        have hden : Real.log (n : ℝ) / (60 * Real.log c) ≤ (q : ℝ) := by
          have : 0.99 * (Real.log (n : ℝ) / (50 * Real.log c)) =
              (0.99 / 50) * (Real.log (n : ℝ) / Real.log c) := by ring
          have : Real.log (n : ℝ) / (60 * Real.log c) =
              (1 / 60) * (Real.log (n : ℝ) / Real.log c) := by ring
          have hqnn : 0 ≤ Real.log (n : ℝ) / Real.log c := by positivity
          nlinarith
        have hdiv : Real.exp 1 * (D : ℝ) / (q : ℝ) ≤
            (9 * c * Real.log (n : ℝ)) / (Real.log (n : ℝ) / (60 * Real.log c)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
        have hsimp : (9 * c * Real.log (n : ℝ)) / (Real.log (n : ℝ) / (60 * Real.log c)) =
            540 * c * Real.log c := by field_simp; ring
        have hlogc_le : 540 * Real.log c ≤ c ^ 2 := by
          have h512 : Real.log 512 ≤ 7 := by
            refine (Real.log_le_iff_le_exp (by norm_num)).mpr ?_
            have h7 : (2.718 : ℝ) ^ 7 ≤ Real.exp 7 := by
              rw [show Real.exp (7 : ℝ) = (Real.exp 1) ^ 7 by rw [← Real.exp_nat_mul]; norm_num]
              exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 7
            have : (512 : ℝ) ≤ (2.718 : ℝ) ^ 7 := by norm_num
            linarith
          have htan := Real.log_le_sub_one_of_pos (show 0 < c / 512 by positivity)
          rw [Real.log_div hc_pos.ne' (by norm_num)] at htan
          nlinarith
        have h540 : 540 * c * Real.log c ≤ c ^ 3 := by
          calc 540 * c * Real.log c = c * (540 * Real.log c) := by ring
            _ ≤ c * c ^ 2 := mul_le_mul_of_nonneg_left hlogc_le hc_pos.le
            _ = c ^ 3 := by ring
        linarith
      calc (pascalTotalLen D q : ℝ)
          ≤ (Real.exp 1 * (D : ℝ) / (q : ℝ)) ^ q := pascalTotalLen_le_exp_mul_div_pow hq_pos hD_lt_q
        _ ≤ (c ^ 3) ^ q := pow_le_pow_left₀ (by positivity) hratio q
        _ = Real.exp ((q : ℝ) * (3 * Real.log c)) := by
            rw [← Real.rpow_natCast (c ^ 3) q, Real.rpow_def_of_pos (by positivity), Real.log_pow]
            push_cast; ring_nf
        _ ≤ Real.exp (0.06 * Real.log (n : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have := mul_le_mul_of_nonneg_right hq_hi (show 0 ≤ 3 * Real.log c by positivity)
            have hsimp : Real.log (n : ℝ) / (50 * Real.log c) * (3 * Real.log c) =
                0.06 * Real.log (n : ℝ) := by field_simp; ring
            linarith
        _ = (n : ℝ) ^ (0.06 : ℝ) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    · have hq_lo : Real.log (n : ℝ) / 40000 ≤ (q : ℝ) :=
        ovDegree_lo_small (n := n) hc (fun h => hc512 ((by
          have : (512 : ℝ) ≤ Real.exp 500 := by
            have h500 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 :=
              pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
            have h10 : Real.exp 10 ≤ Real.exp 500 := Real.exp_le_exp.mpr (by norm_num)
            rw [show Real.exp (10 : ℝ) =
              (Real.exp 1) ^ 10 by rw [← Real.exp_nat_mul]; norm_num] at h10
            linarith [show (512 : ℝ) ≤ (2 : ℝ) ^ 10 by norm_num]
          linarith : 512 ≤ Real.exp 500).trans h)) (by omega) (by
            have := le_max_left (1 : ℝ) (Real.log c); linarith)
      have hq_hi : (q : ℝ) ≤ Real.logb 2 (n : ℝ) / 5000 := ovDegree_le_small n hc512
      have hq_pos_r : (0 : ℝ) < (q : ℝ) := by linarith
      have hq_pos : 0 < q := by exact_mod_cast hq_pos_r
      have hc_lt : c < 512 := lt_of_not_ge hc512
      have hratio : Real.exp 1 * (D : ℝ) / (q : ℝ) ≤ 2 ^ (30 : ℕ) := by
        have hnum : Real.exp 1 * (D : ℝ) ≤ 4500 * Real.log (n : ℝ) := by
          have h1 : (D : ℝ) ≤ 1024 * (Real.log (n : ℝ) / 0.69) := by
            have hlogbn_nn : 0 ≤ Real.logb 2 (n : ℝ) := by linarith
            have : 2 * c * Real.logb 2 (n : ℝ) ≤ 1024 * Real.logb 2 (n : ℝ) := by nlinarith
            linarith [hD_cast, hlogbn_le]
          have h3 : 3 * (1024 * (Real.log (n : ℝ) / 0.69)) ≤ 4500 * Real.log (n : ℝ) := by
            have heq : 3 * (1024 * (Real.log (n : ℝ) / 0.69)) =
                (3072 / 0.69 : ℝ) * Real.log (n : ℝ) := by ring
            have hle : (3072 / 0.69 : ℝ) ≤ 4500 := by norm_num
            nlinarith [heq, hle, hln_pos]
          nlinarith [hexp1_lt3, Nat.cast_nonneg (α := ℝ) D, h1, h3]
        have hdiv : Real.exp 1 * (D : ℝ) / (q : ℝ) ≤
            (4500 * Real.log (n : ℝ)) / (Real.log (n : ℝ) / 40000) :=
          div_le_div₀ (by positivity) hnum (by positivity) hq_lo
        have hsimp : (4500 * Real.log (n : ℝ)) / (Real.log (n : ℝ) / 40000) = 180000000 := by
          field_simp; ring
        have h230 : (180000000 : ℝ) ≤ 2 ^ (30 : ℕ) := by norm_num
        linarith
      calc (pascalTotalLen D q : ℝ)
          ≤ (Real.exp 1 * (D : ℝ) / (q : ℝ)) ^ q := pascalTotalLen_le_exp_mul_div_pow hq_pos hD_lt_q
        _ ≤ ((2 : ℝ) ^ (30 : ℕ)) ^ q := pow_le_pow_left₀ (by positivity) hratio q
        _ = (2 : ℝ) ^ ((30 * q : ℕ) : ℝ) := by
            rw [← pow_mul, Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ (0.06 * Real.logb 2 (n : ℝ)) := by
            refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast; linarith
        _ = (n : ℝ) ^ (0.06 : ℝ) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn_pos,
              Real.logb]
            congr 1; field_simp

/-! ### 3. Shift Bound and Power-of-Two Floor Bounds -/

/-- Whenever `sX ≤ n * d`, `ovEstShift n d sX ≤ d`. -/
theorem ovEstShift_le_d {n d sX : ℕ} (hsX : sX ≤ n * d) : ovEstShift n d sX ≤ d := by
  rw [ovEstShift_eq]
  split_ifs with h1 h2
  · rw [Nat.div_le_iff_le_mul_add_pred h1]
    have hsq : sX * sX ≤ (n * d) * (n * d) := Nat.mul_le_mul hsX hsX
    have hmul : 2 * ((n * d) * (n * d)) = 2 * (n * n * d) * d := by ring
    have hmul' : 2 * sX * sX = 2 * (sX * sX) := Nat.mul_assoc _ _ _
    omega
  · exact Nat.zero_le d
  · exact Nat.zero_le d

/-- For every `K > 0` and `n ≥ 1`, `(1 / 4) * n^(1 / K) ≤ 2 ^ (Nat.log 2 n / K) ≤ n^(1 / K)`. -/
theorem two_pow_natLog_div_bounds {K n : ℕ} (hK : 0 < K) (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / (K : ℝ)) / 4 ≤ ((2 ^ (Nat.log 2 n / K) : ℕ) : ℝ) ∧
    ((2 ^ (Nat.log 2 n / K) : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 / (K : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hnatLog_le : (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := Real.natLog_le_logb n 2
  have hnatLog_gt : Real.logb 2 (n : ℝ) - 1 < (Nat.log 2 n : ℝ) := by
    have hlt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hlb : Real.logb 2 (n : ℝ) < Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.logb_lt_logb (by norm_num) hn_pos hlt
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_add, Nat.cast_one] at hlb
    linarith
  have h2pow : (2 : ℝ) ^ ((1 / (K : ℝ)) * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ (1 / (K : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn_pos, Real.logb]
    congr 1; field_simp
  set e := Nat.log 2 n / K
  have he_le : (e : ℝ) ≤ (1 / (K : ℝ)) * Real.logb 2 (n : ℝ) := by
    have h1 : (e : ℝ) ≤ (Nat.log 2 n : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hK_pos]; exact_mod_cast Nat.div_mul_le_self (Nat.log 2 n) K
    calc (e : ℝ) ≤ Real.logb 2 (n : ℝ) / (K : ℝ) :=
          h1.trans (div_le_div_of_nonneg_right hnatLog_le hK_pos.le)
      _ = (1 / (K : ℝ)) * Real.logb 2 (n : ℝ) := by ring
  have he_ge : (1 / (K : ℝ)) * Real.logb 2 (n : ℝ) - 2 ≤ (e : ℝ) := by
    have hdiv_gt : (Nat.log 2 n : ℝ) / (K : ℝ) - 1 < (e : ℝ) := by
      have h1 : Nat.log 2 n < (e + 1) * K := by
        have := Nat.lt_div_mul_add (a := Nat.log 2 n) hK
        rw [Nat.add_one_mul]; omega
      have h2 : (Nat.log 2 n : ℝ) < ((e : ℝ) + 1) * (K : ℝ) := by exact_mod_cast h1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_pos]; exact h2
    have h1K : 1 / (K : ℝ) ≤ 1 := by
      rw [div_le_one hK_pos]; exact_mod_cast hK
    have hstep : (Real.logb 2 (n : ℝ) - 1) / (K : ℝ) < (Nat.log 2 n : ℝ) / (K : ℝ) :=
      div_lt_div_of_pos_right hnatLog_gt hK_pos
    have hsplit : (Real.logb 2 (n : ℝ) - 1) / (K : ℝ) =
        (1 / (K : ℝ)) * Real.logb 2 (n : ℝ) - 1 / (K : ℝ) := by ring
    linarith
  constructor
  · have h1 : (2 : ℝ) ^ ((1 / (K : ℝ)) * Real.logb 2 (n : ℝ) - 2) ≤ (2 : ℝ) ^ (e : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he_ge
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), h2pow, Real.rpow_natCast,
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] at h1
    simpa [e] using h1
  · have h2 : (2 : ℝ) ^ (e : ℝ) ≤ (2 : ℝ) ^ ((1 / (K : ℝ)) * Real.logb 2 (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he_le
    rw [h2pow, Real.rpow_natCast] at h2
    simpa [e] using h2

/-! ### 4. Unified Large-`n` Package (`polyMethod_asymptotic_ready`) -/

/-- Helper: `ovDegree c n ≤ Nat.log 2 n / 400 + 2` for all `c > 1` and `n ≥ 16`. -/
theorem ovDegree_le_natLog_div {c : ℝ} (hc : 1 < c) {n : ℕ} (hn : 16 ≤ n)
    (hln : 200000 * Real.log c + 200000 ≤ Real.log (n : ℝ)) :
    ovDegree c n ≤ Nat.log 2 n / 400 + 2 := by
  have hc_pos : 0 < c := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog2_lt : Real.log 2 < (0.70 : ℝ) := Real.log_two_lt_d9.trans (by norm_num)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlt_pow : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hlogbn_lt : Real.logb 2 (n : ℝ) < (Nat.log 2 n : ℝ) + 1 := by
    have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hn_pos hlt_pow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_add, Nat.cast_one] at this
    exact this
  have hln_le_L : Real.log (n : ℝ) ≤ 0.70 * ((Nat.log 2 n : ℝ) + 1) := by
    have h1 : Real.log (n : ℝ) = Real.logb 2 (n : ℝ) * Real.log 2 := by
      rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2), hlogbn_lt, hlog2_lt]
  have hq_r : (ovDegree c n : ℝ) ≤ ((Nat.log 2 n : ℝ) + 1) / 400 := by
    by_cases hc512 : 512 ≤ c
    · have hqb := ovDegree_bounds_large (n := n) hc512 (by omega) hln
      have hlc : 6 ≤ Real.log c := by
        refine (Real.le_log_iff_exp_le hc_pos).mpr ?_
        have h1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
        rw [show Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 by rw [← Real.exp_nat_mul]; norm_num]
        calc (Real.exp 1) ^ 6 ≤ (2.72 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 6
          _ ≤ 512 := by norm_num
          _ ≤ c := hc512
      have h1 : Real.log (n : ℝ) / (50 * Real.log c) ≤ Real.log (n : ℝ) / 300 :=
        div_le_div_of_nonneg_left hln_pos.le (by norm_num) (by linarith)
      have h2 : (0.70 / 300 : ℝ) ≤ 1 / 400 := by norm_num
      have h3 : Real.log (n : ℝ) / 300 ≤ 0.70 * ((Nat.log 2 n : ℝ) + 1) / 300 :=
        div_le_div_of_nonneg_right hln_le_L (by norm_num)
      have h4 : 0.70 * ((Nat.log 2 n : ℝ) + 1) / 300 =
          (0.70 / 300) * ((Nat.log 2 n : ℝ) + 1) := by ring
      nlinarith [hqb.2, h1, h2, h3, h4, Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
    · have hqs := ovDegree_le_small n hc512
      have hnn : 0 ≤ (Nat.log 2 n : ℝ) + 1 := by positivity
      linarith
  have hdiv_r : (Nat.log 2 n : ℝ) / 400 - 1 < ((Nat.log 2 n / 400 : ℕ) : ℝ) := by
    have h1 : Nat.log 2 n < (Nat.log 2 n / 400 + 1) * 400 := by
      have := Nat.lt_div_mul_add (a := Nat.log 2 n) (by decide : 0 < 400)
      rw [Nat.add_one_mul]; omega
    have h2 : (Nat.log 2 n : ℝ) < (((Nat.log 2 n / 400 : ℕ) : ℝ) + 1) * 400 := by exact_mod_cast h1
    linarith
  have hfinal : (ovDegree c n : ℝ) < (((Nat.log 2 n / 400 + 2 : ℕ) : ℝ)) := by
    push_cast; linarith
  exact (Nat.cast_lt.mp hfinal).le

/-- Factored runtime upper bound for `polyMethod_asymptotic_ready`, taking abstract scalar
parameters to avoid `whnf` expansion of `expectedLoopState`. -/
private theorem polyMethod_time_bound_aux {c α Cconst : ℝ}
    {n d D q M_tot N s budget S_param C K_b : ℕ}
    (hc : 1 < c) (hα_def : α = ovSavingExp c / 8)
    (hsav_pos : 0 < ovSavingExp c) (hsav_le : ovSavingExp c ≤ 1 / 50000)
    (hKb_pos : 0 < K_b) (hKb_le : K_b ≤ 40000)
    (hn16 : 16 ≤ n) (hn_ge10 : (10 ^ 120 : ℝ) ≤ (n : ℝ))
    (hC17_le : (C : ℝ) * 17 ≤ Cconst) (hn_rpow_C : Cconst ≤ (n : ℝ) ^ α)
    (hd_hi : (d : ℝ) ≤ c * Real.logb 2 (n : ℝ))
    (hD_le_2d : D ≤ 2 * d) (hq_le_L : q ≤ Nat.log 2 n)
    (hM_rpow : (M_tot : ℝ) ≤ (n : ℝ) ^ (0.06 : ℝ))
    (hs_pos : 0 < s) (hs_lo : (n : ℝ) ^ (ovSavingExp c / 2) / 4 ≤ (s : ℝ))
    (hs_hi : (s : ℝ) ≤ (n : ℝ) ^ (ovSavingExp c))
    (hNs : N * s ≤ n) (hN_le_n : N ≤ n)
    (hbud_eq : budget = (N * n) / (2 ^ (Nat.log 2 n / K_b)) + 1)
    (hclogS : Nat.clog 2 S_param ≤
      3 * (Nat.log 2 n + 1) + 2 * (Nat.log 2 (Nat.log 2 n + 2) + 1) * (Nat.log 2 n / 300 + 1) + 4)
    (hL1 : max (100 * c + 100) (1000 * ((C + 1 : ℕ) : ℝ)) * (Real.logb 2 (n : ℝ) + 1) ≤
      (n : ℝ) ^ (α / 2))
    (hL2 : (10 * c + 10) * (Real.logb 2 (n : ℝ) + 1) ≤ (n : ℝ) ^ (0.1 : ℝ)) :
    ((C * polyMethodTime n d D q M_tot N s budget S_param : ℕ) : ℝ) ≤
      (n : ℝ) ^ (2 - ovSavingExp c / 4) := by
  have hα_pos : 0 < α := by rw [hα_def]; positivity
  have hα_le : α ≤ 1 / 400000 := by rw [hα_def]; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlogbn_nn : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn_ge1
  set L := Nat.log 2 n
  set LL := Nat.log 2 (L + 2)
  have hL_le_lb : (L : ℝ) ≤ Real.logb 2 (n : ℝ) := Real.natLog_le_logb n 2
  have hd_r : (d : ℝ) + 1 ≤ (n : ℝ) ^ (α / 2) := by
    have hC1 : c + 1 ≤ max (100 * c + 100) (1000 * ((C + 1 : ℕ) : ℝ)) :=
      le_trans (by linarith) (le_max_left _ _)
    have h1 : (d : ℝ) + 1 ≤ (c + 1) * (Real.logb 2 (n : ℝ) + 1) := by nlinarith
    exact h1.trans ((mul_le_mul_of_nonneg_right hC1 (by linarith)).trans hL1)
  have hD1_r : (D : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (α / 2) := by
    have : (D : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hD_le_2d
    have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (α / 2) := Real.one_le_rpow hn_ge1 (by positivity)
    linarith
  have hq1_r : (q : ℝ) + 1 ≤ (n : ℝ) ^ (α / 2) := by
    have hqL : (q : ℝ) ≤ (L : ℝ) := by exact_mod_cast hq_le_L
    have h1le : (1 : ℝ) ≤ max (100 * c + 100) (1000 * ((C + 1 : ℕ) : ℝ)) :=
      le_trans (by linarith) (le_max_left _ _)
    calc (q : ℝ) + 1 ≤ Real.logb 2 (n : ℝ) + 1 := by linarith
      _ ≤ max (100 * c + 100) (1000 * ((C + 1 : ℕ) : ℝ)) * (Real.logb 2 (n : ℝ) + 1) := by
        nlinarith
      _ ≤ (n : ℝ) ^ (α / 2) := hL1
  have hlogN1_r : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (α / 2) := by
    have h1 : Nat.log 2 N ≤ L := Nat.log_mono_right hN_le_n
    have h2 : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
      push_cast; linarith [show (Nat.log 2 N : ℝ) ≤ (L : ℝ) by exact_mod_cast h1]
    have h1le : (1 : ℝ) ≤ max (100 * c + 100) (1000 * ((C + 1 : ℕ) : ℝ)) :=
      le_trans (by linarith) (le_max_left _ _)
    nlinarith
  have hclogS_r : ((Nat.clog 2 S_param + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (0.3 : ℝ) := by
    have hnat : Nat.clog 2 S_param + 1 ≤ 6 * (L + 2) ^ 2 := by
      have h1 : L / 300 + 1 ≤ L + 2 := by omega
      have h2 : LL + 1 ≤ L + 2 := by
        have : LL < L + 2 := Nat.log_lt_self 2 (by omega)
        omega
      have h3 : (LL + 1) * (L / 300 + 1) ≤ (L + 2) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul h2 h1
      have h3' : 2 * (LL + 1) * (L / 300 + 1) = 2 * ((LL + 1) * (L / 300 + 1)) :=
        Nat.mul_assoc _ _ _
      have h4 : L + 2 ≤ (L + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
      omega
    have hL2_le : ((L + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) := by
      have h2le : (2 : ℝ) ≤ 10 * c + 10 := by linarith
      have h1 : ((L + 2 : ℕ) : ℝ) ≤ 2 * (Real.logb 2 (n : ℝ) + 1) := by push_cast; linarith
      exact h1.trans ((mul_le_mul_of_nonneg_right h2le (by linarith)).trans hL2)
    have h6_le : (6 : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) := by
      have h10 : (10 : ℝ) ^ (12 : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) := by
        calc (10 : ℝ) ^ (12 : ℝ) = ((10 : ℝ) ^ (120 : ℝ)) ^ (0.1 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (n : ℝ) ^ (0.1 : ℝ) := by
              refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
              simpa [Real.rpow_natCast] using hn_ge10
      have : (6 : ℝ) ≤ (10 : ℝ) ^ (12 : ℝ) := by norm_num
      linarith
    calc ((Nat.clog 2 S_param + 1 : ℕ) : ℝ)
        ≤ 6 * ((L + 2 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
      _ ≤ (n : ℝ) ^ (0.1 : ℝ) * ((n : ℝ) ^ (0.1 : ℝ)) ^ 2 := by gcongr
      _ = (n : ℝ) ^ (0.3 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos]
          norm_num
  have hT1 : ((n * (D + 1) * (q + 1) * (M_tot + 1) : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (2 - 3 * α) := by
    have hM1 : (M_tot : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (0.06 : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ (0.06 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
      linarith
    push_cast
    calc (n : ℝ) * ((D : ℝ) + 1) * ((q : ℝ) + 1) * ((M_tot : ℝ) + 1)
        ≤ (n : ℝ) * (2 * (n : ℝ) ^ (α / 2)) * (n : ℝ) ^ (α / 2) * (2 * (n : ℝ) ^ (0.06 : ℝ)) := by
          gcongr
      _ = 4 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (α / 2) * (n : ℝ) ^ (α / 2) * (n : ℝ) ^ (0.06 : ℝ)) :=
          by rw [Real.rpow_one]; ring
      _ = 4 * (n : ℝ) ^ (1 + α / 2 + α / 2 + 0.06) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ ≤ 4 * (n : ℝ) ^ (2 - 3 * α) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_)
            (by norm_num)
          linarith
  have hT2 : ((s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1) : ℕ) : ℝ) ≤
      5 * (n : ℝ) ^ (2 - 3 * α) := by
    have hsN2 : ((s * N ^ 2 : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (2 - 4 * α) := by
      have hs_pos' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
      have hN_le_div : (N : ℝ) ≤ (n : ℝ) / (s : ℝ) := by
        rw [le_div_iff₀ hs_pos']; exact_mod_cast hNs
      have hmul : (s : ℝ) * (N : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / (s : ℝ) := by
        calc (s : ℝ) * (N : ℝ) ^ 2 = (N * s : ℝ) * N := by ring
          _ ≤ (n : ℝ) * ((n : ℝ) / (s : ℝ)) :=
              mul_le_mul (by exact_mod_cast hNs) hN_le_div (Nat.cast_nonneg _) hn_pos.le
          _ = (n : ℝ) ^ 2 / (s : ℝ) := by ring
      have hinv : (n : ℝ) ^ 2 / (s : ℝ) ≤ 4 * (n : ℝ) ^ (2 - 4 * α) := by
        have hs_lo' : (n : ℝ) ^ (4 * α) / 4 ≤ (s : ℝ) := by
          simpa [show 4 * α = ovSavingExp c / 2 by rw [hα_def]; ring] using hs_lo
        calc (n : ℝ) ^ 2 / (s : ℝ) ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ (4 * α) / 4) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hs_lo'
          _ = 4 * ((n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ (4 * α)) := by
              rw [Real.rpow_two]; field_simp
          _ = 4 * (n : ℝ) ^ (2 - 4 * α) := by rw [Real.rpow_sub hn_pos]
      exact (by push_cast; exact hmul.trans hinv)
    have hpart1 : ((s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2) : ℕ) : ℝ) ≤
        4 * (n : ℝ) ^ (2 - 3 * α) := by
      have hsq : (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2) ≤ (n : ℝ) ^ α := by
        calc (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2) ≤ ((n : ℝ) ^ (α / 2)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hlogN1_r 2
          _ = (n : ℝ) ^ α := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; ring_nf
      calc ((s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2) : ℕ) : ℝ)
          = (((Nat.log 2 N + 1 : ℕ) : ℝ) ^ 2) * ((s * N ^ 2 : ℕ) : ℝ) := by
            push_cast; ring
        _ ≤ (n : ℝ) ^ α * (4 * (n : ℝ) ^ (2 - 4 * α)) := by gcongr
        _ = 4 * ((n : ℝ) ^ α * (n : ℝ) ^ (2 - 4 * α)) := by ring
        _ = 4 * (n : ℝ) ^ (2 - 3 * α) := by rw [← Real.rpow_add hn_pos]; ring_nf
    have hpart2 : ((s * (Nat.clog 2 S_param + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 - 3 * α) := by
      calc ((s * (Nat.clog 2 S_param + 1) : ℕ) : ℝ)
          = (s : ℝ) * ((Nat.clog 2 S_param + 1 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (n : ℝ) ^ (ovSavingExp c) * (n : ℝ) ^ (0.3 : ℝ) :=
            mul_le_mul hs_hi hclogS_r (Nat.cast_nonneg _) (by positivity)
        _ = (n : ℝ) ^ (ovSavingExp c + 0.3) := (Real.rpow_add hn_pos _ _).symm
        _ ≤ (n : ℝ) ^ (2 - 3 * α) := Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hsplit : s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2 + Nat.clog 2 S_param + 1) =
        s * ((Nat.log 2 N + 1) ^ 2 * N ^ 2) + s * (Nat.clog 2 S_param + 1) := by ring
    rw [hsplit, Nat.cast_add]; linarith
  have hT3 : ((budget * s * (d + 1) : ℕ) : ℝ) ≤ 5 * (n : ℝ) ^ (2 - 3 * α) := by
    set bDiv := 2 ^ (Nat.log 2 n / K_b)
    obtain ⟨hb_lo, _⟩ := two_pow_natLog_div_bounds hKb_pos (show 1 ≤ n by omega)
    have hKb_ge : 4 * α ≤ 1 / (K_b : ℝ) := by
      have h1 : (K_b : ℝ) ≤ 40000 := by exact_mod_cast hKb_le
      have h2 : (1 / 40000 : ℝ) ≤ 1 / (K_b : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hKb_pos) h1
      rw [hα_def]; linarith only [hsav_le, h2]
    have hbud_s : ((budget * s : ℕ) : ℝ) ≤
        4 * (n : ℝ) ^ (2 - 4 * α) + (n : ℝ) ^ (ovSavingExp c) := by
      rw [hbud_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hdiv_le : (((N * n) / bDiv : ℕ) : ℝ) ≤ ((N * n : ℕ) : ℝ) / (bDiv : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast Nat.two_pow_pos _)]
        exact_mod_cast Nat.div_mul_le_self (N * n) bDiv
      have hprod1 : (((N * n) / bDiv : ℕ) : ℝ) * (s : ℝ) ≤ 4 * (n : ℝ) ^ (2 - 4 * α) := by
        calc (((N * n) / bDiv : ℕ) : ℝ) * (s : ℝ)
            ≤ (((N * n : ℕ) : ℝ) / (bDiv : ℝ)) * (s : ℝ) :=
              mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg _)
          _ = ((N * s : ℕ) : ℝ) * (n : ℝ) / (bDiv : ℝ) := by push_cast; ring
          _ ≤ (n : ℝ) * (n : ℝ) / ((n : ℝ) ^ (1 / (K_b : ℝ)) / 4) := by
              refine div_le_div₀ (by positivity) ?_ (by positivity) hb_lo
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hNs) hn_pos.le
          _ = 4 * ((n : ℝ) ^ (2 : ℝ) / (n : ℝ) ^ (1 / (K_b : ℝ))) := by
              rw [Real.rpow_two]; field_simp
          _ = 4 * (n : ℝ) ^ (2 - 1 / (K_b : ℝ)) := by rw [Real.rpow_sub hn_pos]
          _ ≤ 4 * (n : ℝ) ^ (2 - 4 * α) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hKb_ge]))
                (by norm_num)
      linarith only [hprod1, hs_hi]
    have hs_le_main : (n : ℝ) ^ (ovSavingExp c) ≤ (n : ℝ) ^ (2 - 4 * α) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hsav_le, hα_le])
    calc ((budget * s * (d + 1) : ℕ) : ℝ)
        = ((budget * s : ℕ) : ℝ) * ((d : ℝ) + 1) := by push_cast; rfl
      _ ≤ (5 * (n : ℝ) ^ (2 - 4 * α)) * (n : ℝ) ^ (α / 2) :=
          mul_le_mul (by linarith only [hbud_s, hs_le_main]) hd_r (by positivity) (by positivity)
      _ = 5 * (n : ℝ) ^ (2 - 3.5 * α) := by
          rw [mul_assoc, ← Real.rpow_add hn_pos]; ring_nf
      _ ≤ 5 * (n : ℝ) ^ (2 - 3 * α) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hα_pos]))
            (by norm_num)
  have hT4 : ((s * n * (d + 1) : ℕ) : ℝ) ≤ (n : ℝ) ^ (2 - 3 * α) := by
    push_cast
    calc (s : ℝ) * (n : ℝ) * ((d : ℝ) + 1)
        ≤ (n : ℝ) ^ (ovSavingExp c) * (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (α / 2) := by
          rw [Real.rpow_one]; gcongr
      _ = (n : ℝ) ^ (ovSavingExp c + 1 + α / 2) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ ≤ (n : ℝ) ^ (2 - 3 * α) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hsav_le, hα_le])
  have hT5 : (((q + 1) ^ 2 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (2 - 3 * α) := by
    have hsq : (((q : ℝ) + 1) ^ 2) ≤ (n : ℝ) ^ α := by
      calc (((q : ℝ) + 1) ^ 2) ≤ ((n : ℝ) ^ (α / 2)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hq1_r 2
        _ = (n : ℝ) ^ α := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; ring_nf
    have h1 : (n : ℝ) ^ α ≤ (n : ℝ) ^ (2 - 3 * α) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (2 - 3 * α) := Real.one_le_rpow hn_ge1 (by linarith)
    push_cast; linarith
  have hPT_le : (polyMethodTime n d D q M_tot N s budget S_param : ℝ) ≤
      17 * (n : ℝ) ^ (2 - 3 * α) := by
    rw [polyMethodTime_eq]; push_cast at hT1 hT2 hT3 hT4 hT5 ⊢; linarith
  have hC17 : (C : ℝ) * 17 ≤ (n : ℝ) ^ α := hC17_le.trans hn_rpow_C
  calc ((C * polyMethodTime n d D q M_tot N s budget S_param : ℕ) : ℝ)
      = (C : ℝ) * (polyMethodTime n d D q M_tot N s budget S_param : ℝ) := Nat.cast_mul _ _
    _ ≤ (C : ℝ) * (17 * (n : ℝ) ^ (2 - 3 * α)) :=
        mul_le_mul_of_nonneg_left hPT_le (Nat.cast_nonneg _)
    _ = ((C : ℝ) * 17) * (n : ℝ) ^ (2 - 3 * α) := by ring
    _ ≤ (n : ℝ) ^ α * (n : ℝ) ^ (2 - 3 * α) := mul_le_mul_of_nonneg_right hC17 (by positivity)
    _ = (n : ℝ) ^ (2 - ovSavingExp c / 4) := by
        rw [← Real.rpow_add hn_pos]; congr 1; rw [hα_def]; ring

/-- Factored word-width `Fits W` bound for `polyMethod_asymptotic_ready`, taking abstract scalar
parameters to avoid `whnf` expansion of `expectedLoopState`. -/
private theorem polyMethod_fits_bound_aux
    {W n d q M_tot d4 N s b S_param B sX tNum tDen K_q K_s K_b : ℕ}
    (hn16 : 16 ≤ n) (hL_ge10 : 10 ≤ Nat.log 2 n)
    (hW : 1000 * (Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 2) + 1) ≤ W)
    (hd_le_n : d ≤ n) (hsX : sX ≤ n * d) (hN_le : N ≤ n) (hs_le_n : s ≤ n)
    (hM_le_n : M_tot ≤ n) (hd4_le_5n : d4 ≤ 5 * n)
    (hconst_le : tNum + tDen + K_q + K_s + K_b + 64 ≤ n)
    (hq_le_div : q ≤ Nat.log 2 n / 300)
    (hB_pow_le : B ^ (q + 1) ≤
      2 ^ (2 * (Nat.log 2 (Nat.log 2 n + 2) + 1) * (Nat.log 2 n / 300 + 1)))
    (hclogS : Nat.clog 2 S_param ≤
      3 * (Nat.log 2 n + 1) + 2 * (Nat.log 2 (Nat.log 2 n + 2) + 1) * (Nat.log 2 n / 300 + 1) + 4)
    (hb_eq : b = (3 + 2 * (n * d)) + 8 + 3 * (q + 1) + (q + 1) * M_tot + M_tot) :
    Fits W (2 * (b + 4 * MemoryWindow.dynamicWindowSize 128 S_param) +
      16 * (s + 1) * B ^ (q + 1) + 10 * Nat.clog 4 M_tot + 4 * d4 +
      2 * sX * sX + 2 * sX + 2 * (n * n * d) + 4 * (n * n) + 2 * (tNum * d) + tNum + tDen +
      4 * n + 4 * d + 4 * N + 4 * q + K_q + K_s + K_b + 64) := by
  set L := Nat.log 2 n
  set LL := Nat.log 2 (L + 2)
  have hn_lt_pow : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hn_le_p : n ≤ 2 ^ (L + 1) := hn_lt_pow.le
  have h128_le : 128 * Nat.clog 2 S_param ≤ 900 * (L + 1) * (LL + 1) := by
    have hmul : 128 * (2 * (LL + 1) * (L / 300 + 1)) ≤ 256 * (LL + 1) + (L + 1) * (LL + 1) := by
      have h1 : 256 * (L / 300) ≤ L + 1 := by
        have hq : 300 * (L / 300) ≤ L := Nat.mul_div_le L 300
        have : 256 * (L / 300) ≤ 300 * (L / 300) := Nat.mul_le_mul_right _ (by decide)
        exact (this.trans hq).trans (Nat.le_succ L)
      have h2 : 128 * (2 * (LL + 1) * (L / 300 + 1)) =
          256 * (L / 300) * (LL + 1) + 256 * (LL + 1) := by ring
      have h3 : 256 * (L / 300) * (LL + 1) ≤ (L + 1) * (LL + 1) :=
        Nat.mul_le_mul_right (LL + 1) h1
      rw [h2, Nat.add_comm]; exact Nat.add_le_add_left h3 _
    have hL11 : 11 ≤ L + 1 := by omega
    have hLL1 : 1 ≤ LL + 1 := Nat.succ_pos LL
    have hprod1 : L + 1 ≤ (L + 1) * (LL + 1) := Nat.le_mul_of_pos_right _ hLL1
    have h256 : 256 * (LL + 1) ≤ 24 * ((L + 1) * (LL + 1)) := by
      have : 256 ≤ 24 * (L + 1) := (by decide : 256 ≤ 24 * 11).trans (Nat.mul_le_mul_left 24 hL11)
      calc 256 * (LL + 1) ≤ (24 * (L + 1)) * (LL + 1) := Nat.mul_le_mul_right _ this
        _ = 24 * ((L + 1) * (LL + 1)) := Nat.mul_assoc _ _ _
    have h512 : 512 ≤ 47 * ((L + 1) * (LL + 1)) := by
      have h1 : 512 ≤ 47 * (L + 1) :=
        (by decide : 512 ≤ 47 * 11).trans (Nat.mul_le_mul_left 47 hL11)
      exact h1.trans (Nat.mul_le_mul_left 47 hprod1)
    calc 128 * Nat.clog 2 S_param
        ≤ 128 * (3 * (L + 1) + 2 * (LL + 1) * (L / 300 + 1) + 4) := Nat.mul_le_mul_left 128 hclogS
      _ = 384 * (L + 1) + 128 * (2 * (LL + 1) * (L / 300 + 1)) + 512 := by ring
      _ ≤ 384 * ((L + 1) * (LL + 1)) + (24 * ((L + 1) * (LL + 1)) + (L + 1) * (LL + 1)) +
            47 * ((L + 1) * (LL + 1)) :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 384 hprod1)
            (hmul.trans (Nat.add_le_add_right h256 _))) h512
      _ = 456 * ((L + 1) * (LL + 1)) := by ring
      _ ≤ 900 * ((L + 1) * (LL + 1)) := Nat.mul_le_mul_right _ (by decide)
      _ = 900 * (L + 1) * (LL + 1) := (Nat.mul_assoc _ _ _).symm
  have hwin_le : MemoryWindow.dynamicWindowSize 128 S_param ≤ 2 ^ (900 * (L + 1) * (LL + 1)) :=
    Nat.pow_le_pow_right (by decide) h128_le
  have hpow900_ge : 2 ^ (10 * (L + 1)) ≤ 2 ^ (900 * (L + 1) * (LL + 1)) := by
    refine Nat.pow_le_pow_right (by decide) ?_
    have : 900 * (L + 1) ≤ 900 * (L + 1) * (LL + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hn4_le : n ^ 4 ≤ 2 ^ (4 * (L + 1)) := by
    calc n ^ 4 ≤ (2 ^ (L + 1)) ^ 4 := Nat.pow_le_pow_left hn_le_p 4
      _ = 2 ^ (4 * (L + 1)) := by rw [← pow_mul, Nat.mul_comm]
  have hn2_le : n * n ≤ 2 ^ (2 * (L + 1)) := by
    calc n * n ≤ 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_le_mul hn_le_p hn_le_p
      _ = 2 ^ (2 * (L + 1)) := by rw [← pow_add]; ring_nf
  have hq_le : q ≤ n := by have : L ≤ n := Nat.log_le_self 2 n; omega
  have hb_le_p : b ≤ 2 ^ (10 * (L + 1)) := by
    have hnd : n * d ≤ n * n := Nat.mul_le_mul_left n hd_le_n
    have hqM : (q + 1) * M_tot ≤ (n + 1) * n := Nat.mul_le_mul (by omega) hM_le_n
    have hb_nat : b ≤ 10 * (n * n) + 100 * n + 100 := by
      nlinarith only [hb_eq, hnd, hqM, hq_le, hM_le_n]
    have h200 : 10 * 2 ^ (2 * (L + 1)) + 100 * 2 ^ (L + 1) + 100 ≤ 2 ^ (10 * (L + 1)) := by
      have hp1 : 2 ^ (2 * (L + 1)) ≤ 2 ^ (4 * (L + 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hp2 : 2 ^ (L + 1) ≤ 2 ^ (4 * (L + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp3 : 1 ≤ 2 ^ (4 * (L + 1)) := Nat.one_le_two_pow
      have hp4 : 256 * 2 ^ (4 * (L + 1)) ≤ 2 ^ (10 * (L + 1)) := by
        have : 256 * 2 ^ (4 * (L + 1)) = 2 ^ (8 + 4 * (L + 1)) := by rw [pow_add]; rfl
        rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
      omega
    omega
  have h16B_le : 16 * (s + 1) * B ^ (q + 1) ≤ 2 ^ (900 * (L + 1) * (LL + 1)) := by
    have h1 : 16 * (s + 1) ≤ 2 ^ (5 + (L + 1)) := by
      rw [pow_add]; have : 2 ^ 5 = 32 := rfl; omega
    have h2 : 16 * (s + 1) * B ^ (q + 1) ≤
        2 ^ (5 + (L + 1) + 2 * (LL + 1) * (L / 300 + 1)) := by
      calc _ ≤ 2 ^ (5 + (L + 1)) * 2 ^ (2 * (LL + 1) * (L / 300 + 1)) :=
            Nat.mul_le_mul h1 hB_pow_le
        _ = _ := (pow_add 2 _ _).symm
    refine h2.trans (Nat.pow_le_pow_right (by decide) ?_)
    have : 2 * (LL + 1) * (L / 300 + 1) ≤ 2 * (L + 1) * (LL + 1) := by
      have h1 : L / 300 + 1 ≤ L + 1 := by omega
      calc 2 * (LL + 1) * (L / 300 + 1) = 2 * (L / 300 + 1) * (LL + 1) := by ring
        _ ≤ 2 * (L + 1) * (LL + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1)
    have hL1 : L + 1 ≤ (L + 1) * (LL + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h1 : 1 ≤ (L + 1) * (LL + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have h900 : 900 * (L + 1) * (LL + 1) = 900 * ((L + 1) * (LL + 1)) := Nat.mul_assoc _ _ _
    have h2' : 2 * (L + 1) * (LL + 1) = 2 * ((L + 1) * (LL + 1)) := Nat.mul_assoc _ _ _
    omega
  have hrest_le : 10 * Nat.clog 4 M_tot + 4 * d4 + 2 * sX * sX + 2 * sX +
      2 * (n * n * d) + 4 * (n * n) + 2 * (tNum * d) + tNum + tDen +
      4 * n + 4 * d + 4 * N + 4 * q + K_q + K_s + K_b + 64 ≤
      2 ^ (10 * (L + 1)) := by
    have hsX_le : sX ≤ n * n := hsX.trans (Nat.mul_le_mul_left n hd_le_n)
    have hsX2 : sX * sX ≤ n ^ 4 := by
      calc sX * sX ≤ (n * n) * (n * n) := Nat.mul_le_mul hsX_le hsX_le
        _ = n ^ 4 := by ring
    have h2sX2 : 2 * sX * sX = 2 * (sX * sX) := Nat.mul_assoc _ _ _
    have hnnd : n * n * d ≤ n ^ 4 := by
      have h1 : n * n * d ≤ n * n * n := Nat.mul_le_mul_left _ hd_le_n
      have h2 : n * n * n ≤ n * n * n * n := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : n * n * n * n = n ^ 4 := by ring
      omega
    have htNum_d : tNum * d ≤ n * n := Nat.mul_le_mul (by omega) hd_le_n
    have hclogM : Nat.clog 4 M_tot ≤ n :=
      (Nat.clog_le_of_le_pow (Nat.le_trans Nat.lt_two_pow_self.le
        (Nat.pow_le_pow_left (by decide : 2 ≤ 4) M_tot))).trans hM_le_n
    have hnn_le : n * n ≤ n ^ 4 := by
      have : n * n * 1 ≤ n * n * (n * n) := Nat.mul_le_mul_left _ (by nlinarith only [hn16])
      have h4 : n * n * (n * n) = n ^ 4 := by ring
      omega
    have hn_le_n4 : n ≤ n ^ 4 := by nlinarith only [hnn_le, hn16]
    have hsum_n4 : 10 * Nat.clog 4 M_tot + 4 * d4 + 2 * sX * sX + 2 * sX +
        2 * (n * n * d) + 4 * (n * n) + 2 * (tNum * d) + tNum + tDen +
        4 * n + 4 * d + 4 * N + 4 * q + K_q + K_s + K_b + 64 ≤ 64 * n ^ 4 := by omega
    calc _ ≤ 64 * 2 ^ (4 * (L + 1)) := hsum_n4.trans (Nat.mul_le_mul_left 64 hn4_le)
      _ = 2 ^ (6 + 4 * (L + 1)) := by rw [pow_add]; rfl
      _ ≤ 2 ^ (10 * (L + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  have h16_p : 16 * 2 ^ (900 * (L + 1) * (LL + 1)) < 2 ^ W := by
    have heq : 16 * 2 ^ (900 * (L + 1) * (LL + 1)) = 2 ^ (4 + 900 * (L + 1) * (LL + 1)) := by
      rw [pow_add]; rfl
    rw [heq]
    refine Nat.pow_lt_pow_right (by decide) ?_
    have h900 : 900 * (L + 1) * (LL + 1) = 900 * ((L + 1) * (LL + 1)) := Nat.mul_assoc _ _ _
    have h1000 : 1000 * (L + 1) * (LL + 1) = 1000 * ((L + 1) * (LL + 1)) := Nat.mul_assoc _ _ _
    have hpos : 1 ≤ (L + 1) * (LL + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  have hb_le' : b ≤ 2 ^ (900 * (L + 1) * (LL + 1)) := hb_le_p.trans hpow900_ge
  have hrest_le' : 10 * Nat.clog 4 M_tot + 4 * d4 + 2 * sX * sX + 2 * sX +
      2 * (n * n * d) + 4 * (n * n) + 2 * (tNum * d) + tNum + tDen +
      4 * n + 4 * d + 4 * N + 4 * q + K_q + K_s + K_b + 64 ≤
      2 ^ (900 * (L + 1) * (LL + 1)) := hrest_le.trans hpow900_ge
  change _ < 2 ^ W
  omega

/-- Unified asymptotic package instantiating all preconditions, budget dominance, subquadratic
runtime `≤ n ^ (2 - ovSavingExp c / 4)`, and `W = Ω(log n · log log n)` word-width fit for
`polyMethodCode_spec` and `cpPolyProgram_spec`. -/
theorem polyMethod_asymptotic_ready {c : ℝ} (hc : 1 < c) (K_b tNum tDen C : ℕ) (isCP : Bool)
    (hKb_pos : 0 < K_b) (hKb_le : K_b ≤ 40000) (htDen : 0 < tDen) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d sX : ℕ,
      c * Real.logb 2 (n : ℝ) - 1 ≤ (d : ℝ) →
      (d : ℝ) ≤ c * Real.logb 2 (n : ℝ) →
      sX ≤ n * d →
      let K_q := ovDegreeDivisor c
      let K_s := ovGroupDivisor c
      let ep := expectedPolyParams K_q K_s K_b tNum tDen isCP n d sX
      let st := expectedLoopState K_q K_s K_b tNum tDen isCP n d sX (3 + 2 * (n * d))
      let B := 2 * ep.aNat * ep.q + ep.bNat + 1
      st.q = ovDegree c n ∧ st.s = ovGroupSize c n ∧ st.N = n / ovGroupSize c n ∧
      st.M_tot ^ 10 ≤ st.N ∧ 10 ^ 50 ≤ st.N ∧
      ((st.N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / (K_b : ℝ))) ≤ (ep.budget : ℝ) ∧
      ((C * polyMethodTime n d st.D st.q st.M_tot st.N st.s ep.budget st.S_param : ℕ) : ℝ) ≤
        (n : ℝ) ^ (2 - ovSavingExp c / 4) ∧
      ∀ W : ℕ, 1000 * (Nat.log 2 n + 1) * (Nat.log 2 (Nat.log 2 n + 2) + 1) ≤ W →
        Fits W (2 * (st.b + 4 * MemoryWindow.dynamicWindowSize 128 st.S_param) +
          16 * (st.s + 1) * B ^ (st.q + 1) + 10 * Nat.clog 4 st.M_tot + 4 * st.d4 +
          2 * sX * sX + 2 * sX + 2 * (n * n * d) + 4 * (n * n) + 2 * (tNum * d) + tNum + tDen +
          4 * n + 4 * d + 4 * st.N + 4 * st.q + K_q + K_s + K_b + 64) := by
  have hc_pos : 0 < c := by linarith
  have hsav_pos : 0 < ovSavingExp c := ovSavingExp_pos hc
  have hsav_le : ovSavingExp c ≤ 1 / 50000 := ovSavingExp_le hc
  set K_q := ovDegreeDivisor c
  set K_s := ovGroupDivisor c
  obtain ⟨nM, hnM⟩ := polyMethod_M_tot_le_rpow hc
  set α : ℝ := ovSavingExp c / 8
  have hα_pos : 0 < α := by positivity
  obtain ⟨nL1, hnL1⟩ := logb_le_rpow_eventually (α := α / 2) (by positivity)
    (max (100 * c + 100) (1000 * ((C + 1 : ℕ) : ℝ)))
  obtain ⟨nL2, hnL2⟩ := logb_le_rpow_eventually (α := 0.1) (by norm_num) (10 * c + 10)
  set Cconst : ℝ := ((100 * (C + 1) * (tNum + tDen + K_q + K_s + K_b + 100) : ℕ) : ℝ)
  set M_max : ℝ := max (10 ^ 120 : ℝ) (max (Cconst ^ (1 / α))
    (max (Real.exp (200000 * Real.log c + 200000))
      (2 ^ (Nat.ceil (10 * c + 20) + 10000))))
  set nC : ℕ := Nat.ceil M_max + 16
  set n₀ : ℕ := max (max nM nC) (max nL1 nL2)
  refine ⟨n₀, fun n hn d sX hd_lo hd_hi hsX => ?_⟩
  intro K_q' K_s' ep st B
  have hn_M : nM ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_C : nC ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_L1 : nL1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_L2 : nL2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn16 : 16 ≤ n := le_trans (by omega : 16 ≤ nC) hn_C
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hMmax_le : M_max ≤ (n : ℝ) := by
    have hceil : Nat.ceil M_max ≤ n := by omega
    exact (Nat.le_ceil M_max).trans (by exact_mod_cast hceil)
  have hn_ge10 : (10 ^ 120 : ℝ) ≤ (n : ℝ) := (le_max_left _ _).trans hMmax_le
  have hn_rpow_C : Cconst ≤ (n : ℝ) ^ α := by
    have hCpos : 0 < Cconst := by dsimp only [Cconst]; positivity
    have h1 : Cconst ^ (1 / α) ≤ (n : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hMmax_le
    calc Cconst = (Cconst ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul hCpos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
      _ ≤ (n : ℝ) ^ α := Real.rpow_le_rpow (by positivity) h1 hα_pos.le
  obtain ⟨hst_n, hst_d, hst_D, hst_q, hst_M, hst_d4, hst_N, hst_s, hst_meta, hst_len, hst_off,
    hst_buf, hst_b, hst_S, hst_th⟩ :=
    expectedLoopState_fields K_q' K_s' K_b tNum tDen isCP n d sX (3 + 2 * (n * d))
  have hq_eq : st.q = ovDegree c n := by rw [hst_q, expectedPolyParams_q, ovDegree_eq]
  have hs_eq : st.s = ovGroupSize c n := by rw [hst_s, expectedPolyParams_s, ovGroupSize_eq]
  have hN_eq : st.N = n / ovGroupSize c n := by rw [expectedLoopState_N_eq, hs_eq]
  have hD_le_2d : st.D ≤ 2 * d := by
    rw [hst_D, expectedPolyParams_D]; cases isCP <;> simp <;> omega
  have hM_rpow : (st.M_tot : ℝ) ≤ (n : ℝ) ^ (0.06 : ℝ) := by
    rw [hst_M, ← hst_D, ← hst_q, hq_eq]
    exact hnM n hn_M d st.D hd_lo hd_hi hD_le_2d
  obtain ⟨hs_pos, hs_lo, hs_hi⟩ := ovGroupSize_bounds hc (show 2 ≤ n by omega)
  have hN_lo_r : (n : ℝ) ^ (0.99 : ℝ) ≤ (st.N : ℝ) := by
    have hdiv : (n : ℝ) / (st.s : ℝ) - 1 < (st.N : ℝ) := by
      have hs_pos' : 0 < st.s := by rw [hs_eq]; exact hs_pos
      have h1 : n < (st.N + 1) * st.s := by
        rw [hN_eq, ← hs_eq, Nat.add_one_mul]
        have := Nat.lt_div_mul_add (a := n) hs_pos'; omega
      have h2 : (n : ℝ) < ((st.N : ℝ) + 1) * (st.s : ℝ) := by exact_mod_cast h1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by exact_mod_cast hs_pos')]; exact h2
    have hdiv_ge : (n : ℝ) ^ (1 - ovSavingExp c) ≤ (n : ℝ) / (st.s : ℝ) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one]
      exact div_le_div_of_nonneg_left hn_pos.le (by rw [hs_eq]; exact_mod_cast hs_pos)
        (by rw [hs_eq]; exact hs_hi)
    have hexp_ge : (n : ℝ) ^ (0.999 : ℝ) ≤ (n : ℝ) ^ (1 - ovSavingExp c) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hgap : (n : ℝ) ^ (0.99 : ℝ) + 1 ≤ (n : ℝ) ^ (0.999 : ℝ) := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (0.009 : ℝ) := by
        have h10 : (10 : ℝ) ^ (1.08 : ℝ) ≤ (n : ℝ) ^ (0.009 : ℝ) := by
          calc (10 : ℝ) ^ (1.08 : ℝ) = ((10 : ℝ) ^ (120 : ℝ)) ^ (0.009 : ℝ) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num
            _ ≤ (n : ℝ) ^ (0.009 : ℝ) := by
                refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
                simpa [Real.rpow_natCast] using hn_ge10
        have h2le : (2 : ℝ) ≤ (10 : ℝ) ^ (1.08 : ℝ) := by
          calc (2 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) := by norm_num
            _ ≤ (10 : ℝ) ^ (1.08 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        linarith
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
      have hmul : (n : ℝ) ^ (0.99 : ℝ) * 2 ≤ (n : ℝ) ^ (0.999 : ℝ) := by
        calc (n : ℝ) ^ (0.99 : ℝ) * 2 ≤ (n : ℝ) ^ (0.99 : ℝ) * (n : ℝ) ^ (0.009 : ℝ) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (n : ℝ) ^ (0.999 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      linarith
    linarith
  have hM10 : st.M_tot ^ 10 ≤ st.N := by
    have h1 : ((st.M_tot ^ 10 : ℕ) : ℝ) ≤ (n : ℝ) ^ (0.6 : ℝ) := by
      rw [Nat.cast_pow]
      calc (st.M_tot : ℝ) ^ 10 ≤ ((n : ℝ) ^ (0.06 : ℝ)) ^ 10 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hM_rpow 10
        _ = (n : ℝ) ^ (0.6 : ℝ) := by
            rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul hn_pos.le]; norm_num
    have h2 : (n : ℝ) ^ (0.6 : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    exact_mod_cast (h1.trans (h2.trans hN_lo_r))
  have hN50 : 10 ^ 50 ≤ st.N := by
    have h1 : ((10 ^ 50 : ℕ) : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ) := by
      have h10 : ((10 ^ 50 : ℕ) : ℝ) = (10 : ℝ) ^ (50 : ℝ) := by norm_num
      rw [h10]
      calc (10 : ℝ) ^ (50 : ℝ) ≤ (10 : ℝ) ^ (118.8 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = ((10 : ℝ) ^ (120 : ℝ)) ^ (0.99 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (n : ℝ) ^ (0.99 : ℝ) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
            simpa [Real.rpow_natCast] using hn_ge10
    exact_mod_cast (h1.trans hN_lo_r)
  have hbud_eq : ep.budget = (st.N * n) / (2 ^ (Nat.log 2 n / K_b)) + 1 := by
    rw [expectedPolyParams_budget, ← ovGroupSize_eq, ← hN_eq]
  have hbud_dom : ((st.N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / (K_b : ℝ))) ≤ (ep.budget : ℝ) := by
    rw [hbud_eq]
    set bDiv := 2 ^ (Nat.log 2 n / K_b)
    have hb_pos : 0 < bDiv := Nat.two_pow_pos _
    obtain ⟨_, hb_hi⟩ := two_pow_natLog_div_bounds hKb_pos (show 1 ≤ n by omega)
    have hdiv_ge : ((st.N * n : ℕ) : ℝ) / (bDiv : ℝ) ≤ (((st.N * n) / bDiv + 1 : ℕ) : ℝ) := by
      have hlt : st.N * n < ((st.N * n) / bDiv + 1) * bDiv := by
        have := Nat.lt_div_mul_add (a := st.N * n) hb_pos; rw [Nat.add_one_mul]; omega
      have hlt' : ((st.N * n : ℕ) : ℝ) < (((st.N * n) / bDiv + 1 : ℕ) : ℝ) * (bDiv : ℝ) := by
        exact_mod_cast hlt
      exact (div_le_iff₀ (by exact_mod_cast hb_pos)).mpr hlt'.le
    calc ((st.N * n : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / (K_b : ℝ)))
        = ((st.N * n : ℕ) : ℝ) / (n : ℝ) ^ (1 / (K_b : ℝ)) := by
          rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
      _ ≤ ((st.N * n : ℕ) : ℝ) / (bDiv : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hb_pos) hb_hi
      _ ≤ (((st.N * n) / bDiv + 1 : ℕ) : ℝ) := hdiv_ge
  set L := Nat.log 2 n
  set LL := Nat.log 2 (L + 2)
  have hL_ge : Nat.ceil (10 * c + 20) + 10000 ≤ L := by
    have h2 : (2 : ℝ) ^ (Nat.ceil (10 * c + 20) + 10000) ≤ (n : ℝ) :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hMmax_le
    have h2n : 2 ^ (Nat.ceil (10 * c + 20) + 10000) ≤ n := by exact_mod_cast h2
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h2n
  have hln_ge_c : 200000 * Real.log c + 200000 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp (200000 * Real.log c + 200000) ≤ (n : ℝ) :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hMmax_le
    exact (Real.le_log_iff_exp_le hn_pos).mpr hexp
  have hq_le_div : st.q ≤ L / 300 := by
    rw [hq_eq]
    have h1 := ovDegree_le_natLog_div hc hn16 hln_ge_c
    omega
  have hq_le_L : st.q ≤ L := hq_le_div.trans (Nat.div_le_self _ _)
  have hB_le_sq : B ≤ (L + 2) ^ 2 := by
    have ha_le : ep.aNat ≤ 2 := by rw [expectedPolyParams_aNat]; cases isCP <;> decide
    have hb_le : ep.bNat ≤ d := by
      rw [expectedPolyParams_bNat]; cases isCP
      · exact ovEstShift_le_d hsX
      · exact le_rfl
    have hq_ep : ep.q ≤ L := by rw [← hst_q]; exact hq_le_L
    have hd_le_L : (d : ℝ) ≤ c * ((L : ℝ) + 1) := by
      have hlt : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      have hlb : Real.logb 2 (n : ℝ) < (L : ℝ) + 1 := by
        have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hn_pos hlt
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
          Nat.cast_add, Nat.cast_one] at this
        exact this
      nlinarith only [hd_hi, hlb, hc_pos]
    have hB_r : (B : ℝ) ≤ (4 + c) * ((L : ℝ) + 2) := by
      have hB_nat : B ≤ 4 * L + d + 1 := by
        have : 2 * ep.aNat * ep.q ≤ 4 * L := by nlinarith only [ha_le, hq_ep]
        dsimp only [B]; omega
      have hB_r' : (B : ℝ) ≤ 4 * (L : ℝ) + (d : ℝ) + 1 := by exact_mod_cast hB_nat
      nlinarith only [hB_r', hd_le_L, hc_pos, Nat.cast_nonneg (α := ℝ) L]
    have hc4_le : 4 + c ≤ (L : ℝ) + 2 := by
      have h1 : (Nat.ceil (10 * c + 20) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (show Nat.ceil (10 * c + 20) ≤ L by omega)
      have h2 := Nat.le_ceil (10 * c + 20)
      linarith only [h1, h2, hc_pos]
    have hsq_r : (B : ℝ) ≤ ((L + 2 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith only [hB_r, hc4_le, Nat.cast_nonneg (α := ℝ) L]
    exact_mod_cast hsq_r
  have hn_lt_pow : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hL2_lt_pow : L + 2 < 2 ^ (LL + 1) := Nat.lt_pow_succ_log_self (by decide) (L + 2)
  have hB_pow_le : B ^ (st.q + 1) ≤ 2 ^ (2 * (LL + 1) * (L / 300 + 1)) := by
    have hB_lt : B ≤ 2 ^ (2 * (LL + 1)) := by
      calc B ≤ (L + 2) ^ 2 := hB_le_sq
        _ ≤ (2 ^ (LL + 1)) ^ 2 := Nat.pow_le_pow_left hL2_lt_pow.le 2
        _ = 2 ^ (2 * (LL + 1)) := by rw [← pow_mul, Nat.mul_comm]
    calc B ^ (st.q + 1) ≤ (2 ^ (2 * (LL + 1))) ^ (st.q + 1) := Nat.pow_le_pow_left hB_lt _
      _ = 2 ^ (2 * (LL + 1) * (st.q + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (2 * (LL + 1) * (L / 300 + 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  have hN_le : st.N ≤ n := by rw [hN_eq]; exact Nat.div_le_self _ _
  have hs_le_n : st.s ≤ n := by
    have : (st.s : ℝ) ≤ (n : ℝ) := by
      rw [hs_eq]; exact hs_hi.trans (by
        calc (n : ℝ) ^ (ovSavingExp c) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith only [hsav_le])
          _ = (n : ℝ) := Real.rpow_one _)
    exact_mod_cast this
  have hS_le_pow : st.S_param ≤ 2 ^ (3 * (L + 1) + 2 * (LL + 1) * (L / 300 + 1) + 4) := by
    have hN2 : st.N ^ 2 ≤ 2 ^ (2 * (L + 1)) := by
      calc st.N ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hN_le 2
        _ ≤ (2 ^ (L + 1)) ^ 2 := Nat.pow_le_pow_left hn_lt_pow.le 2
        _ = 2 ^ (2 * (L + 1)) := by rw [← pow_mul, Nat.mul_comm]
    have hBq : B ^ st.q ≤ B ^ (st.q + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hsB : st.s * B ^ st.q ≤ 2 ^ (L + 1 + 2 * (LL + 1) * (L / 300 + 1)) := by
      calc st.s * B ^ st.q ≤ 2 ^ (L + 1) * 2 ^ (2 * (LL + 1) * (L / 300 + 1)) :=
            Nat.mul_le_mul (hs_le_n.trans hn_lt_pow.le) (hBq.trans hB_pow_le)
        _ = 2 ^ (L + 1 + 2 * (LL + 1) * (L / 300 + 1)) := (pow_add 2 _ _).symm
    have hS_eq : st.S_param = st.N + st.N ^ 2 + st.s * B ^ st.q + 3 := by
      rw [hst_S, expectedPolyParams_S_param, ← hst_N, ← hst_s, sq]
      dsimp only [B]; rw [← hst_q]
    set E := 3 * (L + 1) + 2 * (LL + 1) * (L / 300 + 1)
    have hp1 : st.N ≤ 2 ^ E :=
      (hN_le.trans hn_lt_pow.le).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hp2 : st.N ^ 2 ≤ 2 ^ E := hN2.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hp3 : st.s * B ^ st.q ≤ 2 ^ E := hsB.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hp4 : 3 ≤ 2 ^ E :=
      (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h4E : 4 * 2 ^ E ≤ 2 ^ (E + 4) := by
      calc 4 * 2 ^ E ≤ 16 * 2 ^ E := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ E * 2 ^ 4 := by ring
        _ = 2 ^ (E + 4) := (pow_add 2 E 4).symm
    rw [hS_eq]; omega
  have hclogS : Nat.clog 2 st.S_param ≤ 3 * (L + 1) + 2 * (LL + 1) * (L / 300 + 1) + 4 :=
    Nat.clog_le_of_le_pow hS_le_pow
  have hNs : st.N * st.s ≤ n :=
    expectedLoopState_N_mul_s_le K_q' K_s' K_b tNum tDen isCP n d sX (3 + 2 * (n * d))
  have htime_le :
      ((C * polyMethodTime n d st.D st.q st.M_tot st.N st.s ep.budget st.S_param : ℕ) : ℝ) ≤
      (n : ℝ) ^ (2 - ovSavingExp c / 4) :=
    polyMethod_time_bound_aux hc rfl hsav_pos hsav_le hKb_pos hKb_le hn16 hn_ge10
      (by
        dsimp only [Cconst]
        exact_mod_cast (by
          have : 100 ≤ tNum + tDen + K_q + K_s + K_b + 100 := by omega
          nlinarith only [this] : C * 17 ≤ 100 * (C + 1) * (tNum + tDen + K_q + K_s + K_b + 100)))
      hn_rpow_C hd_hi hD_le_2d hq_le_L hM_rpow (by rw [hs_eq]; exact hs_pos)
      (by rw [hs_eq]; exact hs_lo) (by rw [hs_eq]; exact hs_hi)
      hNs hN_le hbud_eq hclogS (hnL1 n hn_L1) (hnL2 n hn_L2)
  refine ⟨hq_eq, hs_eq, hN_eq, hM10, hN50, hbud_dom, htime_le, fun W hW => ?_⟩
  have hd_le_n : d ≤ n := by
    have h2 : c * Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) := by
      have hL2 := hnL2 n hn_L2
      have hlb_nn := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn_ge1
      nlinarith only [hL2, hlb_nn, hc_pos]
    have h3 : (n : ℝ) ^ (0.1 : ℝ) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (0.1 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast (hd_hi.trans (h2.trans h3))
  have hM_le_n : st.M_tot ≤ n := by
    have : (st.M_tot : ℝ) ≤ (n : ℝ) :=
      hM_rpow.trans (by
        calc (n : ℝ) ^ (0.06 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _)
    exact_mod_cast this
  have hd4_le_5n : st.d4 ≤ 5 * n := by
    have h1 := four_pow_clog_four_le' st.M_tot
    have h2 : st.d4 = 4 ^ Nat.clog 4 st.M_tot := hst_d4
    omega
  have hconst_le : tNum + tDen + K_q' + K_s' + K_b + 64 ≤ n := by
    have h1 : ((tNum + tDen + K_q' + K_s' + K_b + 64 : ℕ) : ℝ) ≤ Cconst := by
      dsimp only [Cconst]
      exact_mod_cast (by
        have h100 : 100 ≤ 100 * (C + 1) := Nat.le_mul_of_pos_right 100 (Nat.succ_pos C)
        nlinarith only [h100] :
          tNum + tDen + K_q' + K_s' + K_b + 64 ≤
            100 * (C + 1) * (tNum + tDen + K_q + K_s + K_b + 100))
    have h2 : (n : ℝ) ^ α ≤ (n : ℝ) := by
      calc (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by dsimp only [α]; linarith only [hsav_le])
        _ = (n : ℝ) := Real.rpow_one _
    exact_mod_cast (h1.trans (hn_rpow_C.trans h2))
  have hb_eq : st.b = (3 + 2 * (n * d)) + 8 + 3 * (st.q + 1) +
      (st.q + 1) * st.M_tot + st.M_tot := by
    rw [hst_b, hst_buf, hst_off, hst_len, ← hst_q]; ring
  exact polyMethod_fits_bound_aux hn16 (by omega) hW hd_le_n hsX hN_le hs_le_n hM_le_n
    hd4_le_5n hconst_le hq_le_div hB_pow_le hclogS hb_eq

end Papers.arxiv_2410_22477
