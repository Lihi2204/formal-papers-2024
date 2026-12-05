module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, Symmetry, Smoothing: I", lipics-ccc-2024-18, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2024.18. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2024_18.Defs
public import Papers.lipics_ccc_2024_18.ShiftedSymmetricBase

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Symmetric Small-Bias Distributions (Section 4.1)

Formalizes Theorem 32 (`shifted_symmetric_smallBias_fools_symmetric`), Corollary 33
(`xor_symmetric_smallBias_fools_symmetric`), and Theorem 13
(`xor_two_symmetric_smallBias_fools_all`) from Derksen, Ivanov, Lee, and Viola (LIPIcs CCC 2024,
`doi:10.4230/LIPIcs.CCC.2024.18`): shifted symmetric small-bias distributions fool symmetric
bounded functions, the XOR of a symmetric small-bias distribution and an independent small-bias
distribution fools symmetric functions, and the XOR of two symmetric small-bias distributions
fools all bounded functions. All results are proved from standard Lean axioms with zero `sorry`.
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Finset PaperLib.BooleanFunction
open scoped BigOperators ENNReal

private lemma expect_eq_sum {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect D f = ∑ x : Fin n → Bool, (D x).toReal * f x := rfl

private lemma prob_eq_expect {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] : prob D P = expect D (fun x ↦ if P x then 1 else 0) := rfl

private lemma signSum_eq {n : ℕ} (x : Fin n → Bool) :
    signSum x = ∑ i : Fin n, signVal (x i) := rfl

private lemma hammingWeight_eq {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (univ.filter fun i : Fin n ↦ x i = true).card := rfl

private lemma abs_expect_le_one {n : ℕ} (D : PMF (Fin n → Bool)) {f : (Fin n → Bool) → ℝ}
    (hf1 : ∀ x, |f x| ≤ 1) : |expect D f| ≤ 1 := by
  rw [expect_eq_sum]
  calc |∑ x : Fin n → Bool, (D x).toReal * f x|
      ≤ ∑ x : Fin n → Bool, (D x).toReal * |f x| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun x _ ↦ by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
    _ ≤ ∑ x : Fin n → Bool, (D x).toReal * 1 :=
        sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf1 x) ENNReal.toReal_nonneg
    _ = 1 := by simp [sum_pmf_toReal]

private lemma thm32_mid_small_l_sum {n k : ℕ} {D' : PMF (Fin n → Bool)} {z : Fin n → Bool}
    (hk1 : 1 ≤ k) (h30k : 30 * k ≤ n) (hn_rad : (n : ℝ) ^ (-(3 / 5 : ℝ)) ≤ 1 / 300)
    (hD' : ∀ x, 0 < (D' x).toReal → |signSum x| ≤ (n : ℝ) ^ (3 / 5 : ℝ))
    (hz : |signSum z| ≤ (n : ℝ) ^ (3 / 5 : ℝ)) :
    ∑ l ∈ Icc (k + 1) (n / 4), midTerm n l D' z ≤
      2 * (3 * ((k : ℝ) + 4)) ^ (((k + 1 : ℕ) : ℝ) / 2) *
        (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) +
      (n : ℝ) * (9 / 10 : ℝ) ^ (n / 100) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let base : ℕ → ℝ := fun l ↦
    Real.exp 1 * ((l : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(4 / 5 : ℝ)) +
      (n : ℝ) ^ (-(3 / 5 : ℝ)) / (l : ℝ))
  let a : ℕ → ℝ := fun l ↦ (base l) ^ ((l : ℝ) / 2)
  have hbase_nn : ∀ l, 0 ≤ base l := fun l ↦ by dsimp only [base]; positivity
  have ha_nn : ∀ l, 0 ≤ a l := fun l ↦ Real.rpow_nonneg (hbase_nn l) _
  have hterm_le_a : ∀ l ∈ Icc (k + 1) (n / 4), midTerm n l D' z ≤ a l := fun l hl ↦ by
    have hl_lo : 1 ≤ l := by have := (mem_Icc.mp hl).1; omega
    have hl_hi : l ≤ n := by have := (mem_Icc.mp hl).2; omega
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_lo
    refine (midTerm_le_krawtchouk hl_lo hl_hi hD' hz).trans_eq ?_
    have ht_sq : ((n : ℝ) ^ (3 / 5 : ℝ)) ^ 2 / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul hnpos.le,
        ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hnpos]
      congr 1; norm_num
    have hmul : (n : ℝ) * (n : ℝ) ^ (-(8 / 5 : ℝ)) = (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hnpos]; congr 1; norm_num
    congr 1
    rw [ht_sq]
    calc Real.exp 1 * ((n : ℝ) / (l : ℝ)) *
          ((l : ℝ) / (n : ℝ) + (n : ℝ) ^ (-(4 / 5 : ℝ))) *
          ((l : ℝ) / (n : ℝ) + (n : ℝ) ^ (-(4 / 5 : ℝ)))
        = Real.exp 1 * ((l : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(4 / 5 : ℝ)) +
            ((n : ℝ) * ((n : ℝ) ^ (-(4 / 5 : ℝ))) ^ 2) / (l : ℝ)) := by
          field_simp [hnpos.ne', hl_pos.ne']; ring
      _ = base l := by
          have hsq : ((n : ℝ) ^ (-(4 / 5 : ℝ))) ^ 2 = (n : ℝ) ^ (-(8 / 5 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; congr 1; norm_num
          rw [hsq, hmul]
  have hn45_le : (n : ℝ) ^ (-(4 / 5 : ℝ)) ≤ 1 / 300 := by
    have : (n : ℝ) ^ (-(4 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 5 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    linarith
  have hexp1_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hexp12_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hsplit_cc : Icc (k + 1) (n / 4) ⊆
      Icc (k + 1) (n / 100) ∪ Icc (n / 100 + 1) (n / 4) := by
    intro l hl; simp only [mem_Icc] at hl; simp only [mem_union, mem_Icc]; omega
  have hdisj_cc : Disjoint (Icc (k + 1) (n / 100)) (Icc (n / 100 + 1) (n / 4)) := by
    rw [Finset.disjoint_left]; intro l h1 h2
    simp only [mem_Icc] at h1 h2; omega
  have hsum_split : ∑ l ∈ Icc (k + 1) (n / 4), a l ≤
      ∑ l ∈ Icc (k + 1) (n / 100), a l + ∑ l ∈ Icc (n / 100 + 1) (n / 4), a l := by
    rw [← Finset.sum_union hdisj_cc]
    exact sum_le_sum_of_subset_of_nonneg hsplit_cc fun _ _ _ ↦ ha_nn _
  have hstep_small : ∀ l ∈ Ico (k + 1) (n / 100), a (l + 1) ≤ (1 / 2 : ℝ) * a l := fun l hl ↦ by
    have hl_lo : 1 ≤ l := by have := (mem_Ico.mp hl).1; omega
    have hl_hi : l + 1 ≤ n / 100 := by have := (mem_Ico.mp hl).2; omega
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_lo
    have hbase_step : base (l + 1) ≤ (1 + 1 / (l : ℝ)) * base l := by
      dsimp only [base]
      have h1 : ((l + 1 : ℕ) : ℝ) / (n : ℝ) = (1 + 1 / (l : ℝ)) * ((l : ℝ) / (n : ℝ)) := by
        push_cast; field_simp [hl_pos.ne', hnpos.ne']
      have h2 : 2 * (n : ℝ) ^ (-(4 / 5 : ℝ)) ≤
          (1 + 1 / (l : ℝ)) * (2 * (n : ℝ) ^ (-(4 / 5 : ℝ))) :=
        le_mul_of_one_le_left (by positivity) (by linarith [div_nonneg zero_le_one hl_pos.le])
      have h3 : (n : ℝ) ^ (-(3 / 5 : ℝ)) / ((l + 1 : ℕ) : ℝ) ≤
          (1 + 1 / (l : ℝ)) * ((n : ℝ) ^ (-(3 / 5 : ℝ)) / (l : ℝ)) := by
        calc (n : ℝ) ^ (-(3 / 5 : ℝ)) / ((l + 1 : ℕ) : ℝ)
            ≤ (n : ℝ) ^ (-(3 / 5 : ℝ)) / (l : ℝ) := by
              gcongr; exact_mod_cast Nat.le_succ l
          _ ≤ (1 + 1 / (l : ℝ)) * ((n : ℝ) ^ (-(3 / 5 : ℝ)) / (l : ℝ)) :=
              le_mul_of_one_le_left (by positivity)
                (by linarith [div_nonneg zero_le_one hl_pos.le])
      have hsum_le : ((l + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(4 / 5 : ℝ)) +
          (n : ℝ) ^ (-(3 / 5 : ℝ)) / ((l + 1 : ℕ) : ℝ) ≤
          (1 + 1 / (l : ℝ)) * ((l : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(4 / 5 : ℝ)) +
            (n : ℝ) ^ (-(3 / 5 : ℝ)) / (l : ℝ)) := by linarith
      calc Real.exp 1 * (((l + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(4 / 5 : ℝ)) +
              (n : ℝ) ^ (-(3 / 5 : ℝ)) / ((l + 1 : ℕ) : ℝ))
          ≤ Real.exp 1 * ((1 + 1 / (l : ℝ)) * ((l : ℝ) / (n : ℝ) +
              2 * (n : ℝ) ^ (-(4 / 5 : ℝ)) + (n : ℝ) ^ (-(3 / 5 : ℝ)) / (l : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos 1).le
        _ = _ := by ring
    have hbase_le_16 : base (l + 1) ≤ 1 / 16 := by
      have hln_le : ((l + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 100 := by
        rw [div_le_iff₀ hnpos]
        have : 100 * (l + 1) ≤ n := by omega
        linarith [show (100 : ℝ) * ((l + 1 : ℕ) : ℝ) ≤ (n : ℝ) by exact_mod_cast this]
      have hinv_le : (n : ℝ) ^ (-(3 / 5 : ℝ)) / ((l + 1 : ℕ) : ℝ) ≤ 1 / 300 := by
        calc (n : ℝ) ^ (-(3 / 5 : ℝ)) / ((l + 1 : ℕ) : ℝ)
            ≤ (n : ℝ) ^ (-(3 / 5 : ℝ)) / 1 := by
              gcongr; exact_mod_cast (by omega : 1 ≤ l + 1)
          _ ≤ 1 / 300 := by linarith
      dsimp only [base]
      nlinarith [Real.exp_pos 1]
    have hpow_l : base (l + 1) ^ ((l : ℝ) / 2) ≤ 2 * a l := by
      have hpow1 := Real.rpow_le_rpow (hbase_nn (l + 1)) hbase_step (by positivity : (0 : ℝ) ≤
        (l : ℝ) / 2)
      rw [Real.mul_rpow (by positivity) (hbase_nn l)] at hpow1
      have hexp_l : (1 + 1 / (l : ℝ)) ^ ((l : ℝ) / 2) ≤ Real.exp (1 / 2 : ℝ) := by
        have hlin : 1 + 1 / (l : ℝ) ≤ Real.exp (1 / (l : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (l : ℝ))]
        refine (Real.rpow_le_rpow (by positivity) hlin (by positivity)).trans_eq ?_
        rw [← Real.exp_mul]; congr 1; field_simp [hl_pos.ne']
      exact hpow1.trans (mul_le_mul_of_nonneg_right (hexp_l.trans hexp12_lt.le) (ha_nn l))
    have hsqrt_16 : base (l + 1) ^ (1 / 2 : ℝ) ≤ 1 / 4 := by
      have := Real.rpow_le_rpow (hbase_nn (l + 1)) hbase_le_16 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine this.trans_eq ?_
      rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    calc a (l + 1) = base (l + 1) ^ ((l : ℝ) / 2 + 1 / 2) := by
          dsimp only [a]; push_cast; congr 1; ring
      _ = base (l + 1) ^ ((l : ℝ) / 2) * base (l + 1) ^ (1 / 2 : ℝ) :=
          Real.rpow_add' (hbase_nn (l + 1)) (by positivity)
      _ ≤ (2 * a l) * (1 / 4 : ℝ) := mul_le_mul hpow_l hsqrt_16 (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * a l := by ring
  have hsum1 : ∑ l ∈ Icc (k + 1) (n / 100), a l ≤
      2 * (3 * ((k : ℝ) + 4)) ^ (((k + 1 : ℕ) : ℝ) / 2) *
        (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
    have hg := geom_ratio_sum_le (k + 1) (n / 100) (by norm_num) (by norm_num) a ha_nn hstep_small
    rw [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hg
    have ha_first : a (k + 1) ≤ (3 * ((k : ℝ) + 4)) ^ (((k + 1 : ℕ) : ℝ) / 2) *
        (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
      have hk1_le : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ≤
          ((k : ℝ) + 1) * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
        have : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
          rw [← Real.rpow_neg_one (n : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
        rw [div_eq_mul_inv]
        push_cast
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have hn45_35 : (n : ℝ) ^ (-(4 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have hdiv_35 : (n : ℝ) ^ (-(3 / 5 : ℝ)) / ((k + 1 : ℕ) : ℝ) ≤
          (n : ℝ) ^ (-(3 / 5 : ℝ)) :=
        div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ k + 1))
      have hbase_k : base (k + 1) ≤ 3 * ((k : ℝ) + 4) * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by
        dsimp only [base]
        have hsum_le : ((k + 1 : ℕ) : ℝ) / (n : ℝ) + 2 * (n : ℝ) ^ (-(4 / 5 : ℝ)) +
            (n : ℝ) ^ (-(3 / 5 : ℝ)) / ((k + 1 : ℕ) : ℝ) ≤
            ((k : ℝ) + 4) * (n : ℝ) ^ (-(3 / 5 : ℝ)) := by linarith
        calc Real.exp 1 * _ ≤ 3 * (((k : ℝ) + 4) * (n : ℝ) ^ (-(3 / 5 : ℝ))) :=
              mul_le_mul hexp1_lt.le hsum_le (by positivity) (by norm_num)
          _ = _ := by ring
      have hpow_k : a (k + 1) ≤ (3 * ((k : ℝ) + 4)) ^ (((k + 1 : ℕ) : ℝ) / 2) *
          (n : ℝ) ^ (-(3 / 5 : ℝ) * (((k + 1 : ℕ) : ℝ) / 2)) := by
        calc a (k + 1) ≤ (3 * ((k : ℝ) + 4) * (n : ℝ) ^ (-(3 / 5 : ℝ))) ^
              (((k + 1 : ℕ) : ℝ) / 2) :=
              Real.rpow_le_rpow (hbase_nn (k + 1)) hbase_k (by positivity)
          _ = (3 * ((k : ℝ) + 4)) ^ (((k + 1 : ℕ) : ℝ) / 2) *
              ((n : ℝ) ^ (-(3 / 5 : ℝ))) ^ (((k + 1 : ℕ) : ℝ) / 2) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = _ := by rw [← Real.rpow_mul hnpos.le]
      have hn_exp : (n : ℝ) ^ (-(3 / 5 : ℝ) * (((k + 1 : ℕ) : ℝ) / 2)) ≤
          (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        push_cast; linarith
      exact hpow_k.trans (mul_le_mul_of_nonneg_left hn_exp (by positivity))
    exact hg.trans (by linarith)
  have hsum2 : ∑ l ∈ Icc (n / 100 + 1) (n / 4), a l ≤ (n : ℝ) * (9 / 10 : ℝ) ^ (n / 100) := by
    have hterm_910 : ∀ l ∈ Icc (n / 100 + 1) (n / 4), a l ≤ (9 / 10 : ℝ) ^ (n / 100) :=
      fun l hl ↦ by
      have hl_lo : n / 100 + 1 ≤ l := (mem_Icc.mp hl).1
      have hl_hi : l ≤ n / 4 := (mem_Icc.mp hl).2
      have hln_4 : (l : ℝ) / (n : ℝ) ≤ 1 / 4 := by
        rw [div_le_iff₀ hnpos]
        have : 4 * l ≤ n := by omega
        linarith [show (4 : ℝ) * (l : ℝ) ≤ (n : ℝ) by exact_mod_cast this]
      have hinv_le : (n : ℝ) ^ (-(3 / 5 : ℝ)) / (l : ℝ) ≤ 1 / 300 := by
        calc (n : ℝ) ^ (-(3 / 5 : ℝ)) / (l : ℝ) ≤ (n : ℝ) ^ (-(3 / 5 : ℝ)) / 1 := by
              gcongr; exact_mod_cast (by omega : 1 ≤ l)
          _ ≤ 1 / 300 := by linarith
      have hbase_81 : base l ≤ (9 / 10 : ℝ) ^ 2 := by
        dsimp only [base]
        nlinarith [Real.exp_pos 1]
      calc a l ≤ ((9 / 10 : ℝ) ^ 2) ^ ((l : ℝ) / 2) :=
            Real.rpow_le_rpow (hbase_nn l) hbase_81 (by positivity)
        _ = (9 / 10 : ℝ) ^ l := by
            rw [← Real.rpow_natCast (9 / 10 : ℝ) 2, ← Real.rpow_mul (by norm_num),
              show ((2 : ℕ) : ℝ) * ((l : ℝ) / 2) = (l : ℝ) by push_cast; ring,
              Real.rpow_natCast]
        _ ≤ (9 / 10 : ℝ) ^ (n / 100) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hcard_le : (Icc (n / 100 + 1) (n / 4)).card ≤ n := by
      rw [Nat.card_Icc]; omega
    calc ∑ l ∈ Icc (n / 100 + 1) (n / 4), a l
        ≤ ∑ _l ∈ Icc (n / 100 + 1) (n / 4), (9 / 10 : ℝ) ^ (n / 100) := sum_le_sum hterm_910
      _ = ((Icc (n / 100 + 1) (n / 4)).card : ℝ) * (9 / 10 : ℝ) ^ (n / 100) := by
          simp [nsmul_eq_mul]
      _ ≤ (n : ℝ) * (9 / 10 : ℝ) ^ (n / 100) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  calc ∑ l ∈ Icc (k + 1) (n / 4), midTerm n l D' z
      ≤ ∑ l ∈ Icc (k + 1) (n / 4), a l := sum_le_sum hterm_le_a
    _ ≤ ∑ l ∈ Icc (k + 1) (n / 100), a l + ∑ l ∈ Icc (n / 100 + 1) (n / 4), a l := hsum_split
    _ ≤ _ := add_le_add hsum1 hsum2

/-- **Theorem 32**: for every $k \ge 1$, a symmetric $n^{-20k}$-biased distribution shifted by a
nearly-balanced string $z$ with $|1^\top z| \le n^{3/5}$ fools any symmetric bounded function
$f : \{-1, 1\}^n \to [-1, 1]$ up to $O_k(n^{-3k/10})$. -/
theorem shifted_symmetric_smallBias_fools_symmetric :
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ D_sym : PMF (Fin n → Bool), IsSymmetricDist D_sym →
      IsEpsBiased D_sym ((n : ℝ) ^ (-(20 * (k : ℝ)))) →
      ∀ z : Fin n → Bool, |signSum z| ≤ (n : ℝ) ^ (3 / 5 : ℝ) →
      ∀ f : (Fin n → Bool) → ℝ, BooleanFunction.IsSymmetric f → (∀ x, |f x| ≤ 1) →
      |expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f| ≤
        C * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
  intro k hk1
  let A₀ : ℝ := Real.sqrt 2 * (30 * (k : ℝ)) ^ (15 * k) + 2
  have hA₀_pos : 0 < A₀ := by positivity
  let N₀ : ℕ := max (30 * k + 1) (max (300 ^ 2) (Nat.ceil (2 * A₀) + 1))
  obtain ⟨M₁, hM₁_pos, hM₁⟩ :=
    geom_base_le_const_mul_rpow (r := (9 / 10 : ℝ) ^ (1 / 100 : ℝ)) (c := 3 / 10)
      (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (k + 4)
  obtain ⟨M₂, hM₂_pos, hM₂⟩ :=
    geom_base_le_const_mul_rpow (r := (2 : ℝ) ^ (-(3 / 16 : ℝ))) (c := 3 / 10)
      (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) (by norm_num) (k + 10)
  let C_asym : ℝ := 2 * A₀ + 4 * 2 ^ k * (A₀ + 1) +
    4 * (3 * ((k : ℝ) + 4)) ^ (((k + 1 : ℕ) : ℝ) / 2) + 2 * (10 / 9 : ℝ) * M₁ + 2 * 8 * M₂
  let C : ℝ := max (2 * (N₀ : ℝ) ^ ((3 / 10 : ℝ) * (k : ℝ))) C_asym
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hn D_sym hDsym hDeps z hz f hf hf1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hsmall : n < N₀
  · have htriv : |expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f| ≤ 2 := by
      have h1 : |expect D_sym (fun x ↦ f (z + x))| ≤ 1 := abs_expect_le_one D_sym fun x ↦ hf1 _
      have h2 : |expect (uniformPMF n) f| ≤ 1 := abs_expect_le_one (uniformPMF n) hf1
      linarith [(abs_sub _ _).trans (add_le_add h1 h2)]
    have hpow_ge : 2 ≤ 2 * (N₀ : ℝ) ^ ((3 / 10 : ℝ) * (k : ℝ)) *
        (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
      have hN₀_ge : (n : ℝ) ^ ((3 / 10 : ℝ) * (k : ℝ)) ≤
          (N₀ : ℝ) ^ ((3 / 10 : ℝ) * (k : ℝ)) :=
        Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hsmall.le) (by positivity)
      have hmul :=
        mul_le_mul_of_nonneg_right hN₀_ge (Real.rpow_nonneg hn_pos.le (-(3 / 10 : ℝ) * k))
      rw [← Real.rpow_add hn_pos,
        show (3 / 10 : ℝ) * (k : ℝ) + -(3 / 10 : ℝ) * (k : ℝ) = 0 by ring, Real.rpow_zero] at hmul
      linarith
    have hC_ge : 2 * (N₀ : ℝ) ^ ((3 / 10 : ℝ) * (k : ℝ)) ≤ C := le_max_left _ _
    exact htriv.trans (hpow_ge.trans (mul_le_mul_of_nonneg_right hC_ge (by positivity)))
  · have hn_ge : N₀ ≤ n := not_lt.mp hsmall
    have h30k : 30 * k ≤ n := by have := le_trans (le_max_left _ _) hn_ge; omega
    have h2k_lt : 2 * k < n := by omega
    have hn_300sq : 300 ^ 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge
    have hn_rad : (n : ℝ) ^ (-(3 / 5 : ℝ)) ≤ 1 / 300 := by
      have h300_le : (300 : ℝ) ^ 5 ≤ (n : ℝ) ^ 3 := by
        have h1 : (300 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn_300sq
        have h2 := pow_le_pow_left₀ (by norm_num) h1 3
        nlinarith [show (300 : ℝ) ^ 6 = 300 * (300 : ℝ) ^ 5 by ring]
      have h5 : (300 : ℝ) ≤ (n : ℝ) ^ (3 / 5 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) h300_le (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rwa [← Real.rpow_natCast (300 : ℝ) 5, ← Real.rpow_mul (by norm_num),
          show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one,
          ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le,
          show ((3 : ℕ) : ℝ) * (1 / 5 : ℝ) = 3 / 5 by norm_num] at h
      calc (n : ℝ) ^ (-(3 / 5 : ℝ)) = ((n : ℝ) ^ (3 / 5 : ℝ))⁻¹ :=
            Real.rpow_neg hn_pos.le (3 / 5)
        _ ≤ (300 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h5
        _ = 1 / 300 := by norm_num
    have hN₀_A₀ : (2 * A₀ : ℝ) ≤ (n : ℝ) := by
      have hnat : Nat.ceil (2 * A₀) ≤ n := by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge
        omega
      exact (Nat.le_ceil (2 * A₀)).trans (by exact_mod_cast hnat)
    let t : ℝ := (n : ℝ) ^ (3 / 5 : ℝ)
    have ht_pos : 0 < t := by positivity
    let G : Finset (Fin n → Bool) := univ.filter fun x ↦ |signSum x| ≤ t
    have hGsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), x ∘ σ ∈ G ↔ x ∈ G := fun σ x ↦ by
      have hsign : signSum (x ∘ σ) = signSum x := by
        rw [signSum_eq, signSum_eq]
        exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
      simp only [G, mem_filter, mem_univ, true_and, hsign]
    have hDeps_30k : IsEpsKBiased D_sym ((n : ℝ) ^ (-(20 * (k : ℝ)))) (30 * k) :=
      fun S hS1 hS2 ↦ hDeps S hS1 (hS2.trans h30k)
    obtain ⟨U', hU'_kw, hU'_tv⟩ := exists_kWiseUniform_tvDist_le (by omega : 1 ≤ 30 * k)
      h30k (by positivity) hDeps_30k
    have hexp3_le : Real.exp 3 ≤ 30 * (k : ℝ) := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h3' : Real.exp 3 < 27 := by rw [h3]; nlinarith [Real.exp_pos 1]
      have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
    have hδ_le : tvDist D_sym U' ≤ (n : ℝ) ^ (-(5 * (k : ℝ))) := by
      refine hU'_tv.trans ?_
      have hbase : Real.exp 3 * (n : ℝ) / ((30 * k : ℕ) : ℝ) ≤ (n : ℝ) := by
        have hk_pos : (0 : ℝ) < (30 * k : ℕ) := by positivity
        rw [div_le_iff₀ hk_pos]
        push_cast
        linarith [mul_le_mul_of_nonneg_right hexp3_le hn_pos.le]
      have hpow := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤
        ((30 * k : ℕ) : ℝ) / 2)
      have hexp_eq : ((30 * k : ℕ) : ℝ) / 2 = 15 * (k : ℝ) := by push_cast; ring
      rw [hexp_eq] at hpow
      calc (Real.exp 3 * (n : ℝ) / ((30 * k : ℕ) : ℝ)) ^ (((30 * k : ℕ) : ℝ) / 2) *
            (n : ℝ) ^ (-(20 * (k : ℝ)))
          = (Real.exp 3 * (n : ℝ) / ((30 * k : ℕ) : ℝ)) ^ (15 * (k : ℝ)) *
            (n : ℝ) ^ (-(20 * (k : ℝ))) := by rw [hexp_eq]
        _ ≤ (n : ℝ) ^ (15 * (k : ℝ)) * (n : ℝ) ^ (-(20 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (n : ℝ) ^ (-(5 * (k : ℝ))) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hprob_U'_le : prob U' (fun x ↦ t ≤ |signSum x|) ≤
        Real.sqrt 2 * (30 * (k : ℝ)) ^ (15 * k) * (n : ℝ) ^ (-(3 * (k : ℝ))) := by
      have hU'_2 : IsKWiseUniform U' (2 * (15 * k)) := by
        rwa [show 2 * (15 * k) = 30 * k by ring]
      refine (prob_abs_signSum_ge_le hU'_2 ht_pos).trans ?_
      have hbase : 2 * ((15 * k : ℕ) : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2) ≤
          30 * (k : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
        have hexp1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have ht2 : t ^ 2 = (n : ℝ) ^ (6 / 5 : ℝ) := by
          dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
        have hdiv_n : (n : ℝ) / t ^ 2 = (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [ht2]
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_sub hn_pos]; congr 1; norm_num
        have hrew : 2 * ((15 * k : ℕ) : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2) =
            (30 * (k : ℝ) / Real.exp 1) * ((n : ℝ) / t ^ 2) := by
          push_cast; ring
        rw [hrew, hdiv_n]
        exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hexp1) (by positivity)
      have hpow := pow_le_pow_left₀ (by positivity) hbase (15 * k)
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 5 : ℝ))) (15 * k),
        ← Real.rpow_mul hn_pos.le] at hpow
      have hexp_3k : -(1 / 5 : ℝ) * ((15 * k : ℕ) : ℝ) = -(3 * (k : ℝ)) := by push_cast; ring
      rw [hexp_3k] at hpow
      calc Real.sqrt 2 * (2 * ((15 * k : ℕ) : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2)) ^ (15 * k)
          ≤ Real.sqrt 2 * ((30 * (k : ℝ)) ^ (15 * k) * (n : ℝ) ^ (-(3 * (k : ℝ)))) :=
            mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hprob_out_le : 1 - prob D_sym (· ∈ G) ≤ A₀ * (n : ℝ) ^ (-(3 * (k : ℝ))) := by
      have hcomp : 1 - prob D_sym (· ∈ G) = prob D_sym (fun x ↦ ¬(x ∈ G)) := by
        rw [prob_eq_expect, prob_eq_expect]
        conv_lhs => arg 1; rw [← expect_const D_sym 1]
        rw [← expect_sub]
        congr 1; ext x; split_ifs <;> ring
      have hle_ge : prob D_sym (fun x ↦ ¬(x ∈ G)) ≤ prob D_sym (fun x ↦ t ≤ |signSum x|) := by
        rw [prob_eq_expect, prob_eq_expect]
        refine expect_mono D_sym fun x ↦ ?_
        simp only [G, mem_filter, mem_univ, true_and, not_le]
        split_ifs with h1 h2 <;> linarith
      have htv_prob : |prob D_sym (fun x ↦ t ≤ |signSum x|) -
          prob U' (fun x ↦ t ≤ |signSum x|)| ≤ 2 * tvDist D_sym U' := by
        rw [prob_eq_expect, prob_eq_expect]
        exact abs_expect_sub_le_two_mul_tvDist D_sym U' fun x ↦ by split_ifs <;> norm_num
      have hn5_3 : (n : ℝ) ^ (-(5 * (k : ℝ))) ≤ (n : ℝ) ^ (-(3 * (k : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      calc 1 - prob D_sym (· ∈ G) = prob D_sym (fun x ↦ ¬(x ∈ G)) := hcomp
        _ ≤ prob D_sym (fun x ↦ t ≤ |signSum x|) := hle_ge
        _ ≤ prob U' (fun x ↦ t ≤ |signSum x|) + 2 * tvDist D_sym U' := by
            linarith [(abs_le.mp htv_prob).2]
        _ ≤ Real.sqrt 2 * (30 * (k : ℝ)) ^ (15 * k) * (n : ℝ) ^ (-(3 * (k : ℝ))) +
              2 * (n : ℝ) ^ (-(5 * (k : ℝ))) := add_le_add hprob_U'_le (by linarith)
        _ ≤ (Real.sqrt 2 * (30 * (k : ℝ)) ^ (15 * k) + 2) * (n : ℝ) ^ (-(3 * (k : ℝ))) := by
            linarith
    have hprob_out_half : 1 - prob D_sym (· ∈ G) ≤ 1 / 2 := by
      have hn3k_le : (n : ℝ) ^ (-(3 * (k : ℝ))) ≤ (n : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one (n : ℝ)]
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith
      calc 1 - prob D_sym (· ∈ G) ≤ A₀ * (n : ℝ) ^ (-(3 * (k : ℝ))) := hprob_out_le
        _ ≤ A₀ * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hn3k_le hA₀_pos.le
        _ ≤ 1 / 2 := by
            rw [mul_inv_le_iff₀ hn_pos]; linarith
    have hG_pos : 0 < prob D_sym (· ∈ G) := by linarith
    obtain ⟨D', hD'_sym, hD'_supp, hD'_tv, _⟩ := cond_symm_exists D_sym hDsym G hGsym hG_pos
    have hD'_bound : ∀ x, 0 < (D' x).toReal → |signSum x| ≤ t := fun x hx ↦
      (mem_filter.mp (hD'_supp x hx)).2
    let ε' : ℝ := (n : ℝ) ^ (-(20 * (k : ℝ))) + 2 * A₀ * (n : ℝ) ^ (-(3 * (k : ℝ)))
    have hε'_nn : 0 ≤ ε' := by positivity
    have hD'_bias : IsEpsBiased D' ε' := fun S hS1 hSn ↦ by
      have htv := abs_expect_sub_le_two_mul_tvDist D_sym D' (f := chi ℝ S)
        fun x ↦ by rw [abs_chi]
      have hD_bias := hDeps S hS1 hSn
      have hdiff : |expect D' (chi ℝ S)| ≤ |expect D_sym (chi ℝ S)| + 2 * tvDist D_sym D' := by
        have := abs_sub_abs_le_abs_sub (expect D' (chi ℝ S)) (expect D_sym (chi ℝ S))
        rw [abs_sub_comm] at this
        linarith
      linarith
    have h_tv_err : |expect D_sym (fun x ↦ f (z + x)) - expect D' (fun x ↦ f (z + x))| ≤
        2 * A₀ * (n : ℝ) ^ (-(3 * (k : ℝ))) := by
      have h := abs_expect_sub_le_two_mul_tvDist D_sym D' (f := fun x ↦ f (z + x))
        fun x ↦ hf1 (z + x)
      linarith
    have h_ends : |expect D' (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f| ≤
        4 * 2 ^ k * (A₀ + 1) * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
      have h1 := abs_expect_fEnds_sub_le h2k_lt D' hε'_nn hD'_bias z hf1
      have hn1_le : (n + 1 : ℝ) ^ k ≤ (2 * (n : ℝ)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k
      have hn20_3 : (n : ℝ) ^ (-(20 * (k : ℝ))) ≤ (n : ℝ) ^ (-(3 * (k : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      have hε'_le : ε' ≤ (2 * A₀ + 1) * (n : ℝ) ^ (-(3 * (k : ℝ))) := by
        dsimp only [ε']; linarith
      have hprod : (n : ℝ) ^ (k : ℝ) * (n : ℝ) ^ (-(3 * (k : ℝ))) ≤
          (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
        rw [← Real.rpow_add hn_pos]
        refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
        linarith
      calc |expect D' (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f|
          ≤ 2 * (n + 1 : ℝ) ^ k * ε' := h1
        _ ≤ 2 * ((2 * (n : ℝ)) ^ k) * ((2 * A₀ + 1) * (n : ℝ) ^ (-(3 * (k : ℝ)))) := by
            gcongr
        _ = 2 * (2 : ℝ) ^ k * (2 * A₀ + 1) *
              ((n : ℝ) ^ (k : ℝ) * (n : ℝ) ^ (-(3 * (k : ℝ)))) := by
            rw [mul_pow, Real.rpow_natCast]; ring
        _ ≤ 2 * (2 : ℝ) ^ k * (2 * (A₀ + 1)) * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
            gcongr; linarith
        _ = _ := by ring
    have h_mid : |expect D' (fun x ↦ fMid n k f (z + x))| ≤
        (4 * (3 * ((k : ℝ) + 4)) ^ (((k + 1 : ℕ) : ℝ) / 2) +
          2 * (10 / 9 : ℝ) * M₁ + 2 * 8 * M₂) * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
      have hmid_2 := abs_expect_fMid_le_two_sum_midTerm h2k_lt hD'_sym z hf hf1
      have hsplit_mid : Icc (k + 1) (n / 2) ⊆
          Icc (k + 1) (n / 4) ∪ Icc (n / 4 + 1) (n / 2) := by
        intro l hl; simp only [mem_Icc] at hl; simp only [mem_union, mem_Icc]; omega
      have hdisj_mid : Disjoint (Icc (k + 1) (n / 4)) (Icc (n / 4 + 1) (n / 2)) := by
        rw [Finset.disjoint_left]; intro l h1 h2
        simp only [mem_Icc] at h1 h2; omega
      have hsum_mid : ∑ l ∈ Icc (k + 1) (n / 2), midTerm n l D' z ≤
          ∑ l ∈ Icc (k + 1) (n / 4), midTerm n l D' z +
          ∑ l ∈ Icc (n / 4 + 1) (n / 2), midTerm n l D' z := by
        rw [← Finset.sum_union hdisj_mid]
        exact sum_le_sum_of_subset_of_nonneg hsplit_mid fun _ _ _ ↦ midTerm_nonneg _ _ _ _
      have hsmall_l := thm32_mid_small_l_sum hk1 h30k hn_rad hD'_bound hz
      have h910_bound : (n : ℝ) * (9 / 10 : ℝ) ^ (n / 100) ≤
          (10 / 9 : ℝ) * M₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
        have hexp_100 : ((n : ℝ) / 100 - 1 : ℝ) ≤ (n / 100 : ℕ) := by
          have hdiv : n ≤ 100 * (n / 100) + 99 := by omega
          have hdivR : (n : ℝ) ≤ 100 * ((n / 100 : ℕ) : ℝ) + 99 := by exact_mod_cast hdiv
          linarith
        have hrpow_le : (9 / 10 : ℝ) ^ (n / 100) ≤
            (10 / 9 : ℝ) * ((9 / 10 : ℝ) ^ (1 / 100 : ℝ)) ^ (n : ℝ) := by
          rw [← Real.rpow_natCast (9 / 10 : ℝ) (n / 100)]
          have h1 : (9 / 10 : ℝ) ^ ((n / 100 : ℕ) : ℝ) ≤
              (9 / 10 : ℝ) ^ ((n : ℝ) / 100 - 1) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_100
          refine h1.trans_eq ?_
          rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one,
            ← Real.rpow_mul (by norm_num), mul_comm (1 / 100 : ℝ) (n : ℝ)]
          norm_num; ring
        have hM₁_n := hM₁ n hn
        rw [← neg_mul] at hM₁_n
        have hmul_n : (n : ℝ) * ((9 / 10 : ℝ) ^ (1 / 100 : ℝ)) ^ (n : ℝ) ≤
            M₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
          have h1 : (n : ℝ) * ((9 / 10 : ℝ) ^ (1 / 100 : ℝ)) ^ (n : ℝ) ≤
              (n : ℝ) * (M₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * ((k + 4 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hM₁_n hn_pos.le
          have hmul_k : (n : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ) * ((k + 4 : ℕ) : ℝ)) ≤
              (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]
            refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
            push_cast; linarith
          calc (n : ℝ) * ((9 / 10 : ℝ) ^ (1 / 100 : ℝ)) ^ (n : ℝ)
              ≤ (n : ℝ) * (M₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * ((k + 4 : ℕ) : ℝ))) := h1
            _ = M₁ * ((n : ℝ) * (n : ℝ) ^ (-(3 / 10 : ℝ) * ((k + 4 : ℕ) : ℝ))) := by ring
            _ ≤ M₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) :=
                mul_le_mul_of_nonneg_left hmul_k hM₁_pos.le
        calc (n : ℝ) * (9 / 10 : ℝ) ^ (n / 100)
            ≤ (n : ℝ) * ((10 / 9 : ℝ) * ((9 / 10 : ℝ) ^ (1 / 100 : ℝ)) ^ (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hrpow_le hn_pos.le
          _ = (10 / 9 : ℝ) * ((n : ℝ) * ((9 / 10 : ℝ) ^ (1 / 100 : ℝ)) ^ (n : ℝ)) := by ring
          _ ≤ (10 / 9 : ℝ) * (M₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hmul_n (by norm_num)
          _ = _ := by ring
      have hbig_l : ∑ l ∈ Icc (n / 4 + 1) (n / 2), midTerm n l D' z ≤
          8 * M₂ * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
        have hts : t ^ 2 / (n : ℝ) ^ 2 + t ^ 2 / (n : ℝ) ^ 2 ≤ 3 / 8 := by
          have h1 : t ^ 2 / (n : ℝ) ^ 2 = (n : ℝ) ^ (-(4 / 5 : ℝ)) := by
            dsimp only [t]
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le,
              ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hn_pos]
            congr 1; norm_num
          have h2 : (n : ℝ) ^ (-(4 / 5 : ℝ)) ≤ (n : ℝ) ^ (-(3 / 5 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          linarith
        have hterm_big : ∀ l ∈ Icc (n / 4 + 1) (n / 2),
            midTerm n l D' z ≤ (n + 1 : ℝ) ^ (3 / 2 : ℝ) *
              (2 : ℝ) ^ (-((n : ℝ) * (3 / 16 : ℝ))) := fun l hl ↦ by
          have hl' := mem_Icc.mp hl
          exact midTerm_le_entropy (by omega) (by omega) (by omega) hD'_bound hz hts
        have hcard_le : (Icc (n / 4 + 1) (n / 2)).card ≤ n := by
          rw [Nat.card_Icc]; omega
        have hpow_2 : (2 : ℝ) ^ (-((n : ℝ) * (3 / 16 : ℝ))) =
            ((2 : ℝ) ^ (-(3 / 16 : ℝ))) ^ (n : ℝ) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
        have hM₂_n := hM₂ n hn
        rw [← neg_mul] at hM₂_n
        have hn1_sq : (n : ℝ) * (n + 1 : ℝ) ^ (3 / 2 : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by
          have h1 : n + 1 ≤ 2 * n := by omega
          have h2 : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h1
          have h3 : (n + 1 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * (n : ℝ)) ^ 2 := by
            calc (n + 1 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 * (n : ℝ)) ^ (3 / 2 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) h2 (by norm_num)
              _ ≤ (2 * (n : ℝ)) ^ (2 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
              _ = (2 * (n : ℝ)) ^ 2 := Real.rpow_natCast _ 2
          nlinarith
        have hmul_3 : (n : ℝ) ^ 3 * (n : ℝ) ^ (-(3 / 10 : ℝ) * ((k + 10 : ℕ) : ℝ)) ≤
            (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn_pos]
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          push_cast; linarith
        calc ∑ l ∈ Icc (n / 4 + 1) (n / 2), midTerm n l D' z
            ≤ ∑ _l ∈ Icc (n / 4 + 1) (n / 2),
                (n + 1 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (3 / 16 : ℝ))) :=
              sum_le_sum hterm_big
          _ = ((Icc (n / 4 + 1) (n / 2)).card : ℝ) *
                ((n + 1 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (-((n : ℝ) * (3 / 16 : ℝ)))) := by
              simp [nsmul_eq_mul]
          _ ≤ (n : ℝ) * ((n + 1 : ℝ) ^ (3 / 2 : ℝ) *
                (2 : ℝ) ^ (-((n : ℝ) * (3 / 16 : ℝ)))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
          _ = ((n : ℝ) * (n + 1 : ℝ) ^ (3 / 2 : ℝ)) *
                ((2 : ℝ) ^ (-(3 / 16 : ℝ))) ^ (n : ℝ) := by
              rw [hpow_2]; ring
          _ ≤ (8 * (n : ℝ) ^ 3) * (M₂ * (n : ℝ) ^ (-(3 / 10 : ℝ) * ((k + 10 : ℕ) : ℝ))) :=
              mul_le_mul hn1_sq hM₂_n (by positivity) (by positivity)
          _ = 8 * M₂ * ((n : ℝ) ^ 3 * (n : ℝ) ^ (-(3 / 10 : ℝ) * ((k + 10 : ℕ) : ℝ))) := by ring
          _ ≤ 8 * M₂ * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hmul_3 (by positivity)
      linarith
    have hD'_eq : expect D' (fun x ↦ f (z + x)) =
        expect D' (fun x ↦ fEnds n k f (z + x)) + expect D' (fun x ↦ fMid n k f (z + x)) := by
      rw [← expect_add]
      congr 1; ext x; exact f_eq_fEnds_add_fMid h2k_lt f (z + x)
    have hn3_310 : (n : ℝ) ^ (-(3 * (k : ℝ))) ≤ (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [show (0 : ℝ) ≤ k by positivity])
    have htri : |expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f| ≤
        |expect D_sym (fun x ↦ f (z + x)) - expect D' (fun x ↦ f (z + x))| +
        |expect D' (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f| +
        |expect D' (fun x ↦ fMid n k f (z + x))| := by
      rw [hD'_eq]
      have h1 := abs_add_le
        (expect D_sym (fun x ↦ f (z + x)) - (expect D' (fun x ↦ fEnds n k f (z + x)) +
          expect D' (fun x ↦ fMid n k f (z + x))))
        ((expect D' (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f) +
          expect D' (fun x ↦ fMid n k f (z + x)))
      have h2 := abs_add_le (expect D' (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f)
        (expect D' (fun x ↦ fMid n k f (z + x)))
      have hrew : expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f =
          (expect D_sym (fun x ↦ f (z + x)) - (expect D' (fun x ↦ fEnds n k f (z + x)) +
            expect D' (fun x ↦ fMid n k f (z + x)))) +
          ((expect D' (fun x ↦ fEnds n k f (z + x)) - expect (uniformPMF n) f) +
            expect D' (fun x ↦ fMid n k f (z + x))) := by ring
      rw [hrew]; linarith
    have h_tv_err' : |expect D_sym (fun x ↦ f (z + x)) - expect D' (fun x ↦ f (z + x))| ≤
        2 * A₀ * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) :=
      h_tv_err.trans (mul_le_mul_of_nonneg_left hn3_310 (by positivity))
    have hC_asym_le : C_asym ≤ C := le_max_right _ _
    have hcomb : |expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f| ≤
        C_asym * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
      dsimp only [C_asym]; linarith
    exact hcomb.trans (mul_le_mul_of_nonneg_right hC_asym_le (by positivity))

/-- **Corollary 33**: for every $k \ge 1$, the XOR of a symmetric $n^{-20k}$-biased
distribution $D_{\mathrm{sym}}$ and an independent $n^{-20k}$-biased distribution $D$ fools any
symmetric bounded function $f : \{-1, 1\}^n \to [-1, 1]$ up to $O_k(n^{-3k/10})$. -/
theorem xor_symmetric_smallBias_fools_symmetric :
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ D_sym D : PMF (Fin n → Bool), IsSymmetricDist D_sym →
      IsEpsBiased D_sym ((n : ℝ) ^ (-(20 * (k : ℝ)))) →
      IsEpsBiased D ((n : ℝ) ^ (-(20 * (k : ℝ)))) →
      ∀ f : (Fin n → Bool) → ℝ, BooleanFunction.IsSymmetric f → (∀ x, |f x| ≤ 1) →
      |expect (xorPMF D_sym D) f - expect (uniformPMF n) f| ≤
        C * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
  intro k hk1
  obtain ⟨C₁, hC₁_pos, hthm32⟩ := shifted_symmetric_smallBias_fools_symmetric k hk1
  let B₀ : ℝ := 2 * Real.sqrt 2 * (10 * (k : ℝ)) ^ (5 * k) + 4 * 27 ^ (5 * k)
  let C : ℝ := max (C₁ + B₀) (2 * (10 * (k : ℝ)) ^ ((3 / 10 : ℝ) * (k : ℝ)))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun n hn D_sym D hDsym hD_bias hDbias f hf hf1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hsmall : n < 10 * k
  · have htriv : |expect (xorPMF D_sym D) f - expect (uniformPMF n) f| ≤ 2 := by
      have h1 : |expect (xorPMF D_sym D) f| ≤ 1 := abs_expect_le_one (xorPMF D_sym D) hf1
      have h2 : |expect (uniformPMF n) f| ≤ 1 := abs_expect_le_one (uniformPMF n) hf1
      linarith [(abs_sub _ _).trans (add_le_add h1 h2)]
    have hpow_ge : 2 ≤ 2 * (10 * (k : ℝ)) ^ ((3 / 10 : ℝ) * (k : ℝ)) *
        (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
      have hle : (n : ℝ) ^ ((3 / 10 : ℝ) * (k : ℝ)) ≤
          (10 * (k : ℝ)) ^ ((3 / 10 : ℝ) * (k : ℝ)) :=
        Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hsmall.le) (by positivity)
      have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn_pos.le (-(3 / 10 : ℝ) * k))
      rw [← Real.rpow_add hn_pos,
        show (3 / 10 : ℝ) * (k : ℝ) + -(3 / 10 : ℝ) * (k : ℝ) = 0 by ring, Real.rpow_zero] at hmul
      linarith
    exact htriv.trans (hpow_ge.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  · have h10k : 10 * k ≤ n := not_lt.mp hsmall
    have hDbias_10k : IsEpsKBiased D ((n : ℝ) ^ (-(20 * (k : ℝ)))) (10 * k) :=
      fun S hS1 hS2 ↦ hDbias S hS1 (hS2.trans h10k)
    obtain ⟨U', hU'_kw, hU'_tv⟩ := exists_kWiseUniform_tvDist_le (by omega : 1 ≤ 10 * k)
      h10k (by positivity) hDbias_10k
    let t : ℝ := (n : ℝ) ^ (3 / 5 : ℝ)
    have ht_pos : 0 < t := by positivity
    have hprob_U' : prob U' (fun z ↦ t ≤ |signSum z|) ≤
        Real.sqrt 2 * (10 * (k : ℝ)) ^ (5 * k) * (n : ℝ) ^ (-(k : ℝ)) := by
      have hU'_2 : IsKWiseUniform U' (2 * (5 * k)) := by
        rwa [show 2 * (5 * k) = 10 * k by ring]
      refine (prob_abs_signSum_ge_le hU'_2 ht_pos).trans ?_
      have hbase : 2 * ((5 * k : ℕ) : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2) ≤
          10 * (k : ℝ) * (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
        have hexp1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have ht2 : t ^ 2 = (n : ℝ) ^ (6 / 5 : ℝ) := by
          dsimp only [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
        have hdiv_n : (n : ℝ) / t ^ 2 = (n : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [ht2]
          conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_sub hn_pos]; congr 1; norm_num
        have hrew : 2 * ((5 * k : ℕ) : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2) =
            (10 * (k : ℝ) / Real.exp 1) * ((n : ℝ) / t ^ 2) := by
          push_cast; ring
        rw [hrew, hdiv_n]
        exact mul_le_mul_of_nonneg_right (div_le_self (by positivity) hexp1) (by positivity)
      have hpow := pow_le_pow_left₀ (by positivity) hbase (5 * k)
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 5 : ℝ))) (5 * k),
        ← Real.rpow_mul hn_pos.le] at hpow
      have hexp_k : -(1 / 5 : ℝ) * ((5 * k : ℕ) : ℝ) = -(k : ℝ) := by push_cast; ring
      rw [hexp_k] at hpow
      calc Real.sqrt 2 * (2 * ((5 * k : ℕ) : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2)) ^ (5 * k)
          ≤ Real.sqrt 2 * ((10 * (k : ℝ)) ^ (5 * k) * (n : ℝ) ^ (-(k : ℝ))) :=
            mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
        _ = _ := by ring
    have htv_le : tvDist D U' ≤ 27 ^ (5 * k) * (n : ℝ) ^ (-(15 * (k : ℝ))) := by
      refine hU'_tv.trans ?_
      have hexp3_lt : Real.exp 3 ≤ 27 := by
        have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have h2 : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
        have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h3]; nlinarith [Real.exp_pos 1]
      have hbase : Real.exp 3 * (n : ℝ) / ((10 * k : ℕ) : ℝ) ≤ 27 * (n : ℝ) := by
        have hk_ge : (1 : ℝ) ≤ ((10 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 10 * k)
        calc Real.exp 3 * (n : ℝ) / ((10 * k : ℕ) : ℝ)
            ≤ Real.exp 3 * (n : ℝ) / 1 := by gcongr
          _ = Real.exp 3 * (n : ℝ) := div_one _
          _ ≤ 27 * (n : ℝ) := mul_le_mul_of_nonneg_right hexp3_lt hn_pos.le
      have hexp_eq : ((10 * k : ℕ) : ℝ) / 2 = 5 * (k : ℝ) := by push_cast; ring
      have hpow := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤
        ((10 * k : ℕ) : ℝ) / 2)
      have h27 : (27 : ℝ) ^ (5 * (k : ℝ)) = (27 : ℝ) ^ (5 * k) := by
        rw [← Real.rpow_natCast 27 (5 * k)]; push_cast; rfl
      rw [hexp_eq, Real.mul_rpow (by norm_num) hn_pos.le, h27] at hpow
      calc (Real.exp 3 * (n : ℝ) / ((10 * k : ℕ) : ℝ)) ^ (((10 * k : ℕ) : ℝ) / 2) *
            (n : ℝ) ^ (-(20 * (k : ℝ)))
          = (Real.exp 3 * (n : ℝ) / ((10 * k : ℕ) : ℝ)) ^ (5 * (k : ℝ)) *
            (n : ℝ) ^ (-(20 * (k : ℝ))) := by rw [hexp_eq]
        _ ≤ (27 ^ (5 * k) * (n : ℝ) ^ (5 * (k : ℝ))) * (n : ℝ) ^ (-(20 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = 27 ^ (5 * k) * ((n : ℝ) ^ (5 * (k : ℝ)) * (n : ℝ) ^ (-(20 * (k : ℝ)))) := by ring
        _ = 27 ^ (5 * k) * (n : ℝ) ^ (-(15 * (k : ℝ))) := by
            rw [← Real.rpow_add hn_pos]; congr 2; ring
    have hprob_D : prob D (fun z ↦ t < |signSum z|) ≤
        (B₀ / 2) * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
      have hle_ge : prob D (fun z ↦ t < |signSum z|) ≤ prob D (fun z ↦ t ≤ |signSum z|) := by
        rw [prob_eq_expect, prob_eq_expect]
        exact expect_mono D fun z ↦ by split_ifs with h1 h2 <;> linarith
      have htv_prob : |prob D (fun z ↦ t ≤ |signSum z|) -
          prob U' (fun z ↦ t ≤ |signSum z|)| ≤ 2 * tvDist D U' := by
        rw [prob_eq_expect, prob_eq_expect]
        exact abs_expect_sub_le_two_mul_tvDist D U' fun z ↦ by split_ifs <;> norm_num
      have hnk_310 : (n : ℝ) ^ (-(k : ℝ)) ≤ (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [show (0 : ℝ) ≤ k by positivity])
      have hn15_310 : (n : ℝ) ^ (-(15 * (k : ℝ))) ≤ (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [show (0 : ℝ) ≤ k by positivity])
      calc prob D (fun z ↦ t < |signSum z|)
          ≤ prob D (fun z ↦ t ≤ |signSum z|) := hle_ge
        _ ≤ prob U' (fun z ↦ t ≤ |signSum z|) + 2 * tvDist D U' := by
            linarith [(abs_le.mp htv_prob).2]
        _ ≤ Real.sqrt 2 * (10 * (k : ℝ)) ^ (5 * k) * (n : ℝ) ^ (-(k : ℝ)) +
              2 * (27 ^ (5 * k) * (n : ℝ) ^ (-(15 * (k : ℝ)))) :=
            add_le_add hprob_U' (by linarith)
        _ ≤ (Real.sqrt 2 * (10 * (k : ℝ)) ^ (5 * k) + 2 * 27 ^ (5 * k)) *
              (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hnk_310 (by positivity : 0 ≤
              Real.sqrt 2 * (10 * (k : ℝ)) ^ (5 * k))
            have h2 := mul_le_mul_of_nonneg_left hn15_310 (by positivity : 0 ≤
              2 * (27 : ℝ) ^ (5 * k))
            linarith
        _ = (B₀ / 2) * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by dsimp only [B₀]; ring_nf
    have hswap : expect (xorPMF D_sym D) f - expect (uniformPMF n) f =
        ∑ z : Fin n → Bool, (D z).toReal *
          (expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f) := by
      have hcomm : expect (xorPMF D_sym D) f =
          ∑ z : Fin n → Bool, (D z).toReal * expect D_sym (fun x ↦ f (z + x)) := by
        rw [expect_xorPMF, expect_eq_sum]
        simp_rw [expect_eq_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun z _ ↦ sum_congr rfl fun x _ ↦ ?_
        rw [add_comm x z]; ring
      rw [hcomm]
      conv_lhs => arg 2; rw [← expect_const D (expect (uniformPMF n) f), expect_eq_sum]
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun z _ ↦ by ring
    rw [hswap]
    calc |∑ z : Fin n → Bool, (D z).toReal *
          (expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f)|
        ≤ ∑ z : Fin n → Bool, (D z).toReal *
            |expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun z _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ z : Fin n → Bool, (D z).toReal *
            (C₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) +
              if t < |signSum z| then 2 else 0) := by
          refine sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          by_cases hz : |signSum z| ≤ t
          · simp only [not_lt.mpr hz, ↓reduceIte, add_zero]
            exact hthm32 n hn D_sym hDsym hD_bias z hz f hf hf1
          · simp only [not_le.mp hz, ↓reduceIte]
            have h1 : |expect D_sym (fun x ↦ f (z + x))| ≤ 1 :=
              abs_expect_le_one D_sym fun x ↦ hf1 _
            have h2 : |expect (uniformPMF n) f| ≤ 1 := abs_expect_le_one (uniformPMF n) hf1
            have h3 : |expect D_sym (fun x ↦ f (z + x)) - expect (uniformPMF n) f| ≤ 2 := by
              linarith [(abs_sub _ _).trans (add_le_add h1 h2)]
            linarith [show (0 : ℝ) ≤ C₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) by positivity]
      _ = C₁ * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) + 2 * prob D (fun z ↦ t < |signSum z|) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_pmf_toReal, one_mul]
          congr 1
          rw [prob_eq_expect, expect_eq_sum, Finset.mul_sum]
          refine sum_congr rfl fun z _ ↦ by split_ifs <;> ring
      _ ≤ (C₁ + B₀) * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by linarith
      _ ≤ C * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- **Theorem 13**: for every $k \ge 1$, the XOR of two independent symmetric $n^{-20k}$-biased
distributions fools every bounded function $f : \{-1, 1\}^n \to [-1, 1]$ up to
$O_k(n^{-3k/10})$. -/
theorem xor_two_symmetric_smallBias_fools_all :
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      ∀ D₁ D₂ : PMF (Fin n → Bool), IsSymmetricDist D₁ → IsSymmetricDist D₂ →
      IsEpsBiased D₁ ((n : ℝ) ^ (-(20 * (k : ℝ)))) →
      IsEpsBiased D₂ ((n : ℝ) ^ (-(20 * (k : ℝ)))) →
      ∀ f : (Fin n → Bool) → ℝ, (∀ x, |f x| ≤ 1) →
      |expect (xorPMF D₁ D₂) f - expect (uniformPMF n) f| ≤
        C * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
  intro k hk1
  obtain ⟨C, hC_pos, hcor33⟩ := xor_symmetric_smallBias_fools_symmetric k hk1
  refine ⟨C, hC_pos, fun n hn D₁ D₂ hD₁sym hD₂sym hD₁bias hD₂bias f hf1 ↦ ?_⟩
  let D : PMF (Fin n → Bool) := xorPMF D₁ D₂
  have hDsym : IsSymmetricDist D := isSymmetricDist_xorPMF hD₁sym hD₂sym
  let sgn : ℕ → ℝ := fun w ↦
    if prob (uniformPMF n) (fun y ↦ hammingWeight y = w) ≤
      prob D (fun y ↦ hammingWeight y = w) then 1 else -1
  let g : (Fin n → Bool) → ℝ := fun x ↦ sgn (hammingWeight x)
  have hg_sym : BooleanFunction.IsSymmetric g := fun σ x ↦ by
    have hwt : hammingWeight (x ∘ σ) = hammingWeight x := by
      rw [hammingWeight_eq, hammingWeight_eq]
      refine Finset.card_bij (fun i _ ↦ σ i)
        (fun i hi ↦ by simpa using hi)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j, by simpa using hj, σ.apply_symm_apply j⟩)
    simp only [g, hwt]
  have hg1 : ∀ x, |g x| ≤ 1 := fun x ↦ by
    dsimp only [g, sgn]; split_ifs <;> norm_num
  have hmaps : ∀ x ∈ (univ : Finset (Fin n → Bool)), hammingWeight x ∈ range (n + 1) := by
    intro x _; rw [mem_range, hammingWeight_eq]
    have hle : (univ.filter fun i : Fin n ↦ x i = true).card ≤ n := by
      simpa [Fintype.card_fin] using card_le_univ (univ.filter fun i ↦ x i = true)
    omega
  have hprob_wt (μ : PMF (Fin n → Bool)) (w : ℕ) :
      ∑ x ∈ univ.filter (fun x : Fin n → Bool ↦ hammingWeight x = w), (μ x).toReal =
        prob μ (fun x ↦ hammingWeight x = w) := by
    rw [prob_eq_expect, expect_eq_sum]
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  have hexp_eq : expect D g - expect (uniformPMF n) g =
      ∑ w ∈ range (n + 1),
        |prob D (fun x ↦ hammingWeight x = w) -
          prob (uniformPMF n) (fun x ↦ hammingWeight x = w)| := by
    rw [expect_eq_sum, expect_eq_sum, ← Finset.sum_sub_distrib]
    have hrew : ∑ x : Fin n → Bool, ((D x).toReal * g x - (uniformPMF n x).toReal * g x) =
        ∑ x : Fin n → Bool, ((D x).toReal - (uniformPMF n x).toReal) * sgn (hammingWeight x) :=
      sum_congr rfl fun x _ ↦ by dsimp only [g]; ring
    rw [hrew, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun w _ ↦ ?_
    rw [sum_congr rfl (fun x hx ↦ by rw [(mem_filter.mp hx).2]), ← Finset.sum_mul,
      Finset.sum_sub_distrib, hprob_wt D w, hprob_wt (uniformPMF n) w]
    dsimp only [sgn]
    split_ifs with h
    · rw [mul_one, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [mul_neg_one, abs_of_neg (sub_neg.mpr (not_le.mp h))]
  have htv_eq : 2 * tvDist D (uniformPMF n) = |expect D g - expect (uniformPMF n) g| := by
    rw [tvDist_eq_weight_tvDist_of_isSymmetric hDsym, ← hexp_eq, abs_of_nonneg]
    · ring
    · rw [hexp_eq]; exact sum_nonneg fun _ _ ↦ abs_nonneg _
  have htv_bound : 2 * tvDist D (uniformPMF n) ≤ C * (n : ℝ) ^ (-(3 / 10 : ℝ) * (k : ℝ)) := by
    rw [htv_eq]
    exact hcor33 n hn D₁ D₂ hD₁sym hD₁bias hD₂bias g hg_sym hg1
  exact (abs_expect_sub_le_two_mul_tvDist D (uniformPMF n) hf1).trans htv_bound

end Papers.lipics_ccc_2024_18
