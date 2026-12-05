module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Metsch, "On the treewidth of
   generalized q-Kneser graphs", arXiv:2405.11584 (v1), https://arxiv.org/abs/2405.11584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11584.Basic
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.Analysis.Real.Sqrt

import Papers.arxiv_2405_11584.GaussianEstimates
import Papers.arxiv_2405_11584.ParabolicEstimates
import Papers.arxiv_2405_11584.SeparatorCounting
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import Mathlib.Data.Int.Interval

/-!
# Threshold Dichotomy for Generalized $q$-Kneser Graph Treewidth

Formalizes the threshold dichotomy from Section 3 of Klaus Metsch, "On the treewidth of
generalized $q$-Kneser graphs" (`arXiv:2405.11584v1`), under standard Lean axioms:

1. **Numerical threshold inequality**: establishes
   $q^{-\epsilon(q) - 3/4} (1 + 2/q + 2/q^3) < (q + 1) q^3 / (2 (q + \beta(q))^4)$ for all
   integers $q \ge 2$.
2. **Parabolic reduction**: combines the separator double-counting sum bound from
   `SeparatorCounting` with the two-sided Gaussian $q$-binomial estimates from `GaussianEstimates`
   to produce a lower bound on a parabolic exponential sum.
3. **Threshold dichotomy (`exists_le_epsQ_or_le_sqrt_of_treewidth_ne`)**: applies the parabolic
   sum upper bounds from `ParabolicEstimates` to deduce that if
   $\mathrm{tw}(K_q(V, k, t)) \ne \binom{\dim_F V}{k}_q - \binom{\dim_F V - t}{k - t}_q - 1$,
   then either $t \le \epsilon(q)$ and $\dim_F V \le 3k - 2t + \epsilon(q)$, or $t > \epsilon(q)$
   and $\dim_F V \le 3k - t + 1 - 2\sqrt{t - \epsilon(q)}$.

## Main declarations

* `Papers.«arxiv-2405.11584».exists_le_epsQ_or_le_sqrt_of_treewidth_ne`: Section 3 main dichotomy.

## Source correspondence

* Section 3 (A lower bound for the treewidth):
  - Theorem `\ref{mainwork}`: `exists_le_epsQ_or_le_sqrt_of_treewidth_ne`.
-/

public section

namespace Papers.arxiv_2405_11584

/-! ### 1. Numerical Threshold Inequality -/

section NumericalBound

private lemma rpow_neg_sub_three_quarters_pow_four {q c : ℕ} (hq : 0 < (q : ℝ)) :
    ((q : ℝ) ^ (-(c : ℝ) - 3 / 4)) ^ 4 = ((q : ℝ) ^ (4 * c + 3))⁻¹ := by
  rw [← Real.rpow_natCast ((q : ℝ) ^ (-(c : ℝ) - 3 / 4)) 4, ← Real.rpow_mul hq.le]
  have hexp : (-(c : ℝ) - 3 / 4) * (4 : ℕ) = -((4 * c + 3 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_neg hq.le, Real.rpow_natCast]

private lemma epsQ_rpow_mul_lt_ratio_of_le_eight {q : ℕ} (hq2 : 2 ≤ q) (hq8 : q ≤ 8) :
    (q : ℝ) ^ (-(epsQ q : ℝ) - 3 / 4) * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) <
      ((q : ℝ) + 1) * (q : ℝ) ^ 3 / (2 * ((q : ℝ) + (betaQ q : ℝ)) ^ 4) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hcases : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [epsQ_two, betaQ_two]
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0), mul_pow,
      rpow_neg_sub_three_quarters_pow_four (by norm_num)]
    norm_num
  · rw [epsQ_three, betaQ_three]
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0), mul_pow,
      rpow_neg_sub_three_quarters_pow_four (by norm_num)]
    norm_num
  · rw [epsQ_four, betaQ_of_four_le (by omega)]
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0), mul_pow,
      rpow_neg_sub_three_quarters_pow_four (by norm_num)]
    norm_num
  · rw [epsQ_of_five_le_of_le_eight (by omega) (by omega), betaQ_of_four_le (by omega)]
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0), mul_pow,
      rpow_neg_sub_three_quarters_pow_four (by norm_num)]
    norm_num
  · rw [epsQ_of_five_le_of_le_eight (by omega) (by omega), betaQ_of_four_le (by omega)]
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0), mul_pow,
      rpow_neg_sub_three_quarters_pow_four (by norm_num)]
    norm_num
  · rw [epsQ_of_five_le_of_le_eight (by omega) (by omega), betaQ_of_four_le (by omega)]
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0), mul_pow,
      rpow_neg_sub_three_quarters_pow_four (by norm_num)]
    norm_num
  · rw [epsQ_of_five_le_of_le_eight (by omega) (by omega), betaQ_of_four_le (by omega)]
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0), mul_pow,
      rpow_neg_sub_three_quarters_pow_four (by norm_num)]
    norm_num

private lemma epsQ_rpow_mul_lt_ratio_of_nine_le {q : ℕ} (hq9 : 9 ≤ q) :
    (q : ℝ) ^ (-(epsQ q : ℝ) - 3 / 4) * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) <
      ((q : ℝ) + 1) * (q : ℝ) ^ 3 / (2 * ((q : ℝ) + (betaQ q : ℝ)) ^ 4) := by
  rw [epsQ_of_nine_le hq9, betaQ_of_four_le (by omega)]
  simp only [Nat.cast_zero, neg_zero, zero_sub, Nat.cast_ofNat]
  have hq9R : (9 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq9
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hpow_le : (q : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (9 : ℝ) ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hq9R (by norm_num)
  have hfac_le : 1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3 ≤ 1 + 2 / (9 : ℝ) + 2 / (9 : ℝ) ^ 3 := by
    have h1 : 2 / (q : ℝ) ≤ 2 / (9 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq9R
    have hpow3 : (9 : ℝ) ^ 3 ≤ (q : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hq9R 3
    have h2 : 2 / (q : ℝ) ^ 3 ≤ 2 / (9 : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow3
    linarith
  have hlhs_le :
      (q : ℝ) ^ (-(3 / 4 : ℝ)) * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) ≤
        (9 : ℝ) ^ (-(3 / 4 : ℝ)) * (1 + 2 / (9 : ℝ) + 2 / (9 : ℝ) ^ 3) :=
    mul_le_mul hpow_le hfac_le (by positivity) (by positivity)
  have hconst_lt :
      (9 : ℝ) ^ (-(3 / 4 : ℝ)) * (1 + 2 / (9 : ℝ) + 2 / (9 : ℝ) ^ 3) < 3645 / 14641 := by
    rw [← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0), mul_pow]
    have h9_4 : ((9 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 = ((9 : ℝ) ^ 3)⁻¹ := by
      simpa using rpow_neg_sub_three_quarters_pow_four (q := 9) (c := 0) (by norm_num)
    rw [h9_4]
    norm_num
  have hrhs_le :
      (3645 : ℝ) / 14641 ≤ ((q : ℝ) + 1) * (q : ℝ) ^ 3 / (2 * ((q : ℝ) + 2) ^ 4) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    let u : ℝ := (q : ℝ) - 9
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have hq_eq : (q : ℝ) = u + 9 := by dsimp [u]; ring
    rw [hq_eq]
    have hdiff :
        14641 * ((u + 9 + 1) * (u + 9) ^ 3) - 3645 * (2 * (u + 9 + 2) ^ 4) =
          7351 * u ^ 4 + 220957 * u ^ 3 + 2218293 * u ^ 2 + 7438959 * u := by
      ring
    have hnn : 0 ≤ 7351 * u ^ 4 + 220957 * u ^ 3 + 2218293 * u ^ 2 + 7438959 * u := by
      positivity
    linarith
  exact (hlhs_le.trans_lt hconst_lt).trans_le hrhs_le

private lemma epsQ_rpow_mul_lt_ratio {q : ℕ} (hq : 2 ≤ q) :
    (q : ℝ) ^ (-(epsQ q : ℝ) - 3 / 4) * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) <
      ((q : ℝ) + 1) * (q : ℝ) ^ 3 / (2 * ((q : ℝ) + (betaQ q : ℝ)) ^ 4) := by
  rcases le_or_gt q 8 with hq8 | hq9
  · exact epsQ_rpow_mul_lt_ratio_of_le_eight hq hq8
  · exact epsQ_rpow_mul_lt_ratio_of_nine_le hq9

end NumericalBound

/-! ### 2. Parabolic Inequality Reduction -/

section ParabolicReduction

private lemma parabola_ineq_of_tw_ne
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k t : ℕ} (ht : 1 ≤ t) (htk : t < k) (hkV : 2 * k ≤ Module.finrank F V)
    (hne : (qKneserGraph F V k t).treewidth ≠
      qBinom (Nat.card F) (Module.finrank F V) k -
        qBinom (Nat.card F) (Module.finrank F V - t) (k - t) - 1) :
    (Nat.card F : ℝ) ^ (-(epsQ (Nat.card F) : ℝ) - 3 / 4) *
        (1 + 2 / (Nat.card F : ℝ) + 2 / (Nat.card F : ℝ) ^ 3) <
      ∑ i ∈ Finset.Icc ((2 * t - k : ℕ) : ℤ) ((t - 1 : ℕ) : ℤ),
        (Nat.card F : ℝ) ^ (-(i : ℝ) ^ 2 +
          (((Module.finrank F V : ℤ) - 3 * k + 3 * t - 1 : ℤ) : ℝ) * (i : ℝ) +
          (t : ℝ) * (3 * (k : ℝ) - 2 * t - Module.finrank F V)) := by
  let q := Nat.card F
  let n := Module.finrank F V
  have hq2 : 2 ≤ q := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1_le : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  obtain ⟨s, hs_lt, hsum_lt⟩ := exists_subspace_pair_sum_bound (F := F) (V := V) ht htk hkV hne
  have hk_lt_n : k < n := by omega
  have hkt_pos : 0 < k - t := by omega
  have hkt_lt_nt : k - t < n - t := by omega
  have hlhs_qbinom := qBinom_ge_mul_pow (n := n - t) (k := k - t) (q := q) hkt_pos hkt_lt_nt hq2
  have hlhs_exp :
      ((k - t : ℕ) : ℤ) * (((n - t : ℕ) : ℤ) - (k - t : ℕ)) - 1 =
        ((n : ℤ) - k) * ((k : ℤ) - t) - 1 := by
    zify [htk.le, (by omega : t ≤ n)]
    ring
  rw [hlhs_exp] at hlhs_qbinom
  let C0 : ℤ := ((n : ℤ) - k) * ((k : ℤ) - t)
  have hlhs_gt :
      ((q + 1 : ℕ) : ℝ) * (q : ℝ) ^ (C0 - 1) / 2 <
        ∑ i ∈ Finset.Icc (2 * t - k) s,
          qBinom (q : ℝ) s i * qBinom (q : ℝ) (k - i) (t - i) ^ 2 *
            qBinom (q : ℝ) (n - (2 * t - i)) (k - (2 * t - i)) := by
    have hdiv : ((q + 1 : ℕ) : ℝ) * (q : ℝ) ^ (C0 - 1) / 2 ≤
        qBinom (q : ℝ) (n - t) (k - t) / 2 :=
      div_le_div_of_nonneg_right hlhs_qbinom (by norm_num)
    exact hdiv.trans_lt hsum_lt
  let B : ℝ := ((q + betaQ q : ℕ) : ℝ)
  have hB_pos : 0 < B := by
    dsimp [B]
    exact_mod_cast (by omega : 0 < q + betaQ q)
  have hterm_le : ∀ i ∈ Finset.Icc (2 * t - k) s,
      qBinom (q : ℝ) s i * qBinom (q : ℝ) (k - i) (t - i) ^ 2 *
          qBinom (q : ℝ) (n - (2 * t - i)) (k - (2 * t - i)) ≤
        B ^ 4 * (q : ℝ) ^ (C0 - 4) *
          (q : ℝ) ^ (((t : ℤ) - i) * ((i : ℤ) + 3 * k - 2 * t - n) - i) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have his : i ≤ s := hi.2
    have h2ti : 2 * t - k ≤ i := hi.1
    have hit : i ≤ t := his.trans hs_lt.le
    have hik : i ≤ k := hit.trans htk.le
    have hi2t : i ≤ 2 * t := by omega
    have h2tik : 2 * t - i ≤ k := by omega
    have h2tin : 2 * t - i ≤ n := by omega
    have h1 := qBinom_le_add_betaQ_mul_pow (n := s) (k := i) (q := q) his hq2
    have h1_exp : ((i : ℤ) * ((s : ℤ) - i)) - 1 ≤ (i : ℤ) * ((t : ℤ) - 1 - i) - 1 := by
      have hst1 : (s : ℤ) ≤ (t : ℤ) - 1 := by omega
      nlinarith
    have h1' : qBinom (q : ℝ) s i ≤ B * (q : ℝ) ^ ((i : ℤ) * ((t : ℤ) - 1 - i) - 1) :=
      h1.trans (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hq1_le h1_exp) hB_pos.le)
    have h2_base := qBinom_le_add_betaQ_mul_pow (n := k - i) (k := t - i) (q := q) (by omega) hq2
    have h2_exp :
        ((t - i : ℕ) : ℤ) * (((k - i : ℕ) : ℤ) - (t - i : ℕ)) - 1 =
          ((t : ℤ) - i) * ((k : ℤ) - t) - 1 := by
      zify [hit, hik]
      ring
    rw [h2_exp] at h2_base
    have h2_sq :
        qBinom (q : ℝ) (k - i) (t - i) ^ 2 ≤
          (B * (q : ℝ) ^ (((t : ℤ) - i) * ((k : ℤ) - t) - 1)) ^ 2 :=
      pow_le_pow_left₀ (qBinom_nonneg hq_pos.le (k - i) (t - i)) h2_base 2
    have h2' :
        qBinom (q : ℝ) (k - i) (t - i) ^ 2 ≤
          B ^ 2 * (q : ℝ) ^ (2 * (((t : ℤ) - i) * ((k : ℤ) - t) - 1)) := by
      refine h2_sq.trans_eq ?_
      rw [mul_pow, ← zpow_natCast ((q : ℝ) ^ _) 2, ← zpow_mul, mul_comm _ ((2 : ℕ) : ℤ)]
      rfl
    have h3 := qBinom_le_add_betaQ_mul_pow
      (n := n - (2 * t - i)) (k := k - (2 * t - i)) (q := q) (by omega) hq2
    have h3_exp :
        ((k - (2 * t - i) : ℕ) : ℤ) * (((n - (2 * t - i) : ℕ) : ℤ) - (k - (2 * t - i) : ℕ)) - 1 =
          ((k : ℤ) - 2 * t + i) * ((n : ℤ) - k) - 1 := by
      zify [hi2t, h2tik, h2tin]
      ring
    rw [h3_exp] at h3
    have hprod12 :
        qBinom (q : ℝ) s i * qBinom (q : ℝ) (k - i) (t - i) ^ 2 ≤
          (B * (q : ℝ) ^ ((i : ℤ) * ((t : ℤ) - 1 - i) - 1)) *
            (B ^ 2 * (q : ℝ) ^ (2 * (((t : ℤ) - i) * ((k : ℤ) - t) - 1))) :=
      mul_le_mul h1' h2' (sq_nonneg _) (by positivity)
    have hprod123 :
        qBinom (q : ℝ) s i * qBinom (q : ℝ) (k - i) (t - i) ^ 2 *
            qBinom (q : ℝ) (n - (2 * t - i)) (k - (2 * t - i)) ≤
          ((B * (q : ℝ) ^ ((i : ℤ) * ((t : ℤ) - 1 - i) - 1)) *
            (B ^ 2 * (q : ℝ) ^ (2 * (((t : ℤ) - i) * ((k : ℤ) - t) - 1)))) *
              (B * (q : ℝ) ^ (((k : ℤ) - 2 * t + i) * ((n : ℤ) - k) - 1)) :=
      mul_le_mul hprod12 h3 (qBinom_nonneg hq_pos.le _ _) (by positivity)
    refine hprod123.trans_eq ?_
    have hexp_sum :
        ((i : ℤ) * ((t : ℤ) - 1 - i) - 1) +
          (2 * (((t : ℤ) - i) * ((k : ℤ) - t) - 1)) +
          (((k : ℤ) - 2 * t + i) * ((n : ℤ) - k) - 1) =
          (C0 - 4) + (((t : ℤ) - i) * ((i : ℤ) + 3 * k - 2 * t - n) - i) := by
      dsimp [C0]
      ring
    calc ((B * (q : ℝ) ^ ((i : ℤ) * ((t : ℤ) - 1 - i) - 1)) *
            (B ^ 2 * (q : ℝ) ^ (2 * (((t : ℤ) - i) * ((k : ℤ) - t) - 1)))) *
            (B * (q : ℝ) ^ (((k : ℤ) - 2 * t + i) * ((n : ℤ) - k) - 1))
        = B ^ 4 * ((q : ℝ) ^ ((i : ℤ) * ((t : ℤ) - 1 - i) - 1) *
            (q : ℝ) ^ (2 * (((t : ℤ) - i) * ((k : ℤ) - t) - 1)) *
            (q : ℝ) ^ (((k : ℤ) - 2 * t + i) * ((n : ℤ) - k) - 1)) := by ring
      _ = B ^ 4 * (q : ℝ) ^ ((C0 - 4) +
            (((t : ℤ) - i) * ((i : ℤ) + 3 * k - 2 * t - n) - i)) := by
            rw [← zpow_add₀ hq_pos.ne', ← zpow_add₀ hq_pos.ne', hexp_sum]
      _ = B ^ 4 * (q : ℝ) ^ (C0 - 4) *
            (q : ℝ) ^ (((t : ℤ) - i) * ((i : ℤ) + 3 * k - 2 * t - n) - i) := by
            rw [zpow_add₀ hq_pos.ne']
            ring
  have hsum_le_nat :
      ∑ i ∈ Finset.Icc (2 * t - k) s,
          qBinom (q : ℝ) s i * qBinom (q : ℝ) (k - i) (t - i) ^ 2 *
            qBinom (q : ℝ) (n - (2 * t - i)) (k - (2 * t - i)) ≤
        B ^ 4 * (q : ℝ) ^ (C0 - 4) *
          ∑ i ∈ Finset.Icc (2 * t - k) (t - 1),
            (q : ℝ) ^ (((t : ℤ) - i) * ((i : ℤ) + 3 * k - 2 * t - n) - i) := by
    have h1 := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum] at h1
    have hsub : Finset.Icc (2 * t - k) s ⊆ Finset.Icc (2 * t - k) (t - 1) := by
      intro x hx
      rw [Finset.mem_Icc] at hx ⊢
      exact ⟨hx.1, by omega⟩
    have h2 :
        ∑ i ∈ Finset.Icc (2 * t - k) s,
            (q : ℝ) ^ (((t : ℤ) - i) * ((i : ℤ) + 3 * k - 2 * t - n) - i) ≤
          ∑ i ∈ Finset.Icc (2 * t - k) (t - 1),
            (q : ℝ) ^ (((t : ℤ) - i) * ((i : ℤ) + 3 * k - 2 * t - n) - i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ zpow_nonneg hq_pos.le _
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hpow_C0 : (q : ℝ) ^ (C0 - 1) = (q : ℝ) ^ (C0 - 4) * (q : ℝ) ^ (3 : ℤ) := by
    rw [← zpow_add₀ hq_pos.ne']
    congr 1
    ring
  have hden_pos : 0 < B ^ 4 * (q : ℝ) ^ (C0 - 4) := mul_pos (pow_pos hB_pos 4) (zpow_pos hq_pos _)
  have hratio_lt :
      ((q : ℝ) + 1) * (q : ℝ) ^ 3 / (2 * ((q : ℝ) + (betaQ q : ℝ)) ^ 4) <
        ∑ i ∈ Finset.Icc (2 * t - k) (t - 1),
          (q : ℝ) ^ (((t : ℤ) - i) * ((i : ℤ) + 3 * k - 2 * t - n) - i) := by
    have hlt := hlhs_gt.trans_le hsum_le_nat
    rw [hpow_C0] at hlt
    have heq_lhs :
        ((q + 1 : ℕ) : ℝ) * ((q : ℝ) ^ (C0 - 4) * (q : ℝ) ^ (3 : ℤ)) / 2 =
          (B ^ 4 * (q : ℝ) ^ (C0 - 4)) *
            (((q : ℝ) + 1) * (q : ℝ) ^ 3 / (2 * ((q : ℝ) + (betaQ q : ℝ)) ^ 4)) := by
      dsimp [B]
      push_cast
      field_simp [hB_pos.ne']
    rw [heq_lhs] at hlt
    exact lt_of_mul_lt_mul_left hlt hden_pos.le
  have hsum_cast :
      ∑ i ∈ Finset.Icc (2 * t - k) (t - 1),
          (q : ℝ) ^ (((t : ℤ) - i) * ((i : ℤ) + 3 * k - 2 * t - n) - i) =
        ∑ z ∈ Finset.Icc ((2 * t - k : ℕ) : ℤ) ((t - 1 : ℕ) : ℤ),
          (q : ℝ) ^ (-(z : ℝ) ^ 2 + (((n : ℤ) - 3 * k + 3 * t - 1 : ℤ) : ℝ) * (z : ℝ) +
            (t : ℝ) * (3 * (k : ℝ) - 2 * t - n)) := by
    refine Finset.sum_bij (fun i _ ↦ (i : ℤ)) (fun i hi ↦ ?_)
      (fun _ _ _ _ h ↦ Nat.cast_injective h) (fun z hz ↦ ?_) (fun i _ ↦ ?_)
    · rw [Finset.mem_Icc] at hi ⊢
      exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
    · rw [Finset.mem_Icc] at hz
      refine ⟨z.toNat, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      omega
    · rw [← Real.rpow_intCast]
      congr 1
      push_cast
      ring
  rw [← hsum_cast]
  exact (epsQ_rpow_mul_lt_ratio hq2).trans hratio_lt

end ParabolicReduction

/-! ### 3. Main Dichotomy -/

section Dichotomy

private lemma int_sub_lt_sq_sub_four_mul_imp {m : ℤ} {t eps : ℕ}
    (hlt : -4 * (eps : ℝ) - 3 < (m : ℝ) ^ 2 - 4 * (t : ℝ)) :
    -4 * (eps : ℤ) ≤ m ^ 2 - 4 * (t : ℤ) := by
  have hlt_int : -4 * (eps : ℤ) - 3 < m ^ 2 - 4 * (t : ℤ) := by exact_mod_cast hlt
  have hle_int : -2 ≤ m ^ 2 - 4 * (t : ℤ) + 4 * (eps : ℤ) := by omega
  rcases Int.even_or_odd' m with ⟨r, rfl | rfl⟩
  · have heq : (2 * r) ^ 2 - 4 * (t : ℤ) + 4 * (eps : ℤ) = 4 * (r ^ 2 - t + eps) := by ring
    omega
  · have heq :
        (2 * r + 1) ^ 2 - 4 * (t : ℤ) + 4 * (eps : ℤ) =
          4 * (r ^ 2 + r - t + eps) + 1 := by ring
    omega

/-- **Threshold dichotomy for $q$-Kneser treewidth**: for a generalized $q$-Kneser graph
$K_q(V, k, t)$ with $k > t \ge 1$ and $\dim_F V \ge 2k$, if
$\mathrm{tw}(K_q(V, k, t)) \neq \binom{\dim_F V}{k}_q - \binom{\dim_F V - t}{k - t}_q - 1$, then
either $t \le \epsilon(q)$ and $\dim_F V \le 3k - 2t + \epsilon(q)$, or $t > \epsilon(q)$ and
$\dim_F V \le 3k - t + 1 - 2\sqrt{t - \epsilon(q)}$. -/
theorem exists_le_epsQ_or_le_sqrt_of_treewidth_ne
    {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k t : ℕ} (ht : 1 ≤ t) (htk : t < k) (hkV : 2 * k ≤ Module.finrank F V)
    (hne : (qKneserGraph F V k t).treewidth ≠
      qBinom (Nat.card F) (Module.finrank F V) k -
        qBinom (Nat.card F) (Module.finrank F V - t) (k - t) - 1) :
    (t ≤ epsQ (Nat.card F) ∧ Module.finrank F V ≤ 3 * k - 2 * t + epsQ (Nat.card F)) ∨
      (epsQ (Nat.card F) < t ∧
        (Module.finrank F V : ℝ) ≤
          (3 : ℝ) * k - t + 1 - 2 * Real.sqrt ((t : ℝ) - epsQ (Nat.card F))) := by
  let q := Nat.card F
  let n := Module.finrank F V
  have hq2 : 2 ≤ q := Nat.lt_iff_add_one_le.mp Finite.one_lt_card
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hpara := parabola_ineq_of_tw_ne (F := F) (V := V) ht htk hkV hne
  let b : ℝ := (((n : ℤ) - 3 * k + 3 * t - 1 : ℤ) : ℝ)
  let c : ℝ := (t : ℝ) * (3 * (k : ℝ) - 2 * t - n)
  have hfac_lt : 1 + 1 / (q : ℝ) + 1 / (q : ℝ) ^ 3 < 1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3 := by
    have hq_pos : (0 : ℝ) < q := zero_lt_one.trans hq1
    have h1 : 1 / (q : ℝ) < 2 / (q : ℝ) := div_lt_div_of_pos_right (by norm_num) hq_pos
    have h2 : 1 / (q : ℝ) ^ 3 < 2 / (q : ℝ) ^ 3 :=
      div_lt_div_of_pos_right (by norm_num) (pow_pos hq_pos 3)
    linarith
  have hfac_pos : 0 < 1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3 := by positivity
  rcases le_or_gt (3 * k - t - 1) n with hn1 | hn2
  · have hhi : (((t - 1 : ℕ) : ℤ) : ℝ) ≤ b / 2 := by
      dsimp [b]
      push_cast
      have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        rw [Nat.cast_sub ht, Nat.cast_one]
      rw [ht1]
      have hn1_real : 3 * (k : ℝ) - t - 1 ≤ n := by
        have ht3k : t ≤ 3 * k := by omega
        have h3kt1 : 1 ≤ 3 * k - t := by omega
        have hcast : ((3 * k - t - 1 : ℕ) : ℝ) = 3 * (k : ℝ) - t - 1 := by
          zify [ht3k, h3kt1]
        rw [← hcast]
        exact_mod_cast hn1
      linarith
    have hsum_lt := sum_Icc_pow_quad_lt_of_le_vertex hq2
      (lo := ((2 * t - k : ℕ) : ℤ)) (hi := ((t - 1 : ℕ) : ℤ)) (b := b) (c := c) hhi
    have hpow_lt :
        (q : ℝ) ^ (-(epsQ q : ℝ) - 3 / 4) * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) <
          (q : ℝ) ^ (-(((t - 1 : ℕ) : ℤ) : ℝ) ^ 2 + b * ((t - 1 : ℕ) : ℤ) + c) *
            (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) := by
      have hr := hpara.trans hsum_lt
      have hle_mul := mul_le_mul_of_nonneg_left hfac_lt.le
        (Real.rpow_nonneg (zero_lt_one.trans hq1).le
          (-(((t - 1 : ℕ) : ℤ) : ℝ) ^ 2 + b * ((t - 1 : ℕ) : ℤ) + c))
      exact hr.trans_le hle_mul
    have hpow_lt' :
        (q : ℝ) ^ (-(epsQ q : ℝ) - 3 / 4) <
          (q : ℝ) ^ (-(((t - 1 : ℕ) : ℤ) : ℝ) ^ 2 + b * ((t - 1 : ℕ) : ℤ) + c) :=
      lt_of_mul_lt_mul_right hpow_lt hfac_pos.le
    have hexp_lt :
        -(epsQ q : ℝ) - 3 / 4 <
          -(((t - 1 : ℕ) : ℤ) : ℝ) ^ 2 + b * ((t - 1 : ℕ) : ℤ) + c :=
      (Real.rpow_lt_rpow_left_iff hq1).mp hpow_lt'
    have hft_eq :
        -(((t - 1 : ℕ) : ℤ) : ℝ) ^ 2 + b * ((t - 1 : ℕ) : ℤ) + c =
          ((3 * (k : ℤ) - 2 * t - n : ℤ) : ℝ) := by
      dsimp [b, c]
      have ht1 : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by
        rw [Nat.cast_sub ht, Nat.cast_one]
      push_cast [ht1]
      ring
    rw [hft_eq] at hexp_lt
    have hint_le : -(epsQ q : ℤ) ≤ 3 * (k : ℤ) - 2 * t - n := by
      have : -(epsQ q : ℤ) - 1 < 3 * (k : ℤ) - 2 * t - n := by
        have hltR : (((-(epsQ q : ℤ) - 1 : ℤ)) : ℝ) < ((3 * (k : ℤ) - 2 * t - n : ℤ) : ℝ) := by
          push_cast at hexp_lt ⊢
          linarith
        exact_mod_cast hltR
      omega
    have hn_le : n ≤ 3 * k - 2 * t + epsQ q := by
      zify [(by omega : 2 * t ≤ 3 * k)]
      omega
    have hteps1 : t ≤ epsQ q + 1 := by
      have h3kt1 : 3 * (k : ℤ) - t - 1 ≤ n := by
        have hle : 3 * k - t - 1 ≤ n := hn1
        zify [(by omega : t ≤ 3 * k), (by omega : 1 ≤ 3 * k - t)] at hle
        exact hle
      omega
    rcases le_or_gt t (epsQ q) with hle | hgt
    · exact Or.inl ⟨hle, hn_le⟩
    · have hteq : t = epsQ q + 1 := by omega
      right
      refine ⟨hgt, ?_⟩
      have hsqrt1 : Real.sqrt ((t : ℝ) - epsQ q) = 1 := by
        have hsub1 : (t : ℝ) - epsQ q = 1 := by
          exact_mod_cast (by omega : (t : ℤ) - epsQ q = 1)
        rw [hsub1, Real.sqrt_one]
      rw [hsqrt1]
      have hn_leR : (n : ℝ) ≤ 3 * (k : ℝ) - 2 * t + epsQ q := by
        have : (n : ℤ) ≤ 3 * (k : ℤ) - 2 * t + epsQ q := by omega
        exact_mod_cast this
      have hteqR : (t : ℝ) = (epsQ q : ℝ) + 1 := by exact_mod_cast hteq
      linarith
  · rcases le_or_gt t (epsQ q) with hle | hgt
    · left
      refine ⟨hle, ?_⟩
      have hlt : n < 3 * k - t - 1 := hn2
      have hle_n : (n : ℤ) ≤ 3 * k - t - 2 := by
        zify [(by omega : t ≤ 3 * k), (by omega : 1 ≤ 3 * k - t)] at hlt
        omega
      dsimp [q, n] at hle ⊢
      zify [(by omega : 2 * t ≤ 3 * k)]
      omega
    · right
      refine ⟨hgt, ?_⟩
      have hsum_lt := sum_Icc_pow_quad_lt_of_two_mul_vertex_eq_int hq2
        (lo := ((2 * t - k : ℕ) : ℤ)) (hi := ((t - 1 : ℕ) : ℤ)) (b := b) (c := c)
        ⟨(n : ℤ) - 3 * k + 3 * t - 1, rfl⟩
      have hpow_lt :
          (q : ℝ) ^ (-(epsQ q : ℝ) - 3 / 4) * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) <
            (q : ℝ) ^ ((b / 2) ^ 2 + c) * (1 + 2 / (q : ℝ) + 2 / (q : ℝ) ^ 3) :=
        hpara.trans hsum_lt
      have hpow_lt' :
          (q : ℝ) ^ (-(epsQ q : ℝ) - 3 / 4) < (q : ℝ) ^ ((b / 2) ^ 2 + c) :=
        lt_of_mul_lt_mul_right hpow_lt hfac_pos.le
      have hexp_lt : -(epsQ q : ℝ) - 3 / 4 < (b / 2) ^ 2 + c :=
        (Real.rpow_lt_rpow_left_iff hq1).mp hpow_lt'
      let m : ℤ := 3 * (k : ℤ) + 1 - t - n
      have hvertex_eq : (b / 2) ^ 2 + c = (1 / 4 : ℝ) * (m : ℝ) ^ 2 - (t : ℝ) := by
        dsimp [b, c, m]
        push_cast
        ring
      rw [hvertex_eq] at hexp_lt
      have h4_lt : -4 * (epsQ q : ℝ) - 3 < (m : ℝ) ^ 2 - 4 * (t : ℝ) := by linarith
      have h4_leZ : -4 * (epsQ q : ℤ) ≤ m ^ 2 - 4 * (t : ℤ) :=
        int_sub_lt_sq_sub_four_mul_imp h4_lt
      have h4_leR : 4 * ((t : ℝ) - epsQ q) ≤ (m : ℝ) ^ 2 := by
        have h4R : -4 * (epsQ q : ℝ) ≤ (m : ℝ) ^ 2 - 4 * (t : ℝ) := by exact_mod_cast h4_leZ
        linarith
      have hsqrt_le : Real.sqrt (4 * ((t : ℝ) - epsQ q)) ≤ (m : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨?_, h4_leR⟩
        have hm_pos : 0 < m := by
          have hn2Z : (n : ℤ) ≤ 3 * k - t - 2 := by
            have hlt : n < 3 * k - t - 1 := hn2
            zify [(by omega : t ≤ 3 * k), (by omega : 1 ≤ 3 * k - t)] at hlt
            omega
          dsimp [m]
          omega
        exact_mod_cast hm_pos.le
      have hsqrt_mul :
          Real.sqrt (4 * ((t : ℝ) - epsQ q)) = 2 * Real.sqrt ((t : ℝ) - epsQ q) := by
        rw [Real.sqrt_mul (by norm_num), (by norm_num : (4 : ℝ) = 2 ^ 2),
          Real.sqrt_sq (by norm_num)]
      rw [hsqrt_mul] at hsqrt_le
      have hm_eq : (m : ℝ) = (3 : ℝ) * k + 1 - t - n := by
        dsimp [m]
        push_cast
        ring
      rw [hm_eq] at hsqrt_le
      linarith

end Dichotomy

end Papers.arxiv_2405_11584
