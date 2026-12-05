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
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds

/-!
# Gaussian $q$-Binomial Estimates

Formalizes the quantitative two-sided Gaussian $q$-binomial bounds from Section 3 of Klaus Metsch,
"On the treewidth of generalized $q$-Kneser graphs" (`arXiv:2405.11584v1`), under standard Lean
axioms:

* For $0 < k < n$ and $q \ge 2$, $(q + 1) q^{k(n - k) - 1} \le \binom{n}{k}_q$
  (`qBinom_ge_mul_pow_nat`, `qBinom_ge_mul_pow`).
* For $0 \le k \le n$ and $q \ge 2$, $\binom{n}{k}_q \le (q + \beta(q)) q^{k(n - k) - 1}$
  (`qBinom_le_add_betaQ_mul_pow`).

## Main declarations

* `Papers.«arxiv-2405.11584».qBinom_ge_mul_pow_nat`, `Papers.«arxiv-2405.11584».qBinom_ge_mul_pow`,
  `Papers.«arxiv-2405.11584».qBinom_le_add_betaQ_mul_pow`: two-sided power bounds for Gaussian
  $q$-binomial coefficients.

## Source correspondence

* Section 3 (A lower bound for the treewidth):
  - Gaussian $q$-binomial bounds (`\label{guassestimate}`, `\label{boundsgauss_simple}`):
    `qBinom_ge_mul_pow_nat`, `qBinom_ge_mul_pow`, `qBinom_le_add_betaQ_mul_pow`.
-/

public section

namespace Papers.arxiv_2405_11584

section GaussianBinomialEstimates

private lemma qBinom_succ_succ_mul_pow_sub_one {q n k : ℕ} (hq : 1 ≤ q) (hkn : k ≤ n) :
    qBinom q (n + 1) (k + 1) * (q ^ (k + 1) - 1) = qBinom q n k * (q ^ (n + 1) - 1) := by
  rw [qBinom_succ_succ, add_mul, mul_assoc, qBinom_mul_pow_sub_one,
    mul_left_comm (q ^ (k + 1)), ← mul_add]
  congr 1
  have h1 : 1 ≤ q ^ (n - k) := Nat.one_le_pow (n - k) q hq
  have h2 : 1 ≤ q ^ (k + 1) := Nat.one_le_pow (k + 1) q hq
  have h3 : 1 ≤ q ^ (n + 1) := Nat.one_le_pow (n + 1) q hq
  zify [h1, h2, h3]
  rw [mul_sub, mul_one, ← pow_add, (by omega : k + 1 + (n - k) = n + 1)]
  ring

/-- Natural-number lower bound for Gaussian $q$-binomial coefficients: for integers
$0 < k < n$ and $q \ge 2$, $(q + 1) q^{k(n - k) - 1} \le \binom{n}{k}_q$. -/
theorem qBinom_ge_mul_pow_nat {n k q : ℕ} (hk0 : 0 < k) (hkn : k < n) (hq : 2 ≤ q) :
    (q + 1) * q ^ (k * (n - k) - 1) ≤ qBinom q n k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ]
      have hsub : 1 * (m + 2 - 1) - 1 = m := by omega
      rw [hsub]
      calc (q + 1) * q ^ m
          = q ^ m + q ^ (m + 1) := by ring
        _ ≤ (∑ i ∈ Finset.range m, q ^ i) + q ^ m + q ^ (m + 1) := by omega
    | succ m =>
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hm1 : 0 < m + 1 := Nat.succ_pos m
      have hmn' : m + 1 < n' := by omega
      have hle_n' : m + 1 ≤ n' := hmn'.le
      have hq1 : 1 ≤ q := by omega
      have hden_pos : 0 < q ^ (m + 2) - 1 := by
        have hlt : 1 < q ^ (m + 2) := one_lt_pow₀ (by omega : 1 < q) (by omega)
        omega
      have hstep : q ^ (n' - (m + 1)) * qBinom q n' (m + 1) ≤ qBinom q (n' + 1) (m + 2) := by
        apply Nat.le_of_mul_le_mul_right _ hden_pos
        rw [qBinom_succ_succ_mul_pow_sub_one hq1 hle_n', mul_assoc, mul_left_comm]
        refine Nat.mul_le_mul_left _ ?_
        have h1 : 1 ≤ q ^ (n' - (m + 1)) := Nat.one_le_pow _ _ hq1
        have h2 : 1 ≤ q ^ (m + 2) := Nat.one_le_pow _ _ hq1
        have h3 : 1 ≤ q ^ (n' + 1) := Nat.one_le_pow _ _ hq1
        have hexp : q ^ (n' - (m + 1)) * q ^ (m + 2) = q ^ (n' + 1) := by
          rw [← pow_add, (by omega : n' - (m + 1) + (m + 2) = n' + 1)]
        zify [h1, h2, h3]
        have hexpZ :
            ((q ^ (n' - (m + 1)) : ℕ) : ℤ) * ((q ^ (m + 2) : ℕ) : ℤ) =
              ((q ^ (n' + 1) : ℕ) : ℤ) := by
          exact_mod_cast hexp
        have hge1 : (1 : ℤ) ≤ ((q ^ (n' - (m + 1)) : ℕ) : ℤ) := by exact_mod_cast h1
        linarith
      have hprod_ge1 : 1 ≤ (m + 1) * (n' - (m + 1)) := Nat.mul_pos hm1 (by omega)
      have hprod_ge2 : 1 ≤ (m + 2) * (n' + 1 - (m + 2)) := Nat.mul_pos (by omega) (by omega)
      have hexp2 :
          n' - (m + 1) + ((m + 1) * (n' - (m + 1)) - 1) =
            (m + 2) * (n' + 1 - (m + 2)) - 1 := by
        zify [hle_n', (by omega : m + 2 ≤ n' + 1), hprod_ge1, hprod_ge2]
        ring
      calc (q + 1) * q ^ ((m + 2) * (n' + 1 - (m + 2)) - 1)
          = q ^ (n' - (m + 1)) * ((q + 1) * q ^ ((m + 1) * (n' - (m + 1)) - 1)) := by
            rw [← hexp2, pow_add]
            ring
        _ ≤ q ^ (n' - (m + 1)) * qBinom q n' (m + 1) :=
            Nat.mul_le_mul_left _ (ih hm1 hmn')
        _ ≤ qBinom q (n' + 1) (m + 2) := hstep

/-- Real-valued lower bound for Gaussian $q$-binomial coefficients: for integers
$0 < k < n$ and $q \ge 2$, $(q + 1) q^{k(n - k) - 1} \le \binom{n}{k}_q$ in $\mathbb{R}$. -/
theorem qBinom_ge_mul_pow {n k q : ℕ} (hk0 : 0 < k) (hkn : k < n) (hq : 2 ≤ q) :
    ((q + 1 : ℕ) : ℝ) * (q : ℝ) ^ (((k : ℤ) * ((n : ℤ) - k)) - 1) ≤ (qBinom q n k : ℝ) := by
  have h1 : 1 ≤ k * (n - k) := Nat.mul_pos hk0 (by omega)
  have hexp : (((k * (n - k) - 1 : ℕ) : ℤ)) = (k : ℤ) * ((n : ℤ) - k) - 1 := by
    zify [hkn.le, h1]
  have hreal : (((q + 1) * q ^ (k * (n - k) - 1) : ℕ) : ℝ) ≤ ((qBinom q n k : ℕ) : ℝ) :=
    Nat.cast_le.mpr (qBinom_ge_mul_pow_nat hk0 hkn hq)
  rw [Nat.cast_mul, Nat.cast_pow, qBinom_natCast] at hreal
  rw [← hexp, zpow_natCast]
  exact hreal

private lemma prod_div_pow_sub_one_le_of_base {q k₀ : ℕ} (hq : 3 ≤ q) (hk₀ : 1 ≤ k₀)
    (β : ℝ) (hβ0 : 0 ≤ β)
    (hquad : 0 ≤ β * (q : ℝ) ^ 2 - (2 * β + 1) * (q : ℝ))
    (hbase :
      ∏ i ∈ Finset.range k₀, ((q : ℝ) ^ (i + 1) / ((q : ℝ) ^ (i + 1) - 1)) ≤
        1 + β * ((q : ℝ) ^ (k₀ - 1) - 1) / ((q : ℝ) ^ k₀ - 1)) :
    ∀ {k : ℕ}, k₀ ≤ k →
      ∏ i ∈ Finset.range k, ((q : ℝ) ^ (i + 1) / ((q : ℝ) ^ (i + 1) - 1)) ≤
        1 + β / (q : ℝ) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans hq1
  have hinv : ∀ {k : ℕ}, k₀ ≤ k →
      ∏ i ∈ Finset.range k, ((q : ℝ) ^ (i + 1) / ((q : ℝ) ^ (i + 1) - 1)) ≤
        1 + β * ((q : ℝ) ^ (k - 1) - 1) / ((q : ℝ) ^ k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact hbase
    | succ k hk ih =>
      have hk1 : 1 ≤ k := hk₀.trans hk
      let X : ℝ := (q : ℝ) ^ (k - 1)
      have hX1 : 1 ≤ X := one_le_pow₀ hq1.le
      have hXpos : 0 < X := zero_lt_one.trans_le hX1
      have hqk : (q : ℝ) ^ k = (q : ℝ) * X := by
        rw [← pow_succ', Nat.sub_add_cancel hk1]
      have hqk1 : (q : ℝ) ^ (k + 1) = (q : ℝ) ^ 2 * X := by
        rw [pow_succ', hqk]
        ring
      have hden1 : 0 < (q : ℝ) * X - 1 := by nlinarith
      have hden2 : 0 < (q : ℝ) ^ 2 * X - 1 := by nlinarith
      have hden1' : X * (q : ℝ) - 1 ≠ 0 := by linarith
      have hden2' : X * (q : ℝ) ^ 2 - 1 ≠ 0 := by linarith
      have hfac_pos : 0 < (q : ℝ) ^ (k + 1) / ((q : ℝ) ^ (k + 1) - 1) := by
        rw [hqk1]
        exact div_pos (by positivity) hden2
      rw [Finset.prod_range_succ, Nat.add_sub_cancel]
      calc (∏ i ∈ Finset.range k, ((q : ℝ) ^ (i + 1) / ((q : ℝ) ^ (i + 1) - 1))) *
              ((q : ℝ) ^ (k + 1) / ((q : ℝ) ^ (k + 1) - 1))
          ≤ (1 + β * (X - 1) / ((q : ℝ) * X - 1)) *
              ((q : ℝ) ^ 2 * X / ((q : ℝ) ^ 2 * X - 1)) := by
            rw [← hqk, ← hqk1]
            exact mul_le_mul_of_nonneg_right ih hfac_pos.le
        _ = ((q : ℝ) * X - 1 + β * (X - 1)) * ((q : ℝ) ^ 2 * X) /
              (((q : ℝ) * X - 1) * ((q : ℝ) ^ 2 * X - 1)) := by
            field_simp [hden1.ne', hden2.ne', hden1', hden2']
        _ ≤ ((q : ℝ) ^ 2 * X - 1 + β * ((q : ℝ) * X - 1)) * ((q : ℝ) * X - 1) /
              (((q : ℝ) * X - 1) * ((q : ℝ) ^ 2 * X - 1)) := by
            refine div_le_div_of_nonneg_right ?_ (mul_pos hden1 hden2).le
            have hdiff :
                ((q : ℝ) ^ 2 * X - 1 + β * ((q : ℝ) * X - 1)) * ((q : ℝ) * X - 1) -
                  ((q : ℝ) * X - 1 + β * (X - 1)) * ((q : ℝ) ^ 2 * X) =
                  (β * (q : ℝ) ^ 2 - (2 * β + 1) * (q : ℝ)) * X + (β + 1) := by
              ring
            linarith [mul_nonneg hquad hXpos.le]
        _ = 1 + β * ((q : ℝ) ^ k - 1) / ((q : ℝ) ^ (k + 1) - 1) := by
            rw [hqk, hqk1]
            field_simp [hden1.ne', hden2.ne', hden1', hden2']
  intro k hk
  have hk1 : 1 ≤ k := hk₀.trans hk
  have hden : 0 < (q : ℝ) ^ k - 1 := sub_pos.mpr (one_lt_pow₀ hq1 (by omega))
  have hfrac : ((q : ℝ) ^ (k - 1) - 1) / ((q : ℝ) ^ k - 1) ≤ 1 / (q : ℝ) := by
    rw [div_le_div_iff₀ hden hqpos, one_mul, sub_mul, one_mul, ← pow_succ,
      Nat.sub_add_cancel hk1]
    linarith
  calc ∏ i ∈ Finset.range k, ((q : ℝ) ^ (i + 1) / ((q : ℝ) ^ (i + 1) - 1))
      ≤ 1 + β * ((q : ℝ) ^ (k - 1) - 1) / ((q : ℝ) ^ k - 1) := hinv hk
    _ = 1 + β * (((q : ℝ) ^ (k - 1) - 1) / ((q : ℝ) ^ k - 1)) := by rw [mul_div_assoc]
    _ ≤ 1 + β * (1 / (q : ℝ)) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hfrac hβ0) 1
    _ = 1 + β / (q : ℝ) := by ring

private lemma prod_div_pow_sub_one_le_two {k : ℕ} (hk : 1 ≤ k) :
    ∏ i ∈ Finset.range k, ((2 : ℝ) ^ (i + 1) / ((2 : ℝ) ^ (i + 1) - 1)) ≤ 7 / 2 := by
  rcases lt_or_ge k 6 with hk6 | hk6
  · have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.prod_range_succ]
  · have hinv : ∀ {m : ℕ}, 6 ≤ m →
        ∏ i ∈ Finset.range m, ((2 : ℝ) ^ (i + 1) / ((2 : ℝ) ^ (i + 1) - 1)) ≤
          1 + 5 * ((2 : ℝ) ^ (m - 1) - 2) / ((2 : ℝ) ^ m - 2) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num [Finset.prod_range_succ]
      | succ m hm ih =>
        let X : ℝ := (2 : ℝ) ^ (m - 1)
        have hX32 : 32 ≤ X := by
          have hpow : ((2 ^ 5 : ℕ) : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
          norm_num at hpow
          exact hpow
        have hm1 : 1 ≤ m := by omega
        have h2m : (2 : ℝ) ^ m = 2 * X := by
          rw [← pow_succ', Nat.sub_add_cancel hm1]
        have h2m1 : (2 : ℝ) ^ (m + 1) = 4 * X := by
          rw [pow_succ', h2m]
          ring
        have hden1 : 0 < 2 * X - 2 := by linarith
        have hden2 : 0 < 4 * X - 1 := by linarith
        have hden3 : 0 < 4 * X - 2 := by linarith
        have hfac_pos : 0 < (2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ (m + 1) - 1) := by
          rw [h2m1]
          exact div_pos (by linarith) hden2
        rw [Finset.prod_range_succ, Nat.add_sub_cancel]
        calc (∏ i ∈ Finset.range m, ((2 : ℝ) ^ (i + 1) / ((2 : ℝ) ^ (i + 1) - 1))) *
                ((2 : ℝ) ^ (m + 1) / ((2 : ℝ) ^ (m + 1) - 1))
            ≤ (1 + 5 * (X - 2) / (2 * X - 2)) * (4 * X / (4 * X - 1)) := by
              rw [← h2m, ← h2m1]
              exact mul_le_mul_of_nonneg_right ih hfac_pos.le
          _ = (7 * X - 12) * (2 * X) / ((X - 1) * (4 * X - 1)) := by
              have hX1 : X - 1 ≠ 0 := by linarith
              field_simp [hden1.ne', hden2.ne', hX1]
              ring
          _ ≤ (7 * X - 6) / (2 * X - 1) := by
              have hX1 : 0 < X - 1 := by linarith
              have h2X1 : 0 < 2 * X - 1 := by linarith
              rw [div_le_div_iff₀ (mul_pos hX1 hden2) h2X1]
              have hpoly :
                  (7 * X - 6) * ((X - 1) * (4 * X - 1)) - (7 * X - 12) * (2 * X) * (2 * X - 1) =
                    3 * X ^ 2 + 13 * X - 6 := by
                ring
              nlinarith
          _ = 1 + 5 * ((2 : ℝ) ^ m - 2) / ((2 : ℝ) ^ (m + 1) - 2) := by
              rw [h2m, h2m1]
              have h2X1 : 2 * X - 1 ≠ 0 := by linarith
              have hX2_1 : X * 2 - 1 ≠ 0 := by linarith
              have hX4_2 : X * 4 - 2 ≠ 0 := by linarith
              field_simp [hden3.ne', h2X1, hX2_1, hX4_2]
              ring
    have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hden : 0 < (2 : ℝ) ^ k - 2 := by
      have hpow : ((2 ^ 6 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) hk6
      norm_num at hpow
      linarith
    have hfrac : ((2 : ℝ) ^ (k - 1) - 2) / ((2 : ℝ) ^ k - 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hden (by norm_num), one_mul]
      linarith
    calc ∏ i ∈ Finset.range k, ((2 : ℝ) ^ (i + 1) / ((2 : ℝ) ^ (i + 1) - 1))
        ≤ 1 + 5 * ((2 : ℝ) ^ (k - 1) - 2) / ((2 : ℝ) ^ k - 2) := hinv hk6
      _ = 1 + 5 * (((2 : ℝ) ^ (k - 1) - 2) / ((2 : ℝ) ^ k - 2)) := by rw [mul_div_assoc]
      _ ≤ 1 + 5 * (1 / 2 : ℝ) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hfrac (by norm_num)) 1
      _ = 7 / 2 := by norm_num

private lemma prod_div_pow_sub_one_le {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    ∏ i ∈ Finset.range k, ((q : ℝ) ^ (i + 1) / ((q : ℝ) ^ (i + 1) - 1)) ≤
      1 + (betaQ q : ℝ) / (q : ℝ) := by
  rcases eq_or_lt_of_le hq with rfl | hq3
  · rw [betaQ_two, (by norm_num : (1 : ℝ) + ((5 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = 7 / 2)]
    exact prod_div_pow_sub_one_le_two hk
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq3) with rfl | hq4
    · rw [betaQ_three]
      rcases eq_or_lt_of_le hk with rfl | hk2
      · norm_num [Finset.prod_range_succ]
      · exact prod_div_pow_sub_one_le_of_base (by omega) (by omega) 3 (by norm_num)
          (by norm_num) (by norm_num [Finset.prod_range_succ]) hk2
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq4) with rfl | hq5
      · rw [betaQ_of_four_le (by omega)]
        rcases lt_or_ge k 3 with hk3 | hk3
        · have h12 : k = 1 ∨ k = 2 := by omega
          rcases h12 with rfl | rfl <;> norm_num [Finset.prod_range_succ]
        · exact prod_div_pow_sub_one_le_of_base (by omega) (by omega) 2 (by norm_num)
            (by norm_num) (by norm_num [Finset.prod_range_succ]) hk3
      · rw [betaQ_of_four_le (by omega)]
        have hq5' : (5 : ℝ) ≤ q := by exact_mod_cast hq5
        have hquad : 0 ≤ (2 : ℝ) * (q : ℝ) ^ 2 - (2 * (2 : ℝ) + 1) * (q : ℝ) := by nlinarith
        rcases eq_or_lt_of_le hk with rfl | hk2
        · rw [Finset.prod_range_one, pow_one]
          have hqm1 : (0 : ℝ) < q - 1 := by linarith
          have hqpos : (0 : ℝ) < q := by linarith
          have h1 : (q : ℝ) / ((q : ℝ) - 1) ≤ ((q : ℝ) + 2) / (q : ℝ) := by
            rw [div_le_div_iff₀ hqm1 hqpos]
            nlinarith
          have h2 : ((q : ℝ) + 2) / (q : ℝ) = 1 + ((2 : ℕ) : ℝ) / (q : ℝ) := by
            field_simp [hqpos.ne']
            norm_num
          linarith
        · have hbase :
              ∏ i ∈ Finset.range 2, ((q : ℝ) ^ (i + 1) / ((q : ℝ) ^ (i + 1) - 1)) ≤
                1 + (2 : ℝ) * ((q : ℝ) ^ (2 - 1) - 1) / ((q : ℝ) ^ 2 - 1) := by
            rw [Finset.prod_range_succ, Finset.prod_range_one]
            simp only [Nat.reduceAdd, pow_one]
            have hqm1 : (0 : ℝ) < q - 1 := by linarith
            have hq2m1 : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by nlinarith
            have hstep :
                ((q : ℝ) / ((q : ℝ) - 1)) * ((q : ℝ) ^ 2 / ((q : ℝ) ^ 2 - 1)) ≤
                  ((q : ℝ) ^ 2 + 2 * (q : ℝ) - 3) / ((q : ℝ) ^ 2 - 1) := by
              rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hqm1 hq2m1) hq2m1]
              have hpoly :
                  ((q : ℝ) ^ 2 + 2 * (q : ℝ) - 3) * (((q : ℝ) - 1) * ((q : ℝ) ^ 2 - 1)) -
                    (q : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) ^ 2 - 1) =
                    ((q : ℝ) ^ 2 - 1) * ((q : ℝ) * ((q : ℝ) - 5) + 3) := by
                ring
              have hpos_poly : 0 ≤ (q : ℝ) * ((q : ℝ) - 5) + 3 := by nlinarith
              nlinarith
            have hrhs :
                1 + (2 : ℝ) * ((q : ℝ) ^ (2 - 1) - 1) / ((q : ℝ) ^ 2 - 1) =
                  ((q : ℝ) ^ 2 + 2 * (q : ℝ) - 3) / ((q : ℝ) ^ 2 - 1) := by
              have h21 : (2 : ℕ) - 1 = 1 := rfl
              rw [h21, pow_one]
              field_simp [hq2m1.ne']
              ring
            exact hstep.trans_eq hrhs.symm
          exact prod_div_pow_sub_one_le_of_base (by omega) (by omega) 2 (by norm_num) hquad
            hbase hk2

/-- Real-valued upper bound for Gaussian $q$-binomial coefficients: for integers
$0 \le k \le n$ and $q \ge 2$, $\binom{n}{k}_q \le (q + \beta(q)) q^{k(n - k) - 1}$ in
$\mathbb{R}$. -/
theorem qBinom_le_add_betaQ_mul_pow {n k q : ℕ} (hkn : k ≤ n) (hq : 2 ≤ q) :
    (qBinom q n k : ℝ) ≤ ((q + betaQ q : ℕ) : ℝ) * (q : ℝ) ^ (((k : ℤ) * ((n : ℤ) - k)) - 1) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hqpos : (0 : ℝ) < q := zero_lt_one.trans hq1
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp only [qBinom_zero_right, CharP.cast_eq_zero, zero_mul, zero_sub, zpow_neg_one]
    rw [← div_eq_mul_inv, one_le_div hqpos]
    exact_mod_cast (by omega : q ≤ q + betaQ q)
  · rcases eq_or_lt_of_le hkn with rfl | hkn'
    · simp only [qBinom_self, sub_self, mul_zero, zero_sub, zpow_neg_one]
      rw [← div_eq_mul_inv, one_le_div hqpos]
      exact_mod_cast (by omega : q ≤ q + betaQ q)
    · have hinv_pos : 0 < (q : ℝ)⁻¹ := inv_pos.mpr hqpos
      have hinv_lt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
      have hnum_le : ∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (n - j)) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun j hj ↦ ?_) (fun j _ ↦ ?_)
        · have hjr : j < k := Finset.mem_range.mp hj
          have hlt : (q : ℝ)⁻¹ ^ (n - j) < 1 := pow_lt_one₀ hinv_pos.le hinv_lt (by omega)
          linarith
        · linarith [pow_nonneg hinv_pos.le (n - j)]
      have hden_pos : 0 < ∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (j + 1)) :=
        Finset.prod_pos fun j _ ↦ sub_pos.mpr (pow_lt_one₀ hinv_pos.le hinv_lt (Nat.succ_ne_zero j))
      have hden_inv :
          (∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (j + 1)))⁻¹ =
            ∏ i ∈ Finset.range k, ((q : ℝ) ^ (i + 1) / ((q : ℝ) ^ (i + 1) - 1)) := by
        rw [← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hqi : (q : ℝ) ^ (i + 1) ≠ 0 := (pow_pos hqpos _).ne'
        have hqi1 : (q : ℝ) ^ (i + 1) - 1 ≠ 0 :=
          (sub_pos.mpr (one_lt_pow₀ hq1 (Nat.succ_ne_zero i))).ne'
        rw [inv_pow]
        field_simp [hqi, hqi1]
      have h1 : 1 ≤ k * (n - k) := Nat.mul_pos hk0 (by omega)
      have hexp : (((k * (n - k) - 1 : ℕ) : ℤ)) = (k : ℤ) * ((n : ℤ) - k) - 1 := by
        zify [hkn, h1]
      have hpow_eq :
          (q : ℝ) ^ (k * (n - k)) =
            (q : ℝ) ^ (((k : ℤ) * ((n : ℤ) - k)) - 1) * (q : ℝ) := by
        rw [← hexp, zpow_natCast, ← pow_succ, Nat.sub_add_cancel h1]
      have hpow_nonneg : 0 ≤ (q : ℝ) ^ (((k : ℤ) * ((n : ℤ) - k)) - 1) * (q : ℝ) := by
        rw [← hpow_eq]
        exact pow_nonneg hqpos.le _
      calc (qBinom q n k : ℝ)
          = (q : ℝ) ^ (k * (n - k)) * (∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (n - j))) /
              (∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (j + 1))) :=
            qBinom_eq_pow_mul_prod_div_prod hq1 hkn
        _ ≤ (q : ℝ) ^ (k * (n - k)) * 1 /
              (∏ j ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (j + 1))) := by
            apply div_le_div_of_nonneg_right _ hden_pos.le
            exact mul_le_mul_of_nonneg_left hnum_le (pow_nonneg hqpos.le _)
        _ = ((q : ℝ) ^ (((k : ℤ) * ((n : ℤ) - k)) - 1) * (q : ℝ)) *
              ∏ i ∈ Finset.range k, ((q : ℝ) ^ (i + 1) / ((q : ℝ) ^ (i + 1) - 1)) := by
            rw [mul_one, div_eq_mul_inv, hden_inv, hpow_eq]
        _ ≤ ((q : ℝ) ^ (((k : ℤ) * ((n : ℤ) - k)) - 1) * (q : ℝ)) *
              (1 + (betaQ q : ℝ) / (q : ℝ)) :=
            mul_le_mul_of_nonneg_left (prod_div_pow_sub_one_le hq hk0) hpow_nonneg
        _ = ((q + betaQ q : ℕ) : ℝ) * (q : ℝ) ^ (((k : ℤ) * ((n : ℤ) - k)) - 1) := by
            push_cast
            field_simp [hqpos.ne']

end GaussianBinomialEstimates

end Papers.arxiv_2405_11584
