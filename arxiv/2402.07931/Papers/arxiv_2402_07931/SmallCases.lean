module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rui-Jing Wang,
"On a problem of Pongsriiam", arXiv:2402.07931 (v2),
https://arxiv.org/abs/2402.07931. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv-2402.07931/README.md. -/

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.NumberTheory.ArithmeticFunction.NearPerfect

/-!
# Small-Modulus Divisor-Sum Inequalities for Multiples of 30

For every integer $1 \le k \le 29$ coprime to $30$ and every positive integer $K < 1000$, this
module proves the strict divisor-sum inequality
$$\sum_{m=1}^{K} \sigma_1(30m) > \sum_{m=1}^{K} \sigma_1(30m + k)$$
by establishing the stronger termwise inequality $\sigma_1(30m + k) < \sigma_1(30m)$ for all
$1 \le m < 1000$. Specifically, scaling the divisors of $30$ yields $72 m \le \sigma_1(30 m)$,
while coprimality of $30 m + k$ to $30$ forces every prime factor of $30 m + k$ to be at least $7$,
bounding its abundancy index via `Nat.sigma_one_div_le_prod_primeFactors` for $2 \le m \le 8$ and
$9 \le m < 1000$ alongside the base case $m = 1$.

## Main declarations

- `Papers.arxiv_2402_07931.seventy_two_mul_le_sigma_thirty_mul`: $72 m \le \sigma_1(30 m)$ for
  every $m \ge 1$.
- `Papers.arxiv_2402_07931.sigma_thirty_mul_add_lt_sigma_thirty_mul`:
  $\sigma_1(30 m + k) < \sigma_1(30 m)$ for every $1 \le m < 1000$ and $1 \le k \le 29$ with
  $\gcd(k, 30) = 1$.
- `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_of_lt_thousand`:
  $\sum_{m=1}^{K} \sigma_1(30 m) > \sum_{m=1}^{K} \sigma_1(30 m + k)$ for every $1 \le K < 1000$
  and $1 \le k \le 29$ with $\gcd(k, 30) = 1$.

## Source correspondence

`main.tex` (`arXiv:2402.07931v2`, Section 3 finite-range bound for
`1 ≤ K < 1000` in the proof of Theorem 1.1):
- `Papers.arxiv_2402_07931.seventy_two_mul_le_sigma_thirty_mul`,
  `Papers.arxiv_2402_07931.sigma_thirty_mul_add_lt_sigma_thirty_mul`,
  `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_of_lt_thousand`.
-/

@[expose] public section

namespace Papers.arxiv_2402_07931

private lemma seven_le_of_mem_primeFactors_of_coprime_thirty {N p : ℕ}
    (hcop : N.Coprime 30) (hp : p ∈ N.primeFactors) : 7 ≤ p := by
  by_contra! hlt
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp30 : p ∣ 30 := (by decide : ∀ q < 7, q.Prime → q ∣ 30) p hlt hp_prime
  exact hp_prime.ne_one
    (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hp30))

private lemma sigma_one_le_seven_div_six_pow_mul {N r : ℕ} (hN0 : 0 < N) (hcop : N.Coprime 30)
    (hN : N < 7 ^ (r + 1)) :
    (ArithmeticFunction.sigma 1 N : ℝ) ≤ (7 / 6 : ℝ) ^ r * (N : ℝ) := by
  have hpow : 7 ^ N.primeFactors.card ≤ N := calc
    7 ^ N.primeFactors.card = ∏ _ ∈ N.primeFactors, 7 := (Finset.prod_const 7).symm
    _ ≤ ∏ p ∈ N.primeFactors, p :=
      Finset.prod_le_prod fun p hp ↦ seven_le_of_mem_primeFactors_of_coprime_thirty hcop hp
    _ ≤ N := Nat.le_of_dvd hN0 (Nat.prod_primeFactors_dvd N)
  have hcard : N.primeFactors.card ≤ r :=
    Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 7)).mp (hpow.trans_lt hN))
  have hdiv : (ArithmeticFunction.sigma 1 N : ℝ) / (N : ℝ) ≤ (7 / 6 : ℝ) ^ r := calc
    (ArithmeticFunction.sigma 1 N : ℝ) / (N : ℝ)
      ≤ ∏ p ∈ N.primeFactors, (p : ℝ) / ((p : ℝ) - 1) :=
        Nat.sigma_one_div_le_prod_primeFactors hN0.ne'
    _ ≤ ∏ _ ∈ N.primeFactors, (7 / 6 : ℝ) :=
        Finset.prod_le_prod₀ (fun p hp ↦ by
          have hp7 : (7 : ℝ) ≤ (p : ℝ) :=
            Nat.ofNat_le_cast.mpr (seven_le_of_mem_primeFactors_of_coprime_thirty hcop hp)
          exact div_nonneg (Nat.cast_nonneg p) (by linarith)) fun p hp ↦ by
          have hp7 : (7 : ℝ) ≤ (p : ℝ) :=
            Nat.ofNat_le_cast.mpr (seven_le_of_mem_primeFactors_of_coprime_thirty hcop hp)
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
    _ = (7 / 6 : ℝ) ^ N.primeFactors.card := Finset.prod_const (7 / 6 : ℝ)
    _ ≤ (7 / 6 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hcard
  exact (div_le_iff₀ (Nat.cast_pos.mpr hN0)).mp hdiv

private lemma sigma_thirty_add_lt_of_mem_Icc :
    ∀ j ∈ Finset.Icc 1 29, j.Coprime 30 →
      ArithmeticFunction.sigma 1 (30 + j) < ArithmeticFunction.sigma 1 30 := by
  decide

/-- For every positive integer `m`, `72 * m ≤ σ₁(30 * m)`. -/
theorem seventy_two_mul_le_sigma_thirty_mul {m : ℕ} (hm : 1 ≤ m) :
    72 * m ≤ ArithmeticFunction.sigma 1 (30 * m) := by
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm
  let f : ℕ ↪ ℕ := ⟨fun d ↦ d * m, mul_left_injective₀ hm0⟩
  have hsub : (30 : ℕ).divisors.map f ⊆ (30 * m).divisors := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨d, hd, rfl⟩
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) m,
      mul_ne_zero (by decide) hm0⟩
  have h72 : ∑ d ∈ (30 : ℕ).divisors, d = 72 := by decide
  calc
    72 * m = (∑ d ∈ (30 : ℕ).divisors, d) * m := by rw [h72]
    _ = ∑ d ∈ (30 : ℕ).divisors, d * m := Finset.sum_mul _ _ _
    _ = ∑ x ∈ (30 : ℕ).divisors.map f, x := (Finset.sum_map _ f id).symm
    _ ≤ ∑ x ∈ (30 * m).divisors, x := Finset.sum_le_sum_of_subset hsub
    _ = ArithmeticFunction.sigma 1 (30 * m) := (ArithmeticFunction.sigma_one_apply _).symm

/-- For every positive integer `m < 1000` and every integer `1 ≤ k ≤ 29` coprime to `30`,
`σ₁(30 * m + k) < σ₁(30 * m)`. -/
theorem sigma_thirty_mul_add_lt_sigma_thirty_mul {k m : ℕ} (hk1 : 1 ≤ k) (hk29 : k ≤ 29)
    (hcop : k.Coprime 30) (hm1 : 1 ≤ m) (hm : m < 1000) :
    ArithmeticFunction.sigma 1 (30 * m + k) < ArithmeticFunction.sigma 1 (30 * m) := by
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · simpa only [mul_one] using
      sigma_thirty_add_lt_of_mem_Icc k (Finset.mem_Icc.mpr ⟨hk1, hk29⟩) hcop
  · have hN0 : 0 < 30 * m + k := lt_of_lt_of_le hk1 (Nat.le_add_left k (30 * m))
    have hNcop : (30 * m + k).Coprime 30 :=
      add_comm (30 * m) k ▸ (Nat.coprime_add_mul_left_left k 30 m).mpr hcop
    have hsigma30 : 72 * (m : ℝ) ≤ (ArithmeticFunction.sigma 1 (30 * m) : ℝ) := by
      exact_mod_cast seventy_two_mul_le_sigma_thirty_mul hm1
    have hk_real : (k : ℝ) ≤ 29 := by exact_mod_cast hk29
    rcases le_or_gt m 8 with hm8 | hm9
    · have hbound := sigma_one_le_seven_div_six_pow_mul (r := 2) hN0 hNcop (by omega)
      have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm2
      have hlt : (ArithmeticFunction.sigma 1 (30 * m + k) : ℝ) <
          (ArithmeticFunction.sigma 1 (30 * m) : ℝ) := by
        push_cast at hbound
        linarith
      exact Nat.cast_lt.mp hlt
    · have hbound := sigma_one_le_seven_div_six_pow_mul (r := 5) hN0 hNcop (by omega)
      have hm_real : (9 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm9
      have hlt : (ArithmeticFunction.sigma 1 (30 * m + k) : ℝ) <
          (ArithmeticFunction.sigma 1 (30 * m) : ℝ) := by
        push_cast at hbound
        linarith
      exact Nat.cast_lt.mp hlt

/-- For every positive integer `K < 1000` and every integer `1 ≤ k ≤ 29` coprime to `30`,
`∑ m ∈ Finset.Icc 1 K, σ₁(30 * m) > ∑ m ∈ Finset.Icc 1 K, σ₁(30 * m + k)`. -/
theorem sum_sigma_thirty_mul_gt_of_lt_thousand {k K : ℕ} (hk1 : 1 ≤ k) (hk29 : k ≤ 29)
    (hcop : k.Coprime 30) (hK1 : 1 ≤ K) (hK : K < 1000) :
    ∑ m ∈ Finset.Icc 1 K, ArithmeticFunction.sigma 1 (30 * m) >
      ∑ m ∈ Finset.Icc 1 K, ArithmeticFunction.sigma 1 (30 * m + k) :=
  Finset.sum_lt_sum_of_nonempty (Finset.nonempty_Icc.mpr hK1) fun m hm ↦
    sigma_thirty_mul_add_lt_sigma_thirty_mul (m := m) hk1 hk29 hcop (Finset.mem_Icc.mp hm).1
      ((Finset.mem_Icc.mp hm).2.trans_lt hK)

end Papers.arxiv_2402_07931
