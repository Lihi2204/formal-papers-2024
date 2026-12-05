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

import Papers.arxiv_2402_07931.Estimations
import Papers.arxiv_2402_07931.SmallCases

/-!
# Strict Dominance of Divisor Sums Along Multiples of 30

For every integer $1 \le k \le 29$ coprime to $30$ and every positive integer $K \ge 1$, this
module establishes the strict divisor-sum inequality
$$\sum_{m=1}^{K} \sigma_1(30m) > \sum_{m=1}^{K} \sigma_1(30m + k)$$
by combining the finite-range verification for $1 \le K < 1000$ from `SmallCases` with the
asymptotic partial-summation estimate for $x \ge 1000$ from `Estimations`. Specializing to $k = 1$
resolves Pongsriiam's problem in the affirmative for all positive integers $K \ge 1$.

## Main declarations

- `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_sum_sigma_thirty_mul_add`:
  $\sum_{m=1}^{K} \sigma_1(30m) > \sum_{m=1}^{K} \sigma_1(30m + k)$ for every $1 \le k \le 29$
  with $\gcd(k, 30) = 1$ and every $K \ge 1$.
- `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_sum_sigma_thirty_mul_add_one`: affirmative
  resolution of Pongsriiam's problem,
  $\sum_{m=1}^{K} \sigma_1(30m) > \sum_{m=1}^{K} \sigma_1(30m + 1)$ for every $K \ge 1$.

## Source correspondence

References to `main.tex` (`arXiv:2402.07931v2`, Sections 1 and 3):
- Main divisor-sum inequality for $1 \le k \le 29$ coprime to $30$ (Theorem 1.1):
  `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_sum_sigma_thirty_mul_add`.
- Affirmative resolution of Pongsriiam's problem at $k = 1$ (Problem 1.1):
  `Papers.arxiv_2402_07931.sum_sigma_thirty_mul_gt_sum_sigma_thirty_mul_add_one`.
-/

@[expose] public section

namespace Papers.arxiv_2402_07931

/-- For every integer $1 \le k \le 29$ coprime to $30$ and every positive integer $K \ge 1$,
$\sum_{m=1}^{K} \sigma_1(30m) > \sum_{m=1}^{K} \sigma_1(30m + k)$. -/
theorem sum_sigma_thirty_mul_gt_sum_sigma_thirty_mul_add {k K : ℕ} (hk1 : 1 ≤ k) (hk29 : k ≤ 29)
    (hcop : k.Coprime 30) (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Icc 1 K, ArithmeticFunction.sigma 1 (30 * m) >
      ∑ m ∈ Finset.Icc 1 K, ArithmeticFunction.sigma 1 (30 * m + k) := by
  rcases lt_or_ge K 1000 with hK_lt | hK_ge
  · exact sum_sigma_thirty_mul_gt_of_lt_thousand hk1 hk29 hcop hK hK_lt
  · have hreal :=
      sum_sigma_thirty_mul_gt_of_thousand_le_real hk1 hk29 hcop (x := (K : ℝ))
        (Nat.ofNat_le_cast.mpr hK_ge)
    rw [Nat.floor_natCast, ← Nat.cast_sum, ← Nat.cast_sum] at hreal
    exact Nat.cast_lt.mp hreal

/-- Affirmative resolution of Pongsriiam's problem: for every positive integer $K \ge 1$,
$\sum_{m=1}^{K} \sigma_1(30m) > \sum_{m=1}^{K} \sigma_1(30m + 1)$. -/
theorem sum_sigma_thirty_mul_gt_sum_sigma_thirty_mul_add_one {K : ℕ} (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Icc 1 K, ArithmeticFunction.sigma 1 (30 * m) >
      ∑ m ∈ Finset.Icc 1 K, ArithmeticFunction.sigma 1 (30 * m + 1) :=
  sum_sigma_thirty_mul_gt_sum_sigma_thirty_mul_add le_rfl (by decide) (Nat.coprime_one_left 30) hK

end Papers.arxiv_2402_07931
