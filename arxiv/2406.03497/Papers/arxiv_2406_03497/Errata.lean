module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evelina Dubovski, "Divisor Functions:
   Train-like Structure and Density Properties", arXiv:2406.03497,
   https://arxiv.org/abs/2406.03497. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03497.Basic
public import Papers.arxiv_2406_03497.GlobalDensity
public import Papers.arxiv_2406_03497.RationalComplement

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formalization Notes and Repaired Statements

Compiling Lean 4 counterexamples and repaired theorem statements for the verified statement and
proof discrepancies in the compiled source `main.tex`
(`arXiv:2406.03497`, strictly before `\end{document}` at line 769):

1. **Non-integer prime-power exponent in Lemma 4 (`\label{lm4}`, line 369)**:
   the literal expression $q_1^{s k_1}$ at $s = 1 / 2$, $q_1 = 2$, $k_1 = 1$ equals $\sqrt{2}
   \notin \mathbb{N}$; repaired via integer prime powers $q_i^{k_i}$ matching Eq. `\ref{3}`.
2. **Missing $0 < s$ hypothesis in Theorem 4 (`\label{thm3A}`, line 420)**:
   at $s = 0 \le 1$, $f_0(n) = d(n) \in \mathbb{N}$ stays at distance $\ge 1 / 2$ from $3 / 2$, so
   `posDivisorRange 0` is not dense in $[1, \infty)$; repaired by adding `0 < s` (matching
   Conclusions line 723).
3. **False non-range criterion in Corollary `\label{cor3}` (lines 602–612)**:
   $(1 + 1 / n^s) f_s(N)$ can belong to $R(f_s)$ for composite $n$ coprime to $N$ (e.g.
   $s = 1, n = 8, N = 3$, giving $3 / 2 = f_1(2)$) and even when $\gcd(n, N \sigma_1(N)) = 1$
   (e.g. $s = 1, n = 35, N = 3$, giving $48 / 35 = f_1(35)$); repaired by the prime-reciprocal
   subtraction witness $f_s(N) - 1 / (P^s N^{s+1}) \notin R(f_s)$ for prime $P > N$.
4. **Unsound proof claims in Theorem 6 (lines 624–636)**:
   - $1 = f_s(1) \in R(f_s) \cap \mathbb{Q}$ for every $s \in \mathbb{R}$, and even for $n > 1$
     and non-integer $s = \log 3 / \log 2 \in (0, 2) \setminus \mathbb{Z}$, $f_s(2) = 4 / 3 \in
     R(f_s) \cap \mathbb{Q}$ (refuting line 627);
   - at $s = 2$, the nonempty open interval $(11 / 10, 10 / 9) \subseteq [1, \infty)$ is disjoint
     from $R(f_2)$ (refuting line 635);
   - repaired by restricting to natural exponents $s \in \mathbb{N}$ (matching lines 576 & 729).

## Main declarations

- `Papers.arxiv_2406_03497.erratum_lm4_noninteger_exponent`,
  `Papers.arxiv_2406_03497.repaired_lm4`.
- `Papers.arxiv_2406_03497.erratum_thm3A_dist_ge_half`,
  `Papers.arxiv_2406_03497.erratum_thm3A_at_zero`,
  `Papers.arxiv_2406_03497.repaired_thm3A`.
- `Papers.arxiv_2406_03497.erratum_cor3_counterexample_eight`,
  `Papers.arxiv_2406_03497.erratum_cor3_counterexample_coprime_sigma`,
  `Papers.arxiv_2406_03497.repaired_cor3`.
- `Papers.arxiv_2406_03497.erratum_thm6_rational_in_range_at_one`,
  `Papers.arxiv_2406_03497.erratum_thm6_rational_in_range_noninteger_exp`,
  `Papers.arxiv_2406_03497.erratum_thm6_empty_subinterval_at_two`,
  `Papers.arxiv_2406_03497.repaired_thm6`.

## Source correspondence

- `main.tex` (`arXiv:2406.03497`):
  - Section 3, Lemma 4 (`\label{lm4}`, lines 365–372) and Eq. `\ref{3}`
    (line 252): `erratum_lm4_noninteger_exponent`, `repaired_lm4`.
  - Section 3, Theorem 4 (`\label{thm3A}`, lines 419–421) and Conclusions
    (line 723): `erratum_thm3A_dist_ge_half`, `erratum_thm3A_at_zero`, `repaired_thm3A`.
  - Section 4, Corollary `\label{cor3}` (lines 602–612): `erratum_cor3_counterexample_eight`,
    `erratum_cor3_counterexample_coprime_sigma`, `repaired_cor3`.
  - Section 4, Theorem 6 (lines 624–636) and lines 576, 729:
    `erratum_thm6_rational_in_range_at_one`, `erratum_thm6_rational_in_range_noninteger_exp`,
    `erratum_thm6_empty_subinterval_at_two`, `repaired_thm6`.

## Formalization Notes

- All four items above correspond to verified discrepancies in `arXiv:2406.03497` strictly
  before `\end{document}` (line 769), with explicit Lean counterexamples and repaired forms.
-/

@[expose] public section

namespace Papers.arxiv_2406_03497

section LemmaFourExponent

/-- At $s = 1 / 2 > 0$, prime $q = 2$, and $k = 1$, the real power $2^{(1/2) \cdot 1} = \sqrt{2}$
does not belong to $\mathbb{N}$. -/
theorem erratum_lm4_noninteger_exponent :
    (2 : ℝ) ^ ((1 / 2 : ℝ) * (1 : ℕ)) ∉ Set.range ((↑) : ℕ → ℝ) := by
  rintro ⟨n, hn⟩
  have hsqrt : Real.sqrt 2 = ((n : ℚ) : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    simpa using hn.symm
  exact irrational_sqrt_two ⟨(n : ℚ), hsqrt.symm⟩

/-- Uniform prime-power exponent approximation with integer prime powers $\prod_i q_i^{k_i}$ for
$s > 0$, $m > 0$, strictly increasing primes $q_0 < \dots < q_{m-1}$, and $\varepsilon > 0$. -/
theorem repaired_lm4 {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 0 < m)
    {q : Fin m → ℕ} (hq_mono : StrictMono q) (hq_prime : ∀ i, (q i).Prime)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k : Fin m → ℕ, (∀ i, N < k i) →
      (∏ i, eulerFactor s (q i)) - ε < divisorRatio s (∏ i, q i ^ k i) ∧
        divisorRatio s (∏ i, q i ^ k i) < ∏ i, eulerFactor s (q i) :=
  exists_exp_prod_prime_pow_btwn hs hm hq_mono hq_prime hε

end LemmaFourExponent

section TheoremFourPositivity

/-- At $s = 0$, `divisorRatio 0 n` equals the integer divisor count of $n$, so its distance from
$3 / 2$ is at least $1 / 2$ for every $n \in \mathbb{N}$. -/
theorem erratum_thm3A_dist_ge_half (n : ℕ) :
    (1 / 2 : ℝ) ≤ |divisorRatio 0 n - 3 / 2| := by
  rw [divisorRatio_zero_eq_card_divisors]
  rcases le_or_gt n.divisors.card 1 with hcard | hcard
  · have hcast : ((n.divisors.card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hcard
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hcast : (2 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- At $s = 0 \le 1$, the positive-integer range `posDivisorRange 0` fails to be dense in
$[1, \infty)$, witnessed concretely at $a = 3 / 2$ and $\varepsilon = 1 / 2$. -/
theorem erratum_thm3A_at_zero :
    ¬ (∀ a : ℝ, 1 ≤ a → ∀ ε > 0, ∃ n : ℕ, 0 < n ∧ |divisorRatio 0 n - a| < ε) := by
  intro hdense
  obtain ⟨n, _, hn⟩ := hdense (3 / 2) (by linarith) (1 / 2) (by linarith)
  linarith [erratum_thm3A_dist_ge_half n]

/-- For $s > 0$, `posDivisorRange s` fails to be dense in $[1, \infty)$ if and only if
$1 < s$. -/
theorem repaired_thm3A {s : ℝ} (hs : 0 < s) :
    ¬ (∀ a : ℝ, 1 ≤ a → ∀ ε > 0, ∃ n : ℕ, 0 < n ∧ |divisorRatio s n - a| < ε) ↔ 1 < s :=
  not_dense_posDivisorRange_iff hs

end TheoremFourPositivity

section CorollaryThreeCriterion

/-- At $s = 1$, composite $n = 8$ and $N = 3$ satisfy $\gcd(8, 3) = 1$, yet
$(1 + 1 / 8^1) f_1(3) = 3 / 2 = f_1(2)$ belongs to `posDivisorRange 1`. -/
theorem erratum_cor3_counterexample_eight :
    (1 < 8 ∧ ¬ Nat.Prime 8) ∧ 0 < 3 ∧ Nat.Coprime 8 3 ∧
      (1 + 1 / (8 : ℝ) ^ (1 : ℝ)) * divisorRatio 1 3 ∈ posDivisorRange 1 := by
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, 2, by decide, ?_⟩
  have h2 : divisorRatio 1 2 = 3 / 2 := by
    rw [divisorRatio_prime Nat.prime_two, Real.rpow_neg (by linarith) 1, Real.rpow_one]
    ring
  have h3 : divisorRatio 1 3 = 4 / 3 := by
    rw [divisorRatio_prime Nat.prime_three, Real.rpow_neg (by linarith) 1, Real.rpow_one]
    ring
  rw [h2, h3, Real.rpow_one]
  ring

/-- Even under the stronger coprimality condition $\gcd(n, N \sigma_1(N)) = 1$, at $s = 1$,
composite $n = 35$ and $N = 3$ satisfy $\gcd(35, 3 \cdot \sigma_1(3)) = \gcd(35, 12) = 1$, yet
$(1 + 1 / 35^1) f_1(3) = 48 / 35 = f_1(35)$ belongs to `posDivisorRange 1`. -/
theorem erratum_cor3_counterexample_coprime_sigma :
    (1 < 35 ∧ ¬ Nat.Prime 35) ∧ 0 < 3 ∧ Nat.Coprime 35 3 ∧
      Nat.Coprime 35 (3 * ArithmeticFunction.sigma 1 3) ∧
      (1 + 1 / (35 : ℝ) ^ (1 : ℝ)) * divisorRatio 1 3 ∈ posDivisorRange 1 := by
  have hsigma3 : ArithmeticFunction.sigma 1 3 = 4 := by
    rw [ArithmeticFunction.sigma_apply]
    decide
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, ?_, 35, by decide, ?_⟩
  · rw [hsigma3]
    decide
  · have h3 : divisorRatio 1 3 = 4 / 3 := by
      rw [divisorRatio_prime Nat.prime_three, Real.rpow_neg (by linarith) 1, Real.rpow_one]
      ring
    have h5 : divisorRatio 1 5 = 6 / 5 := by
      rw [divisorRatio_prime (by decide : Nat.Prime 5),
        Real.rpow_neg (by linarith) 1, Real.rpow_one]
      ring
    have h7 : divisorRatio 1 7 = 8 / 7 := by
      rw [divisorRatio_prime (by decide : Nat.Prime 7),
        Real.rpow_neg (by linarith) 1, Real.rpow_one]
      ring
    have h35 : divisorRatio 1 35 = 48 / 35 := by
      have hmul : (35 : ℕ) = 5 * 7 := by decide
      rw [hmul, divisorRatio_mul_of_coprime (by decide : Nat.Coprime 5 7), h5, h7]
      ring
    rw [h3, h35, Real.rpow_one]
    ring

/-- For $s > 0$, $N > 0$, and prime $P > N$, the rational number
$f_s(N) - \frac{1}{P^s N^{s+1}}$ lies outside `posDivisorRange s`. -/
theorem repaired_cor3 {s : ℕ} (hs : 0 < s) {N : ℕ} (hN : 0 < N)
    {P : ℕ} (hP : P.Prime) (hNP : N < P) :
    divisorRatio (s : ℝ) N - 1 / ((P : ℝ) ^ s * (N : ℝ) ^ (s + 1)) ∉
      posDivisorRange (s : ℝ) :=
  sub_inv_prime_pow_mul_not_mem hs hN hP hNP

end CorollaryThreeCriterion

section TheoremSixRationalComplement

/-- For every real exponent $s \in \mathbb{R}$, the rational number $1 = f_s(1)$ belongs to
`posDivisorRange s ∩ Set.range ((↑) : ℚ → ℝ)`. -/
theorem erratum_thm6_rational_in_range_at_one (s : ℝ) :
    (1 : ℝ) ∈ posDivisorRange s ∩ Set.range ((↑) : ℚ → ℝ) :=
  ⟨one_mem_posDivisorRange s, 1, Rat.cast_one⟩

/-- For the non-integer exponent $s = \log 3 / \log 2 \in (0, 2) \setminus \mathbb{Z}$,
$f_s(2) = 4 / 3$ belongs to `posDivisorRange s ∩ Set.range ((↑) : ℚ → ℝ)`. -/
theorem erratum_thm6_rational_in_range_noninteger_exp :
    let s : ℝ := Real.log 3 / Real.log 2
    0 < s ∧ s < 2 ∧ s ∉ Set.range ((↑) : ℤ → ℝ) ∧
      divisorRatio s 2 = 4 / 3 ∧
      (4 / 3 : ℝ) ∈ posDivisorRange s ∩ Set.range ((↑) : ℚ → ℝ) := by
  intro s
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by linarith)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by linarith)
  have hs_pos : 0 < s := div_pos hlog3_pos hlog2_pos
  have hs_lt : s < 2 := by
    have hlog_lt : Real.log 3 < Real.log 4 := Real.log_lt_log (by linarith) (by linarith)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = 2 * 2 := by ring
      rw [h4, Real.log_mul (by linarith) (by linarith)]
      ring
    rw [hlog4] at hlog_lt
    exact (div_lt_iff₀ hlog2_pos).mpr hlog_lt
  have hs_not_int : s ∉ Set.range ((↑) : ℤ → ℝ) := by
    rintro ⟨k, hk⟩
    have hk_pos : 0 < k := Int.cast_pos.mp (hk.symm ▸ hs_pos)
    have hk_lt : k < 2 := Int.cast_lt.mp (by simpa using hk.symm ▸ hs_lt)
    have hk_one : k = 1 := by omega
    have hs_one : s = 1 := by simpa [hk_one] using hk.symm
    have hlog_eq : Real.log 3 = Real.log 2 :=
      (div_eq_one_iff_eq hlog2_pos.ne').mp hs_one
    have h3_pos : (0 : ℝ) < 3 := by positivity
    have h2_pos : (0 : ℝ) < 2 := by positivity
    have h32 : (3 : ℝ) = 2 := Real.log_injOn_pos h3_pos h2_pos hlog_eq
    linarith
  have hratio : divisorRatio s 2 = 4 / 3 := by
    have h2s : ((2 : ℕ) : ℝ) ^ s = 3 := by
      rw [Nat.cast_ofNat, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < 2)]
      have hexp : Real.log 2 * s = Real.log 3 := mul_div_cancel₀ _ hlog2_pos.ne'
      rw [hexp, Real.exp_log (by linarith)]
    rw [divisorRatio_prime Nat.prime_two, Real.rpow_neg (by linarith) s, h2s]
    ring
  refine ⟨hs_pos, hs_lt, hs_not_int, hratio, ?_⟩
  refine ⟨⟨2, by decide, hratio⟩, ⟨4 / 3, ?_⟩⟩
  push_cast
  ring

/-- At $s = 2$, the nonempty open subinterval $(11 / 10, 10 / 9) \subseteq [1, \infty)$ has empty
intersection with `posDivisorRange 2`. -/
theorem erratum_thm6_empty_subinterval_at_two :
    posDivisorRange 2 ∩ Set.Ioo (11 / 10) (10 / 9) = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, mem_posDivisorRange, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨n, hn, rfl⟩
  exact divisorRatio_two_interior_rupture hn

/-- For every natural exponent $s \in \mathbb{N}$ and every open subinterval
$(a, b) \subseteq [1, \infty)$, there exists a rational $q \in (a, b)$ outside
`posDivisorRange s`. -/
theorem repaired_thm6 (s : ℕ) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) < b ∧ (q : ℝ) ∉ posDivisorRange (s : ℝ) :=
  rational_complement_dense s ha hab

end TheoremSixRationalComplement

end Papers.arxiv_2406_03497
