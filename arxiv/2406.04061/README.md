# Computing `φ(N)` for an RSA Module with a Single Quantum Query (`arXiv:2406.04061`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Computing $\varphi(N)$ for an RSA module with a single quantum query*
by Luis Víctor Dieulefait and Jorge Urróz (`arXiv:2406.04061`). Every definition, lemma,
corollary, theorem, and algorithm in the paper is formalized unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with multi-tape Turing machine
polynomial-time computability proofs (`Turing.MultiTapeTM.ComputableInPolyTime`) and finite
probability mass function semantics (`Cslib.Probability.PMF.uniformOfFinset`).

## Source & Attribution

- **Title**: *Computing $φ(N)$ for an RSA module with a single quantum query*
- **Author(s)**: Luis Víctor Dieulefait, Jorge Urróz
- **Copyright**: Copyright © 2024 Luis Víctor Dieulefait, Jorge Urróz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04061 (`arXiv:2406.04061v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Source Correspondence

All declarations live in `namespace Papers.arxiv_2406_04061` and are re-exported by
`Papers/arxiv_2406_04061.lean`.

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Quadratic factoring from `φ(N)` (L137–140) | `Factoring.lean` | `recoverFactors`, `recoverFactors_eq`, `computableInPolyTime_recoverFactors` |
| Theorem 2.1 (`th:squareroot`, L147–149) | `Factoring.lean` | `factorFromLargeDivisor`, `factorFromLargeDivisor_eq`, `computableInPolyTime_factorFromLargeDivisor` |
| Corollary 2.2 (`th:laphi`, L172–177) | `Factoring.lean` | `phiFromLargeDivisor`, `totient_eq_of_large_divisor`, `totient_eq_floor_mul_of_large_divisor` |
| Theorem 2.3 (`th:gcd`, L179–196) | `Factoring.lean` | `sumFromGcd`, `factorFromGcd`, `sumFromGcd_eq`, `factorFromGcd_eq`, `computableInPolyTime_factorFromGcd` |
| Remark 2.4 (L197–198) | `Factoring.lean` | `factorFromGcd_of_same_bits` |
| Theorem 2.5 (L204–205) | `Factoring.lean` | `factorFromRSAInverse`, `factorFromRSAInverse_eq`, `computableInPolyTime_factorFromRSAInverse` |
| Corollary 2.6 (L207–211) | `Factoring.lean` | `phiFromRSAInverse`, `totient_eq_of_rsa_inverse`, `totient_eq_div_floor_add_one_of_rsa_inverse`, `rsa_inverse_formula_counterexample_e_eq_one` |
| Lemma 3.1 (`lem:ordmultgen`, L235–259) | `OrderCounting.lean` | `orderCount`, `orderCountArith`, `orderCountArith_isMultiplicative` |
| Lemma 3.2 (`lem:ord`, `eq:orderspq`, L261–289) | `OrderCounting.lean` | `orderCount_rsa_eq`, `orderCount_le_mul_gcd` |
| Lemma 3.3 (L290–294) | `OrderCounting.lean` | `gcd_lcm_eq_gcd_sub_one` |
| Corollary 3.4 (`cor:biggerd`, L295–313) | `OrderCounting.lean` | `mul_gcd_sub_one_dvd_totient` |
| Corollary 3.5 (`cor:pq`, L314–319) | `OrderCounting.lean` | `commonPart`, `coprimePart`, `divGcdSeq`, `divGcdSeq_stabilizes` |
| Remark 3.6 (L320–322) | `OrderCounting.lean` | `divGcdSeq_limit_eq` |
| Theorem 3.7 (L325–349) | `OrderCounting.lean` | `phiFromDivGcd`, `factorFromDivGcd`, `phiFromDivGcd_eq`, `factorFromDivGcd_eq`, `computableInPolyTime_factorFromDivGcd` |
| Divisor bound in Theorem 3.9 proof (L371–375) | `DivisorBound.lean` | `card_divisors_le_const_mul_rpow`, `sixteen_mul_card_divisors_lt_rpow` |
| Definition 3.8 (L353–354) | `MainTheorem.lean` | `oraclePairSet`, `card_oraclePairSet`, `orderOracle`, `orderOracle_apply` |
| Theorem 3.9 (`th:principal`, L355–393) | `MainTheorem.lean` | `principalConstant`, `principal_theorem`, `principal_theorem_nonvacuity` |
| Section 4 Algorithm (`sec:alg`, L395–408) | `MainTheorem.lean` | `computePhiFromOrder`, `factorFromOrder`, `computableInPolyTime_computePhiFromOrder`, `computableInPolyTime_factorFromOrder` |

## Formalization Notes

- **Boundary condition `1 < e` in Theorem 2.5 and Corollary 2.6 (`main.tex:204-225`, `arXiv:2406.04061`):**
  The stated hypotheses of Theorem 2.5 (`main.tex:204`) and Corollary 2.6 (`main.tex:207`) require
  `(e, φ(N)) = 1`, `e < (√2 / 3) √N`, and `1 ≤ d ≤ φ(N)` with `e d ≡ 1 (mod φ(N))`, without
  explicitly excluding the trivial exponent `e = 1`. When `e = 1`, the unique inverse in
  `[1, φ(N)]` is `d = 1`, yielding `M = e d - 1 = 0` (`k = 0`), for which the proof's step
  `0 < k (p + q - 1) / N` (`main.tex:222`) does not hold and Corollary 2.6 evaluates to
  `M / (⌊M / N⌋ + 1) = 0 ≠ φ(N)`. The theorem
  `Papers.arxiv_2406_04061.rsa_inverse_formula_counterexample_e_eq_one` verifies this at
  `L = 3, p = 5, q = 7, N = 35, e = 1, d = 1`. Adding the sharp standard RSA condition `1 < e`
  restores `k ≥ 1`, under which `totient_eq_of_rsa_inverse`,
  `totient_eq_div_floor_add_one_of_rsa_inverse`, and `factorFromRSAInverse_eq` hold
  unconditionally (note also that `Nat.Coprime e (φ(N))` follows automatically from
  `e * d ≡ 1 [MOD φ(N)]` and is therefore omitted as a redundant assumption).

## Implementation Notes

- **Self-contained proof of the divisor bound in Theorem 3.9 (`main.tex:371-375`):**
  Rather than axiomatizing the cited divisor bound `τ(m) < m^(3 / log log m)`, `DivisorBound.lean`
  proves an elementary Hardy–Wright bound (`card_divisors_le_const_mul_rpow`) directly under
  standard Lean axioms and derives `16 * τ(m) < N^ε` for all `0 < ε < 1 / 2`,
  `L > exp (3 / ε) / log 2`, `N > 4^(L - 1)`, and `1 ≤ m ≤ N`
  (`sixteen_mul_card_divisors_lt_rpow`), validating the exact explicit threshold
  `K(ε) = exp (3 / ε) / log 2` from `main.tex:375`.
- **Complexity and oracle modeling:**
  Polynomial-time computability claims in Theorems 2.1, 2.3, 2.5, 3.7, and 3.9 are formalized
  via `Turing.MultiTapeTM.ComputableInPolyTime` over binary-encoded natural numbers (`encNat` /
  `encPair`) from `CslibFrontier`. The random order oracle `O` of Definition 3.8 is formalized as
  a `PMF ℕ` induced by `Cslib.Probability.PMF.uniformOfFinset` on `oraclePairSet p q`.
- **Joint non-vacuity witnesses:**
  Concrete intended-domain witnesses are proved for Section 2 (`large_divisor_witness`,
  `gcd_factoring_witness`, `rsa_inverse_witness`), Section 3 (`divGcd_factoring_witness`), and
  Theorem 3.9 in the nontrivial probability regime `ε = 1 / 4` (`principal_theorem_nonvacuity`,
  using `Nat.centralBinom_le_pow_card_primes_Ioc` from `CslibFrontier` to inhabit two distinct
  `L`-bit primes `2^(L - 1) < p < q < 2^L`).
