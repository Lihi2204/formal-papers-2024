# On the Discriminants of Truncated Logarithmic Polynomials (`arXiv:2401.14138v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John Cullinan and Rylan Gajek-Leonard, *"On the discriminants of truncated logarithmic polynomials"* (`arXiv:2401.14138v1`).

## Source & Attribution

- **Title**: *On the discriminants of truncated logarithmic polynomials*
- **Authors / Creators**: John Cullinan, Rylan Gajek-Leonard
- **Copyright**: Copyright © 2024 the authors (John Cullinan and Rylan Gajek-Leonard), retained under CC BY 4.0
- **Source**: [https://arxiv.org/abs/2401.14138](https://arxiv.org/abs/2401.14138) (`arXiv:2401.14138v1`, 2024-01-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2401.14138/`, the umbrella `Papers/arxiv-2401.14138.lean`, and this documentation are an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical definitions, statements, and proofs in Lean 4 (with formal repairs and counterexamples documented under `## Formalization Notes` below).
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope and Verification Notes

This formalization covers every formalizable compiled definition, theorem, proposition, corollary, example, and numerical observation in `main.tex` (stopping at `\end{document}` and excluding commented `\iffalse...\fi` blocks; Section 2 is expository commentary on classical orthogonal polynomials and Sturm–Liouville equations).

## Formalization Notes

### Compiled-Source Statement Clarifications and Repairs (`arXiv:2401.14138v1`)

1. **Definition of the exceptional set $\mathrm{E}_m$ (`main.tex:384-386`)**:
   - *Compiled source*: `main.tex:384` displays ${\rm E}_m = \{\text{primes }\ell \mid v_\ell(X(m)) > 0,\; v_\ell(Y(m)) > 0,\text{ and } m\ell \equiv 1 \pmod{4}\}$, while the prose at `main.tex:386` describes $\mathrm{E}_m$ as consisting of all prime divisors of $X(m)$ and $Y(m)$ whose product with $m$ is congruent to $1 \pmod{4}$.
   - *Discrepancy & repair*: Under a conjunctive reading (`∧`), primes dividing the numerator of only one of $X(m)$ or $Y(m)$ would be excluded, yet $\mathcal{P}_{mq} \equiv (L_{mq}/q)^{mq-1} X(m)^q Y(m)^{q-1} \pmod{q}$ (`main.tex:428`) vanishes modulo $q$ whenever $q$ divides the numerator of *either* $X(m)$ *or* $Y(m)$ (as in the paper's own Section 5 table, where $11 \in \mathrm{E}_3$ even though $X(3) = 13/36$ and $Y(3) = 11/6$). `Papers.arxiv_2401_14138.exceptionalPrimes_conj_counterexample_three_eleven` (`Discrepancies.lean`) witnesses this at $(m, \ell) = (3, 11)$ ($v_{11}(X(3)) = 0$, $0 < v_{11}(Y(3))$, and $11 \mid \mathcal{P}_{33}$). The formalization defines `Papers.arxiv_2401_14138.exceptionalPrimes` (`Defs.lean`, characterized by `Papers.arxiv_2401_14138.mem_exceptionalPrimes_iff` in `Valuations.lean`) using the disjunction `0 < padicValRat ℓ (X m) ∨ 0 < padicValRat ℓ (Y m)`, under which all downstream theorems hold.

2. **Hypothesis $m < q$ in Theorem 16 (`main.tex:392-395, 413, 430`)**:
   - *Compiled source*: Theorem 16 (`main.tex:392-395`) states that for all primes $q \notin \mathrm{E}_m$ with $\gcd(q, m) = 1$ and $mq \equiv 1 \pmod{4}$, $\disc(F_{mq}) \notin \mathbb{Q}^{\times 2}$, and its proof asserts $L_{mq}/q \not\equiv 0 \pmod{q}$ (`main.tex:413`) and $v_q(\mathcal{P}_{mq}) = 0$ (`main.tex:430`).
   - *Discrepancy & repair*: The hypothesis $m < q$ (used later in Section 5 at `main.tex:435, 466, 481`) is omitted from Theorem 16. Whenever $q \le m$, we have $q^2 \le mq$, so $q \mid L_{mq}/q$ and $X(m), Y(m)$ need not be $q$-integral; consequently, the proof's congruence and non-divisibility $v_q(\mathcal{P}_{mq}) = 0$ fail without $m < q$. `Papers.arxiv_2401_14138.mainthm2restated_missing_lt_counterexample` (`Discrepancies.lean`, supported by `Y_nineteen_eq`, `padicValRat_three_Y_19`, `padicValRat_three_X_19`, and `three_dvd_P_57`) witnesses at $(m, q) = (19, 3)$ that $3 \notin \mathrm{E}_{19}$ ($v_3(X(19)) = -36 \le 0$, $v_3(Y(19)) = -1 \le 0$), $\gcd(3, 19) = 1$, and $19 \cdot 3 \equiv 1 \pmod{4}$, yet $3 \mid \mathcal{P}_{57}$. The formalized results `Papers.arxiv_2401_14138.P_mul_prime_zmod_eq`, `Papers.arxiv_2401_14138.not_dvd_P_mul_prime`, and `Papers.arxiv_2401_14138.not_isSquare_discr_mul_prime` (`ProdCase.lean`) include `hmq : m < q`, and all downstream finiteness and Section 5 results follow without loss.

3. **Prime $3 \in \mathrm{E}_7$ in the Section 5 table (`main.tex:452`)**:
   - *Compiled source*: The Section 5 table (`main.tex:452`) lists $Y(7) = (3 \cdot 11^2)/(2^2 \cdot 5 \cdot 7)$ and ${\rm E}_7 = \{11\}$.
   - *Discrepancy & repair*: Since $v_3(Y(7)) = 1 > 0$ and $7 \cdot 3 = 21 \equiv 1 \pmod{4}$, $3$ also belongs to $\mathrm{E}_7$, so $\mathrm{E}_7 = \{3, 11\}$ (whereas $\{11\} = \mathrm{E}_7 \cap \{q > 7\}$ is the subset relevant for $q > 7$ at `main.tex:444`). `Papers.arxiv_2401_14138.three_mem_exceptionalPrimes_seven` (`Discrepancies.lean`), `Papers.arxiv_2401_14138.exceptionalPrimes_seven`, and `Papers.arxiv_2401_14138.exceptionalPrimes_seven_gt` (`Examples.lean`) verify `exceptionalPrimes 7 = {3, 11}` and `(exceptionalPrimes 7).filter (7 < ·) = {11}`.

4. **Lower endpoint $n = 1$ in Section 5, Item 4 (`main.tex:519`)**:
   - *Compiled source*: `main.tex:519` states that no odd square $n$ from $1$ to $1000$ has $\disc(F_n) \in \mathbb{Q}^{\times 2}$.
   - *Discrepancy & repair*: At the lower endpoint $n = 1$, $F_1(x) = 1 + x$ has $\disc(F_1) = 1 \in \mathbb{Q}^{\times 2}$ (matching `main.tex:213`, which restricts to $n > 1$). `Papers.arxiv_2401_14138.isSquare_discr_truncLogPoly_one` (`Discrepancies.lean`) proves `IsSquare (truncLogPoly 1).discr`, while `Papers.arxiv_2401_14138.not_isSquare_discr_of_odd_sq_le_thousand` (`Observations.lean`) proves non-squareness for every odd square $n$ with `1 < n ≤ 1000`.

### Computational Witness Notes

1. **Factorization of $\mathcal{P}_9$ and $\mathcal{P}_{21}$ (`P_nine_eq`, `P_nine_prime_factors`, `P_twentyOne_eq`, `P_twentyOne_prime_factors`, `padicValInt_three_P_twentyOne`, `padicValRat_three_discr_twentyOne`)**: Lean verifies the exact integer product factorizations of $\mathcal{P}_9$ and $\mathcal{P}_{21}$, certifies Lucas–Pratt primality (`Nat.Prime`) for **every** prime factor in both factorizations (including the 80-digit prime factor `90049891376102126355272132265856263101732032218747905873236753813403920291816681` of $\mathcal{P}_{21}$), and verifies $v_3(\mathcal{P}_{21}) = 5$ and $v_3(\disc(F_{21})) = -34$.
2. **Case $n = 333$ (Section 5, Item 2)**: Lean certifies $37 \mid \mathcal{P}_{333}$ (`dvd_P_333_37`), verifies $v_{37}(\mathcal{P}_{333}) = 37$ (`padicValInt_37_P_333`) and $v_{37}(\disc(F_{333})) = -294$ (`padicValRat_37_discr_333`), and proves $\disc(F_{333}) \notin \mathbb{Q}^{\times 2}$ via the $2 p^e \le n < 3 p^e$ modular criterion at $p = 127$ (`not_isSquare_discr_truncLogPoly_333`).
3. **Cases $n = 505, 685, 15005$ (Proposition 18)**: non-squareness of $\disc(F_n)$ is proved via the $2 p^e \le n < 3 p^e$ modular criterion (`not_isSquare_discr_of_two_mul_primePow_le`) at auxiliary primes $229$, $229$, and $5503$ rather than by computing discriminant residues modulo $509$, $709$, and $15017$.

## Section-to-Module Mapping

All formal declarations live in `namespace Papers.arxiv_2401_14138`.

| Module | Paper Coverage (`arXiv:2401.14138v1`) | Key Declarations |
| :--- | :--- | :--- |
| [../arxiv-2401.14138.lean](Papers/arxiv_2401_14138/) | Umbrella re-export | Publicly exports all fourteen submodules |
| [Defs.lean](Papers/arxiv_2401_14138/Defs.lean) | Sections 1 & 4 definitions, Eq. (3) | `truncLogPoly`, `truncLogDerivPoly`, `intTruncLogPoly`, `reducedCoeff`, `reducedIntPoly`, `P`, `Y` (`harmonic`), `X`, `exceptionalPrimes` |
| [Discriminant.lean](Papers/arxiv_2401_14138/Discriminant.lean) | Eqs. (1), (2), (4), (5) | `discr_eq_sign_mul_inv_leadingCoeff_mul_resultant`, `P_eq_resultant_reducedIntPoly`, `P_coe_complex_eq_prod*`, `discr_truncLogPoly`, `discr_truncLogPoly_coe_complex_eq_prod*` |
| [Valuations.lean](Papers/arxiv_2401_14138/Valuations.lean) | Positivity of $\mathcal{P}_n$, `p`-adic valuations, Section 4 invariants | `truncLogPoly_aeval_ne_zero_of_norm_le_one`, `P_pos`, `padicValNat_lcmUpto`, `padicValRat_discr_truncLogPoly`, `X_coe_complex_eq_prod`, `X_ne_zero`, `mem_exceptionalPrimes_iff` |
| [Primes.lean](Papers/arxiv_2401_14138/Primes.lean) | Modular exponentiation, Euler criterion, Lucas–Pratt primes | `modPow`, `modPow16`, `zmodInv`, `not_isSquare_zmod_of_modPow16`, `checkLucasWitness`, `prime_of_lucas`, `prime_*` |
| [Computations.lean](Papers/arxiv_2401_14138/Computations.lean) | Euclidean resultants and computable `List K` polynomials | `resultant_mod_step`, `discr_eq_of_resultant_deriv`, `ofList`, `trimList`, `resStepBy`, `listResBy`, `listDiscrBy`, `discr_map_eq_listDiscrBy` |
| [Preliminary.lean](Papers/arxiv_2401_14138/Preliminary.lean) | Section 3 (Proposition 12, Theorem 13, Corollary 14), Theorem 8, Theorem 9 | `not_isSquare_discr_truncLogPoly_of_mod_four_ne_one`, `coprime_P_of_prime_pow_mod_four_eq_one`, `coprime_P_of_odd_prime_pow_even`, `not_isSquare_discr_of_prime_pow_odd`, `not_isSquare_discr_iff_of_prime_pow_even`, `not_isSquare_discr_mainthm1` |
| [ModularCriterion.lean](Papers/arxiv_2401_14138/ModularCriterion.lean) | Auxiliary `2 * p ^ e ≤ n < 3 * p ^ e` criterion | `not_isSquare_discr_of_two_mul_primePow_le` |
| [ProdCase.lean](Papers/arxiv_2401_14138/ProdCase.lean) | Section 4 (Eq. (17), Theorem 16 repaired), Theorem 10 | `discr_truncLogPoly_mul_of_mod_four_eq_one`, `intXPoly`, `lcmUpto_pow_mul_X_eq_resultant`, `lcmUpto_mul_Y`, `P_mul_prime_zmod_eq`, `not_dvd_P_mul_prime`, `not_isSquare_discr_mul_prime`, `finite_isSquare_discr_mul_prime`, `eventually_not_isSquare_discr_mul_prime` |
| [Certificates.lean](Papers/arxiv_2401_14138/Certificates.lean) | Certified `ℤ[X]` PRS chains and `ZMod p` discriminants | `zb`, `checkResChain`, `resultant_ofList_of_checkResChain`, `P_eq_of_checkResChain`, `X_eq_of_checkResChain`, `zmodTruncList`, `not_isSquare_discr_of_zmodTruncList` |
| [Examples.lean](Papers/arxiv_2401_14138/Examples.lean) | Example 7, Section 5 table ($p = 3, 5, 7$), Proposition 18 | `discr_truncLogPoly_nine`, `P_nine_eq`, `P_nine_prime_factors`, `not_isSquare_discr_truncLogPoly_nine`, `X_*_eq`, `Y_*_eq`, `exceptionalPrimes_*`, `not_isSquare_discr_truncLogPoly_mul_prime_three_five_seven` |
| [Section5Certificates.lean](Papers/arxiv_2401_14138/Section5Certificates.lean) | Large PRS resultant certificates for Section 5 | `P_twentyOne_eq`, `P_twentyOne_prime_factors`, `X_nine_eq`, `P_fifteen_eq` |
| [Valuation333.lean](Papers/arxiv_2401_14138/Valuation333.lean) | Exact `37`-adic valuations for Section 5 Item 2 (`n = 333`) | `padicValInt_37_P_333`, `padicValRat_37_discr_333` |
| [Observations.lean](Papers/arxiv_2401_14138/Observations.lean) | Section 5 dichotomy, product corollary, Items 1–4 | `mod_four_eq_one_remaining_cases`, `not_isSquare_discr_of_prod_prime_last`, `eventually_not_isSquare_discr_of_prod_prime_last`, `padicValRat_three_discr_twentyOne`, `exceptionalPrimes_nine`, `not_isSquare_discr_truncLogPoly_45`, `dvd_P_333_37`, `not_isSquare_discr_truncLogPoly_333`, `padicValRat_4019_discr_fifteen`, `not_isSquare_discr_of_odd_sq_le_thousand` |
| [Discrepancies.lean](Papers/arxiv_2401_14138/Discrepancies.lean) | Formal witnesses for compiled-source discrepancies | `exceptionalPrimes_conj_counterexample_three_eleven`, `mainthm2restated_missing_lt_counterexample`, `three_mem_exceptionalPrimes_seven`, `isSquare_discr_truncLogPoly_one` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2401_14138'
```
