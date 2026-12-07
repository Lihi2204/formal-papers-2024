# Density Properties of Fractions with Euler's Totient Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Karin Halupczok and Marvin Ohst, *Density Properties of Fractions with Euler's Totient Function*, `arXiv:2411.11065v1` (`PhiFractions_MO_KH_acceptedversion_for_Arxiv.tex`, accepted version submitted on 2024-11-17).

Each entry below records a minor discrepancy in a compiled statement of `arXiv:2411.11065v1`, paired with a compiling Lean counterexample on the paper's stated domain and the amended statement proved in this formalization.

---

### 1. Sign of $\gamma_n(a)\cdot\tau_n(a)$ for negative $a$ (Section 2, Lemma 4(i), L273–275)

- **Compiled statement**: For $a \in \mathbb{Z}$, $a \neq 0$, and $n \in \mathbb{Z}$, Lemma 4(i) states $\gamma_n(a) \cdot \tau_n(a) = a$, where Definition 3 defines $\gamma_n(a)$ and $\tau_n(a)$ as products of positive prime powers $p^k \parallel a$ ($p \in \mathbb{P} \subset \mathbb{N}$).
- **Note**: Because every prime $p \in \mathbb{P}$ is positive, $\gamma_n(a) > 0$ and $\tau_n(a) > 0$, so $\gamma_n(a) \cdot \tau_n(a) = |a|$ rather than $a$ whenever $a < 0$. (All downstream applications in Sections 2–5 apply Lemma 4(i) to positive integers.)
- **Counterexample**: Taking $a = -6 \neq 0$ and $n = 2$ gives $\gamma_2(-6) = 2$ and $\tau_2(-6) = 3$, so $\gamma_2(-6)\cdot\tau_2(-6) = 6 \neq -6$. Formalized in `Papers.arxiv_2411_11065.lemma1_part1_neg_counterexample` (`Papers/arxiv_2411_11065/Basic.lean`).
- **Amended statements**: `gammaPart_mul_tauPart_eq_natAbs` proves $\gamma_n(a) \cdot \tau_n(a) = |a|$ for all $a \neq 0$, and `gammaPart_mul_tauPart_of_pos` / `gammaPart_mul_tauPart_nat` prove $\gamma_n(a) \cdot \tau_n(a) = a$ for $a > 0$.

---

### 2. Non-strict upper bound when $k = 1$ in the simplex lattice-point estimate (Section 2, Lemma 8, L340–350)

- **Compiled statement**: Quoting Tenenbaum (*Introduction to Analytic and Probabilistic Number Theory*, III.5.2, Theorem 3, p. 366), Lemma 8 states for all $k \in \mathbb{N}$, $z \in \mathbb{R}_{\ge 0}$, and $a_1, \dots, a_k \in \mathbb{R}_{>0}$ that
  $$
  \frac{z^k}{k!}\prod_{i=1}^{k}\frac{1}{a_i} < N_k(z) < \frac{\bigl(z + \sum_{i=1}^{k} a_i\bigr)^k}{k!}\prod_{i=1}^{k}\frac{1}{a_i}.
  $$
- **Note**: When $k = 1$, $N_1(z) = \lfloor z / a_1 \rfloor + 1$, which equals $(z + a_1) / a_1$ whenever $z / a_1 \in \mathbb{N}_0$, so the upper inequality is non-strict ($\le$) in dimension $k = 1$ (and strict for all $k \ge 2$). The asymptotic application in Section 5.3 (Theorem 33) uses only the non-strict upper bound and is unaffected.
- **Counterexample**: Taking $k = 1$, $a_1 = 1$, and $z = 0$ gives $N_1(0) = 1$ and $\frac{(0 + 1)^1}{1!}\cdot \frac{1}{1} = 1$, so strict inequality fails. Formalized in `Papers.arxiv_2411_11065.lemTen_upper_strict_counterexample` (`Papers/arxiv_2411_11065/Basic.lean`).
- **Amended statements**: `simplexLatticeCount_gt_lower` proves the strict lower bound for all $k \ge 1$, `simplexLatticeCount_le_upper` proves the non-strict upper bound for all $k \ge 1$, and `simplexLatticeCount_lt_upper_of_two_le` proves the strict upper bound for all $k \ge 2$.

---

### 3. Sign of $c$ in the characterization of $M = \mathbb{N}_{>-b/a}$ (Section 5.1, Theorem 23, L1393–1441)

- **Compiled statement**: Theorem 23 allows $c \in \mathbb{R}_{\neq 0}$ while keeping the defining inequality $\frac{\varphi(an+b)}{cn+d} \le \frac{a\varphi(g)}{cg}$ in $M$, and the opening step of the proof (L1436–1441) asserts $\frac{\varphi(an+b)}{cn+d} \le \frac{a\varphi(g)}{cg} \iff \frac{\varphi(an+b)}{n + d/c} \le \frac{a\varphi(g)}{g}$ to reduce to $c = 1$.
- **Note**: When $c < 0$, multiplying both sides by $c$ reverses the inequality direction. With the stated $\le$ condition and $c < 0$, the density interval is $[D, 0)$ (as noted in the abstract) rather than $(0, D]$, so the set $M$ misses almost all positive integers and parts (i), (ii), and (iii) all fail.
- **Counterexample**: Taking $a = 1$, $b = 0$, $c = -1$, and $d = 0$ gives $g = 1$, $D = -1$, and $M = \{n \in \mathbb{N}_{>0} : \varphi(n)/(-n) \le -1\} = \{1\}$, which is finite (contradicting part (i)) and strictly smaller than $\mathbb{N}_{>0}$ despite $d/c = 0 \ge 0 = b/a$ (contradicting parts (ii) and (iii)). Formalized in `Papers.arxiv_2411_11065.thm3_6_neg_c_counterexample` (`Papers/arxiv_2411_11065/BoundaryCondition.lean`).
- **Amended statements**: Parts (i)–(iii) are proved for all $c > 0$ (`linearAdmissibleSet_infinite`, `linearAdmissibleSet_eq_ge_bound`, `linearAdmissibleSet_eq_pos_gt_iff`, and the implications in part (ii)), and the corresponding reversed-inequality characterization for $c < 0$ is proved on `linearAdmissibleSetNeg` (`linearAdmissibleSetNeg_infinite`, `linearAdmissibleSetNeg_eq_ge_bound`, `linearAdmissibleSetNeg_eq_pos_gt_iff`).

## Source & Attribution

- **Title**: *Density Properties of Fractions with Euler's Totient Function*
- **Author(s)**: Karin Halupczok, Marvin Ohst
- **Copyright**: Copyright © 2024 Karin Halupczok, Marvin Ohst (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11065v1 (`arXiv:2411.11065v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, algorithms, worked examples, and quantitative bounds of `arXiv:2411.11065v1` (`PhiFractions_MO_KH_acceptedversion_for_Arxiv.tex`, accepted version submitted on 2024-11-17) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- Williams's (1974) Mertens theorem for primes in arithmetic progressions (cited as Lemma 7) is proved unconditionally from the Siegel–Walfisz theorem and Abel summation in `PaperLib.NumberTheory.EulerProduct.MertensArithmeticProgression`.
- All results of Sections 1–5.3 and the unconditional upper and lower pair-counting bounds of Section 5.4 are proved unconditionally under standard Lean axioms.
- The heuristic Artin primitive-root lower bound $\gg x^2 / \log x$ in Section 5.4 is formalized conditionally in `infiniteRhoPairCount_ge_div_log_of_artin` and `infiniteRhoPairCount_ge_div_log_of_artinConjecture` under the canonical open-conjecture predicates `Nat.ArtinPrimitiveRootConjectureAt` and `Nat.ArtinPrimitiveRootConjecture` (`PaperLib.NumberTheory.Analytic.ArtinPrimitiveRoot`).
- Three minor statement discrepancies discovered during formalization are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

---

## Section-to-Module Mapping

| Paper Section / Items | Lean Module | Key Declarations (`Papers.arxiv_2411_11065.*`) |
|:--- |:--- |:--- |
| Sec. 2: Def. 3, Lemmas 4, 5, 8, 9 | `Papers/arxiv_2411_11065/Basic.lean` | `gammaPart`, `tauPart`, `gammaPart_mul_tauPart_eq_natAbs`, `lemma1_part1_neg_counterexample`, `totient_mul_eq_mul_iff`, `totient_mul_eq_left_mul_iff`, `totient_mul_eq_gamma_tau`, `simplexLatticeCount_gt_lower`, `simplexLatticeCount_le_upper`, `simplexLatticeCount_lt_upper_of_two_le`, `lemTen_upper_strict_counterexample`, `int_gcd_eq_of_modEq` |
| Sec. 2–3: Lemma 7, Thm. 1, Cor. 10, Cor. 15, Remarks 11–14 | `Papers/arxiv_2411_11065/LinearFraction.lean` | `mertens_ap_asymp`, `linearPhiFractionSet_dense_Ioc`, `linearRestrictedPhiFractionSet_dense_Ioc`, `linearAPRestrictedPhiFractionSet_dense_Ioc`, `limsup_linearPhiFraction_eq`, `liminf_linearPhiFraction_eq_zero`, `limsup_linearPhiFraction_eq_zero_of_neg`, `liminf_linearPhiFraction_eq_of_neg` |
| Sec. 4 (dense): Lemma 17, Thm. 18 | `Papers/arxiv_2411_11065/TotientRatioDense.lean` | `shiftedPhiRatioAPSet_dense_Ioi`, `phiRatioSet_dense_Ioi_of_det_ne` |
| Sec. 4 (finite) & Sec. 1: Lemma 19, Thm. 20, Thm. 2 | `Papers/arxiv_2411_11065/TotientRatioFinite.lean` | `tauPart_gammaPart_linear_left`, `totient_div_ratio_ne_of_radical_ne`, `ncard_exactDivisors_eq_two_pow_omega`, `phiRatioSet_eq_image_exactDivisors`, `ncard_phiRatioSet_of_det_eq`, `phiRatioSet_dichotomy` |
| Sec. 5.1–5.2: Def. 22, Thm. 24, Thm. 26, Algos. 27–28, Examples 29–31, Thm. 32 | `Papers/arxiv_2411_11065/RadicalSet.lean` | `radicalSet`, `baseRadicalSet`, `rho`, `rhoZero`, `rho_eq_top_of_cases`, `rho_of_radical_dvd`, `rho_eq_top_tfae`, `rho_mem_zero_one_top`, `algo1`, `algo2`, `algo1_eq_true_iff`, `algo2_eq_rho`, `exa1b_rho_14_6`, `exa2_rho_1_0`, `exa3_rho_6_10`, `exa3_radicalSet_6_10`, `rho_prime_pow_add_mul` |
| Sec. 5.1: Thm. 23 (+ $c < 0$ counterexample & repair) | `Papers/arxiv_2411_11065/BoundaryCondition.lean` | `linearAdmissibleSet_infinite`, `linearAdmissibleSet_eq_ge_bound`, `primeRadicalSet_infinite`, `linearAdmissibleSet_eq_pos_gt_iff`, `thm3_6_neg_c_counterexample`, `linearAdmissibleSetNeg_eq_pos_gt_iff` |
| Sec. 5.3–5.4: Thm. 33, pair-counting bounds of Section 5.4, Question 34 | `Papers/arxiv_2411_11065/AsymptoticCount.lean` | `radicalCount`, `thm3_11_card_pos_and_rhoZero_pos`, `radicalCount_asymptotic`, `infiniteRhoPairCount_le_sq`, `infiniteRhoPairCount_ge_arnoldGeneralizedSum`, `infiniteRhoPairCount_ge_sum_orderOf`, `sum_orderOf_coprime_eq_moebius`, `infiniteRhoPairCount_ge_sum_orderOf_of_prime_pow`, `arnoldGeneralizedSum_le_sq`, `infiniteRhoPairCount_ge_div_log_of_artin`, `infiniteRhoPairCount_ge_div_log_of_artinConjecture` |
| Umbrella export | `Papers/arxiv_2411_11065.lean` | Re-exports all seven modules |

### Reusable Library Additions

- `PaperLib/NumberTheory/EulerProduct/MertensArithmeticProgression.lean`: Williams's (1974) Mertens theorem for primes in arithmetic progressions (`EulerProduct.tendsto_mertensAPSum_sub_inv_totient_mul_log_log`, `EulerProduct.tendsto_mertensAPProd_mul_rpow_log`, `EulerProduct.isEquivalent_mertensAPProd`, and `EulerProduct.tendsto_prod_primes_Ioc_modEq_one_sub_inv`), proved unconditionally under standard Lean axioms.
- `PaperLib/NumberTheory/Analytic/ArtinPrimitiveRoot.lean`: canonical primitive-root prime counting function `Nat.primitiveRootPrimeCount` and open-conjecture predicates `Nat.ArtinPrimitiveRootConjectureAt` and `Nat.ArtinPrimitiveRootConjecture`, with unconditional sharpness results excluding perfect-square bases.
