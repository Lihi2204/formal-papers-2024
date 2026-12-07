# Formalization of *Linear Congruences and a Conjecture of Bibak* (`arXiv:2403.01923v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Linear Congruences and a Conjecture of Bibak*
- **Author(s)**: C. G. Karthick Babu, Ranjan Bera, B. Sury
- **Copyright**: Copyright © 2024 C. G. Karthick Babu, Ranjan Bera, B. Sury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.01923 (`arXiv:2403.01923v1`, 2024-03-04); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This Lean 4 formalization covers **100%** of the compiled definitions, constructions, intermediate
lemmas, theorems, corollaries, specializations, and numerical illustrations in
`main.tex` (`arXiv:2403.01923v1`, Sections 1–6). Every declaration
in the project sits strictly inside `namespace Papers.arxiv_2403_01923`, builds on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`GaussSum.oddGaussSign`, `ZMod.ramanujanSum`,
`ZMod.intRamanujanSum`, `gaussSum`, `ZMod.stdAddChar`, `Nat.Partition`, `MvPowerSeries`),
contains zero `sorry`, and uses **only standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) — with zero additional axioms, zero external axiomatized theorems, and zero unproved
conjecture hypotheses.

Six mathematical statement discrepancies in `arXiv:2403.01923v1` (affecting Corollary 1.1,
Section 2 unit-coefficient $k \ge 3$ square existence, Theorem 2, Corollary 1.2, Theorem 3
Parts 1–2, and Lemma 1) were identified during formalization; each is proved via a concrete
counterexample and formalized in repaired form (see [Formalization Notes](#formalization-notes)).

## Module Map

| Module | Contents & Main Results |
| :--- | :--- |
| [`../arxiv-2403.01923.lean`](Papers/arxiv_2403_01923/) | Top-level umbrella importing all submodules |
| [`Preliminaries.lean`](Papers/arxiv_2403_01923/Preliminaries.lean) | Additive character `expChar`, Lehmer's solvability and counting theorems (`exists_isLinearCongruenceSol_iff`, `linearCongruenceCount_of_dvd`), restricted counts (`squareSolutionCount`, `strictOrderedSolutionCount`, `subsetSumCount`, `blockOrderedSolutionCount`, `distinctSolutionCount`), and DFT / Fourier inversion (`arithDFT`, `arithFourierInv`) |
| [`GaussRamanujan.lean`](Papers/arxiv_2403_01923/GaussRamanujan.lean) | General Gauss sum reduction (`gaussSum_mulShift_stdAddChar_of_dvd`, `gaussSum_mulShift_stdAddChar_of_coprime`), counterexamples to the unedited shift divisor and non-coprime norm claims, Gauss's sign theorem (`gaussSum_of_real_isPrimitive_odd` on `GaussSum.oddGaussSign`), and Ramanujan sums (`ramanujanSum_eq_holder`, `multiplicative_ramanujanSum_right_iff_moebius_eq_one` on `ZMod.ramanujanSum` / `ZMod.intRamanujanSum`) |
| [`Partitions.lean`](Papers/arxiv_2403_01923/Partitions.lean) | Euler's analytic partition product (`hasSum_card_partition_mul_pow` for `‖q‖ < 1`), bivariate infinite generating series (`restrictedPartGenSeries`, `distinctRestrictedPartGenSeries`) and exact coefficient identities for arbitrary sets `A ⊆ ℤ_{>0}` (Lemma 3), univariate $f_A(q)$ (`coeff_univarRestrictedPartGenSeries`), and `{1, …, a}` specializations (`coeff_Icc_one_prod_inv_one_sub`) |
| [`MultiBlockPartitions.lean`](Papers/arxiv_2403_01923/MultiBlockPartitions.lean) | Multi-block bivariate infinite product (`multiBlockPartGenSeries`, `multiBlockPartCount`, `coeff_multiBlockPartGenSeries`) across $t$ partition blocks $A_0, \dots, A_{t-1} \subseteq \mathbb{Z}_{>0}$ |
| [`SquareDecomp.lean`](Papers/arxiv_2403_01923/SquareDecomp.lean) | Hensel's lemma (`hensel_lift_unique`), Stangl's square-counting recursion (`zmodSquareCount`, `zmodQuadResidueCount`, `zmodSquareCount_prime_pow_add_two`), prime-power square indicator decomposition (`sum_squareChar_expChar_prime_pow`), multiplicativity of `squareSolutionCount` (`squareSolutionCount_mul_of_coprime`), and Legendre-character Gauss sums (`gaussSum_mulShift_legendreInducedChar`) |
| [`SquareSolutions.lean`](Papers/arxiv_2403_01923/SquareSolutions.lean) | Explicit formula for square solutions modulo odd `n` (`squareSolutionCount_eq_prod_primeFactors`), repaired coprime specialization (`squareSK_eq_coprime`), quadratic-residue specialization (`squareSK_eq_of_legendreSym_eq_one`), counterexample (`counterexample_squareCorollary`), and modulo `9` benchmark (`squareSolutionCount_nine_two_benchmark`) |
| [`SquareExistence.lean`](Papers/arxiv_2403_01923/SquareExistence.lean) | Subset-sum & Hull existence criteria (`exists_squareSolution_odd_of_subset`, `hull_sum_two_squares_prime_pow_of_coprime`, `hull_sum_three_squares_prime_pow_of_dvd`), repaired $k \ge 3$ existence for odd $n$ (`squareSolutionCount_pos_of_three_le_of_odd`), even-modulus counterexample (`counterexample_three_squares_even`), $k = 1$ equivalence (`squareSolutionCount_one_iff_isSquare`), and modulo `9` / `27` illustrations |
| [`DistinctSolutions.lean`](Papers/arxiv_2403_01923/DistinctSolutions.lean) | Bibak–Kapron–Srinivasan distinct-solutions formula (`distinctSolutionCount_of_subset_sum_coprime`), Schönemann's theorem (`distinctSolutionCount_prime_zero`), and the cyclotomic root-of-unity polynomial identity (`prod_one_sub_expChar_X`, `prod_one_sub_mul_expChar`) |
| [`BlockOrderedGenFun.lean`](Papers/arxiv_2403_01923/BlockOrderedGenFun.lean) | Formal power series evaluation of antitone block exponential sums (`sum_antitone_expChar_eq_coeff_powerSeries`) and multi-block generating function evaluation of the block-ordered DFT (`sum_blockOrderedSolutionCount_const_dft_eq_coeff_multiBlock`) |
| [`BlockOrderedSolutions.lean`](Papers/arxiv_2403_01923/BlockOrderedSolutions.lean) | Blockwise non-increasing congruence counts (`blockOrderedSolutionCount_eq_sum_divisors`, `blockOrderedSolutionCount_of_common_gcd` on `ZMod.intRamanujanSum`), counterexamples to the omitted filter and equal-gcd discrepancies, Bibak and Lehmer specializations, and modulo `6` (`63`) and modulo `4` (`24`) illustrations |
| [`OrderedSolutions.lean`](Papers/arxiv_2403_01923/OrderedSolutions.lean) | Repaired strictly ordered congruence formula (`strictOrderedSolutionCount_of_dvd` on `ZMod.intRamanujanSum`), Ramanathan and cyclic subset-sum specializations (`subsetSumCount_zmod_univ`), equal-coefficient distinct-solution formula (`distinctSolutionCount_const_of_dvd`), errata counterexamples, and recovery of the coprime equal-coefficient theorem (`distinctSolutionCount_const_recover_bks`) |

## Formalization Notes

This file records the mathematical statement discrepancies identified while formalizing
C. G. Karthick Babu, Ranjan Bera, and B. Sury, *"Linear Congruences and a Conjecture of Bibak"*
(`arXiv:2403.01923v1`, compiled source `main.tex`). Each item is
accompanied by a machine-checked counterexample and a repaired formulation proved under standard
Lean axioms inside `namespace Papers.arxiv_2403_01923`.

### Statement Discrepancies

### 1. Coprime Specialization of $S_K$ (Corollary 1.1, label `square corollary`, `main.tex` lines 168–174)

- **Source statement**: Under $n = p^\ell$ and $(a_i, p^\ell) = 1 = (b, p^\ell)$ for all $i$,
  the corollary writes $S_K$ as a $|K|$-th power
  $$\left(\sum_{\substack{j = 0 \\ j \equiv 0 \pmod 2}}^{\ell - 1} \phi(p^{\ell - j})\right)^{|K|} +
  \sum_{m = 1}^{p - 1} e\left(\frac{-bm}{p}\right) \left(-p^{\ell - 1} +
  \sum_{\substack{j = 2 \\ j \equiv 0 \pmod 2}}^{\ell - 1} \phi(p^{\ell - j}) +
  \varepsilon_p \left(\frac{m}{p}\right) p^{\ell - 1/2}\right)^{|K|}.$$
- **Discrepancy**: In the proof (`main.tex` line 886), replacing $a_i m$ by $m$ inside the
  Legendre symbol drops the factor $\left(\frac{a_i}{p}\right)$ from
  $\left(\frac{a_i m / p^{\ell - j - 1}}{p}\right) = \left(\frac{a_i}{p}\right)\left(\frac{m / p^{\ell - j - 1}}{p}\right)$.
  The stated $|K|$-th power formula only holds when $\left(\frac{a_i}{p}\right) = 1$ for every
  $i \in K$; in general, $\left(\frac{a_i}{p}\right)$ remains inside the product over $i \in K$.
- **Counterexample**: Taking $p = 3$, $\ell = 1$, $k = 2$, $a = (1, 2)$, $b = 1$, and $K = \{2\}$
  (index `1` in `Fin 2`), all coprimality conditions $(1, 3) = (2, 3) = (1, 3) = 1$ hold, yet the
  exact value is $S_{\{2\}} = 0$ (giving $S_3(1; 1, 2) = 1$), whereas the unedited formula yields
  $6$ (and would yield $S_3(1; 1, 2) = 2$).
- **Lean formalization**: Disproof in `counterexample_squareCorollary`; repaired general formula in
  `squareSK_eq_coprime` and quadratic-residue specialization in `squareSK_eq_of_legendreSym_eq_one`
  (`Papers/arxiv-2403.01923/SquareSolutions.lean`).

### 2. Ramanujan-Sum Argument in $N_n(k, a, b)$ and $D_n(b; a, \dots, a)$ (Theorem 2, label `strict ord thm`, `main.tex` lines 182–189; Corollary 1.2, label `to strict ord thm`, `main.tex` lines 323–329)

- **Source statement**: For $f = (a, n)$ and $f \mid b$, both formulas end with $C_d(b)$ (with
  Theorem 2 giving $\frac{(-1)^k f}{n} \sum_{d \mid (n/f, k)} (-1)^{k/d} \binom{n/d}{k/d} C_d(b)$
  and Corollary 1.2 multiplying by $k!$).
- **Discrepancy**: In the reduction at `main.tex` lines 1000–1002, substituting $m$ by $f$ copies
  modulo $n / f$ yields $\sum_{q=0}^{f-1} e(-b(m_0 + q(n/f))/n) = f e(-(b/f) m_0 / (n/f))$ when
  $f \mid b$ (and $0$ when $f \nmid b$), so the Ramanujan-sum factor is $C_d(b / f)$ rather than
  $C_d(b)$.
- **Counterexample**: At $n = 4$, $k = 2$, $a = 2$, and $b = 2$, we have $f = (2, 4) = 2 \mid 2$,
  and the actual counts are $N_4(2, 2, 2) = 4$ and $D_4(2; 2, 2) = 8$, whereas the unedited
  formulas with $C_d(2)$ evaluate to $2$ and $4$, respectively.
- **Lean formalization**: Disproofs in `counterexample_strict_ord_thm_unedited_ramanujan` and
  `counterexample_cor_const_unedited_ramanujan`; repaired statements (covering both $f \nmid b$ and
  $f \mid b$) in `strictOrderedSolutionCount_eq_zero_of_not_dvd`,
  `strictOrderedSolutionCount_of_dvd`, `distinctSolutionCount_const_eq_zero_of_not_dvd`, and
  `distinctSolutionCount_const_of_dvd` (`Papers/arxiv-2403.01923/OrderedSolutions.lean`).

### 3. Omitted Divisibility Filter in Block-Ordered General Formula (Theorem 3, Part 1, label `perm thm`, `main.tex` lines 225–228)

- **Source statement**: The outer sum runs over all $d_1 \mid n, \dots, d_t \mid n$ with binomial
  terms $\binom{d_i + k_i d_i / n}{k_i d_i / n}$.
- **Discrepancy**: From the generating series $(1 - z_i^{n / d_i})^{-d_i}$, the coefficient of
  $z_i^{k_i}$ vanishes unless $(n / d_i) \mid k_i$, and otherwise $k_i d_i / n$ is not an integer.
- **Witness**: Even in the paper's own modulo $6$ illustration ($n = 6, k_1 = 2, a_1 = 2$), at
  $m = 1$ one has $d_1 = (2 \cdot 1, 6) = 2 \mid 6$, yet $n / d_1 = 3 \nmid 2$, so
  $k_1 d_1 / n = 2 / 3 \notin \mathbb{Z}$.
- **Lean formalization**: Witness in `counterexample_perm_thm_part1_missing_filter`; repaired
  statement with explicit `(n / ds i) ∣ ks i` filter in `blockOrderedSolutionCount_eq_sum_divisors`
  (`Papers/arxiv-2403.01923/BlockOrderedSolutions.lean`).

### 4. Divisibility Guard and Ramanujan-Sum Argument in Equal-GCD Block-Ordered Formula (Theorem 3, Part 2, label `perm thm`, `main.tex` lines 229–236)

- **Source statement**: Assuming $(a_i, n) = f$ for all $i$, the second display states
  $$M_n(k_1, \dots, k_t, a_1, \dots, a_t, b) = \frac{f}{n}
  \sum_{d \mid (n/f, k_1, \dots, k_t)} \frac{n^t}{(n + k_1) \cdots (n + k_t)}
  \binom{\frac{n+k_1}{d}}{\frac{k_1}{d}} \cdots \binom{\frac{n+k_t}{d}}{\frac{k_t}{d}} C_d(b).$$
- **Discrepancies**:
  1. When $f \nmid b$, the congruence $\sum_{i=1}^t a_i \sum_j x_{i, j} \equiv b \pmod n$ has no
     solutions ($M_n = 0$), which the unedited formula omits.
  2. When $f \mid b$, the exponential sum yields $f C_d(b / f)$ rather than $f C_d(b)$ (matching
     Item 2 above).
- **Counterexamples**: For $n = 4, t = 1, k_1 = 2, a_1 = 2$ ($f = 2$): at $b = 1$, $M_4 = 0$
  whereas the unedited display evaluates to $4$; at $b = 2$, $M_4 = 4$ whereas the unedited display
  with $C_d(2)$ evaluates to $6$.
- **Lean formalization**: Disproofs in `counterexample_perm_thm_part2_not_dvd` and
  `counterexample_perm_thm_part2_unedited_ramanujan`; repaired statements in
  `blockOrderedSolutionCount_eq_zero_of_not_dvd_gcd` and
  `blockOrderedSolutionCount_of_common_gcd` (`Papers/arxiv-2403.01923/BlockOrderedSolutions.lean`).

### 5. Shift Quotient and Non-Coprime Norm in Induced Gauss Sum Reduction (Lemma 1, label `gen sum lem`, `main.tex` lines 478–491)

- **Source statement**: For a non-principal character $\chi$ modulo $n$ induced by a primitive
  character $\chi^\star$ modulo $n^\star$, Lemma 1 defines $r = \frac{n}{(m, n^\star)}$ and
  concludes unconditionally that $\lvert \tau_m(\chi^\star) \rvert = \sqrt{n^\star}$.
- **Discrepancies**:
  1. In Montgomery–Vaughan Theorem 9.12, the quotient is $r = \frac{n}{(m, n)}$ rather than
     $\frac{n}{(m, n^\star)}$. At $n = 9, n^\star = 3, \chi^\star = (\frac{\cdot}{3}), m = 9$,
     we have $\tau_9(\chi) = 0$, whereas $r_{\mathrm{bad}} = 9 / (9, 3) = 3$ gives
     $n^\star \mid r_{\mathrm{bad}}$ and a nonzero product.
  2. For a primitive character $\chi^\star$ modulo $n^\star$,
     $\lvert \tau_m(\chi^\star) \rvert = \sqrt{n^\star}$ holds under $\gcd(m, n^\star) = 1$; at
     $n^\star = 3, m = 3$, $\tau_3(\chi^\star) = 0 \ne \sqrt{3}$.
- **Lean formalization**: Disproofs in `counterexample_gen_sum_lem_r_def` and
  `counterexample_gen_sum_lem_noncoprime_norm`; repaired formulas in
  `gaussSum_mulShift_stdAddChar_of_dvd` and
  `norm_gaussSum_mulShift_stdAddChar_of_isPrimitive_of_coprime`
  (`Papers/arxiv-2403.01923/GaussRamanujan.lean`).

### 6. Missing Odd-Modulus Hypothesis in $k \ge 3$ Unit-Coefficient Square Existence (Section 2, `main.tex` line 395)

- **Source statement**: In Section 2 (`main.tex` lines 348–351 introduce an arbitrary positive
  integer $n$), after quoting Hull's conditions (i)–(ii) for $n = p^\ell$ with $p$ an odd prime,
  line 395 concludes unconditionally: *"As a result, (1) has a square solution whenever
  $k \geq 3$ and $a_1 = \dots = a_k = 1$."*
- **Discrepancy**: Hull's sufficient conditions (i)–(ii) apply only to odd prime powers $p^\ell$;
  without requiring $n$ to be odd, the claim fails at even moduli divisible by $4$ or $8$.
- **Counterexample**: At $n = 8$, $k = 3$, $a = (1, 1, 1)$, and $b = 7$, the squares modulo $8$ are
  $\{0, 1, 4\}$, so no triple $(x_1, x_2, x_3)$ of squares modulo $8$ sums to $7 \pmod 8$
  ($S_8(7; 1, 1, 1) = 0$).
- **Lean formalization**: Disproof in `counterexample_three_squares_even`; repaired existence
  theorem under `(hodd : Odd n)` in `squareSolutionCount_pos_of_three_le_of_odd`
  (`Papers/arxiv-2403.01923/SquareExistence.lean`).

### Typographical Notes

The following minor typographical slips in `main.tex` do not affect
the mathematical statements formalized here:

- Lines 131–149: $p^{\ell_q}$ and $p$ are printed without the subscript $q$ ($p_q^{\ell_q}, p_q$).
- Line 364: $\mathbb{Z}_9^2$ is printed in place of $\mathbb{Z}_{27}^2$.
- Line 395: $y_1 + \dots + y_n$ is printed in place of $y_1 + \dots + y_k$.
- Line 568: "the function $b \to C_n(b)$ is multiplicative" refers to $n \mapsto C_n(b)$.
- Line 945: $e(j_i m / n)$ omits the factor $a_i$ in $e(j_i a_i m / n)$.
