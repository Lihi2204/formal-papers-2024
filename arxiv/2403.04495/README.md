# Formalization of arXiv:2403.04495: High order congruences for $M$-ary partitions

Lean 4 formalization of Błażej Żmija, *High order congruences for $M$-ary partitions*
(`arXiv:2403.04495`, submitted 2024-03-07).

All declarations live strictly in `namespace Papers.arxiv_2403_04495` and are verified under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
external axiomatic pillars or conjecture axioms. Every sound definition, lemma, generating-series
factorization, Theorem 1.3, Remark 3.1 (Eq. (5)), counterexample to the
Folsom–Homma–Ryu–Tong conjectures (Conjectures 1.1 and 1.2), repaired statement
(Lemma 2.5, Corollary 1.4), and standard-Lean-axiom literal refutation (Corollary 1.5, with zero
downstream dependents) in `main.tex` is formalized.

**Upfront Refutation & Formalization Notes Notice**: Literally as printed in
`main.tex`, Corollary 1.5 (lines 274–276) is refuted under standard
Lean axioms (see [`## Refuted Key Results`](#refuted-key-results) below; zero subsequent paper
results depend on it, and the valid Theorem-1.3 consequences intended in lines 264–272 are
proved alongside the refutations), while typographical/index discrepancies in Corollary 1.4 (lines
254–259) and Lemma 2.5 (lines 396–404) are refuted literally and repaired with all
downstream theorems proved in full. See `## Formalization Notes`.

## Formalization Notes

During formalization of Błażej Żmija, *High order congruences for $M$-ary partitions*
(`arXiv:2403.04495`, `main.tex`), three compiled statements were
found to require refutation or repair under all standing paper assumptions. Every disproof and
amended theorem below is formalized in `namespace Papers.arxiv_2403_04495` strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Corollary 1.5 (`main.tex:274-276`): Literal Specialization of Conjectures 1.1 and 1.2 at $r \in \{1, 2, 3\}, \sigma = 0$

- **Compiled claim (`main.tex:274-276`)**:
  "Conjectures 1.1 and 1.2 are true if $r \in \{1, 2, 3\}$ and $\sigma = 0$."
  This draws on lines 264–272 noting $\gcd(m, \mathrm{lcm}(1, 2)) = \gcd(m, 2)$ and
  $\gcd(m, \mathrm{lcm}(1, 2, 3)) = \gcd(m, 2 \cdot 3)$.
- **Note**:
  In Theorem 1.3 (`main.tex:247`), the modulus product $\prod_{t=2}^r \mathcal{M}(m_t, t - 1)$
  starts at $t = 2$ (omitting $\mu_1 = m_1$ in Conjecture 1.1 and $2$ in Conjecture 1.2) and the
  partition index is $m_1 \cdots m_r n - 1$, which agrees with $m_1 \cdots m_r n - m_1 - c$
  only at $c = 0$ (i.e. $c = 2$ in Conjecture 1.2, since $m_1 = 2$ for factorial partitions).
  Moreover, $\mathcal{M}(m_t, t - 1)$ matches $\mu_t = m_t / \gcd(m_t, P_t)$ up to $t = 4$
  ($\mu_t \mid \mathcal{M}(m_t, t - 1)$ for $2 \le t \le 4$, failing at $t = 5$ for $m_5 = 4$:
  `Papers.arxiv_2403_04495.not_folsomMu_five_dvd_lcmGcdQuot_four`).
- **Standard-Lean-axiom refutations**:
  - `Papers.arxiv_2403_04495.not_folsom_mary_conjecture_sigma_zero_c_zero` and
    `Papers.arxiv_2403_04495.not_folsom_mary_conjecture_sigma_zero_of_mem`: for every
    $r \in \{1, 2, 3\}$, Conjecture 1.1 at $\sigma = 0$ fails even when restricted to $c = 0$ and
    positive partition arguments, witnessed by `constMarySeq 5` ($5 \nmid p_M(5) = 2$,
    $25 \nmid p_M(20) = 5$, and $125 \nmid p_M(120) = 75$).
  - `Papers.arxiv_2403_04495.not_folsom_factorial_conjecture_two`: for `factorialMarySeq` at
    $r = 2, \sigma = 0$, Conjecture 1.2 fails modulo $2!/D_2 = 2$ at both $c = 1$
    ($n = 3$, $2 \nmid p_M(5) = 3$) and $c = 2$ ($n = 4$, $2 \nmid p_M(6) = 5$).
  - `Papers.arxiv_2403_04495.not_folsom_factorial_conjecture_three`: for `factorialMarySeq` at
    $r = 3, \sigma = 0$, Conjecture 1.2 fails modulo $3!/D_3 = 6$ at both $c = 1$
    ($n = 1$, $6 \nmid p_M(5) = 3$) and $c = 2$ ($n = 1$, $6 \nmid p_M(4) = 3$).
- **Valid Theorem-1.3 consequences & downstream impact**:
  - Zero subsequent results in `main.tex` depend on Corollary 1.5.
  - At $r = 1$, $1!/D_1 = 1$ holds trivially (`Papers.arxiv_2403_04495.factorial_modEq_zero_r_one`).
  - Removing $\mu_1$ and fixing $c = 0$ (resp. $c = 2$) yields the valid Theorem-1.3 weakenings for
    $r \le 4$: `Papers.arxiv_2403_04495.prod_folsomMu_Icc_two_dvd_maryPartitionCount`,
    `Papers.arxiv_2403_04495.maryPartitionCount_sub_first_modEq_zero_of_le_four`,
    `Papers.arxiv_2403_04495.factorial_div_two_mul_denom_dvd`, and
    `Papers.arxiv_2403_04495.factorial_modEq_zero_div_two`, jointly witnessed by
    `Papers.arxiv_2403_04495.corollaries_nonvacuity_witness`.

### 2. Corollary 1.4 (`main.tex:254-259`): Modulus Index and Range Qualifier

- **Compiled claim (`main.tex:254-259`)**:
  States "Assume for every prime $p$ that if $p \mid m_r$ then $p \ge r$. Then for every $n$ we
  have $p_M(m_1 m_2 \cdots m_r n - 1) \equiv 0 \pmod{\prod_{t=2}^r m_r}$."
- **Note**:
  1. The printed modulus writes $m_r$ in place of $m_t$ inside $\prod_{t=2}^r m_t$ (so at $r = 3$,
     $m_3^2$ replaces $m_2 m_3$).
  2. Unlike the preceding motivating sentence (`main.tex:252`: "if we assume that $m_r$ has only
     large prime factors for every $r$"), the corollary hypothesis restricts only $m_r$ rather than
     every $m_t$ with $2 \le t \le r$ (and leaves $n, r \ge 1$ implicit from Theorem 1.3).
- **Counterexample and formalization**:
  - `Papers.arxiv_2403_04495.not_cor1_printed`: even when every $m_t$ ($t \ge 1$) has all prime
    factors $\ge t$ and $r, n \ge 1$, the printed modulus $\prod_{t=2}^r m_r$ fails for
    $(m_1, m_2, m_3) = (2, 3, 5)$, $r = 3, n = 1$ ($5^2 = 25 \nmid p_M(29) = 45$).
  - `Papers.arxiv_2403_04495.not_cor1_single_r_hyp`: constraining only $m_r$ fails even with
    the repaired modulus $\prod_{t=2}^r m_t$ for $(m_1, m_2, m_3, m_4) = (2, 3, 2, 5)$,
    $r = 4, n = 1$ ($3 \cdot 2 \cdot 5 = 30 \nmid p_M(59) = 375$).
  - Amended statements proved in full:
    `Papers.arxiv_2403_04495.prod_dvd_maryPartitionCount_of_forall_prime_dvd`,
    `Papers.arxiv_2403_04495.maryPartitionCount_modEq_zero_of_forall_prime_dvd`,
    `Papers.arxiv_2403_04495.maryPartitionCount_modEq_zero_of_all_prime_dvd`,
    `Papers.arxiv_2403_04495.prod_dvd_finiteMaryPartitionCount_of_forall_prime_dvd`, and
    `Papers.arxiv_2403_04495.finiteMaryPartitionCount_modEq_zero_of_forall_prime_dvd`.

### 3. Lemma 2.5 (`main.tex:396-404`): Sign in the Printed $\beta$ Recurrences

- **Compiled claim (`main.tex:381-405`, proof `430-462`)**:
  Defines $\beta_{(j_1, \dots, j_s)}(m_1, \dots, m_r)$ for the expansion
  $$H_{(m_1,\dots,m_r)} = m_1 m_2^2 \cdots m_r^r h_r - \sum_{s=1}^{r-1} \sum_{1 \le j_1 < \dots < j_s \le r} \beta_{(j_1,\dots,j_s)}(m_1,\dots,m_r) H_{(m_{j_1},\dots,m_{j_s})}$$
  with positive signs on the right-hand sides of the second and third recurrence cases (lines
  398–399, 403, and proof lines 453–455, 459).
- **Note**:
  In proof lines 434 and 448, the lower-pole expansion of $m_1 \cdots m_{r-1}^{r-1} U_{m_r}(h_r)$
  enters with a `+` sign on the right-hand side, whereas line 384 writes `-\sum \beta_J H`. Moving
  that sum into `-\sum \beta_J H` negates both non-$j_s = r$ recurrence branches (in particular
  giving $\beta_{(r-s, \dots, r-1)} = -(\dots)\alpha_{m_r, r}(s) - \sum \dots$). Note also that
  the inner sum lower index `s = 0` in proof lines 443 and 448 is empty at $s = 0$ (matching
  $s \ge 1$ in lines 410 and 439).
- **Counterexample and formalization**:
  - `Papers.arxiv_2403_04495.not_exists_beta_printed_rec_two`: at $r = 2$ and $m_1 = m_2 = 2$,
    the printed recurrence yields $\beta_{(1)}(2, 2) = \alpha_{2, 2}(1) = -1$ and
    $\beta_{(2)}(2, 2) = 0$, contradicting the $X^1$-coefficient of
    $H_{(2, 2)} = 8 h_2 - \binom{2}{2} H_{(2)}$ (Example 2.4, line 374).
  - Amended in `Papers.arxiv_2403_04495.betaCoeff` and proved for all $r \ge 1$ and $m_j \ge 1$
    in `Papers.arxiv_2403_04495.auxHSeries_eq_binomialPoleSeries_sub_sum_betaCoeff`. Because
    sign negation preserves divisibility, all downstream results (Lemma 2.7, Lemma 2.8,
    and Theorem 1.3) hold unchanged and are proved in full.

## Source & Attribution

- **Title**: *High order congruences for $M$-ary partitions*
- **Author(s)**: Błażej Żmija
- **Copyright**: Copyright © 2024 Błażej Żmija (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04495 (`arXiv:2403.04495`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Corollary 1.5 (`main.tex:274-276`, `arXiv:2403.04495`)**: Literally
  asserts that Conjectures 1.1 and 1.2 hold when $r \in \{1, 2, 3\}$
  and $\sigma = 0$. As detailed in `## Formalization Notes`, Theorem 1.3 omits the first-factor
  modulus $\mu_1 = m_1$ and fixes the partition shift to $-1 \equiv -m_1 \pmod{m_1}$ ($c = 0$ in
  Conjecture 1.1 and $c = 2$ in Conjecture 1.2). Conjecture 1.1 at $\sigma = 0$ is refuted for
  every $r \in \{1, 2, 3\}$ (even at $c = 0$, via `constMarySeq 5`) by
  `Papers.arxiv_2403_04495.not_folsom_mary_conjecture_sigma_zero_c_zero` and
  `Papers.arxiv_2403_04495.not_folsom_mary_conjecture_sigma_zero_of_mem`; Conjecture 1.2 at
  $\sigma = 0$ is refuted at $r = 2$ and $r = 3$ (for both $c = 1$ and $c = 2$) by
  `Papers.arxiv_2403_04495.not_folsom_factorial_conjecture_two` and
  `Papers.arxiv_2403_04495.not_folsom_factorial_conjecture_three` (while at $r = 1$,
  $1!/D_1 = 1$ gives `Papers.arxiv_2403_04495.factorial_modEq_zero_r_one`).
  Standing-hypothesis non-vacuity and the true Theorem-1.3 weakenings (omitting $\mu_1 = m_1$ and
  fixing $c = 0$, resp. $c = 2$, valid for $r \le 4$) are proved in
  `Papers.arxiv_2403_04495.corollaries_nonvacuity_witness`,
  `Papers.arxiv_2403_04495.prod_folsomMu_Icc_two_dvd_maryPartitionCount`,
  `Papers.arxiv_2403_04495.maryPartitionCount_sub_first_modEq_zero_of_le_four`,
  `Papers.arxiv_2403_04495.factorial_div_two_mul_denom_dvd`, and
  `Papers.arxiv_2403_04495.factorial_modEq_zero_div_two`.
  Downstream results not formalized (depend on refuted Corollary 1.5): None — Corollary 1.5 is the
  final corollary of Section 1 and no subsequent results in `main.tex`
  depend on it.

Two further typographical/index discrepancies in Corollary 1.4 (`main.tex:254-259`) and Lemma 2.5
(`main.tex:396-404`) are refuted literally and repaired cleanly with all downstream
theorems proved in full; see `## Formalization Notes`.

## Scope Notes

- Eq. (1) (`main.tex:179`) is cited in Section 1 from prior work of Andrews,
  Gupta, and Rødseth–Sellers (`[Anda, Gup, RS]`) for arbitrary base-$m$ digit sums $\sigma$. In
  keeping with Section 1 (`main.tex:135, 233`), `MainCongruence.lean` proves the $\sigma = 0$
  specialization (`Papers.arxiv_2403_04495.pow_div_c_dvd_mAryPartitionCount`,
  `Papers.arxiv_2403_04495.mAryPartitionCount_modEq_zero_of_const`) as a consequence of the
  paper's generating-series machinery.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_04495.lean` | Top-level entry point exporting all submodules |
| [`Papers/arxiv_2403_04495/Partitions.lean`](Papers/arxiv_2403_04495/Partitions.lean) | Infinite and $L$-truncated $M$-ary partitions, generating series $F_M(X)$, block-step recurrence, Remark 3.1, Folsom–Homma–Ryu–Tong counterexamples |
| [`Papers/arxiv_2403_04495/BinomialOperators.lean`](Papers/arxiv_2403_04495/BinomialOperators.lean) | Arithmetic quotients $\mu(a, b)$ and $\mathcal{M}(m, r)$, decimation operators $U_m$, pole series $h_r(X)$, Rødseth–Sellers $\alpha_{m, r}(i)$ API |
| [`Papers/arxiv_2403_04495/AuxiliarySeries.lean`](Papers/arxiv_2403_04495/AuxiliarySeries.lean) | Auxiliary series $H_{(m_1, \dots, m_r)}$, low-order examples, repaired $\beta_J$ recurrences and printed-sign refutation, coefficient divisibilities |
| [`Papers/arxiv_2403_04495/MainCongruence.lean`](Papers/arxiv_2403_04495/MainCongruence.lean) | Generating-series factorization Eq. (4), Theorem 1.3, $\sigma = 0$ $m$-ary specialization |
| [`Papers/arxiv_2403_04495/Corollaries.lean`](Papers/arxiv_2403_04495/Corollaries.lean) | Amended Corollary 1.4, primorial–LCM bridges, valid Theorem-1.3 weakenings and literal refutations of Corollaries 1.4 and 1.5 |

## Source Correspondence

| Source item (`main.tex`) | Lean declarations (`Papers.arxiv_2403_04495.*`) | Status |
|:--- |:--- |:--- |
| Binary benchmark $b_2(5) = 4$ (`main.tex:163-167`) | `mAryPartitionCount_two_five` | Faithful |
| Eq. (1) at $\sigma = 0$ (`main.tex:179`) | `pow_div_c_dvd_mAryPartitionCount`, `mAryPartitionCount_modEq_zero_of_const` | Faithful ($\sigma = 0$ case proved in paper) |
| Admissible $M$-sequences, $M_r$, $p_M(n)$ (`main.tex:193-201`) | `IsMarySeq`, `IsFiniteMarySeq`, `maryPart`, `IsMaryPart`, `maryPartitions`, `maryPartitionCount`, `finiteMaryPartitionCount` | Faithful |
| Conjectures 1.1 & 1.2 + counterexamples (`main.tex:205-233`) | `folsomMu`, `maryDigitSum`, `folsomFactorialDenom`, `maryPartitionCount_factorialMarySeq_counterexample`, `not_folsom_mary_conjecture`, `not_folsom_factorial_conjecture`, `not_folsom_factorial_conjecture_sigma` | Faithful (paper counterexamples) |
| $\mu(a, b)$ and $\mathcal{M}(m, r)$ (`main.tex:236-240`) | `gcdQuot`, `lcmGcdQuot`, `gcd_Icc_gcdQuot_eq_lcmGcdQuot` | Faithful |
| Theorem 1.3 (`main.tex:244-249`) | `prod_lcmGcdQuot_dvd_maryPartitionCount`, `maryPartitionCount_modEq_zero`, `maryPartitionCount_maryPart_modEq_zero`, `prod_lcmGcdQuot_dvd_finiteMaryPartitionCount`, `finiteMaryPartitionCount_modEq_zero` | Faithful |
| Corollary 1.4 (`main.tex:254-259`) | `prod_dvd_maryPartitionCount_of_forall_prime_dvd`, `maryPartitionCount_modEq_zero_of_all_prime_dvd`, `prod_dvd_finiteMaryPartitionCount_of_forall_prime_dvd`, `not_cor1_printed`, `not_cor1_single_r_hyp` | Disproved literally & repaired (`## Formalization Notes`) |
| Primorial–LCM identities (`main.tex:264-272`) | `folsomMu_eq_lcmGcdQuot_of_le_three`, `folsomMu_dvd_lcmGcdQuot_pred`, `not_folsomMu_five_dvd_lcmGcdQuot_four` | Faithful |
| Corollary 1.5 (`main.tex:274-276`) | `not_folsom_mary_conjecture_sigma_zero_c_zero`, `not_folsom_mary_conjecture_sigma_zero_of_mem`, `not_folsom_factorial_conjecture_two`, `not_folsom_factorial_conjecture_three`; weakenings `prod_folsomMu_Icc_two_dvd_maryPartitionCount`, `factorial_modEq_zero_r_one`, `factorial_div_two_mul_denom_dvd` | Refuted literally & weakenings proved (`## Formalization Notes`) |
| Lemma 2.1 (`main.tex:292-305`) | `rodsethAlpha`, `rodsethAlpha_choose_eq`, `existsUnique_rodsethAlpha`, `rodsethAlpha_self`, `two_mul_rodsethAlpha_pred`, `rodsethAlpha_pred` | Faithful |
| Generating series $F_M(q)$ (`main.tex:308-315`) | `maryGenSeries`, `maryGenSeries_eq_invOneSubPow_mul_expand`, `finiteMaryGenSeries_eq_prod`, `hasProd_maryGenSeries`, `maryGenSeries_eq_tprod` | Faithful |
| $U_m$ operator & Lemma 2.2 (`main.tex:317-339`) | `atkinU`, `atkinU_X_mul`, `coeff_atkinU_X_mul_of_pos`, `coeff_atkinU_X_mul_eq_extend`, `atkinU_mul_expand` | Faithful |
| Pole series $h_r$ & Lemma 2.3 (`main.tex:343-357`) | `binomialPoleSeries`, `atkinU_binomialPoleSeries`, `atkinU_binomialPoleSeries_eq_sum_Icc_zero` | Faithful |
| Series $H_{(m_1,\dots,m_r)}$ & Example 2.4 (`main.tex:359-378`) | `auxHSeries`, `auxHSeries_nil`, `auxHSeries_concat`, `auxHSeries_singleton_eq`, `auxHSeries_pair_eq`, `auxHSeries_triple_eq` | Faithful |
| Lemma 2.5 (`main.tex:381-462`) | `prefProd`, `betaCoeff`, `auxHSeries_eq_binomialPoleSeries_sub_sum_betaCoeff`, `not_exists_beta_printed_rec_two` | Disproved literally & repaired (`## Formalization Notes`) |
| Lemma 2.6 (`main.tex:509-544`) | `mul_rodsethAlpha_eq_sum_Icc`, `gcdQuot_mul_dvd_rodsethAlpha`, `gcdQuot_dvd_rodsethAlpha` | Faithful |
| Lemma 2.7 (`main.tex:546-602`) | `prod_gcdQuot_dvd_betaCoeff`, `pow_div_gcd_two_dvd_betaCoeff_const` | Faithful |
| Lemma 2.8 (`main.tex:609-614`) | `prod_lcmGcdQuot_dvd_coeff_auxHSeries`, `prod_lcmGcdQuot_dvd_coeff_auxHSeries_Ico`, `prod_lcmGcdQuot_dvd_coeff_auxHSeries_list`, `pow_div_gcd_two_pow_dvd_coeff_auxHSeries_replicate` | Faithful |
| Eq. (4) & proof of Theorem 1.3 (`main.tex:620-640`) | `maryStepSeries_eq_auxHSeries_mul_maryGenSeries`, `finiteMaryStepSeries_eq_auxHSeries_mul_finiteMaryGenSeries` | Faithful |
| Remark 3.1 & Eq. (5) (`main.tex:643-658`) | `one_sub_X_mul_mk_maryPartitionCount_mul_sub_one`, `maryPartitionCount_mul_sub_one`, `natCast_maryPartitionCount_mul_sub` | Faithful |
