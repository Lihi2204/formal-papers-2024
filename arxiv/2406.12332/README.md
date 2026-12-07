# Congruences for Sums of MacMahon's $q$-Catalan Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tewodros Amdeberhan and Roberto Tauraso, *Congruences for sums of MacMahon's $q$-Catalan polynomials* (`arXiv:2406.12332v1`, 2024).

## Formalization Notes

All main theorems and corollaries of Tewodros Amdeberhan and Roberto Tauraso, *Congruences for sums of MacMahon's $q$-Catalan polynomials* (`arXiv:2406.12332v1`), are mathematically valid as stated. During formalization, three intermediate display-level algebraic slips in the proofs of Sections 2 and 5 were identified, verified via counterexamples, and repaired without affecting any main result:

### 1. Section 2 Sub-Central Summation Range (`main.tex`, lines 182–191)

- **Source location**: Section 2, unnumbered display on lines 182–191 of `main.tex`.
- **Note**: On line 161, Tauraso's sub-central identity (`Tauraso 2013`, Theorem 4.2) is stated correctly as a sum over $1 \le k \le n$:
  $$\sum_{k=0}^{n-1} q^{k+1}\binom{2k}{k+1}_q = \sum_{k=1}^{n} \left(\frac{k-1}{3}\right) q^{\frac{1}{3}\left(2k^2 - k\left(\frac{k-1}{3}\right)\right)} \binom{2n}{n+k}_q.$$
  On line 183, the index range is inadvertently written as $\sum_{k=0}^{n-1}$ (which includes a spurious $k = 0$ term and omits the $k = n$ boundary term), and on lines 185–190 the sum is restricted to $1 \le k \le n - 1$, omitting the $k = n$ summand $\left(\frac{n-1}{3}\right) q^{\frac{1}{3}\left(2n^2 - n\left(\frac{n-1}{3}\right)\right)}$. For $3 \mid n$, this omitted $k = n$ term evaluates to $-q^{n(2n+1)/3}$, which is tacitly restored in line 193 when combining with Eq. (2) to obtain $+q^{n(2n+1)/3}$ in Theorem 1.1.
- **Lean counterexamples and repair** (`Papers/arxiv_2406_12332/ErrataCounterexamples.lean` and `Papers/arxiv_2406_12332/CyclotomicReduction.lean`):
  - `Papers.arxiv_2406_12332.not_cyclotomic_three_dvd_section2_line183` and `Papers.arxiv_2406_12332.section2_line183_counterexample_three` prove at $n = 3$ in $\mathbb{Q}[X]$ that $\Phi_3(X)$ (and hence $\Phi_3(X)^2$) does not divide the difference with the shifted range $0 \le k \le n - 1$.
  - `Papers.arxiv_2406_12332.not_cyclotomic_dvd_subcentral_sum_without_top_term` and `Papers.arxiv_2406_12332.section2_line188_counterexample_three` prove at $n = 3$ in $\mathbb{Q}[X]$ that omitting the $k = n$ summand breaks divisibility by $\Phi_3(X)$ and $\Phi_3(X)^2$.
  - `Papers.arxiv_2406_12332.section2_subcentral_congruence_repaired_ring` and `Papers.arxiv_2406_12332.section2_subcentral_congruence_repaired` establish the repaired denominator-cleared congruence modulo $\Phi_n(X)^2$ with the $k = n$ boundary term retained.

### 2. Section 5 Cubic Partial-Fraction Scalar Factor (`main.tex`, line 429)

- **Source location**: Section 5, unnumbered display on line 429 (and the three instantiations on lines 432–434) of `main.tex`.
- **Note**: Line 429 prints
  $$\frac{x(1 - x)}{1 + x^3} = -\frac{2}{1 + x} + \frac{1}{1 - \omega x} + \frac{1}{1 + \omega^2 x},$$
  omitting a factor of $3$ on the left-hand side (the right-hand side equals $\frac{3x(1 - x)}{1 + x^3}$ when $1 - \omega + \omega^2 = 0$). The same factor of $3$ is omitted homogeneously on lines 432–434 and cancels out when forming Eq. (13) on lines 438–440.
- **Lean counterexamples and repair** (`Papers/arxiv_2406_12332/ErrataCounterexamples.lean`):
  - `Papers.arxiv_2406_12332.section5_line429_counterexample` (at $x = 2$, $\omega = e^{\pi i / 3}$) and `Papers.arxiv_2406_12332.section5_line429_root_of_unity_counterexample` (at the Section 5 parameters $N = 2$, $k = 1$, $q = e^{2\pi i / 9}$, $x = q$) prove that the display without the factor $3$ is unequal.
  - `Papers.arxiv_2406_12332.section5_line429_repaired` proves the corrected identity $\frac{3x(1 - x)}{1 + x^3} = -\frac{2}{1 + x} + \frac{1}{1 - \omega x} + \frac{1}{1 + \omega^2 x}$ over any field $K$ with $1 - \omega + \omega^2 = 0$.

### 3. Section 5 Sixth-Degree Partial-Fraction Prefactor (`main.tex`, line 453)

- **Source location**: Section 5, unnumbered display on line 453 of `main.tex`.
- **Note**: Line 450 states the partial-fraction decomposition with prefactor $\frac{1 - \omega^2}{3}$:
  $$\frac{z(1 + \omega z^3)(1 - \omega z)}{1 - z^6} = \frac{1 - \omega^2}{3}\left(\frac{1}{1 - z^{-2}} + \frac{1}{1 + \omega z^2} - \frac{1}{1 - z^{-1}} - \frac{1}{1 + \omega z}\right).$$
  When specializing to $z = q^k$ on line 453, the prefactor $\frac{1 - \omega^2}{3}$ is misprinted as $\frac{1 - \omega^3}{3}$ (which equals $\frac{2}{3}$ since $\omega^3 = -1$, whereas $\frac{1 - \omega^2}{3} \neq \frac{2}{3}$). Because the sum equals $0$, dividing out the nonzero prefactor on lines 457–460 leaves the subsequent deduction unaffected.
- **Lean counterexamples and repair** (`Papers/arxiv_2406_12332/ErrataCounterexamples.lean`):
  - `Papers.arxiv_2406_12332.section5_line453_counterexample` ($\frac{1 - \omega^3}{3} \neq \frac{1 - \omega^2}{3}$ for $\omega = e^{\pi i / 3}$) and `Papers.arxiv_2406_12332.section5_line453_summand_counterexample` (at the Section 5 parameters $N = 3$, $k = 1$, $q = e^{2\pi i / 15}$) prove the inequality with $\frac{1 - \omega^3}{3}$.
  - `Papers.arxiv_2406_12332.section5_line450_repaired` and `Papers.arxiv_2406_12332.section5_line453_repaired` prove the corrected identities with prefactor $\frac{1 - \omega^2}{3}$.

## Source & Attribution

- **Title**: *Congruences for sums of MacMahon's $q$-Catalan polynomials*
- **Author(s)**: Tewodros Amdeberhan, Roberto Tauraso
- **Copyright**: Copyright © 2024 Tewodros Amdeberhan, Roberto Tauraso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12332 (`arXiv:2406.12332v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, intermediate lemmas, propositions, theorems, and corollaries in `main.tex` (Sections 1–6) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. All declarations live inside `namespace Papers.arxiv_2406_12332` and are built directly on the canonical $q$-binomial (`QAnalogue.qBinom`, `QAnalogue.polyQBinom`) and cyclotomic (`Polynomial.cyclotomic`) carriers.

Specifically, the formalization proves:
- MacMahon's $q$-Catalan elements $\mathcal{C}_k(q) = \binom{2k}{k}_q - q \binom{2k}{k+1}_q$ over arbitrary rings and polynomials $\mathcal{C}_k(X) \in R[X]$, small-index values, specialization $\mathcal{C}_k(1) = C_k$, and denominator-cleared defining relations $(1 - q^{k+1})\mathcal{C}_k(q) = (1 - q)\binom{2k}{k}_q$.
- Tauraso's three-step $q$-binomial telescoping identities (`Tauraso 2013`, Theorems 4.1 and 4.2), Sagan's $q$-Lucas congruence (`Sagan 1992`, Theorem 2.2), the $3 \mid n$ case of the Liu–Petrov central $q$-binomial congruence modulo $\Phi_n(q)^2$ (`Liu–Petrov 2020`, Theorem 1.2; Eq. (2)), and the equivalence between Theorem 1.1 and Theorem 1.2 (Eq. (1)) for $3 \mid n$.
- The preparatory partial-fraction transformation (Lemma 3.1, Eq. (4)), root-of-unity logarithmic-derivative identity (Lemma 3.2, Eq. (5)), evaluation Eq. (6), and reductions of Eq. (3) via Eq. (7) to the even-order ($n = 2N$) and odd-order ($n = 2N - 1$) cases.
- Complete algebraic proofs of Lemma 4.1 (Eq. (8), $n = 2N$) and Lemma 5.1 (Eq. (11), $n = 2N - 1$) over arbitrary fields of characteristic not $2$ and over $\mathbb{C}$.
- Theorem 1.2 (Eq. (1)) for primitive $n$-th roots of unity ($3 \mid n$) and Theorem 1.1 modulo $\Phi_n(X)^2$ over $\mathbb{Q}[X]$, over arbitrary commutative $\mathbb{Q}$-algebras, over fields of characteristic not $3$, and in denominator-cleared form over arbitrary commutative rings $R$.
- Both Section 6 consequences of Eq. (14): the trigonometric cosecant-cotangent sum identity and Terence Tao's non-principal Dirichlet character sum identity (Corollary 6.1, Eq. (15)) modulo $2N - 1$ for $N > 1$ with $3 \nmid (2N - 1)$, together with a concrete instantiation for the quadratic character modulo $5$.

## Module Structure

- `Papers/arxiv_2406_12332.lean` — Root module re-exporting all paper modules.
- `Papers/arxiv_2406_12332/Defs.lean` — MacMahon's $q$-Catalan polynomials $\mathcal{C}_k(q)$ and $\mathcal{C}_k(X)$, small evaluations, specialization at $q = 1$, denominator-cleared defining identities, and mod-$3$ Legendre symbol lemmas.
- `Papers/arxiv_2406_12332/TaurasoIdentities.lean` — Three-step $q$-binomial telescoping identity and Tauraso's central and sub-central $q$-binomial sum identities (`Tauraso 2013`, Theorems 4.1–4.2).
- `Papers/arxiv_2406_12332/CyclotomicReduction.lean` — Cauchy's $q$-binomial product identity, Sagan's $q$-Lucas congruence modulo $\Phi_n(X)$, shifted central congruences modulo $\Phi_n(X)^2$, the $3 \mid n$ Liu–Petrov congruence (Eq. (2)), and the reduction equivalence between Theorem 1.1 and Theorem 1.2.
- `Papers/arxiv_2406_12332/PrepIdentities.lean` — Section 3 partial-fraction identity (Lemma 3.1, Eq. (4)), logarithmic-derivative root-of-unity sum (Lemma 3.2, Eq. (5)), evaluation Eq. (6), and reductions Eq. (3) $\leftrightarrow$ Eq. (7) to the even and odd cases.
- `Papers/arxiv_2406_12332/EvenCase.lean` — Section 4 proof of Lemma 4.1 (Eq. (8)) for $n = 2N$ via Eqs. (9)–(10) and auxiliary sums $A_1, \dots, A_6$, $B_1, B_2, B_3$, and $C_1, C_2$.
- `Papers/arxiv_2406_12332/OddCase.lean` — Section 5 proof of Lemma 5.1 (Eq. (11)) for $n = 2N - 1$ via Eqs. (12), (13), and (14) (including divisor- and gcd-filtered generalizations).
- `Papers/arxiv_2406_12332/MainTheorems.lean` — Assembly of Eq. (3), Theorem 1.2 (Eq. (1)), and Theorem 1.1 over $\mathbb{Q}[X]$, $\mathbb{Q}$-algebras, fields of characteristic $\ne 3$, and general commutative rings, plus concrete instantiations at $n = 3, 6, 9$.
- `Papers/arxiv_2406_12332/Applications.lean` — Section 6 circular-function conversion ($\csc$/$\cot$ sum identity) and Terence Tao's non-principal Dirichlet character sum identity (Corollary 6.1, Eq. (15)), plus an explicit witness modulo $5$.
- `Papers/arxiv_2406_12332/ErrataCounterexamples.lean` — Concrete counterexamples and amended statements for the three display-level discrepancies in `arXiv:2406.12332v1` (detailed in `## Formalization Notes`).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2406_12332.*`) |
|:--- |:--- |
| Section 1, $\mathcal{C}_k(q)$ & values | `qCatalan`, `polyQCatalan`, `qCatalan_zero`, `qCatalan_one_right`, `qCatalan_two`, `qCatalan_three`, `qCatalan_one_left`, `one_sub_pow_mul_qCatalan` |
| Theorem 1.1 | `qCatalan_sum_congruence_rat`, `three_mul_qCatalan_sum_congruence`, `three_mul_qCatalan_sum_eval_congruence`, `qCatalan_sum_congruence_field`, `qCatalan_sum_congruence_of_algebra_rat`, `qCatalan_sum_eval_congruence_of_algebra_rat` |
| Theorem 1.2 (Eq. (1)) | `qCatalan_primitive_root_sum_identity`, `qCatalan_primitive_root_sum_cpow_identity` |
| Section 2, Eq. (2) ($3 \mid n$) | `sum_pow_mul_qBinom_central`, `cyclotomic_sq_dvd_sum_pow_mul_polyQBinom_central`, `eval_cyclotomic_sq_dvd_sum_pow_mul_qBinom_central` |
| Section 2, Tauraso (2013) Thm. 4.2 | `sum_pow_succ_mul_qBinom_succ` |
| Section 2, Sagan (1992) $q$-Lucas congruence | `coeff_prod_one_add_C_pow_mul_X`, `cyclotomic_dvd_polyQBinom_sub_choose_mul_polyQBinom`, `eval_cyclotomic_dvd_qBinom_sub_choose_mul_qBinom` |
| Section 2, $\binom{n-1}{k-1}_q$ & $\binom{2n}{n+k}_q$ congruences | `cyclotomic_dvd_X_pow_choose_two_mul_polyQBinom_sub_neg_one_pow`, `cyclotomic_sq_dvd_one_sub_X_pow_mul_polyQBinom_central_shift` |
| Section 2, reduction equivalence | `cyclotomic_sq_dvd_polyQCatalan_sum_iff`, `cyclotomic_sq_dvd_polyQCatalan_sum_iff_of_isPrimitiveRoot`, `polyQCatalan_sum_congruence_of_primitiveRoot_id`, `cyclotomic_sq_dvd_three_mul_polyQCatalan_sum_of_primitiveRoot_id` |
| Section 3, Eq. (3) | `primitive_three_mul_root_sum_eq`, `primitive_three_mul_root_sum_cpow_eq` |
| Lemma 3.1 (Eq. (4)) | `mid_identity_field`, `mid_identity_complex` |
| Lemma 3.2 (Eq. (5)) | `sum_inv_one_sub_inv_mul_primitive_pow` |
| Section 3, Eq. (6) & Eq. (7) | `sum_inv_one_sub_pow_three_mul_sub_one`, `main3n_iff_main3n_new`, `main3n_new_even_iff`, `main3n_new_odd_iff` |
| Lemma 4.1 (Eq. (8)) | `even_case_lemma_field`, `even_case_lemma_complex` (via `pfd_six_mul_div_one_sub_pow_six` for Eq. (9), `pfd_three_mul_div_one_sub_cube` for Eq. (10), `evenA1`–`evenC2`) |
| Lemma 5.1 (Eq. (11)) | `odd_case_lemma_field`, `odd_case_lemma_complex` (via `odd_case_odd2_field` for Eq. (12), `odd_case_odd3_field` for Eq. (13), `odd_case_odd4_field` for Eq. (14)) |
| Section 6, trigonometric conversion & sum | `exp_mul_I_div_one_sub_exp_two_mul_I`, `one_div_one_add_exp_two_mul_I`, `tan_pi_div_two_sub_eq_cot`, `odd4_summand_eq_csc_add_cot_sub_cot`, `sum_csc_add_cot_sub_cot_eq_zero` |
| Section 6, discrete sawtooth & double sums | `odd4_expanded_numerator_eq_zero`, `one_div_one_sub_eq_neg_inv_mul_sum_sawtooth`, `odd4_sawtooth_double_sum_eq_zero`, `odd4_primitiveRoot_double_sum_eq` |
| Corollary 6.1 (Eq. (15)) | `dirichletCharacter_sum_identity`, `dirichletCharacter_sum_identity_mod_five` |
