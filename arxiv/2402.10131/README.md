# A Study of Monogenity of Binomial Composition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Anuj Jakhar, Ravi Kalwaniya, Prabhakar Yadav
- **Title**: *A Study of monogenity of Binomial Composition*
- **Source**: `arXiv:2402.10131v1` (*Acta Arithmetica*, 2025, DOI `10.4064/aa250406-17-6`)
- **Umbrella module**: `Papers.arxiv_2402_10131`
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing
*A Study of monogenity of Binomial Composition* by Anuj Jakhar, Ravi Kalwaniya, and Prabhakar
Yadav (`arXiv:2402.10131v1`, `main.tex`). Each entry includes a
compiling Lean counterexample on irreducible integer polynomials satisfying the standing hypotheses
of the paper, together with the amended statement proved in the formalization.

---

### 1. Sign Exponent in the Discriminant Formula (`\eqref{eq:1.1}`, Lemma `\ref{disc lemma}`)

- **Source location**: `main.tex`, Section 1 Equation `\eqref{eq:1.1}`
  (line 338) and Section 2 Lemma `\ref{disc lemma}` Equation `\eqref{discriminant}` (line 425).
- **Note**: The source writes
  $$D_F = (-1)^{\frac{n(n-1)}{2} + m} (mn)^{mn} a^{m(n-1)} ((-b)^n - a)^{m-1}.$$
  Since $\deg F = mn$, Lemma `\ref{2.1lemma}` contributes $(-1)^{\frac{mn(mn-1)}{2}}$ rather than
  $(-1)^{\frac{n(n-1)}{2}}$, while $\mathcal{N}_{K/\mathbb{Q}}(\theta^{m-1}) =
  ((-1)^{mn}((-b)^n - a))^{m-1} = ((-b)^n - a)^{m-1}$ (as $m(m-1)$ is even) and
  $\mathcal{N}_{K/\mathbb{Q}}(z^{n-1}) = (-1)^{m(n-1)} a^{m(n-1)}$. Thus the exact sign is
  $(-1)^{\frac{mn(mn-1)}{2} + m(n-1)}$.
- **Counterexamples**:
  - At $m = 1, n = 3, a = 2, b = 0$ ($F(x) = x^3 - 2$), the source formula gives
    $(-1)^{3 + 1} 3^3 2^2 (-2)^0 = +108$, whereas $D_{x^3 - 2} = -108$.
  - At $m = 2, n = 2, a = 2, b = 2$ ($F(x) = (x^2 - 2)^2 - 2$), the source formula gives
    $(-1)^{1 + 2} 4^4 2^2 (2)^1 = -2048$, whereas $D_{(x^2 - 2)^2 - 2} = +2048$.
- **Amended formalization**: `Papers.arxiv_2402_10131.discr_binomial_comp` and
  `Papers.arxiv_2402_10131.discr_minpoly_binomial_comp` in `Papers/arxiv_2402_10131/Preliminaries.lean` prove
  $$D_F = (-1)^{\frac{mn(mn-1)}{2} + m(n-1)} (mn)^{mn} a^{m(n-1)} ((-b)^n - a)^{m-1}$$
  over every commutative ring for all $m \ge 1, n \ge 1$.

---

### 2. Omitted Factor in Case (iv) of Theorem `\ref{1.1}`

- **Source location**: `main.tex`, Section 1 Theorem `\ref{1.1}`(iv)
  (line 353) and Section 3 Proof of Theorem `\ref{1.1}`, Case (iv) (lines 519–527).
- **Note**: In Section 3 line 519, the binomial expansion yields
  $$F(x) = (x^s - b)^{n p^j} + n (x^s - b)^{(n - 1)p^j} \left( \sum_{i = 1}^{p^j - 1} \binom{p^j}{i} (x^s - b)^{p^j - i} b^i + b^{p^j} - b \right) + p^2 N_1(x) - a.$$
  When distributing $(x^s - b)^{(n - 1)p^j}$ across the sum in lines 520 and 526 (and in Theorem
  `\ref{1.1}`(iv), line 353), the factor $(x^s - b)^{(n - 1)p^j}$ multiplying $n(b^{p^j} - b)$ is
  omitted. The true modulo-$p^2$ remainder polynomial is
  $$\mathrm{caseIvRemainder}(p, n, j, s, a, b) = (a^{p^j} - a) + n \sum_{i = 1}^{p - 1} \binom{p^j}{i p^{j - 1}} (x^s - b)^{n p^j - i p^{j - 1}} b^i + n (b^{p^j} - b) (x^s - b)^{(n - 1)p^j}.$$
- **Compiling counterexample**: Let $m = 3, n = 4, a = 13, b = 2$, so $F(x) = (x^3 - 2)^4 - 13$,
  and take $p = 3$.
  - `Papers.arxiv_2402_10131.irreducible_caseIv_counterexample` proves $F(x)$ is monic and irreducible over
    $\mathbb{Q}$ (generating a degree-$12$ number field $K = \mathbb{Q}(\theta)$), and
    `Papers.arxiv_2402_10131.three_dvd_discr_caseIv_counterexample` proves $3 \mid D_F$, while $3 \nmid abn = 104$
    and $3 \mid m = 3$ ($j = 1, s = 1$).
  - `Papers.arxiv_2402_10131.paper_caseIv_condition_fails_counterexample` proves that the un-multiplied
    remainder divides by $3$ to $Q_{\mathrm{paper}}(x) = 728 + 8(x - 2)^{11} + 16(x - 2)^{10} + 8$,
    which vanishes at $x = 1$ modulo $3$, so $x - 1$ divides both $(x - 2)^4 - 13$ and
    $Q_{\mathrm{paper}}(x)$ modulo $3$ (violating coprimality).
  - `Papers.arxiv_2402_10131.three_not_dvd_index_caseIv_counterexample` proves that the true quotient
    $Q(x) = 728 + 8(x - 2)^{11} + 16(x - 2)^{10} + 8(x - 2)^9$ is coprime to $(x - 2)^4 - 13$ modulo
    $3$, and therefore $3 \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$.
- **Amended formalization**: `Papers.arxiv_2402_10131.caseIvRemainder` and
  `Papers.arxiv_2402_10131.exists_case_iv_expansion` (`Papers/arxiv_2402_10131/Congruences.lean`), and
  `Papers.arxiv_2402_10131.not_dvd_index_binomial_comp_iff` (`Papers/arxiv_2402_10131/MainTheorem.lean`).

---

### 3. The `m = 1` Boundary in Corollaries `\ref{newcor}` and `\ref{cor:1.3}` and the `p ∣ n` Condition in Corollary `\ref{cor:1.2}`(ii)

- **Source locations**: `main.tex`, Section 1 Corollary `\ref{newcor}`
  (line 360), Corollary `\ref{cor:1.2}`(ii) (line 376), and Corollary `\ref{cor:1.3}`(iii) (line 386).
- **Statement discrepancies**:
  1. **Corollaries `\ref{newcor}` and `\ref{cor:1.3}` at $m = 1$**: In $D_F$, the factor
     $((-b)^n - a)^{m - 1}$ has exponent $m - 1 = 0$ when $m = 1$, and $F(x) = (x - b)^n - a$ is
     an integer translate of $x^n - a$, so $\mathbb{Z}[\theta] = \mathbb{Z}[\theta - b]$ is independent
     of $b$. Thus the square-freeness condition on $(-b)^n - a$ holds only for $m \ge 2$ (and is
     vacuously absent for $m = 1$).
  2. **Corollary `\ref{cor:1.2}`(ii)**: Clause (ii) states "when $p \nmid a$, then
     $p^2 \nmid (a^p - a)$" without requiring $p \mid n$. When $p \nmid abmn$ and $p \mid D_F$,
     $p^2 \mid (a^p - a)$ does not obstruct $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2402_10131.cor_newcor_m_one_counterexample` (`Papers/arxiv_2402_10131/Applications.lean`):
    for $F(x) = (x - 10)^2 - 2$ ($m = 1, n = 2, a = 2, b = 10$), $F(x)$ is Eisenstein at $2$ and
    monogenic and $\mathrm{rad}(1 \cdot 2) \mid \mathrm{rad}(2)$, yet $(-10)^2 - 2 = 98 = 2 \cdot 7^2$
    is divisible by $7^2$ (with $7 \nmid abn = 40$).
  - `Papers.arxiv_2402_10131.cor_1_2_clause_ii_counterexample` (`Papers/arxiv_2402_10131/Applications.lean`):
    for $F(x) = (x^2 - 2)^2 - 10$ ($m = 2, n = 2, a = 10, b = 2$), $F(x)$ is Eisenstein at $2$ and
    monogenic and $\mathrm{rad}(2) \mid \mathrm{rad}(10 \cdot 2)$, yet $p = 3$ divides
    $D_F = -2^{11} \cdot 3 \cdot 5^2$ with $3 \nmid 10$ and $3^2 \mid (10^3 - 10) = 990$.
- **Amended formalization**: `Papers.arxiv_2402_10131.isMonogenicPoly_binomial_comp_iff_of_radical_mn_dvd`
  ($m \ge 2$), `Papers.arxiv_2402_10131.isMonogenicPoly_X_sub_C_pow_sub_C_iff_of_radical_n_dvd` ($m = 1$),
  `Papers.arxiv_2402_10131.isMonogenicPoly_binomial_comp_iff_of_radical_m_dvd`, and
  `Papers.arxiv_2402_10131.isMonogenicPoly_both_iff` in `Papers/arxiv_2402_10131/Applications.lean`.

## Source & Attribution

- **Title**: *A Study of monogenity of Binomial Composition*
- **Author(s)**: Anuj Jakhar, Ravi Kalwaniya, Prabhakar Yadav
- **Copyright**: Copyright © 2025 Anuj Jakhar, Ravi Kalwaniya, Prabhakar Yadav (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.10131 (`arXiv:2402.10131v1`); DOI: https://doi.org/10.4064/aa250406-17-6; Acta Arithmetica
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, remarks, and examples in
Sections 1–3 of `arXiv:2402.10131v1`:

1. **Monogenicity setup, discriminant formula, and Dedekind's index criterion**:
   - Equivalence of $\mathbb{Z}_K = \mathbb{Z}[\theta]$, $[\mathbb{Z}_K : \mathbb{Z}[\theta]] = 1$,
     $D_h = d_K$, and $p \nmid [\mathbb{Z}_K : \mathbb{Z}[\theta]]$ for all primes $p \mid D_h$.
   - The quadratic converse witness showing $\mathbb{Q}(\sqrt{5})$ is generated by both
     $x^2 - x - 1$ (monogenic) and $x^2 - 5$ (not monogenic).
   - Discriminant via the norm of the derivative, norm transitivity in
     intermediate extensions, the discriminant of $F(x) = (x^m - b)^n - a$
     (`\label{disc lemma}`, Equation `\eqref{eq:1.1}`), and the three-way Dedekind index criterion.
2. **Prime-divisor characterization (`\label{1.1}`, Section 3 Cases (i)–(v))**:
   - Complete characterization of all primes $p \mid D_F$ not dividing $[\mathbb{Z}_K : \mathbb{Z}[\theta]]$
     across all five cases of $p$-divisibility of $a, b, m, n$.
3. **Applications and prime family (Section 1)**:
   - Jhorar–Khanduja's criterion for irreducible binomials $x^n - b$.
   - Monogenicity criteria under $\mathrm{rad}(mn) \mid \mathrm{rad}(a)$ and
     $\mathrm{rad}(m) \mid \mathrm{rad}(an)$, including
     the exact $m = 1$ boundary specialization.
   - General irreducibility, discriminant magnitude, and square-free monogenicity equivalence for
     $F_p(x) = (x^p - 2p)^p - p$ for every prime $p$ (Example 1.7), together with explicit
     certifications for $p \in \{2, 3, 5, 11, 29\}$. (The paper's Sage factorizations of
     $(-2p)^p - p$ for the remaining primes $7 \le p < 43$ are not mechanically enumerated.)

Three statement discrepancies in `arXiv:2402.10131v1` are documented with compiling Lean
counterexamples and proved in amended form in `## Formalization Notes`.

## Module Map

| Module | Source correspondence (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| `Preliminaries.lean` | Sec. 1 setup (`lines 317–340`), Sec. 2 | `IsMonogenicPoly`, `adjoin_eq_top_iff_index_eq_one`, `discr_minpoly_eq_sign_mul_norm_derivative`, `norm_eq_norm_adjoin_pow`, `discr_binomial_comp`, `dedekind_criterion_tfae`, `not_dvd_index_iff_forall_monic_notMem_span_sq` |
| `Congruences.lean` | Sec. 1 (`line 340`, Remark `lines 364–366`), Sec. 3 expansions & ideal reductions (`lines 471–556`) | `emultiplicity_pow_prime_pow_sub_one`, `sq_dvd_pow_prime_pow_sub_self_iff`, `caseIvRemainder`, `exists_case_iv_expansion`, `exists_case_ii_expansion`, `forall_monic_notMem_span_sq_of_pow_expansion`, `radical_dvd_iff_forall_prime_dvd` |
| `MainTheorem.lean` | Sec. 1 Theorem `\label{1.1}` (`lines 347–356`), Sec. 3 Cases (i)–(v) (`lines 470–569`) | `caseIiRemainder`, `not_dvd_index_binomial_comp_iff`, `isMonogenicPoly_binomial_comp_iff`, `three_not_dvd_index_caseIv_counterexample` |
| `Applications.lean` | Sec. 1 Theorem `\label{binom}` (`lines 321–327`), Corollaries `\label{newcor}`, Example (`lines 401–405`) | `isMonogenicPoly_X_pow_sub_C_iff`, `isMonogenicPoly_binomial_comp_iff_of_radical_mn_dvd`, `isMonogenicPoly_X_sub_C_pow_sub_C_iff_of_radical_n_dvd`, `isMonogenicPoly_binomial_comp_iff_of_radical_m_dvd`, `isMonogenicPoly_both_iff`, `isMonogenicPoly_prime_example_iff` |
