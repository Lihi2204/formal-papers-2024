# On Congruence Properties of Poly-Bernoulli Numbers with Negative Upper-Indices (`arXiv:2409.18404v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"On congruence properties of poly-Bernoulli numbers with negative
upper-indices"* by Yasuo Ohno and Mika Sakata (`arXiv:2409.18404v1`).

## Formalization Notes

None (`## Formalization Notes`).

## Source & Attribution

- **Title**: *On congruence properties of poly-Bernoulli numbers with negative upper-indices*
- **Author(s)**: Yasuo Ohno and Mika Sakata
- **Copyright**: Dedicated to the public domain by the authors under the CC0 1.0 Universal
  (`CC0 1.0`) Public Domain Dedication.
- **Source**: [https://arxiv.org/abs/2409.18404](https://arxiv.org/abs/2409.18404)
  (formalized version: `arXiv:2409.18404v1`, dated September 26, 2024); arXiv math.NT (2024)
- **Source Paper License**: CC0 1.0 Universal (`CC0 1.0`) Public Domain Dedication
  ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/),
  legal code:
  [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Provided "as-is" without warranties of any kind (Section 4(b) of
  CC0 1.0; see
  [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2409_18404.lean` and
  `Papers/arxiv_2409_18404/*.lean`) and companion `README.md` is an AI-generated
  mathematical formalization adapted from `arXiv:2409.18404v1`. No endorsement by or affiliation
  with the original authors is implied.

## Mathematical Scope & Foundations

All definitions, cited foundational identities, theorems, and corollaries in `arXiv:2409.18404v1`
are formalized unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero axiomatized external pillars, and zero open-conjecture
hypotheses:

1. **Poly-Bernoulli numbers, companion type-$C$ numbers, duality, and lonesum matrices
   (Section 1)**:
   - Formal polylogarithm series $\mathrm{Li}_k(t) = \sum_{n=1}^\infty t^n / n^k$
     (`PowerSeries.polylogSeries`) and exponential generating series for Kaneko's poly-Bernoulli
     numbers $\mathbb{B}_n^{(k)}$ (`Bernoulli.intPolyBernoulli`,
     `PowerSeries.intPolyBernoulliSeries`) and Arakawa–Kaneko companion type-$C$ numbers
     $C_n^{(k)}$ (`Bernoulli.intPolyBernoulliC`, `PowerSeries.intPolyBernoulliCSeries`), together
     with the classical Bernoulli specializations $\mathbb{B}_n^{(1)}$ and $C_n^{(1)}$.
   - Reciprocal binomial conversions, step recurrence
     $\mathbb{B}_n^{(k)} = C_n^{(k)} + C_{n-1}^{(k-1)}$ ($n \ge 1$), explicit Stirling-number
     formulas, integer-valued nonpositive-order carriers
     `Bernoulli.negPolyBernoulli` and `Bernoulli.negPolyBernoulliC`, Kaneko's duality formulas
     $\mathbb{B}_n^{(-k)} = \mathbb{B}_k^{(-n)}$ and
     $C_n^{(-k-1)} = C_k^{(-n-1)}$, and Arakawa–Kaneko's alternating
     diagonal identity $\sum_{l=0}^n (-1)^l \mathbb{B}_{n-l}^{(-l)} = 0$ ($n \ge 1$).
   - Genuine $(0, 1)$-matrix line-sum uniqueness (`Matrix.IsLonesum`) and Brewbaker's bijective
     Stirling enumeration of $k \times n$ lonesum matrices (`Matrix.card_isLonesum`,
     `Matrix.lonesumCount`).
2. **Periodicity modulo $p^N$ and modulo composite $M$ (Section 2)**:
   - Theorem 2.1: for any prime $p$, non-negative integers $k, N$, and
     $n, m \ge N$ with $n \equiv m \pmod{\varphi(p^N)}$,
     $\mathbb{B}_n^{(-k)} \equiv \mathbb{B}_m^{(-k)} \pmod{p^N}$ (generalizing the paper's
     $k, N \ge 1$ statement to all $k, N \in \mathbb{N}$).
   - Corollary 2.3 and the Section 2 lonesum periodicity theorem (via
     Brewbaker's relation $L(k, m) = \mathbb{B}_m^{(-k)}$): for any positive
     integer $M = p_1^{e_1} \cdots p_l^{e_l}$, any $k \in \mathbb{N}$, and any
     $n, m \ge \max_j e_j$ satisfying $n \equiv m \pmod{\varphi(M)}$, both
     $\mathbb{B}_n^{(-k)} \equiv \mathbb{B}_m^{(-k)} \pmod{M}$ and
     $L(k, n) \equiv L(k, m) \pmod{M}$ hold.
   - Theorem 2.5: for any prime $p$, $k \ge 1$, $N \in \mathbb{N}$, and
     $n, m \ge N$ with $n \equiv m \pmod{\varphi(p^N)}$,
     $C_n^{(-k)} \equiv C_m^{(-k)} \pmod{p^N}$.
3. **Prime congruences and Euler-totient period-sum vanishing (Section 3)**:
   - Theorems 3.1–3.4:
     congruences modulo any odd prime $p$ for $\mathbb{B}_{p-1}^{(-k)}$, $C_{p-2}^{(-k-1)}$,
     $C_{p-1}^{(-k-1)}$, and $\mathbb{B}_n^{(-k)}$ when $k \equiv n \equiv 0, 1 \pmod{p - 1}$.
   - Theorem 3.5: $\mathbb{B}_{p-3}^{(-p+3)} \equiv 0 \pmod{p}$ for every prime
     $p \ge 7$, proved via $2 C_{p-4}^{(-p+2)} \equiv 2 C_{p-4}^{(1)} \pmod{p}$ and the vanishing
     of odd-index classical Bernoulli numbers $B_{p-4} = 0$ for $p - 4 \ge 3$.
   - Theorem 3.6, Corollary 3.7, and the Section 3 lonesum
     period-sum theorem: vanishing of $\sum_{i=0}^{\varphi(p^N)-1} \mathbb{B}_{n+i}^{(-k)}$ and
     $\sum_{i=0}^{\varphi(p^N)-1} \mathbb{B}_k^{(-n-i)}$ modulo $p^N$ ($k \ge 1$, $n \ge N$), and
     vanishing of the corresponding sums of $\mathbb{B}_{n+i}^{(-k)}$, $\mathbb{B}_k^{(-n-i)}$,
     $L(k, n + i)$, and $L(n + i, k)$ over $0 \le i < \varphi(M)$ modulo any positive integer $M$
     for $k \ge 1$ and $n \ge \max_{p \mid M} v_p(M)$.

## Module Organization

| Section in `arXiv:2409.18404v1` | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella re-export | `Papers/arxiv_2409_18404.lean` | Re-exports `Periodicity` and `Congruences` |
| Section 1 (generating series, Stirling formulas, dualities, diagonal sum, lonesum enumeration) | `PaperLib/NumberTheory/BernoulliPolynomial/NegativeOrder.lean`, `PaperLib/Combinatorics/GaleRyser/Lonesum.lean`, `PaperLib/Combinatorics/Enumerative/Twelvefold.lean` | `Bernoulli.intPolyBernoulli`, `Bernoulli.intPolyBernoulliC`, `PowerSeries.subst_one_sub_exp_neg_polylogSeries`, `PowerSeries.subst_one_sub_exp_neg_polylogSeries_eq_exp_sub_one_mul`, `Bernoulli.negPolyBernoulli`, `Bernoulli.negPolyBernoulliC`, `Bernoulli.negPolyBernoulli_symm`, `Bernoulli.negPolyBernoulliC_succ_symm`, `Bernoulli.sum_alternating_negPolyBernoulli`, `Matrix.IsLonesum`, `Matrix.card_isLonesum`, `Matrix.lonesumCount` |
| Section 2 (`\label{period1}`, lonesum periodicity) | `Papers/arxiv_2409_18404/Periodicity.lean` | `Papers.arxiv_2409_18404.cast_lonesumCount_eq_negPolyBernoulli`, `Papers.arxiv_2409_18404.negPolyBernoulli_modEq_of_modEq_totient_prime_pow`, `Papers.arxiv_2409_18404.negPolyBernoulli_modEq_of_modEq_totient`, `Papers.arxiv_2409_18404.negPolyBernoulli_modEq_of_modEq_totient_sup`, `Papers.arxiv_2409_18404.lonesumCount_modEq_of_modEq_totient`, `Papers.arxiv_2409_18404.lonesumCount_modEq_of_modEq_totient_sup`, `Papers.arxiv_2409_18404.negPolyBernoulliC_modEq_of_modEq_totient_prime_pow` |
| Section 3 (`\label{yosou2}`, lonesum period-sum vanishing) | `Papers/arxiv_2409_18404/Congruences.lean` | `Papers.arxiv_2409_18404.negPolyBernoulli_prime_sub_one_modEq`, `Papers.arxiv_2409_18404.negPolyBernoulliC_succ_prime_sub_two_modEq`, `Papers.arxiv_2409_18404.negPolyBernoulliC_succ_prime_sub_one_modEq`, `Papers.arxiv_2409_18404.negPolyBernoulli_modEq_two_of_modEq_zero_or_one`, `Papers.arxiv_2409_18404.negPolyBernoulli_prime_sub_three_modEq_zero`, `Papers.arxiv_2409_18404.sum_totient_prime_pow_negPolyBernoulli_modEq_zero`, `Papers.arxiv_2409_18404.sum_totient_negPolyBernoulli_modEq_zero`, `Papers.arxiv_2409_18404.sum_totient_negPolyBernoulli_modEq_zero_sup`, `Papers.arxiv_2409_18404.sum_totient_lonesumCount_modEq_zero`, `Papers.arxiv_2409_18404.sum_totient_lonesumCount_modEq_zero_sup` |

## Verification

- Build: `lake build --no-ansi -q PaperLib.NumberTheory.BernoulliPolynomial PaperLib.Combinatorics.GaleRyser 'Papers.arxiv_2409_18404'`
- Lint: `lake exe runLinter --no-build PaperLib.NumberTheory.BernoulliPolynomial PaperLib.Combinatorics.GaleRyser 'Papers.arxiv_2409_18404'`
- Module system: `lake exe module-system PaperLib Papers`
- Axiom audit: `lake exe axioms --module 'Papers.arxiv_2409_18404'`
