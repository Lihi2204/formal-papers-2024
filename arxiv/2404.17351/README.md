# On the Index of Power Compositional Polynomials (`arXiv:2404.17351v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sumandeep Kaur, Surender Kumar, and László Remete, *On the index of power compositional polynomials* (`arXiv:2404.17351v2`, submitted 2024-08-29; published in *Finite Fields and Their Applications*, DOI `10.1016/j.ffa.2025.102642`).

## Source & Attribution

- **Title**: *On the index of power compositional polynomials*
- **Author(s)**: Sumandeep Kaur, Surender Kumar, László Remete
- **Copyright**: Copyright © 2024 Sumandeep Kaur, Surender Kumar, László Remete (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.17351 (`arXiv:2404.17351v2`); DOI: https://doi.org/10.1016/j.ffa.2025.102642
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, proposition, corollary, remark, and concrete family in `main.tex` (excluding commented-out draft blocks) is formalized in Lean 4 with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Cited literature results used in the proofs are proved directly rather than axiomatized:
- Dedekind's criterion, discriminant-index identity, Uchida's Lemma 2.A / Theorem 2.B, Narkiewicz's Eisenstein index criterion (Lemma 2.13), and tower discriminant divisibility (Lemma 2.9) in `PaperLib.RingTheory.AdjoinRoot.Uchida` and `PaperLib.NumberTheory.NumberField.PolynomialIndex`.
- L. Jones's irreducibility theorem for power compositions of simplest cubic polynomials via Capelli's theorem and real-root norm bounds in `Papers/arxiv_2404_17351/SimplestCubic.lean`.
- Kaur–Kumar's monogenicity characterization (Theorem 1.1) for $x^d + A(Bx + 1)^m$ via splitting-field resultants in `Papers/arxiv_2404_17351/TrinomialFamilies.lean`.
- L. Jones's Wall–Sun–Sun prime equivalence for $(x^2 - x - 1)(x^p)$ in `Papers/arxiv_2404_17351/FibonacciFamily.lean`.

## Formalization Notes

1. **Proposition 4.2 (`main.tex:802-809`, `arXiv:2404.17351v2`)**: The source statement assumes that $k$ is a positive integer ($k \ge 1$) rather than $k > 1$ (as in Theorem 1.1). At $k = 1$, the modular splitting assumption and condition (ii) are vacuously satisfied, while $f(x^1) = f(x)$ can be monogenic without $f(0)$ being squarefree. Specifically, $f(x) = x^2 + x + 4$ has discriminant $-15$ (hence is irreducible over $\mathbb{Q}$ and monogenic) while $f(0) = 4$ is not squarefree. This is formally proved in [`SplittingFamilies.lean`](Papers/arxiv_2404_17351/SplittingFamilies.lean) by `Papers.arxiv_2404_17351.counterexample_split_at_one` and `Papers.arxiv_2404_17351.not_isMonogenic_comp_X_pow_of_splits_pos`. Adding `1 < k` restores the equivalence (`Papers.arxiv_2404_17351.isMonogenic_comp_X_pow_of_splits`), and all downstream applications (such as Proposition 4.3, which applies the splitting reduction only to prime divisors $p \mid k$) are proved without further restriction.
2. **Proof of Proposition 4.5 (`main.tex:851`, `arXiv:2404.17351v2`)**: The statement of Proposition 4.5 (`main.tex:840-849`) holds as written (`Papers.arxiv_2404_17351.isMonogenic_trinomial_perturbed_comp_X_pow_iff`, `Papers.arxiv_2404_17351.isMonogenic_trinomial_perturbed_comp_X_pow_of_radical_dvd`). Inside the proof (`main.tex:851`), the text writes that for squarefree $A \neq \pm 1$, $f(x^k) = x^{dk} + A(Bx^k + 1)^m$ is Eisenstein with respect to a prime divisor of $k$ (and writes $C^d$ in place of $B^d$). When $\gcd(k, A) = 1$, $f(x^k)$ need not be Eisenstein at primes dividing $k$ (witnessed by `Papers.arxiv_2404_17351.counterexample_prop44_eisenstein_prime_of_k` for $f(x) = x^3 + 2(x + 1)^2$ and $k = 3$); instead, $f(x^k)$ is Eisenstein with respect to any prime divisor $p \mid A$ (`Papers.arxiv_2404_17351.isEisensteinAt_trinomial_perturbed_comp_X_pow`, `Papers.arxiv_2404_17351.irreducible_trinomial_perturbed_comp_X_pow_of_squarefree`).

## Module Map

### Paper Formalization (`Papers.arxiv_2404_17351`)

| Module | Source Coverage | Key Lean Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2404_17351.lean`](Papers/arxiv_2404_17351/) | Root module | Re-exports all 9 paper modules |
| [`Basic.lean`](Papers/arxiv_2404_17351/Basic.lean) | Sec. 1 (field-tower diagram, Eq. (1.1), Dedekind Criterion, `rad`) & Sec. 2 (Lemma 2.A, Theorem 2.B, Lemma 2.1, Corollary 2.2) | `powerCompTowerHom`, `powerCompTowerHom_root`, `finrank_powerCompTower`, `dedekind_criterion`, `discr_eq_intIndex_sq_mul_adjoinRoot_discr`, `uchida_isMonogenic_iff`, `span_prime_monic_sq_eq_inf`, `intDiv` |
| [`PowerDiscriminant.lean`](Papers/arxiv_2404_17351/PowerDiscriminant.lean) | Sec. 2 (Lemma 2.7, Eq. (2.6), Lemma 2.8, Lemma 2.9) | `resultant_eq_prod_eval_left`, `resultant_eq_prod_eval_right`, `discr_eq_neg_one_pow_mul_resultant`, `discr_comp_X_pow_eq_pm`, `tower_discr_pow_finrank_dvd` |
| [`IndexTransfer.lean`](Papers/arxiv_2404_17351/IndexTransfer.lean) | Sec. 2 (Proposition 2.3, Theorem 2.4, Corollary 2.5, Lemma 2.6, Proposition 2.10, Lemma 2.13) | `dvd_intIndex_comp_X_pow_of_sq_dvd_eval_zero`, `comp_X_pow_mem_span_sq_iff`, `dvd_intIndex_comp_X_pow_prime_pow_iff`, `dvd_intIndex_comp_X_pow_of_dvd_intIndex`, `dvd_intIndex_comp_X_pow_iff_of_not_dvd`, `not_dvd_index_of_eisenstein_minpoly` |
| [`MainTheorems.lean`](Papers/arxiv_2404_17351/MainTheorems.lean) | Sec. 1 & 3 (Theorem 1.1, Remarks 1.2–1.3, Corollary 1.4, Corollary 1.5) | `isMonogenic_comp_X_pow_iff`, `isMonogenic_comp_X_pow_of_dvd`, `isMonogenic_comp_X_pow_prime_pow`, `dvd_eval_zero_of_dvd_intIndex_comp_X_pow`, `isMonogenic_iff_isMonogenic_comp_X_pow_of_radical_dvd` |
| [`PrimePowerTheorems.lean`](Papers/arxiv_2404_17351/PrimePowerTheorems.lean) | Sec. 1 & 3 (Theorem 1.6, Remark 1.7, Corollary 1.8, Theorem 1.9) | `exists_intIndex_comp_X_pow_prime_pow_eq_pow`, `not_dvd_intIndex_comp_X_pow_prime_pow_iff_isCoprime`, `not_dvd_intIndex_comp_X_pow_prime_iff_isCoprime`, `isMonogenic_iff_isMonogenic_comp_X_pow_prime_pow_of_eisenstein`, `isMonogenic_comp_X_pow_perturbed_monomial_iff` |
| [`SplittingFamilies.lean`](Papers/arxiv_2404_17351/SplittingFamilies.lean) | Sec. 4 (Proposition 4.1, Proposition 4.2) | `isMonogenic_comp_X_pow_X_sub_C_iff`, `isMonogenic_X_pow_sub_C_iff`, `isMonogenic_comp_X_pow_of_splits`, `counterexample_split_at_one`, `not_isMonogenic_comp_X_pow_of_splits_pos` |
| [`SimplestCubic.lean`](Papers/arxiv_2404_17351/SimplestCubic.lean) | Sec. 4 (Proposition 4.3, Remark 4.4) | `simplestCubic`, `irreducible_simplestCubic_comp_X_pow`, `splits_simplestCubic_map_zmod_of_not_irreducible`, `isMonogenic_simplestCubic_comp_X_pow_iff`, `not_isMonogenic_simplestCubic_71_comp_13` |
| [`TrinomialFamilies.lean`](Papers/arxiv_2404_17351/TrinomialFamilies.lean) | Sec. 4 (Proposition 4.5, Kaur–Kumar Thm. 1.1) | `discr_trinomial_perturbed`, `isMonogenic_trinomial_perturbed_iff`, `isMonogenic_trinomial_perturbed_comp_X_pow_iff`, `isMonogenic_trinomial_perturbed_comp_X_pow_of_radical_dvd`, `counterexample_prop44_eisenstein_prime_of_k` |
| [`FibonacciFamily.lean`](Papers/arxiv_2404_17351/FibonacciFamily.lean) | Sec. 4 (Proposition 4.6, Wall–Sun–Sun Remark 4.7) | `isMonogenic_X_sq_sub_X_sub_one_comp_X_pow`, `isMonogenic_X_sq_sub_X_sub_one_comp_X_sq`, `dvd_intIndex_X_sq_sub_X_sub_one_comp_X_pow_iff_wallSunSun` |

### Reusable Library Extensions (`PaperLib`)

- `PaperLib.RingTheory.AdjoinRoot.Uchida`: Euclidean theory of polynomial fiber ideals `Ideal.polyFiberIdeal`, Uchida's maximal-ideal classification in `ℤ[X]`, and the intersection identity `(Ideal.span {(p : ℤ[X]), g}) ^ 2 = Ideal.span {(p : ℤ[X]) ^ 2, g} ⊓ Ideal.span {(p : ℤ[X]), g ^ 2}`.
- `PaperLib.NumberTheory.NumberField.PolynomialIndex`: canonical `Polynomial.intIndex` and `Polynomial.IsMonogenic` API, Dedekind's criterion, Uchida's criterion, Eisenstein irreducibility and index non-divisibility, and tower discriminant divisibility.
