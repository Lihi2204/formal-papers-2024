# Polynomials with factors of the form $(x^q-a)$ with roots modulo every integer

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Bhawesh Mishra's paper characterizing when a finite product $\prod_{j=1}^l (x^q - a_j) \in \mathbb{Z}[x]$ (for an odd prime $q$ and non-zero $q$-free integers $a_1, \dots, a_l \notin \{-1, 1\}$ with $k \ge 2$ distinct prime divisors) is intersective, i.e. admits a root modulo every positive integer.

## Source & Attribution

- **Title**: *Polynomials with factors of the form $(x^q-a)$ with roots modulo every integer*
- **Author(s)**: Bhawesh Mishra
- **Copyright**: Copyright © 2025 Bhawesh Mishra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05872 (`arXiv:2408.05872v2`); DOI: https://doi.org/10.1080/00927872.2024.2362332; Communications in Algebra. Volume 52, 2024 - Issue 11. pp. 4946-4954 (Rank #172)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable definition, proposition, lemma, theorem, corollary, and concrete example in `main.tex` (`arXiv:2408.05872`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`Polynomial.IsIntersective`, `Polynomial.IsEverywhereModSolvable`, `Submodule.IsLinearCovering`, `Submodule.linearCoveringNumber`, `Int.IsPowerFree`, `Int.powerFreePart`, `Nat.HasRelativePrimeDensity`, and `Nat.ContainsPowerResidueAlmostEveryPrime`).

## Section-to-Module Mapping

| Source Location (`main.tex`) | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 1.1 (eq. `\eqref{defn1}` & `\cite{KaMF}`) | Symmetric upper density, intersective sets/polynomials, modular solvability, CRT prime-power reduction, and Kamae–Mendès France equivalence | `PaperLib.NumberTheory.Diophantine.IntersectivePolynomial` (`Polynomial.IsIntersective`, `Polynomial.IsEverywhereModSolvable`, `Polynomial.isIntersective_iff_isEverywhereModSolvable`, `Polynomial.isEverywhereModSolvable_iff_forall_prime_pow`) & `Papers.arxiv_2408_05872.MainTheorem` (`powSubProd`, `powSubProd_isIntersective_iff_isEverywhereModSolvable`) |
| Section 1.4, Proposition 1 | Linear covering number $\#\mathrm{LC}(V) = q + 1$ for $\dim_{\mathbb{F}_q} V \ge 2$ | `Papers.arxiv_2408_05872.MainTheorem` (`prop1_linearCoveringNumber_eq`, `prop1_linearCoveringNumber_fin_eq`) |
| Section 1.5, Theorem 1 & Section 3 | Necessary and sufficient conditions for intersectivity of $\prod_{j=1}^l (x^q - a_j)$ | `Papers.arxiv_2408_05872.MainTheorem` (`theorem1_powSubProd_isIntersective_iff`) |
| Section 1.5, single-prime remark (line 96) | Non-intersectivity for $k = 1$ and for $\prod_{m=1}^{q-1} (x^q - p_1^m)$ | `Papers.arxiv_2408_05872.MainTheorem` (`note_single_prime_not_isIntersective`, `note_single_prime_powers_not_isIntersective`) |
| Section 2, Proposition 2 | Density-$1$ $q$-th power residue equivalence with hyperplane covering | `Papers.arxiv_2408_05872.MainTheorem` (`prop2_containsPowerResidueAlmostEveryPrime_tfae`, `prop2_of_isPowerFree_tfae`) |
| Section 2, Lemma 1 | Valuation obstruction $x^q \not\equiv a \pmod{p^{\nu+1}}$ for $p^\nu \parallel a$, $1 \le \nu \le q-1$ | `Papers.arxiv_2408_05872.Elementary` (`lemma1_not_pow_mod_prime_pow_succ`, `lemma1_not_pow_mod_prime_pow_exp`) |
| Section 2, Lemma 2 | Non-solvability of $\prod_{j=1}^l (x^q - a_j) \equiv 0 \pmod{p^{kl}}$ | `Papers.arxiv_2408_05872.Elementary` (`lemma2_prod_not_solvable_mod_prime_pow`) |
| Section 3.2, Cases 1–3 | Coprime and ramified Hensel lifting for $X^q - a$ | `Papers.arxiv_2408_05872.Elementary` (`hensel_pow_sub_of_ne_prime`, `hensel_pow_sub_of_prime_pow_self`) |
| Section 4, Corollary 1 | Lower bound $l \ge q + 1$ when no $a_j$ is a $q$-th power | `Papers.arxiv_2408_05872.Corollaries` (`corollary1_exists_isPow_of_isIntersective_of_le`) |
| Section 4, Corollary 2 | Invariance under $a_j \mapsto \mathrm{rad}_q(a_j^{c_j})$ for $c_j \in \mathbb{F}_q^\times$ | `Papers.arxiv_2408_05872.Corollaries` (`corollary2_isIntersective_iff_powerFreePart_pow_nat`, `corollary2_isIntersective_iff_powerFreePart_pow`) |
| Section 4.1, Corollary 3 & Examples 1–2 | Cubic criterion ($q = 3$), $(7, 251)$, $(7, 2141)$, and $16$-element orbits | `Papers.arxiv_2408_05872.Examples` (`cubicTwoPrimesTuple`, `corollary3_cubic_two_primes_isIntersective_iff`, `example_cubic_7_251_isIntersective`, `example_cubic_7_2141_isIntersective`, `card_zmod_three_units_tuple_four`, `example_cubic_7_251_exponentiated_isIntersective`, `example_cubic_7_2141_exponentiated_isIntersective`) |
| Section 4.1, Corollary 4 | Quintic criterion ($q = 5$) for two distinct primes $p_1, p_2 \neq 5$ | `Papers.arxiv_2408_05872.Examples` (`quinticTwoPrimesTuple`, `corollary4_quintic_two_primes_isIntersective_iff`) |
