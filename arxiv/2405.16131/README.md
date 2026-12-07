# Irreducible Integer-Valued Polynomials with Prescribed Minimal Power that Factors Non-Uniquely

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`module` system) formalization of Sarah Nakato and Roswitha Rissner, *Irreducible integer-valued polynomials with prescribed minimal power that factors non-uniquely* (`arXiv:2405.16131v2`).

## Formalization Notes

### 1. Section 2: Irreducible Integer-Valued Polynomials and Image-Primitivity

- **Source location**: `main.tex` (`arXiv:2405.16131v2`), Section 2, lines 280–281:
  > *"We call a polynomial **image-primitive** if its fixed divisor is equal $1$. Note that an irreducible integer-valued polynomial is necessarily image-primitive."*
- **Note**: Under the paper's standing setup ($\mathrm{Int}(D) = \{F \in K[x] \mid F(D) \subseteq D\}$ over a principal ideal domain $D$ with fraction field $K$), any prime element $p \in D$ embeds as a constant polynomial in $\mathrm{Int}(D)$ that is irreducible in $\mathrm{Int}(D)$: any factorization $p = G H$ in $\mathrm{Int}(D)$ forces $\deg(G) = \deg(H) = 0$ in $K[x]$, hence $G, H \in \mathrm{Int}(D) \cap K = D$, so irreducibility of $p$ in $D$ implies irreducibility in $\mathrm{Int}(D)$. However, its fixed divisor ideal in $D$ is $\mathrm{d}(p) = (p) \neq (1)$, so $p$ is not image-primitive.
- **Effect on the rest of the paper**: None. In Section 3, the constructed irreducible elements $F$ and $G_2 = f_q$ have positive degree ($\deg(F) > N \ge 2$ and $\deg(f_q) = N \ge 2$), and image-primitivity of $G_2$ is deduced directly from image-primitivity of $F^N$.
- **Lean counterexamples on genuine carriers**:
  - Concrete $(\mathbb{Z}, \mathbb{Q})$ counterexample (where $\mathbb{Z}$ is a PID with fraction field $\mathbb{Q}$ and infinitely many prime ideals of finite index): `Papers.arxiv_2405_16131.not_isImagePrimitive_two_intValued` (`Papers/arxiv_2405_16131/Preliminaries.lean`, backed by `Polynomial.irreducible_two_intValued` in `PaperLib/RingTheory/Polynomial/IntValued.lean` and `Polynomial.not_isImagePrimitive_two_intValued` in `PaperLib/RingTheory/Polynomial/FixedDivisor.lean`), showing that the constant polynomial `2 : Polynomial.intValued ℤ ℚ` is irreducible yet fails `Polynomial.IsImagePrimitive`.
  - General prime-element counterexample over any integral domain $D$ with fraction field $K$ and any prime element $p : D$: `Papers.arxiv_2405_16131.irreducible_algebraMap_prime_intValued` and `Papers.arxiv_2405_16131.not_isImagePrimitive_algebraMap_prime` (`Papers/arxiv_2405_16131/Preliminaries.lean`).
- **Sharp amended statement proved in Lean**: Restricting to non-constant polynomials (`0 < (F : K[X]).natDegree`) restores the claim verbatim: `Papers.arxiv_2405_16131.isImagePrimitive_of_irreducible_of_natDegree_pos` (`Papers/arxiv_2405_16131/Preliminaries.lean`), proved from `Polynomial.Irreducible.isImagePrimitive_of_natDegree_pos` (`PaperLib/RingTheory/Polynomial/ReducedFraction.lean`).

## Source & Attribution

- **Title**: *Irreducible integer-valued polynomials with prescribed minimal power that factors non-uniquely*
- **Author(s)**: Sarah Nakato, Roswitha Rissner
- **Copyright**: Copyright © 2025 Sarah Nakato, Roswitha Rissner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16131 (`arXiv:2405.16131`); DOI: https://doi.org/10.1007/978-3-031-75326-8_17; Springer Proceedings in Mathematics & Statistics (vol. 477, 2025, 381-389)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2405.16131v2` (`main.tex`).
- **Completeness**: All formalizable definitions (Definition 1.1), supporting facts (Fact 1.2, Fact 2.1, Fact 2.2), fixed-divisor and prime-index criteria (Equation (2.1)), and Theorem 1 are formalized unconditionally in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero non-standard axioms, and zero unproved external postulates.
- **Concrete witnesses**: In addition to the general theorem over any PID `D` with infinitely many prime ideals of finite index, the formalization proves `ℤ` satisfies the hypothesis (`Papers.arxiv_2405_16131.infinite_prime_finite_quotient_int`) and instantiates Theorem 1 on `(ℤ, ℚ)` for arbitrary `N ≥ 2` (`Papers.arxiv_2405_16131.theorem_main_int`), `N = 2` (`Papers.arxiv_2405_16131.theorem_main_int_two`), and `N = 3` (`Papers.arxiv_2405_16131.theorem_main_int_three`).

## Supporting Library Modules

General reusable theory for integer-valued polynomial factorizations over Dedekind domains and PIDs lives in canonical leaves under `PaperLib.RingTheory.DedekindDomain` and `PaperLib.RingTheory.Polynomial`:

- `PaperLib.RingTheory.DedekindDomain.IrreducibleReplacement`: finiteness of bounded-index height-one primes, simultaneous monic irreducible polynomial replacements preserving congruences modulo powers of small primes, and adic-valuation preservation lemmas.
- `PaperLib.RingTheory.DedekindDomain.AbsoluteIrred`: unique irreducible factorization (`Factorization.HasUniqueIrreducibleFactorization`), equivalence classes up to permutation and associates (`Factorization.FactorizationClass`), absolutely irreducible atoms (`Factorization.IsAbsolutelyIrreducibleAtom`), and prime-power divisibility APIs.
- `PaperLib.RingTheory.Polynomial.FixedDivisor`: fixed divisor ideals (`Polynomial.fixedDivisorPoly`, `Polynomial.fixedDivisor`), image-primitivity (`Polynomial.IsImagePrimitive`), membership criteria, the prime-index dichotomy, unit group identification, and the bounded factorization monoid instance on `Polynomial.intValued D K`.
- `PaperLib.RingTheory.Polynomial.ReducedFraction`: positive-degree image-primitivity of irreducibles (`Polynomial.Irreducible.isImagePrimitive_of_natDegree_pos`), reduced fraction representations (`Polynomial.IsReducedFraction`), and square-free denominators (`Polynomial.HasSquarefreeDenom`).
- `PaperLib.RingTheory.Polynomial.Quintessential`: adic-valuation dictionary for `IsDedekindDomain.HeightOneSpectrum.ofIrreducible` and the quintessential factorization theorem (`Polynomial.quintessential_factorization_prod`, `Polynomial.quintessential_factorization_mul`, `Polynomial.quintessential_factorization_multiset`) with positive and negative `(ℤ, ℚ)` sharpness checks.
- `PaperLib.RingTheory.Polynomial.SquarefreeBound`: proof of the cubic unique-factorization criterion for absolute irreducibility with square-free denominator (`Polynomial.isAbsolutelyIrreducibleAtom_of_hasSquarefreeDenom_of_cube`) with positive and negative `(ℤ, ℚ)` witnesses.

## Source-to-Lean Mapping

| Source location (`main.tex`, `arXiv:2405.16131v2`) | Lean module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1, Definition 1.1 (lines 150–153) | `PaperLib.RingTheory.DedekindDomain.AbsoluteIrred` | `Factorization.IsAbsolutelyIrreducibleAtom`, `Factorization.HasUniqueIrreducibleFactorization` |
| Section 1, Fact 1.2 (lines 218–224) | `Papers.arxiv_2405_16131.Preliminaries` | `Papers.arxiv_2405_16131.fact_squareFreeBound` |
| Section 2, Fixed divisor & image-primitive (lines 273–281) | `PaperLib.RingTheory.Polynomial.FixedDivisor`, `Papers.arxiv_2405_16131.Preliminaries` | `Polynomial.fixedDivisorPoly`, `Polynomial.fixedDivisor`, `Polynomial.IsImagePrimitive`, `Papers.arxiv_2405_16131.isImagePrimitive_of_irreducible_of_natDegree_pos`, `Papers.arxiv_2405_16131.not_isImagePrimitive_two_intValued`, `Papers.arxiv_2405_16131.not_isImagePrimitive_algebraMap_prime` |
| Section 2, Membership & Equation (2.1) (lines 283–288) | `Papers.arxiv_2405_16131.Preliminaries` | `Papers.arxiv_2405_16131.mem_intValued_iff_fixedDivisorPoly_le`, `Papers.arxiv_2405_16131.mem_intValued_iff_dvd_fixedDivisor`, `Papers.arxiv_2405_16131.primes_with_large_index` |
| Section 2, Fact 2.1 (lines 301–322) | `Papers.arxiv_2405_16131.Preliminaries` | `Papers.arxiv_2405_16131.fact_irreducibleReplacements` |
| Section 2, Fact 2.2 (lines 327–351) | `Papers.arxiv_2405_16131.Preliminaries` | `Papers.arxiv_2405_16131.fact_quintessential` |
| Section 3, Theorem 1 (lines 365–529) | `Papers.arxiv_2405_16131.MainResult` | `Papers.arxiv_2405_16131.theorem_main`, `Papers.arxiv_2405_16131.infinite_prime_finite_quotient_int`, `Papers.arxiv_2405_16131.theorem_main_int`, `Papers.arxiv_2405_16131.theorem_main_int_two`, `Papers.arxiv_2405_16131.theorem_main_int_three` |
