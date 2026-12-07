# Algebraic Properties of Indigenous Semirings (`arXiv:2412.02118`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `main.tex` (staged from `arXiv:2412.02118`, DOI `10.1142/S2811007225500051`).

### 1. Theorem 3.4(12) (`\label{Monoidnonzeroidealsnilpotent}`, `main.tex:348`)

**Source statement**:

> If $n$ is a positive integer number such that $2^n > k$, then for any nonzero proper ideals $\{I_i\}_{i=1}^n$ of $S_k$, we have $\prod_{i=1}^n I_i = \mathfrak{s}_k$; in other words, the multiplicative monoid $M = \mathrm{Id}(S_k) \setminus \{\mathbf{0}\}$ is nilpotent (i.e., there is a positive integer number $n$ with $M^n = \{\mathfrak{s}_k\}$).

**Discrepancy**:

The first assertion—that every product $\prod_{i=1}^n I_i$ of $n$ nonzero *proper* ideals of $S_k$ equals $\mathfrak{s}_k = \{0, m\}$ whenever $2^n > k$—holds as stated (`prod_nonzero_proper_ideals_eq_smallest`).

However, the concluding paraphrase sets $M = \mathrm{Id}(S_k) \setminus \{\mathbf{0}\}$, which includes the improper unit ideal $S_k = \top$. Because $S_k$ is the multiplicative identity of $\mathrm{Id}(S_k)$, for every positive integer $k$ and every $n \in \mathbb{N}$ we have $S_k^n = S_k \in M^n$, while $1 \in S_k$ and $1 \notin \mathfrak{s}_k$ give $S_k \neq \mathfrak{s}_k$. Hence $M^n \neq \{\mathfrak{s}_k\}$ for all $n$.

**Formalization and resolution**:

In [`IndigenousSemirings.lean`](Papers/arxiv_2412_02118/IndigenousSemirings.lean):

- `prod_nonzero_proper_ideals_eq_smallest` formalizes the exact first claim for arbitrary families of $n$ nonzero proper ideals when $k < 2^n$.
- `prod_nonzeroProperIdeals_eq_singleton` formalizes the corrected nilpotency statement for the multiplicative *semigroup* of nonzero *proper* ideals $M' = \mathrm{Id}(S_k) \setminus \{\mathbf{0}, S_k\}$ (`nonzeroProperIdeals k`), showing $(M')^n = \{\mathfrak{s}_k\}$ whenever $k < 2^n$.
- `nonzeroIdealSubmonoid_pow_ne_singleton` formally proves the counterexample showing that for every $k \in \mathbb{N}_+$ and every $n \in \mathbb{N}$, the $n$-fold product set of $M = \mathrm{Id}(S_k) \setminus \{\mathbf{0}\}$ (`IndigenousSemiring.nonzeroIdealSubmonoid k`) contains $\top \neq \mathfrak{s}_k$ and therefore does not equal $\{\mathfrak{s}_k\}$.

## Source & Attribution

- **Title**: *Algebraic properties of Indigenous semirings*
- **Author(s)**: Hussein Behzadipour, Henk Koppelaar, Peyman Nasehpour
- **Copyright**: Copyright © 2025 Hussein Behzadipour, Henk Koppelaar, Peyman Nasehpour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.02118 (`arXiv:2412.02118v2`); DOI: https://doi.org/10.1142/S2811007225500051; Published (math.AC, DOI 10.1142/S2811007225500051)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, examples, propositions, theorems, and corollaries of the paper (`main.tex`, Sections 0–4) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

One statement discrepancy in the concluding restatement of Theorem 3.4(12) is recorded in `## Formalization Notes`, together with the verbatim first statement (`prod_nonzero_proper_ideals_eq_smallest`), the repaired semigroup-nilpotency theorem (`prod_nonzeroProperIdeals_eq_singleton`), and a formal counterexample to the unguarded monoid-nilpotency restatement (`nonzeroIdealSubmonoid_pow_ne_singleton`).

## Module Overview

All declarations live in `namespace Papers.arxiv_2412_02118` and are re-exported by [`Papers/arxiv_2412_02118.lean`](Papers/arxiv_2412_02118/).

| Module | Sections / Topics | Key Declarations |
|:--- |:--- |:--- |
| [`EntireSemirings.lean`](Papers/arxiv_2412_02118/EntireSemirings.lean) | Sec. 0–1: Information algebras, Sierpiński Zariski spectrum, localization, ideal semiring $\mathrm{Id}(S)$ | `IsInformationAlgebra`, `zariskiTopology_homeomorph_sierpinski`, `isInformationAlgebra_nat`, `isInformationAlgebra_minTropical_withTop_real`, `IsLocalization.noZeroDivisors_of_zero_notMem`, `IsLocalization.isInformationAlgebra`, `ideal_isOrderedRing`, `ideal_isZeroSumFree`, `ideal_add_self`, `isInformationAlgebra_ideal_iff` |
| [`IndigenousPresemirings.lean`](Papers/arxiv_2412_02118/IndigenousPresemirings.lean) | Sec. 2: Presemirings, $(\mathbb{N}_+, +, \cdot)$, Indigenous presemiring $I_k = \mathbb{N}_k \cup \{m\}$ | `CommPresemiring`, `UnitalCommPresemiring`, `PresemiringHom`, `instUnitalCommPresemiringPNat`, `IndigenousPresemiring`, `IndigenousPresemiring.instUnitalCommPresemiring`, `IndigenousPresemiring.epimorphismFromPNat`, `IndigenousPresemiring.epimorphismFromPNat_surjective` |
| [`AdjoinZero.lean`](Papers/arxiv_2412_02118/AdjoinZero.lean) | Sec. 3: Embedding presemirings into hemirings, Indigenous semiring $S_k = I_k \cup \{0\}$ | `AdjoinZero`, `AdjoinZero.instNonUnitalCommSemiring`, `AdjoinZero.embed`, `AdjoinZero.embed_injective`, `IndigenousSemiring`, `indigenousPresemiringEmbed`, `indigenousPresemiringEmbed_injective`, `IndigenousSemiring.instIsOrderedRing` |
| [`IndigenousGraphs.lean`](Papers/arxiv_2412_02118/IndigenousGraphs.lean) | Sec. 2: Indigenous graph $\mathrm{IG}_k$, connectivity, diameter, girth, clique number, chromatic number | `indigenousGraph`, `indigenousGraph_connected`, `indigenousGraph_diam_one`, `indigenousGraph_diam_of_one_lt`, `indigenousGraph_egirth`, `indigenousGraph_cliqueNum_one`..`four`, `indigenousGraph_cliqueNum_ge`, `indigenousGraph_chromaticNumber_ge` |
| [`IndigenousSemirings.lean`](Papers/arxiv_2412_02118/IndigenousSemirings.lean) | Sec. 3: General algebraic & ideal-theoretic properties of $S_k$ (all 12 items) | `indigenousSemiring_isInformationAlgebra`, `indigenousSemiring_not_isDomain`, `localizationEquivBoolSemifield`, `IndigenousSemiring.instIsLocalRing`, `IndigenousSemiring.smallestNonzeroIdeal`, `indigenousSemiring_isAustere`, `indigenousSemiring_isPrime_iff`, `indigenousSemiring_exists_nonzero_principal_prime_iff`, `indigenousSemiring_zariskiTopology_homeomorph_sierpinski`, `indigenousSemiring_radical_eq_maxIdeal`, `indigenousSemiring_isRadical_iff`, `mul_smallestNonzeroIdeal_eq`, `prod_nonzero_proper_ideals_eq_smallest`, `prod_nonzeroProperIdeals_eq_singleton`, `nonzeroIdealSubmonoid_pow_ne_singleton` |
| [`MonoidSemirings.lean`](Papers/arxiv_2412_02118/MonoidSemirings.lean) | Sec. 3: Monoid semirings $S_k[M]$ and tropical degree homomorphism | `isInformationAlgebra_monoidAlgebra`, `isInformationAlgebra_addMonoidAlgebra`, `indigenousSemiring_monoidAlgebra_isInformationAlgebra`, `addMonoidAlgebraDegreeHom`, `indigenousSemiringDegreeHom` |
| [`PolynomialsPowerSeries.lean`](Papers/arxiv_2412_02118/PolynomialsPowerSeries.lean) | Sec. 4: Zero-divisors, units, idempotents, and quadratic irreducibility in $S_k$, $S_k[X]$, $S_k[[X]]$ | `noZeroDivisors_powerSeries_of_noZeroDivisors`, `isUnit_indigenousSemiring_iff`, `isUnit_polynomial_indigenousSemiring_iff`, `isUnit_powerSeries_indigenousSemiring_iff`, `isIdempotentElem_indigenousSemiring_iff`, `isIdempotentElem_polynomial_indigenousSemiring_iff`, `isIdempotentElem_powerSeries_indigenousSemiring_iff`, `irreducible_quadratic_indigenousSemiring_iff` |

## Shared Carriers

The formalization states its definitions and theorems on canonical `Mathlib` and `PaperLib` types, including `PrimeSpectrum`, `Localization` / `IsLocalization`, `Ideal`, `Ideal.radical`, `IsLocalRing`, `IsDomain`, `IsCancelMulZero`, `IsOrderedRing`, `SimpleGraph` (`Connected`, `diam`, `ediam`, `egirth`, `cliqueNum`, `chromaticNumber`), `MonoidAlgebra`, `AddMonoidAlgebra`, `Polynomial`, `PowerSeries`, `Irreducible`, `IsIdempotentElem`, `MinTropical`, `MaxTropical`, `IsZeroSumFree` and `BoolSemifield` (`PaperLib.Algebra.Semimodule.Boolean`), and `Ideal.IsSubtractive` (`PaperLib.Algebra.Semiring.BourneQuotient`).

## Building

```bash
lake build
```
