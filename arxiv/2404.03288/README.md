# Small degree Salem numbers with trace $-3$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Small degree Salem numbers with trace -3*
- **Author(s)**: Jean-Marc Sac-Épée
- **Copyright**: Copyright © 2024 Jean-Marc Sac-Épée (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03288 (`arXiv:2404.03288v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, correspondences, root-location criteria, and all 65 tabulated polynomial/Salem-number pairs from Jean-Marc Sac-Épée, *"Small degree Salem numbers with trace $-3$"* (`arXiv:2404.03288`), inside `namespace Papers.arxiv_2404_03288` and on shared algebraic-integer and polynomial carriers in `PaperLib`.

Using the shifted Joukowsky transformation $z = x + x^{-1} + 2$, a monic irreducible Salem polynomial $P(x) \in \mathbb{Z}[x]$ of degree $2d$ and trace $-3$ corresponds bijectively to a monic $\mathbb{Q}$-irreducible totally positive polynomial $Q(z) \in \mathbb{Z}[z]$ of degree $d$ and trace $2d - 3$ having $d - 1$ roots in $(0, 4)$ and a single root strictly greater than $4$.

## Conditional Hypotheses

None. All results in this formalization—including the general Table 1 root-interval bounds (`table1_deg17_root_interval`–`table1_deg20_root_interval`, `table1_flammang_bounds`) and all 65 tabulated polynomial/Salem-number pairs—are proved unconditionally under standard Lean axioms.

## Mathematical Scope

- **Unconditional results** (`paper_unconditional_summary`):
  - **Section 1**: Basic structural properties of Salem minimal polynomials (`salem_minimal_poly_basic`), the infinite positive-trace quartic family $x^4 - n x^3 - (2n+1)x^2 - n x + 1$ for $n \ge 1$ (`quarticSalemPoly_isSalem`), and the zero-trace sextic $x^6 - x^4 - 2x^3 - x^2 + 1$ (`sexticZeroTracePoly_isSalem`).
  - **Section 2.1**: Forward and converse correspondence between degree-$2d$ trace-$-3$ Salem polynomials and degree-$d$ trace-$(2d - 3)$ totally positive polynomials (`salem_trace_neg_three_forward`, `salem_trace_neg_three_converse`).
  - **Section 2.2**: Unconditional general Table 1 root-interval bounds $(0, 6.69)$, $(0, 7.11)$, $(0, 7.50)$, $(0, 7.86)$ for arbitrary monic $\mathbb{Q}$-irreducible totally positive polynomials of degrees $d = 17, 18, 19, 20$ and trace $2d - 3$ via certified Smyth–Flammang auxiliary functions (`table1_deg17_root_interval`–`table1_deg20_root_interval`, `table1_flammang_bounds`, `flammang_deg17_hyp`–`flammang_deg20_hyp`), unconditional Smyth two-polynomial root upper bound $(0, \frac{15}{7}d - 5)$ (`table1_unconditional_smyth_bound`), and alternating-sign separator criterion for total positivity and root splitting across $4$ (`alternatingSigns_linear_feasibility`).
  - **Section 3 & Tables 2–7**: Complete verification of all 65 matched totally positive and trace-$-3$ Salem polynomial pairs (`2` at degree `17`/`34`, `4` at degree `18`/`36`, `14` at degree `19`/`38`, `45` at degree `20`/`40`), including irreducibility over $\mathbb{Z}$ and $\mathbb{Q}$, total positivity with $d - 1$ roots in $(0, 4)$ and one root in $(4, B)$ for the exact Table 1 upper bounds $B \in \{6.69, 7.11, 7.50, 7.86\}$, pairwise distinctness of all 65 polynomials and Salem numbers, and approximation within $10^{-10}$ of every tabulated 10-decimal value.
- **Non-theorem computational procedures**:
  - Algorithmic search heuristics (random separator sampling and JuMP/Gurobi feasibility runs in Sections 2.2–3) are computational search procedures rather than mathematical claims; their formal mathematical soundness (sign-alternation feasibility) and all 65 produced polynomial/Salem outputs are proved formally.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2404_03288/FlammangBound.lean` | Rational interval-certificate verifier and soundness (`auxCertOk_sound`) for Smyth–Flammang auxiliary functions |
| `Papers/arxiv_2404_03288/FlammangFastDefs.lean` | Core `Int`/`Nat` integer-pair (`QVal`) arithmetic and chunked interval checker for `decide` |
| `Papers/arxiv_2404_03288/FlammangFastCheck.lean` | Soundness bridge (`auxCertOkZ_sound`) from integer-pair chunk checks to `Polynomial.FlammangAuxFunctionHypothesis` |
| `Papers/arxiv_2404_03288/FlammangCert17Part1.lean`–`FlammangCert20Part2.lean` | Kernel-certified Table 1 Smyth–Flammang interval partitions and unconditional `flammang_deg17_hyp`–`flammang_deg20_hyp` for `d = 17..20` |
| `Papers/arxiv_2404_03288/Theory.lean` | Computable certification, Section 1 examples, Section 2.1 correspondence, Section 2.2 Table 1 and linear-feasibility theorems |
| `Papers/arxiv_2404_03288/TablesDeg17to19.lean` | Certified rows for degrees `17`/`34` (`2`), `18`/`36` (`4`), and `19`/`38` (`14`) |
| `Papers/arxiv_2404_03288/TableDeg20Part1.lean` | Certified rows `1`–`23` for degree `20`/`40` |
| `Papers/arxiv_2404_03288/TableDeg20Part2.lean` | Certified rows `24`–`45` for degree `20`/`40` |
| `Papers/arxiv_2404_03288/MainResults.lean` | Indexed table families, pairwise distinctness, `Finset` counts (`2`, `4`, `14`, `45`, `65`), and paper synthesis |

## Formalization Notes

None. Every result in the paper—including the four general Table 1 root-interval bounds (`d = 17, 18, 19, 20`) via certified Smyth–Flammang interval partitions (`FlammangBound.lean`, `FlammangFastCheck.lean`, `FlammangCert17Part1`–`FlammangCert20Part2`)—is proved unconditionally under standard Lean axioms.

## Supporting PaperLib Modules

- `PaperLib/Algebra/Polynomial/ModularIrreducibility.lean`: Rabin irreducibility test over $\mathbb{F}_p$ and two-prime degree-set disjointness certificates lifted to $\mathbb{Z}[X]$ and $\mathbb{Q}[X]$.
- `PaperLib/NumberTheory/AlgebraicIntegers/TotallyPositive.lean`: Totally positive polynomials, sign-alternation root separation, Smyth/Flammang auxiliary-function resultant inequalities, and `Polynomial.FlammangAuxFunctionHypothesis`.
- `PaperLib/NumberTheory/AlgebraicIntegers/SalemCorrespondence.lean`: Shifted Joukowsky reciprocal lift/trace, bidirectional Salem–totally-positive correspondence, and root-interval uniqueness for Salem numbers.
