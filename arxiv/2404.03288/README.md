# Small degree Salem numbers with trace $-3$

## Source & Attribution

- **Title**: *Small degree Salem numbers with trace -3*
- **Author(s)**: Jean-Marc Sac-Épée
- **Copyright**: Copyright © 2024 Jean-Marc Sac-Épée (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03288 (`arXiv:2404.03288`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, correspondences, root-location criteria, and all 65 tabulated polynomial/Salem-number pairs from Jean-Marc Sac-Épée, *"Small degree Salem numbers with trace $-3$"* (`arXiv:2404.03288`), inside `namespace Papers.arxiv_2404_03288` and on shared algebraic-integer and polynomial carriers in `PaperLib`.

Using the shifted Joukowsky transformation $z = x + x^{-1} + 2$, a monic irreducible Salem polynomial $P(x) \in \mathbb{Z}[x]$ of degree $2d$ and trace $-3$ corresponds bijectively to a monic $\mathbb{Q}$-irreducible totally positive polynomial $Q(z) \in \mathbb{Z}[z]$ of degree $d$ and trace $2d - 3$ having $d - 1$ roots in $(0, 4)$ and a single root strictly greater than $4$.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Polynomial.FlammangAuxFunctionHypothesis` (`PaperLib/NumberTheory/AlgebraicIntegers/TotallyPositive.lean`) — models the unpublished auxiliary-function note by V. Flammang (*"Une nouvelle minoration pour la trace absolue des entiers algébriques totalement positifs"*, Note, 2016, `hal-01346165`) used for the general Table 1 root-interval bounds in `table1_deg17_root_interval`–`table1_deg20_root_interval` and `table1_flammang_conditional_bounds`. All 65 tabulated polynomial/Salem-number pairs and all remaining theorems are proved unconditionally under standard Lean axioms.

## Mathematical Scope

- **Unconditional results** (`paper_unconditional_summary`):
  - **Section 1**: Basic structural properties of Salem minimal polynomials (`salem_minimal_poly_basic`), the infinite positive-trace quartic family $x^4 - n x^3 - (2n+1)x^2 - n x + 1$ for $n \ge 1$ (`quarticSalemPoly_isSalem`), and the zero-trace sextic $x^6 - x^4 - 2x^3 - x^2 + 1$ (`sexticZeroTracePoly_isSalem`).
  - **Section 2.1**: Forward and converse correspondence between degree-$2d$ trace-$-3$ Salem polynomials and degree-$d$ trace-$(2d - 3)$ totally positive polynomials (`salem_trace_neg_three_forward`, `salem_trace_neg_three_converse`).
  - **Section 2.2**: Unconditional Smyth two-polynomial root upper bound $(0, \frac{15}{7}d - 5)$ (`table1_unconditional_smyth_bound`) and alternating-sign separator criterion for total positivity and root splitting across $4$ (`alternatingSigns_linear_feasibility`).
  - **Section 3 & Tables 2–7**: Complete verification of all 65 matched totally positive and trace-$-3$ Salem polynomial pairs (`2` at degree `17`/`34`, `4` at degree `18`/`36`, `14` at degree `19`/`38`, `45` at degree `20`/`40`), including irreducibility over $\mathbb{Z}$ and $\mathbb{Q}$, total positivity with $d - 1$ roots in $(0, 4)$ and one root in $(4, B)$ for the exact Table 1 upper bounds $B \in \{6.69, 7.11, 7.50, 7.86\}$, pairwise distinctness of all 65 polynomials and Salem numbers, and approximation within $10^{-10}$ of every tabulated 10-decimal value.
- **Conditional / non-theorem scope**:
  - The general Table 1 root-interval bounds for arbitrary irreducible totally positive polynomials of degrees $d = 17, 18, 19, 20$ (`table1_deg17_root_interval`–`table1_deg20_root_interval`, packaged in `table1_flammang_conditional_bounds`) depend on V. Flammang's unpublished 2016 auxiliary-function note (`hal-01346165`) and are therefore stated conditionally on explicit `Polynomial.FlammangAuxFunctionHypothesis` binders. (Each of the 65 explicit tabulated polynomials satisfies these bounds unconditionally.)
  - Algorithmic search heuristics (random separator sampling and JuMP/Gurobi feasibility runs in Sections 2.2–3) are computational search procedures rather than mathematical claims; their formal mathematical soundness (sign-alternation feasibility) and all 65 produced polynomial/Salem outputs are proved formally.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2404_03288.lean` | Umbrella module re-exporting the formalization |
| `Papers/arxiv_2404_03288/Theory.lean` | Computable certification, Section 1 examples, Section 2.1 correspondence, Section 2.2 Table 1 and linear-feasibility theorems |
| `Papers/arxiv_2404_03288/TablesDeg17to19.lean` | Certified rows for degrees `17`/`34` (`2`), `18`/`36` (`4`), and `19`/`38` (`14`) |
| `Papers/arxiv_2404_03288/TableDeg20Part1.lean` | Certified rows `1`–`23` for degree `20`/`40` |
| `Papers/arxiv_2404_03288/TableDeg20Part2.lean` | Certified rows `24`–`45` for degree `20`/`40` |
| `Papers/arxiv_2404_03288/MainResults.lean` | Indexed table families, pairwise distinctness, `Finset` counts (`2`, `4`, `14`, `45`, `65`), and paper synthesis |
| `## Formalization Notes` | Formalization notes (`None.`) |

## Supporting PaperLib Modules

- `PaperLib/Algebra/Polynomial/ModularIrreducibility.lean`: Rabin irreducibility test over $\mathbb{F}_p$ and two-prime degree-set disjointness certificates lifted to $\mathbb{Z}[X]$ and $\mathbb{Q}[X]$.
- `PaperLib/NumberTheory/AlgebraicIntegers/TotallyPositive.lean`: Totally positive polynomials, sign-alternation root separation, Smyth/Flammang auxiliary-function resultant inequalities, and `Polynomial.FlammangAuxFunctionHypothesis`.
- `PaperLib/NumberTheory/AlgebraicIntegers/SalemCorrespondence.lean`: Shifted Joukowsky reciprocal lift/trace, bidirectional Salem–totally-positive correspondence, and root-interval uniqueness for Salem numbers.
