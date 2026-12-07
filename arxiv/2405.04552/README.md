# Nonstandard Arguments for Infinite Systems of Equations (`arXiv:2405.04552`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David A. Ross, *Nonstandard arguments for results about infinite systems of
equations in infinitely many variables* (`arXiv:2405.04552`, submitted 2024-05-06).

## Formalization Notes

The notes below record discrepancies identified during the Lean 4 formalization of David A. Ross,
*Nonstandard arguments for results about infinite systems of equations in infinitely many variables*
(`arXiv:2405.04552`, submitted 2024-05-06, `main.tex`).

### 1. Separate vs. Joint Continuity in the Compact Common-Root Theorem

- **Source location**: Section 1, Theorem 3 (`\label{thm:common}`,
  `main.tex:112–115`, `arXiv:2405.04552`).
- **Note**: The compiled statement assumes that $\mathscr{K} \subseteq \mathbb{R}^I$ is
  compact in the product topology and that each $f \in \mathfrak{F}$ (a) depends only on finitely
  many variables in $I$, and (b) "is continuous in each variable" (separate continuity). Separate
  continuity in each variable—even for a function depending on only two coordinates—does not imply
  joint continuity or closedness of the zero set $\{x \in \mathscr{K} : f(x) = 0\}$. As a result,
  a family $\mathfrak{F}$ satisfying (a), (b), and finite satisfiability in compact $\mathscr{K}$
  need not possess a common root in $\mathscr{K}$.
- **Formalized counterexample**: `Papers.arxiv_2405_04552.not_common_roots_separatelyContinuous_witness`
  in `Papers/arxiv_2405_04552/FinitePolynomials.lean`, taking $I = \mathbb{N}$,
  $\mathscr{K} = [-1, 1]^{\mathbb{N}}$, and $\mathfrak{F} = \{f_n : n \in \mathbb{N}\}$ with
  $$f_n(x) = |2 g(x_0, x_1) - 1| + \max\!\left(|x_0| - \frac{1}{n + 1}, 0\right) + \max\!\left(|x_1| - \frac{1}{n + 1}, 0\right),$$
  where $g(u, v) = uv / (u^2 + v^2)$ for $(u, v) \ne (0, 0)$ and $g(0, 0) = 0$. Each $f_n$ depends
  only on $\{0, 1\}$ (`DependsOnFinset`) and is separately continuous everywhere on
  $\mathbb{R}^{\mathbb{N}}$ (`SeparatelyContinuous`). Every finite subset of $\mathfrak{F}$
  vanishes at $x_0 = x_1 = (N + 1)^{-1}$, $x_k = 0$ ($k \ge 2$) in $\mathscr{K}$, whereas any
  common root of $\mathfrak{F}$ would have to satisfy $x_0 = x_1 = 0$, at which $f_0(x) = 1 \ne 0$.
- **Amended statements**: Strengthening condition (b) from separate continuity to joint continuity
  on the finite dependency coordinates yields
  `Papers.arxiv_2405_04552.common_roots_of_dependsOnFinset_continuous` (and, more generally for
  continuous functions $(I \to X) \to Y$ between Hausdorff spaces,
  `Papers.arxiv_2405_04552.common_roots_of_continuous`).

## Source & Attribution

- **Title**: *Nonstandard arguments for results about infinite systems of equations in infinitely many variables*
- **Author(s)**: David A. Ross
- **Copyright**: Copyright © 2024 David A. Ross (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04552 (`arXiv:2405.04552v1`); arXiv math.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, theorems, propositions, and counterexamples in Sections 1–3 of
`main.tex` (`arXiv:2405.04552`, lines 68–244) are formalized and
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero external axiom pillars. One statement discrepancy in Section 1
(`\label{thm:common}`, separate vs. joint continuity) is documented with a formalized counterexample
and sharp amended theorems in `## Formalization Notes`.

Nonstandard arguments in the paper are formalized using saturated ultrapowers (`IsSaturatedUltrapower`)
and topological monads/standard parts from `PaperLib.ModelTheory.Saturation`.

## Section-to-Module Mapping

| Source Section | Source Location | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella | `main.tex` | `Papers/arxiv_2405_04552.lean` | Re-exports all three sections |
| Section 1: Finite polynomials | `main.tex:68–116` | `Papers/arxiv_2405_04552/FinitePolynomials.lean` | `abian_finiteRing_freeRing`, `abian_finiteRing`, `abianCounterexample_finite_solvable`, `abianCounterexample_no_global_solution`, `bounded_real_mvPolynomial`, `bounded_real_mvPolynomial_coord`, `bounded_complex_mvPolynomial`, `not_common_roots_separatelyContinuous_witness`, `common_roots_of_continuous`, `common_roots_of_dependsOnFinset_continuous` |
| Section 2: Functions of infinitely many variables | `main.tex:120–195` | `Papers/arxiv_2405_04552/InfiniteLinear.lean` | `tailSeq`, `tailLp`, `memℓp_tailSeq`, `tendsto_norm_tailLp`, `abs_apply_le_norm`, `abianEslami_lp`, `hellyCoeff`, `not_memℓp_hellyCoeff`, `helly_finite_solvable`, `helly_no_global_solution` |
| Section 3: Generalizing the result | `main.tex:196–244` | `Papers/arxiv_2405_04552/EpsilonApproximation.lean` | `memℓp_of_memℓp_tailSeq`, `epsilon_approx_lp_iff` |

Each section module also includes explicit non-vacuity witnesses on the infinite index set
$I = \mathbb{N}$ (`nonvacuity_abian_finiteRing`, `nonvacuity_bounded_real_mvPolynomial`,
`nonvacuity_common_roots_of_continuous`, `nonvacuity_abianEslami_lp`, and
`nonvacuity_epsilon_approx_lp_iff`).
