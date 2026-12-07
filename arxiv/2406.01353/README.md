# Bohr Recurrence and Density of Non-Lacunary Semigroups of $\mathbb{N}$

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms of all definitions, lemmas, propositions,
theorems, corollaries, and counterexamples in Nikos Frantzikinakis, Bernard Host, and Bryna Kra,
*Bohr recurrence and density of non-lacunary semigroups of $\mathbb{N}$*
(`main.tex`).

## Source & Attribution

- **Title**: *Bohr recurrence and density of non-lacunary semigroups of ℕ*
- **Author(s)**: Nikos Frantzikinakis, Bernard Host, Bryna Kra
- **Copyright**: Copyright © 2024 Nikos Frantzikinakis, Bernard Host, Bryna Kra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.01353 (`arXiv:2406.01353v3`); DOI: https://doi.org/10.1090/proc/17006; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every declaration in `Papers.arxiv_2406_01353` and its supporting `PaperLib` modules is
verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). In particular, Furstenberg's Diophantine theorem and Lemma IV.1
(`PaperLib/Dynamics/Torus/Furstenberg.lean`), multivariate Weyl polynomial equidistribution
and density (`PaperLib/NumberTheory/Equidistribution/Multivariate.lean`), and Maucourant's
Diophantine lemma (`Papers/arxiv_2406_01353/NonBohr.lean`) are proved from first principles.

## Module Layout

- **Supporting Library Modules (`PaperLib`)**:
  - `PaperLib/NumberTheory/Equidistribution/Multivariate.lean`: multivariate Weyl criterion,
    Cramér–Wold reduction, and multivariate Weyl polynomial equidistribution and density on
    `UnitAddTorus d`.
  - `PaperLib/Dynamics/Torus/Furstenberg.lean`: multiplicative independence, non-lacunary
    subsemigroups of $\mathbb{N}_+$, Furstenberg's Lemma IV.1 (multiplicative gaps and
    consecutive ratios), and Furstenberg's Diophantine theorem (via Boshernitzan's elementary
    proof).
- **Paper Formalization (`Papers/arxiv_2406_01353`, `namespace Papers.arxiv_2406_01353`)**:
  - `Papers/arxiv_2406_01353/BohrRecurrence.lean`: `IsBohrRecurrence` (Section 1.1),
    `IsRationalWithDenominatorsCoprimeTo` and Proposition 4, Theorem 2, Theorem 1, and
    simultaneous polynomial approximation (Section 3.1).
  - `Papers/arxiv_2406_01353/NonBohr.lean`: elementary proof of Maucourant's Diophantine lemma,
    non-Bohr recurrence of $\{2^m 3^n\}$ on $\mathbb{T}^4$ and $\{\prod_i p_i^{n_i}\}$ on
    $\mathbb{T}^{2\ell}$ for totally ergodic rotations (Section 3.2), and failure of
    $4$-dimensional polynomial orbit density (Section 1.3).
  - `Papers/arxiv_2406_01353/PolynomialDensity.lean`: Lemma 6, anisotropic quasi-norm
    (Equation (3)), Proposition 7, Corollary 8, Proposition 5, and Theorem 3.
  - `Papers/arxiv_2406_01353.lean`: public export module.

## Formalization Notes

- **Lemma 6 (`Papers.arxiv_2406_01353.dense_pow_mul_add_int`)**: In the displayed set of Lemma 6
  in the source manuscript, the integer shift $+ k_2$ is inadvertently omitted from the second
  coordinate $t^2 u_2$, even though $k_1, \ldots, k_d \in \mathbb{Z}$ are quantified and the proof
  works modulo $\mathbb{Z}$ on every coordinate (via $\|t^2 u_2 - x_2\|_{\mathbb{T}} \le \varepsilon$).
  Without $+ k_2$, the displayed set would fail to be dense in $\mathbb{R}^d$ whenever $u_2 > 0$.
  The Lean formalization includes `+ (k j : ℝ)` on every coordinate `j`, matching the proof and
  intended statement of Lemma 6.
