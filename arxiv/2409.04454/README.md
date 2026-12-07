# Formalization of `arXiv:2409.04454v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on Jordan-Kronecker invariants of semi-direct sums of sl(n) with a commutative ideal*
- **Author(s)**: I. K. Kozlov
- **Copyright**: Copyright © 2024 I. K. Kozlov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.04454v1 (`arXiv:2409.04454v1`); arXiv math.RT (submitted 2024-08-26, announced 2024-09-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

This Lean 4 formalization covers the mathematical results of `arXiv:2409.04454v1` on the
semidirect sum Lie algebras $\mathfrak{g} = \mathfrak{sl}_n(\mathbb{C}) \ltimes (\mathbb{C}^n)^k$:

- **Formalized results**:
  - The polynomial block-Krylov matrix $M_y$, Vorontsov determinants $\det M_y$, evaluation
    formulas, and homogeneity in degree $\frac{(d + 1)(n + r)}{2}$ (`CoadjointInvariants.lean`).
  - Coadjoint invariance of $\det M_y$ via first-order dual-number perturbations
    (`VorontsovInvariance.lean`).
  - Algebraic independence of the $k$-element family `kozlovInvariants` for $0 < k < n$,
    $n = kd + r$, and $r \in \{1, k - 1\}$ (`Independence.lean`).
  - The index formula $\mathrm{ind}\,\mathfrak{g} = k$, the degree-sum identity
    $\sum_{i=1}^k \deg f_i = \frac{1}{2}(\dim \mathfrak{g} + \mathrm{ind}\,\mathfrak{g})$,
    Theorem 1.1 (`main_theorem`, `main_theorem_general`, including the degenerate case $k = 0$, a
    direct canonical block-congruence proof for $(n, k) = (2, 1)$, and general $0 < k < n$,
    $r \in \{1, k - 1\}$ combining Vorushilov's Kronecker-type theorem from
    `PaperLib.Algebra.Lie.SemidirectKronecker` with Bolsinov–Zhang Theorem 9), and joint
    non-vacuity checks (`MainResult.lean`).
- **Open conjecture (explicit `Prop` hypothesis)**:
  - Conjecture 1.2 (`main.tex`, lines 84–93) for intermediate remainders $1 < r < k - 1$ is
    formalized as the canonical predicate `LieAlgebra.SpecialLinearSemidirectKroneckerConjecture` in
    `PaperLib.Algebra.Lie.SemidirectKronecker` and bridged over $\mathbb{C}$ in
    `MainResult.lean` (`conjecture_one_iff` and its conditional consequences).

## Module Map

| File | Contents |
|:--- |:--- |
| [CoadjointInvariants.lean](Papers/arxiv_2409_04454/CoadjointInvariants.lean) | `SemidirectSl`, `vorontsovMatrix`, `vorontsovDet`, evaluation maps, and exact degree homogeneity. |
| [VorontsovInvariance.lean](Papers/arxiv_2409_04454/VorontsovInvariance.lean) | Coadjoint invariance `vorontsovDet_mem_lieInvariants` via `TrivSqZeroExt`. |
| [Independence.lean](Papers/arxiv_2409_04454/Independence.lean) | `kozlovColumnChoice`, `kozlovInvariants`, and `algebraicIndependent_kozlovInvariants`. |
| [MainResult.lean](Papers/arxiv_2409_04454/MainResult.lean) | `index_semidirectSl_eq`, `sum_vorontsovDegree_eq`, `main_theorem`, unconditional `(2, 1)` witness, non-vacuity checks, and Conjecture 1.2 bridge. |
