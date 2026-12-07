# Fields of $U$-Invariants of Matrix Tuples (`arXiv:2404.04944`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. N. Panov, *"Fields of $U$-invariants of matrix tuples"* (`arXiv:2404.04944`), constructing explicit systems of free generators for the rational function fields $K(\mathrm{Mat}(n))^U$ and $K(\mathrm{Mat}(n)^{\oplus m})^U$ of invariants under the adjoint action of the upper unitriangular subgroup $U = \mathrm{UT}(n) \le \mathrm{GL}(n, K)$.

## Source & Attribution

- **Title**: *Fields of $U$-invariants of matrix tuples*
- **Author(s)**: A. N. Panov
- **Copyright**: Copyright © 2024 A. N. Panov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.04944 (`arXiv:2404.04944v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

General reusable field-extension machinery on triangular transformations of free generating families is placed in `PaperLib`:

- [`PaperLib/FieldTheory/Transcendence/TriangularGenerators.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/FieldTheory/Transcendence/TriangularGenerators.lean): `Algebra.IsFreeGeneratingFamily`, `Algebra.IsTriangularTransform`, well-founded invariance (`adjoin_Iic_eq`, `adjoin_Iio_eq`, `adjoin_range_eq`, `algebraicIndependent`, `isFreeGeneratingFamily`, `isPurelyTranscendental`), tower composition (`sumElim_comp`), pull-back along injective algebra homs (`of_algHom_injective`), and polynomial base change (`algebraicIndependent_mvPolynomial_map_fractionRing`).

All paper-specific definitions, lemmas, examples, counterexamples, and main theorems live inside `namespace Papers.arxiv_2404_04944` and are re-exported by [`Papers/arxiv_2404_04944.lean`](Papers/arxiv_2404_04944/):

- [`Papers/arxiv_2404_04944/Defs.lean`](Papers/arxiv_2404_04944/Defs.lean): polynomial algebras `MatPoly`, rational function fields `MatRat`, canonical upper unitriangular subgroup `UnitriangularGroup` (`TauCeti.upperUnitriangularGroup`), adjoint actions `rhoAlgEquiv` and `ratRhoAlgEquiv`, invariant subalgebra/field `uInvariantSubalgebra` and `uInvariantField`, minors `minorM`, `minorN`, `cornerMinor`, invariant polynomials `invPolyP` and `invPolyP₁`, section restriction `piSectionAlgHom`, and generating families `singleGenerators` and `tupleGenerators`.
- [`Papers/arxiv_2404_04944/Examples.lean`](Papers/arxiv_2404_04944/Examples.lean): explicit matrix-minor and $P_{ik}(X, Y)$ formulas from both Section 2 examples ($n = 5$ and $n = 3$).
- [`Papers/arxiv_2404_04944/Invariance.lean`](Papers/arxiv_2404_04944/Invariance.lean): generation of $\mathrm{UT}(n, K)$ by adjacent simple-root transvections, transvection action formulas on $M_{ij}(X)$ and $N_{jk}(Y)$, Proposition 2.1, Corollary 2.2, and $U$-invariance of all generators.
- [`Papers/arxiv_2404_04944/SectionEmbedding.lean`](Papers/arxiv_2404_04944/SectionEmbedding.lean): conjugation invariance of corner minors $D_k$, explicit unitriangular elimination into the anti-lower-triangular section $\mathcal{S}$, and Zariski-density extension of $\pi$ to an injective $K$-algebra embedding `piInvariantField : uInvariantField K m n →ₐ[K] TupleSectionRat K m n` over any infinite field $K$.
- [`Papers/arxiv_2404_04944/SingleSectionGenerators.lean`](Papers/arxiv_2404_04944/SingleSectionGenerators.lean): explicit section formulas for $D_k(S)$, $N_{jk}(S) = 0$ ($j < k$), $M_{ik}(S)$, and equation `(4)` for $\pi(P_{ik}(X))$, proving that $\pi(\{P_{ik}(X), D_k(X)\})$ freely generates $K(\mathcal{S})$ over any field $K$.
- [`Papers/arxiv_2404_04944/TupleSectionStep.lean`](Papers/arxiv_2404_04944/TupleSectionStep.lean): Panov's linear order `PanovIdx` and the single-matrix induction step (Items 1 and 2 of Section 3) over an arbitrary base field $K_0$.
- [`Papers/arxiv_2404_04944/TupleSectionGenerators.lean`](Papers/arxiv_2404_04944/TupleSectionGenerators.lean): induction over $m$ establishing that $\pi(\mathcal{B})$ freely generates $K(\mathcal{S}_{\mathcal{H}})$ over any field $K$.
- [`Papers/arxiv_2404_04944/Counterexamples.lean`](Papers/arxiv_2404_04944/Counterexamples.lean): concrete counterexample over $\mathbb{F}_2$ ($n = 2$) and general finite-field counterexamples for every finite field $K$ and $n \ge 2$ ($m \ge 1$).
- [`Papers/arxiv_2404_04944/MainTheorems.lean`](Papers/arxiv_2404_04944/MainTheorems.lean): recalls of Definition 2.4 and its remark, sharp repairs and exact if-and-only-if characterizations of Theorems 2.3 and 3.1, surjectivity of $\pi$, pure transcendence corollaries, and concrete non-degenerate witnesses over $\mathbb{Q}$.

## Paper-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2404_04944.*`) |
| --- | --- |
| Example, $n = 5$ (`main.tex:139–163`) | `example_n5_M34`, `example_n5_M45`, `example_n5_M53`, `example_n5_N23`, `example_n5_N14`, `example_n5_N35` |
| Identities $D_k(X) = M_{k, k'}(X) = N_{k, k}(X)$ (`main.tex:170`) | `minorM_rev_self`, `minorN_self` |
| Example, $n = 3$ (`main.tex:171–208`) | `example_n3_D3`, `example_n3_D2`, `example_n3_D1`, `example_n3_P32`, `example_n3_P33`, `example_n3_P23` |
| Proposition 2.1 (`main.tex:209–229`) | `proposition_2_1_P`, `proposition_2_1_DX`, `proposition_2_1_DY` |
| Corollary 2.2 (`main.tex:236`) | `corollary_2_2` |
| Equation `(4)` (`\label{piPik}`, `main.tex:278–280`) | `invPolyP₁_sectionTupleMatrix_eq` |
| Theorem 2.3 (`\label{ThUone}`, `main.tex:239–284`) | `theorem_2_3`, `theorem_2_3_iff`, `piInvariantField_single_surjective`, `theorem_2_3_isPurelyTranscendental` |
| Definition 2.4 (`main.tex:288–292`) | `definition_2_4_IsTriangularTransform` (`Algebra.IsTriangularTransform`) |
| Remark (`main.tex:294`) | `remark_2_4_triangularTransform_isFreeGeneratingFamily` (`Algebra.IsTriangularTransform.isFreeGeneratingFamily`) |
| Theorem 3.1 (`\label{ThU}`, `main.tex:304–357`) | `theorem_3_1`, `theorem_3_1_iff`, `piInvariantField_surjective`, `theorem_3_1_isPurelyTranscendental` |

## Formalization Notes

- **Infinite-field hypothesis in Theorems 2.3 and 3.1 (`main.tex:95`, `main.tex:239`, `main.tex:304`, `arXiv:2404.04944`)**: Section 1 (`main.tex:95`) opens with *"Let $K$ be an arbitrary field"*, and Theorems 2.3 and 3.1 are stated without a cardinality restriction on $K$. However, the proof's Zariski-density step (injectivity of $\pi : K(\mathcal{H})^U \hookrightarrow K(\mathcal{S}_{\mathcal{H}})$ via density of $\bigcup_{g \in U} g \mathcal{S} g^{-1}$ in $\mathrm{Mat}(n)$) requires $K$ to be infinite. Over any finite field $K$ and any $n \ge 2$ (with $m \ge 1$), the literal arbitrary-field statements of Theorems 2.3 and 3.1 fail because $U = \mathrm{UT}(n, K)$ is finite and admits nonzero $U$-invariant polynomials vanishing on the section $\mathcal{S}_{\mathcal{H}}$ (for instance, for $K = \mathbb{F}_2$ and $n = 2$, $f = x_{11}(x_{11} + x_{21}) \in \mathbb{F}_2[\mathrm{Mat}(2)]^U$ does not lie in the subfield generated by $\{D_1, D_2, P_{22}\}$). We formalize both the concrete $\mathbb{F}_2$ counterexample (`Papers.arxiv_2404_04944.theorem_2_3_counterexample_zmod2`, `Papers.arxiv_2404_04944.theorem_2_3_not_isFreeGeneratingFamily_zmod2`) and the general finite-field counterexamples (`Papers.arxiv_2404_04944.theorem_2_3_not_isFreeGeneratingFamily_of_finite`, `Papers.arxiv_2404_04944.theorem_3_1_not_isFreeGeneratingFamily_of_finite`), prove the sharp repairs under `[Infinite K]` (`Papers.arxiv_2404_04944.theorem_2_3`, `Papers.arxiv_2404_04944.theorem_3_1`) together with the trivial boundary cases ($n \le 1$ or $m = 0$), and establish the exact characterizations `Papers.arxiv_2404_04944.theorem_2_3_iff` ($\iff n \le 1 \lor \mathrm{Infinite}\;K$) and `Papers.arxiv_2404_04944.theorem_3_1_iff` ($\iff m = 0 \lor n \le 1 \lor \mathrm{Infinite}\;K$).
- **Minor typographical slips in `main.tex`**: We follow the intended mathematics in three local typographical slips: `main.tex:170` writes *"For each $1 \le i \le n$, let $D_k(X)$..."* (intended $1 \le k \le n$); `main.tex:324` writes *"pairs $\{(a, b) : 1 \le a, b \le m\}$"* (intended $1 \le a, b \le n$); and `main.tex:356–357` at the end of Item 2 writes $\pi(\mathbb{P}_{1,\ell})$ where Item 2's heading (`main.tex:341`) and equation `(7)` establish free generation for $\pi(\mathbb{P}_\ell) = \mathbb{P}_\ell$.
