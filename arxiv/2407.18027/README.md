# Are free groups of different ranks bi-invariantly quasi-isometric?

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jarek Kędra and Assaf Libman, *"Are free groups of different ranks bi-invariantly quasi-isometric?"*, Glasgow Mathematical Journal (2025).

## Source & Attribution

- **Title**: *Are free groups of different ranks bi-invariantly quasi-isometric?*
- **Author(s)**: Jarek Kędra, Assaf Libman
- **Copyright**: Copyright © 2025 Jarek Kędra, Assaf Libman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.18027 (`arXiv:2407.18027v2`); DOI: https://doi.org/10.1017/s0017089524000429; Glasgow Mathematical Journal
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the entire mathematical content of `arXiv:2407.18027v2` (source TeX `2024-12-03-qiso-free-group-revision.tex`, corresponding to the Glasgow Math. J. 2025 revision): Sections 1–3 and Appendix A, including all definitions, lemmas, propositions, examples, remarks, and Theorem 1.1. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main Result

For $n \ge 2$, let $\mathbf{F}_m$ and $\mathbf{F}_n$ be finitely generated free groups equipped with the bi-invariant word metrics associated with finite normally generating sets $S_m$ and $S_n$ (in particular, their standard generating sets). A homomorphism $\varphi : \mathbf{F}_m \to \mathbf{F}_n$ is a quasi-isometry if and only if $\varphi$ is an isomorphism (`Papers.arxiv_2407_18027.isQuasiIsometry_iff_bijective` and `Papers.arxiv_2407_18027.isQuasiIsometry_iff_bijective_stdGen`).

## Section-to-Module & Statement Mapping

| Paper Item | Lean Module | Key Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 2.1: Conjugation-invariant word norm & bi-invariant metric | `Papers/arxiv_2407_18027/BiInvariantWordMetric.lean` | `conjClosure`, `conjWordNorm`, `conjWordDist`, `conjWordMetricSpace`, `IsBiInvariantDist` |
| Lemma 2.1 | `Papers/arxiv_2407_18027/BiInvariantWordMetric.lean` | `lipschitzWith_id_conjWordMetricSpace`, `biLipschitzWith_id_conjWordMetricSpace`, `isQuasiIsometric_conjWordMetricSpace` |
| Section 2.2: Quasi-isometries & quasi-surjectivity | `Papers/arxiv_2407_18027/BiInvariantWordMetric.lean` | `IsQuasiSurjective`, `exists_isQuasiIsometricEmbedding_iff`, `exists_isQuasiIsometry_iff` |
| Lemma 2.2 | `Papers/arxiv_2407_18027/BiInvariantWordMetric.lean` | `lipschitzWith_of_isHomogeneousQuasimorphism` |
| Definition 2.3 & Section 2.4 (little counting quasimorphism and bounds) | `Papers/arxiv_2407_18027/LittleCountingQuasimorphism.lean` | `littleCount`, `littleCountingQuasimorphism`, `isQuasimorphismWith_two_littleCountingQuasimorphism`, `abs_homogenize_littleCountingQuasimorphism_le`, `homogenize_littleCountingQuasimorphism_self` |
| Lemma 3.1 | `Papers/arxiv_2407_18027/BiInvariantWordMetric.lean` | `not_isQuasiIsometricEmbedding_of_conj_of_hom` |
| Lemma 3.2 | `Papers/arxiv_2407_18027/BiInvariantWordMetric.lean` | `not_isQuasiSurjective_of_comp_eq_zero`, `not_isQuasiIsometry_of_comp_eq_zero` |
| Separation Lemma 3.3 | `Papers/arxiv_2407_18027/LittleCountingQuasimorphism.lean` | `exists_isHomogeneousQuasimorphism_ne_of_not_isConj_zpowers` |
| Proposition 3.4 | `Papers/arxiv_2407_18027/FiniteIndexDistortion.lean` | `not_isQuasiIsometricEmbedding_of_finiteIndex_ne_top`, `not_isQuasiIsometricEmbedding_stdGenSet_of_finiteIndex_ne_top` |
| Lemma 3.5 | `Papers/arxiv_2407_18027/KillerWords.lean` | `exists_isKillerWord_pagliantini_rolli` |
| Proposition 3.6 | `Papers/arxiv_2407_18027/MainTheorem.lean` | `not_isQuasiSurjective_of_infiniteIndex`, `not_isQuasiIsometry_of_infiniteIndex` |
| Remark 3.7 | `Papers/arxiv_2407_18027/FiniteIndexDistortion.lean` | `DihedralFreeProd`, `dihedralQuotientHom`, `dihedralKernel`, `isFreeGroup_dihedralKernel`, `not_fg_dihedralKernel`, `isQuasiSurjective_dihedralKernel_subtype`, `not_isQuasiIsometricEmbedding_dihedralKernel_subtype` |
| Section 3 remark on nontrivial normal subgroups | `Papers/arxiv_2407_18027/MainTheorem.lean` | `not_bddAbove_norm_of_normal_ne_bot`, `not_isQuasiIsometricEmbedding_of_not_injective` |
| Theorem 1.1 | `Papers/arxiv_2407_18027/MainTheorem.lean` | `isQuasiIsometry_iff_bijective`, `isQuasiIsometry_iff_bijective_stdGen` |
| Lemma A.1 | `Papers/arxiv_2407_18027/KillerWords.lean` | `exists_isReduced_path_prefix` |
| Theorem A.2 | `Papers/arxiv_2407_18027/KillerWords.lean` | `IsKillerWord`, `exists_isKillerWord_of_fg_of_infiniteIndex` |
| Example A.3 | `Papers/arxiv_2407_18027/KillerWordExample.lean` | `exStallingsGraph`, `exSubgroup`, `exStallingsGraph_subgroup`, `isKillerWord_ex`, `isKillerWord_ex_cyclicallyReduced` |

## Formalization Notes

- **Homogeneity in Section 3 (Lemmas 3.1 and 3.2)**: Section 3 of `arXiv:2407.18027v2` (`2024-12-03-qiso-free-group-revision.tex:459`) defines a function $f : G \to \mathbb{R}$ to be homogeneous if $f(g^n) = n \cdot f(g)$ for all $n > 0$. This is formalized directly as `IsPosHomogeneous` and used in `not_isQuasiIsometricEmbedding_of_conj_of_hom`, `not_isQuasiSurjective_of_comp_eq_zero`, and `not_isQuasiIsometry_of_comp_eq_zero`, with `isPosHomogeneous_of_isPowerHomogeneous` supplying the bridge from `Group.IsPowerHomogeneous` (Section 2.3).
- **Rank generality in Theorem A.2**: Theorem A.2 (`2024-12-03-qiso-free-group-revision.tex:828-831`) is formalized in `exists_isKillerWord_of_fg_of_infiniteIndex` for any finite alphabet `α` without an explicit `2 ≤ Fintype.card α` side condition (handling ranks `0` and `1` directly).
- **Killer word in Example A.3**: Following the construction in Example A.3 of `arXiv:2407.18027v2` (`2024-12-03-qiso-free-group-revision.tex:929-989`), the word $a^{-1}ba^2$ (and its cyclically reduced extension $a^{-1}ba^2b$) is proved to be a killer word for $\langle aba^{-1}b^{-1}, b^4, a^3 \rangle \le \mathbf{F}_2$ (`isKillerWord_ex`, `isKillerWord_ex_cyclicallyReduced`). Note that the concluding sentence of Example A.3 (`2024-12-03-qiso-free-group-revision.tex:985`) writes $a^{-1}ba$ as shorthand for $a^{-1}ba^2$, while $a^{-1}ba$ itself can be read along $v_2 v_0 v_4 v_3$ in $\Gamma$.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2407_18027'
lake exe axioms --root Papers
```
