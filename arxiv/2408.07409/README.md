# Local and Global Properties of Spaces of Minimal USCO Maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Serhii Bardyla, Branislav Novotný, and Jaroslav Šupina**, *Local and global properties of spaces of minimal usco maps*, `arXiv:2408.07409v1` (DOI: `10.1016/j.jmaa.2025.129472`, *Journal of Mathematical Analysis and Applications*, 2025).

## Formalization Notes

1. **Dense selection membership typo (`main.tex`, line 133)**:
   In Section 2, the definition of a dense selection $f \colon A \to Y$ of a multifunction $F \colon X \to Y$ prints $f(x) \in F(X)$ instead of $f(x) \in F(x)$. In `Papers.arxiv_2408_07409.DenseSelection` (`IsDenseSelection`), we formalize the intended pointwise membership condition `∀ x : A, f x ∈ F x.1`.

2. **Uniform vs. metric structure on $MU(X, Y)$ (`main.tex`, line 192)**:
   In Section 2, the statement writes that $\phi \colon Y \to MU(X, Y)$ defined by $\phi(a) = c_a$ is an isometry. Under Definition 2.3 (lines 155–161), $MU(X, Y)$ is equipped with the uniformity $\mathcal{U}_{uc}$ of uniform convergence on compact sets rather than a global metric (indeed, when $X$ is not hemicompact—for example an uncountable discrete space—$MU(X, \mathbb{R})$ is not metrizable, as shown by `metrizableSpace_minimalUscoSpace_tfae` in `Papers.arxiv_2408_07409.Metrizability`). In `Papers.arxiv_2408_07409.UniformSpaceMu`, we formalize Lemma 2.7 via `isUniformEmbedding_constMinimalUsco`, `isClosedEmbedding_constMinimalUsco`, and exact pointwise/compact-supremum Hausdorff distance preservation `hausdorffDist_constMinimalUsco`.

## Source & Attribution

- **Title**: *Local and global properties of spaces of minimal usco maps*
- **Author(s)**: Serhii Bardyla, Branislav Novotný, Jaroslav Šupina
- **Copyright**: Copyright © 2025 Serhii Bardyla, Branislav Novotný, Jaroslav Šupina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07409 (`arXiv:2408.07409v1`); DOI: https://doi.org/10.1016/j.jmaa.2025.129472; *Journal of Mathematical Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, constructions, intermediate lemmas, propositions, theorems, and corollaries across Sections 2–4 of `arXiv:2408.07409v1` (`main.tex`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The spaces $MU(X, Y)$ (`MinimalUscoSpace X Y`) and $MC(X, Y)$ (`MinimalCuscoSpace X Y`) of minimal USCO and minimal cusco multifunctions from a locally compact Hausdorff space $X$ into a metric space $Y$ (respectively, a locally convex metric topological vector space $Y$ over $\mathbb{R}$ or $\mathbb{C}$) are modeled as subspaces of Mathlib's uniform convergence space `UniformOnFun X (NonemptyCompacts Y) {K : Set X | IsCompact K}` equipped with the Hausdorff uniformity $\mathcal{U}_{uc}$ and topology $\tau_{uc}$ of uniform convergence on compact subsets of $X$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2408_07409.MinimalUsco` | USCO and minimal USCO multifunctions, closed graphs in Hausdorff codomains, Kuratowski–Zorn existence, Christensen's open-set minimality criterion |
| `Papers.arxiv_2408_07409.DenseSelection` | Neubrunn quasicontinuity, Moore–Smith subcontinuity, dense-selection theorem (`thm:minimalusco`), canonical two-point minimal USCO maps $f_U^{a,b}$ and $F_U^{a,b}$ |
| `Papers.arxiv_2408_07409.UniformSpaceMu` | Uniform convergence space $(K(Y)^X, \mathcal{U}_{uc}, \tau_{uc})$, closedness of $MU(X, Y)$, constant-map embedding (`trivial1`), discrete domain identification (`trivial`), topological-sum homeomorphism (`lem:homeomorphism`) |
| `Papers.arxiv_2408_07409.ArzelaAscoli` | Guarded strict diameter, dense equicontinuity (`lem:densely`), pointwise boundedness, Holá–Holý Arzelà–Ascoli theorem (`thm:arzel`) |
| `Papers.arxiv_2408_07409.CompactnessLocal` | Compact-plus-discrete clopen splitting (`lem:useful`), closed subspace $D_2(X, Y)$ (`closed`), local and global $\sigma$-compactness discreteness lemmas (`lem:local`, `lem:global`), compactness characterization of $MU(X, Y)$ (`comp`) |
| `Papers.arxiv_2408_07409.CompactnessGlobal` | Compactness of $X$ for non-compact $Y$ (`lem:Xcompact`), characterizations of $\sigma$-compactness (`thm:sigma`), discreteness (`thdiscrete`), local compactness (`locallycomp`), local $\sigma$-compactness (`newlocal`, Corollary 3.14), and completely metrizable TVS equivalence (`precusco`) |
| `Papers.arxiv_2408_07409.Metrizability` | Suslin and locally Suslin equivalence (`thm:ccc`), cardinal invariants $t = \chi = w = \operatorname{cf}(K(X), \subseteq)$ (`tight`), metrizability via hemicompactness (`cor:metrizable`), second-countability (`thm:loc2count`) |
| `Papers.arxiv_2408_07409.CuscoEquivalence` | Cusco and minimal cusco multifunctions, $MC(X, Y)$, two-point minimal cusco maps $G_U^{a,b}$, dense single-valuedness on Baire spaces, Holá–Novotný homeomorphism $MU(X, Y) \simeq_t MC(X, Y)$ |
| `Papers.arxiv_2408_07409.MinimalCusco` | Local compactness (`Corollary 4.1`), Suslin property (`thm:cccc`), cardinal invariants, metrizability (`MCcor`), second-countability for $MC(X, Y)$, and concrete intended-domain witnesses |
| `PaperLib.Topology.Cardinal.ProductSuslin` | General Marczewski–Kunen product cellularity criterion and Marczewski's arbitrary-product Suslin theorem |

## Main Theorems

| Paper Result (`main.tex`) | Lean Declaration |
|:--- |:--- |
| Theorem 2.1 (`thm:minimalusco`) | `isMinimalUsco_iff_exists_denseSelection` |
| Theorem 2.5 (`thm:arzel`) | `MinimalUscoSpace.isCompact_iff_isClosed_and_isDenselyEquicontinuous_and_isPointwiseBounded` |
| Lemma 2.7 (`trivial1`) | `isUniformEmbedding_constMinimalUsco`, `isClosedEmbedding_constMinimalUsco`, `hausdorffDist_constMinimalUsco` |
| Lemma 2.8 (`trivial`) | `discreteUniformEquiv` |
| Lemma 3.1 (`lem:useful`) | `exists_isCompact_isOpen_superset_of_union_discrete` |
| Lemma 3.2 (`lem:densely`) | `isDenselyEquicontinuousAt_iff_forall_isOpen_nhds` |
| Lemma 3.4 (`closed`) | `isClosed_twoValuedMinimalUscoSet` |
| Lemma 3.5 (`lem:local`) | `exists_isCompact_isOpen_discrete_compl_of_isLocallySigmaCompact_twoValued`, `discreteTopology_of_isLocallySigmaCompact_twoValued_of_not_discreteTopology` |
| Lemma 3.6 (`lem:global`) | `discreteTopology_of_sigmaCompactSpace_twoValued` |
| Theorem 3.7 (`comp`) | `compactSpace_minimalUscoSpace_tfae` |
| Lemma 3.8 (`lem:homeomorphism`) | `sumUniformEquiv`, `clopenHomeomorph` |
| Lemma 3.9 (`lem:Xcompact`) | `compactSpace_of_isLocallySigmaCompact_minimalUscoSpace_of_not_compactSpace` |
| Theorem 3.10 (`thm:sigma`) | `sigmaCompactSpace_minimalUscoSpace_iff`, `sigmaCompactSpace_minimalUscoSpace_moreover` |
| Proposition 3.11 (`thdiscrete`) | `discreteTopology_minimalUscoSpace_tfae` |
| Theorem 3.12 (`locallycomp`) | `locallyCompactSpace_minimalUscoSpace_iff`, `locallyCompactSpace_minimalUscoSpace_moreover` |
| Theorem 3.13 (`newlocal`) | `isLocallySigmaCompact_minimalUscoSpace_iff` |
| Corollary 3.14 | `isLocallySigmaCompact_minimalUscoSpace_iff_of_infinite` |
| Proposition 3.15 (`precusco`) | `locallyCompactSpace_minimalUscoSpace_tvs_tfae` |
| Theorem 3.16 (`thm:ccc`) | `hasSuslinProperty_minimalUscoSpace_tfae` |
| Proposition 3.17 (`tight`) | `tightness_eq_character_eq_uniformWeight_eq_compactCofinality` |
| Theorem 3.18 (`cor:metrizable`) | `metrizableSpace_minimalUscoSpace_tfae` |
| Theorem 3.19 (`thm:loc2count`) | `secondCountableTopology_minimalUscoSpace_tfae` |
| Holá–Novotný homeomorphism (`Hola2022a`, Thm. 4.5) | `minimalUscoHomeomorphMinimalCusco`, `isClosed_minimalCuscoSet` |
| Corollary 4.1 | `locallyCompactSpace_minimalCuscoSpace_tfae` |
| Theorem 4.3 (`thm:cccc`) | `hasSuslinProperty_minimalCuscoSpace_tfae` |
| Proposition 4.4 | `tightness_eq_character_eq_uniformWeight_minimalCuscoSpace` |
| Corollary 4.5 (`MCcor`) | `metrizableSpace_minimalCuscoSpace_tfae` |
| Theorem 4.6 | `secondCountableTopology_minimalCuscoSpace_tfae` |
