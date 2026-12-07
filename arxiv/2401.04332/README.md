# Mix-GENEO: Multiparameter Persistent Homology for Digital Images (`arXiv:2401.04332v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Mix-GENEO: A Flexible Filtration for Multiparameter Persistent Homology
Detects Digital Images* (`arXiv:2401.04332v3`) and two general reusable `PaperLib` algebraic
topology modules, proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero unproved axioms or hypotheses.

## Formalization Notes

Source paper: Jiaxing He, Bingzhe Hou, Tieru Wu, and Yue Xin,
*Mix-GENEO: A Flexible Filtration for Multiparameter Persistent Homology Detects Digital Images*,
`arXiv:2401.04332v3` (`sn-article_Mix.tex`).

The items below record compiled-source statements in `arXiv:2401.04332v3` that require refined
hypotheses, codomain typing, or index sets together with their verified counterexamples and repairs
in Lean 4.

### 1. Vanishing $L^1$ Norm in the Radial Kernel Parameter Set $S$ (Section 3.2, lines 478–484)

- **Source location**: `sn-article_Mix.tex` (`arXiv:2401.04332v3`), Section 3.2
  ("Representation on Discrete Function Spaces"), lines 478–484.
- **Statement as written**: For an integer $k \ge 1$, the parameter set $S \subset \mathbb{R}^{2k}$
  is defined by $\sum_{j=1}^k a_j^2 = \sum_{j=1}^k \tau_j^2$ (line 478), the radial kernel is set
  to $G_p^i(x, y) := \sum_{j=1}^k a_j g_{\tau_j^i}(\sqrt{x^2 + y^2})$ (line 479, where line 476
  writes $\exp\{-(t - \tau^i)/(2(\sigma^i)^2)\}$ for the 1D Gaussian
  $\exp\{-(t - \tau^i)^2/(2(\sigma^i)^2)\}$), and the convolutional operator $F_p^i(\varphi)$
  divides by $\|G_p^i\|_{L^1}$ for arbitrary $p_i \in S$ (line 483).
- **Counterexample**: For $k = 2$ and any $\sigma^i > 0$, the tuple
  $p_i = (1, 1, -1, 1) \in \mathbb{R}^4$ satisfies $1^2 + (-1)^2 = 1^2 + 1^2$ and therefore lies in
  $S$, while $G_p^i = 1 \cdot g_1 - 1 \cdot g_1 \equiv 0$ and $\|G_p^i\|_{L^1} = 0$ (both for the
  squared Gaussian exponent and for the literal exponent on line 476). Verified in
  `Papers.arxiv_2401_04332.exists_mem_gaussianParamSet_kernel_eq_zero`
  (`Papers/arxiv_2401_04332/ConvolutionalGENEO.lean`).
- **Formalization**: Require $\|G_p^i\|_{L^1} \ne 0$ when normalizing by $\|G_p^i\|_{L^1}$, and verify
  unconditional positivity $\|G_p^i\|_{L^1} > 0$ on natural parameter regimes such as $k \ge 1$
  with positive weights $a_j > 0$ (`integral_abs_radialGaussianKernel_pos_of_pos_weights`) or a
  single nonzero term $k = 1, a_1 \ne 0$ (`integral_abs_radialGaussianKernel_ne_zero_of_single`).

### 2. Codomain Support of the Radial Convolutional Operator $F_p^i$ (Section 3.2, lines 481–484)

- **Source location**: `sn-article_Mix.tex` (`arXiv:2401.04332v3`), Section 3.2,
  lines 481–484.
- **Statement as written**: Lines 481–484 state that for every continuous map
  $\varphi : \mathbb{R}^2 \to \mathbb{R}$ with compact support, the normalized convolution
  $F_p^i(\varphi) : \mathbb{R}^2 \to \mathbb{R}$ is again a continuous map with compact support.
- **Counterexample**: Take $k = 1$, $\sigma^i = 1 > 0$, $p_i = (1, 1) \in S$, and a nonzero
  nonnegative continuous function $\varphi \in C_c(\mathbb{R}^2, \mathbb{R})$. Because the kernel
  $G_p^i$ is strictly positive everywhere on $\mathbb{R}^2$, the convolution satisfies
  $F_p^i(\varphi)(x, y) > 0$ for every $(x, y) \in \mathbb{R}^2$ (both for the squared Gaussian
  kernel and for the literal kernel on line 476). Its topological support is therefore all of
  $\mathbb{R}^2$, which is not compact. Verified in
  `Papers.arxiv_2401_04332.exists_compactSupport_not_hasCompactSupport_normalizedConv`
  (`Papers/arxiv_2401_04332/ConvolutionalGENEO.lean`).
- **Formalization**: Realize $F_p^i$ as a linear GENEO taking values in the perception pair of bounded
  continuous functions $C_b(\mathbb{R}^2, \mathbb{R})$ under the Euclidean plane isometry group $I$:
  both from $C_c(\mathbb{R}^2, \mathbb{R})$ into $C_b(\mathbb{R}^2, \mathbb{R})$
  (`radialConvCompactToBCFLinearGENEO`, `radialGaussianCompactMultiGENEO`,
  `radialGaussianCompactMultiDGENEO`, `radialGaussianCompactMixGENEO`) and as an endomorphism on
  $C_b(\mathbb{R}^2, \mathbb{R})$ (`radialConvLinearGENEO`, `radialGaussianMultiGENEO`).

### 3. Four-Vertex Square Maximum in Algorithm 1 Face Births (Section 4.1, Algorithm 1 , lines 659–664)

- **Source location**: `sn-article_Mix.tex` (`arXiv:2401.04332v3`), Section 4.1
  ("Generating Bifiltrations on Digital Images"), Algorithm 1, lines 659–664.
- **Statement as written**: For a unit square $\{v_i, v_j, v_k, v_s\}$ subdivided along the
  diagonal $e_{ik}$ into two $2$-simplices $f_{ijk}$ and $f_{isk}$, lines 659–664 assign to both
  $f_{ijk}$ and $f_{isk}$ the componentwise maximum over all four vertices
  $\{v_i, v_j, v_k, v_s\}$ of the ambient square rather than the three vertices of each triangle
  specified by the upper-left-to-lower-right triangulation (line 510) and sublevel definition
  $\varphi_1(x) \le p \wedge \varphi_2(x) \le q$ (lines 563–564), which match Figure 5
  (, line 609).
- **Counterexample**: On the worked $3 \times 3$ image pair $(\varphi_1, \varphi_2)$ (lines 539–560),
  the lower-left triangle $\{a, b, d\}$ has vertex coordinates $(1, 5), (4, 6), (8, 4)$ while the
  fourth corner $e$ of the lower-left unit square has coordinate $(6, 9)$. At parameter $(8, 6)$,
  all three boundary edges $\{a, b\}, \{a, d\}, \{b, d\}$ are present; under the four-vertex square
  rule (`algo1LiteralSublevel`), $\{a, b, d\}$ is delayed until $(8, 9)$, producing a nonzero class
  $\dim_{\mathbb{Z}/2\mathbb{Z}} H_1(K_{(8, 6)}^{\mathrm{Alg1}}; \mathbb{Z}/2\mathbb{Z}) = 1$ that
  contradicts the sublevel filtration on the line 510 triangulation (lines 563–564, where
  $\{a, b, d\}$ is filled at $(8, 6)$) and Figure 5 (, line 609, where $H_1$ is born
  only at $(9, 8)$). (Note that Figure 4, , only displays the 9 vertex-birth
  cells plus $(9, 9)$, leaving $(8, 6)$ blank, and draws the reflected lower-left-to-upper-right
  diagonal in Figures 3–4.) Verified in
  `Papers.arxiv_2401_04332.algo1LiteralSublevel_h1_ne_digitalImageFiltration_eight_six` and
  `Papers.arxiv_2401_04332.finrank_h1_algo1LiteralSublevel_eight_six`
  (`Papers/arxiv_2401_04332/DigitalImages.lean`).
- **Formalization**: Assign each simplex $\sigma$ of the Freudenthal pixel-grid complex its three-vertex
  (general $\sigma$-vertex) componentwise supremum `simplexBirthCoord` (`digitalImageFiltration`),
  under which every simplex is one-critical (`isLeast_digitalImageFiltration_simplexBirthCoord`),
  $H_1$ vanishes at $(8, 6)$ and for all $(p, q)$ with $p < 9 \vee q < 8$
  (`finrank_h1_example_eight_six`, `finrank_h1_example_eq_zero_of_lt`), is 1-dimensional at
  $(9, 8)$ (`finrank_h1_example_nine_eight`), and vanishes again at $(9, 9)$
  (`finrank_h1_example_nine_nine`).

## Source & Attribution

- **Title**: *Mix-GENEO: A Flexible Filtration for Multiparameter Persistent Homology Detects Digital Images*
- **Author(s)**: Jiaxing He, Bingzhe Hou, Tieru Wu, Yue Xin
- **Copyright**: Copyright © 2024 Jiaxing He, Bingzhe Hou, Tieru Wu, Yue Xin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.04332 (`arXiv:2401.04332v3`); arXiv cs.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, constructions, lemmas, propositions, theorems,
corollaries, algorithms, and exact discrete homology computations in Sections 1–4.1 of
`sn-article_Mix.tex` (`arXiv:2401.04332v3`) are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the background
stability theorems of Lesnick (interleaving distance) and Vipond (multiparameter persistence
landscapes) and Zomorodian's lower-/upper-star filtrations. Section 4.2 reports empirical MNIST
classification experiments (`PCA`, `LDA`, `SVM`, Tables 1–3) and is outside theorem formalization
scope. Verified compiled-source discrepancies, disproofs, and formal repairs are recorded in
`## Formalization Notes`.

## Module Map

### Paper Modules (`Papers.arxiv_2401_04332`)

- [`Papers/arxiv_2401_04332.lean`](Papers/arxiv_2401_04332/): root export module importing the five
  paper modules below.
- [`Papers/arxiv_2401_04332/Defs.lean`](Papers/arxiv_2401_04332/Defs.lean): bounded-function space `BoundedFun X`,
  homeomorphism action and `Homeo_Φ(X)`, `PerceptionPair` and `LinearPerceptionPair`,
  `GENEO` and `LinearGENEO`, `MultiGENEO`, `DGENEO`, `MultiDGENEO`, `MixGENEO`, and
  homeomorphism natural isomorphism of multiparameter sublevel filtrations and persistent singular
  homology.
- [`Papers/arxiv_2401_04332/Background.lean`](Papers/arxiv_2401_04332/Background.lean): multiparameter filtration and
  persistence-module categories `Top^{K^n}` and `M^{K^n}`, singular homology functoriality,
  extended pseudometrics and metrics, homeomorphism-infimum filtration distance `d_∞`,
  homological stability for diagonal interleaving and `∞`-landscape distances, and lower-/upper-star
  filtrations.
- [`Papers/arxiv_2401_04332/Stability.lean`](Papers/arxiv_2401_04332/Stability.lean): stability chains and `G`-orbit
  infimum bounds for `MultiGENEO`, `MultiDGENEO`, and `MixGENEO` in both `ℝ≥0∞` and `ℝ`, linear
  GENEO specializations, strict orbit-improvement examples, and sharp constant-factor witnesses.
- [`Papers/arxiv_2401_04332/ConvolutionalGENEO.lean`](Papers/arxiv_2401_04332/ConvolutionalGENEO.lean): Euclidean plane
  isometry perception pairs on `C_b(ℝ², ℝ)` and `C_c(ℝ², ℝ)`, `L¹`-integrable radial Gaussian
  convolutional `LinearGENEO` operators and multifiltrations, and verified counterexamples /
  repairs for Section 3.2.
- [`Papers/arxiv_2401_04332/DigitalImages.lean`](Papers/arxiv_2401_04332/DigitalImages.lean): Freudenthal rectangular
  pixel-grid simplicial complex, tight vertex-incidence complexity bounds (`≤ 6` edges, `≤ 6` faces,
  `≤ 13` simplices per vertex), one-criticality and simplex birth coordinates, worked `3 × 3`
  digital-image persistent homology over `ℤ/2ℤ`, and the `(8, 6)` counterexample / repair for
  the four-vertex square rule in Algorithm 1.

### Companion `PaperLib` Modules

- `PaperLib.AlgebraicTopology.MultiparameterPersistence.Landscape`: multiparameter persistence
  landscapes, `p`- and `∞`-landscape distances, spatial `1`-Lipschitz continuity, interleaving
  perturbation bounds, Vipond's `d_λ^{(∞)} ≤ d_I` stability theorem, and exact evaluations on
  interval modules.
- `PaperLib.AlgebraicTopology.PersistentHomology.StarFiltration`: vertex stars, lower and upper
  stars, union partitions, unique extremal vertices under injective height functions, sublevel /
  superlevel star filtrations, and sorted vertex-prefix filtrations.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2401_04332'
```
