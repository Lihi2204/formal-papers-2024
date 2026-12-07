# A Refinement of the Šidák–Khatri Inequality and a Strong Gaussian Correlation Conjecture

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rotem Assouline, Arnon Chor, and Shay Sadovsky, *"A refinement of the Šidák-Khatri inequality and a strong Gaussian correlation conjecture"* (`arXiv:2407.15684v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `Arxiv-Note.tex` (`arXiv:2407.15684v1`).

### 1. Support Function of an Intersection of Origin-Symmetric Polytopes

- **Location**: `Arxiv-Note.tex`, line 363 (within the proof of Proposition 7).
- **Source statement**: In the reverse implication showing that the probabilistic strong Gaussian correlation conjecture implies Tehranchi's geometric conjecture for origin-symmetric polytopes $K, T \subseteq \mathbb{R}^d$, the proof writes $h_{K \cap T} = \min\{h_K, h_T\}$.
- **Note**: Pointwise equality $h_{K \cap T}(u) = \min(h_K(u), h_T(u))$ does not hold in general, even for compact, convex, origin-symmetric, full-dimensional planar polytopes: taking $K = [-1, 1] \times [-2, 2]$, $T = [-2, 2] \times [-1, 1]$, and the unit direction $u = (1/\sqrt{2}, 1/\sqrt{2})$ in $\mathbb{R}^2$ gives $K \cap T = [-1, 1]^2$, so
  $$h_{K \cap T}(u) = \sqrt{2} < \frac{3}{\sqrt{2}} = \min\bigl(h_K(u),\, h_T(u)\bigr).$$
- **Formalization & counterexample**:
  - Counterexample witness: `Papers.arxiv_2407_15684.supportFun_inter_lt_min_fin_two` in `Papers/arxiv_2407_15684/Equivalence.lean`.
  - Resolution: Proposition 7 (`tehranchiGaussianCorrelationConjecture_iff_probStrongGaussianCorrelationConjecture`) holds unconditionally without invoking $h_{K \cap T} = \min\{h_K, h_T\}$, because the slab intersection identity
    $$\{z \mid \forall i,\, |\langle u_i, z \rangle| \le \min(s_i, t_i)\} = \{z \mid \forall i,\, |\langle u_i, z \rangle| \le s_i\} \cap \{z \mid \forall i,\, |\langle u_i, z \rangle| \le t_i\}$$
    holds directly on coordinate boxes without identifying $\min(h_K(u_i), h_T(u_i))$ with $h_{K \cap T}(u_i)$.

### 2. Literal Product Decomposition of $\mathrm{conv}(K \cup T)$ for a Body and a Slab

- **Location**: `Arxiv-Note.tex`, line 432 (within the proof of Lemma 9).
- **Source statement**: For a convex body $K \subseteq \mathbb{R}^{d_1} \times \mathbb{R}^{d_2}$ and a product slab $T = T_1 \times \mathbb{R}^{d_2}$, the proof writes $\mathrm{conv}\{K \cup T\} = \pi_1(\mathrm{conv}\{K \cup T\}) \times \mathbb{R}^{d_2}$ as an equality of sets.
- **Note**: Boundary fibers over $\partial(\mathrm{conv}(\pi_1(K) \cup T_1))$ can be proper subsets of $\mathbb{R}^{d_2}$. For instance, when $K = \{(x, y) \in \mathbb{R}^2 : x^2 + y^2 \le 1\}$ is the closed Euclidean unit disk and $T = [-1/2, 1/2] \times \mathbb{R}$, we have $(1, 0) \in K \subseteq \mathrm{conv}(K \cup T)$ so $(1, 1) \in \pi_1(\mathrm{conv}(K \cup T)) \times \mathbb{R}$, whereas every point $(x, y) \in \mathrm{conv}(K \cup T)$ with $x = 1$ must satisfy $y = 0$, so $(1, 1) \notin \mathrm{conv}(K \cup T)$.
- **Formalization & counterexample**:
  - Counterexample witness: `Papers.arxiv_2407_15684.not_convexHull_product_eq_disk_slab` in `Papers/arxiv_2407_15684/RefinedSidak.lean`.
  - Resolution: The topological closures coincide,
    $$\overline{\mathrm{conv}(K \cup T)} = \overline{\mathrm{conv}(\pi_1(K) \cup T_1)} \times \mathbb{R}^{d_2},$$
    and since convex sets in finite-dimensional Euclidean space have zero Gaussian frontier measure (`stdGaussian_frontier_eq_zero_of_convex`), the Gaussian measures $\gamma_d(\mathrm{conv}(K \cup T))$ and $\gamma_{d_1}(\mathrm{conv}(\pi_1(K) \cup T_1))$ are identical, leaving Lemma 9 (`stdGaussian_lift_convexHull_slab`) and Theorem 3 (`stdGaussian_mul_le_convexHull_union_mul_inter_slab`) valid as stated.

### 3. Union vs. Intersection Notation in the Planar Cross-Rectangle Counterexample

- **Location**: `Arxiv-Note.tex`, line 498 (within Example 14).
- **Source statement**: For $K = [-1/N, 1/N] \times [-N, N]$ and $T = [-N, N] \times [-1/N, 1/N]$ in $\mathbb{R}^2$, the penultimate displayed inequality writes
  $$\gamma_2(K)\gamma_2(T) \le \gamma_2(K \cup T)\gamma_2(\mathrm{conv}(K \cup T))$$
  with $K \cup T$ in the first factor on the right-hand side instead of $K \cap T$.
- **Note**: The preceding derivation on line 493 computes $\gamma_2(K \cap T)\gamma_2(\mathrm{conv}(K \cup T))$, matching the geometric refined Šidák–Khatri inequality (Equation (5)). With $K \cup T$, the inequality $\gamma_2(K)\gamma_2(T) \le \gamma_2(K \cup T)\gamma_2(\mathrm{conv}(K \cup T))$ holds trivially for every $N > 0$ by monotonicity ($K \subseteq K \cup T$ and $T \subseteq \mathrm{conv}(K \cup T)$), whereas the intended inequality $\gamma_2(K)\gamma_2(T) \le \gamma_2(K \cap T)\gamma_2(\mathrm{conv}(K \cup T))$ fails strictly for every $N \ge 3$.
- **Formalization & counterexample**:
  - Formalized witnesses: `Papers.arxiv_2407_15684.stdGaussian_convexHull_union_mul_inter_lt_of_three_le` (strict failure with $K \cap T$ for all $N \ge 3$) and `Papers.arxiv_2407_15684.uncondCrossRect_union_le_and_oneDim_lt_of_three_le` (showing both that the literal $K \cup T$ inequality holds and that the underlying 1-dimensional Gaussian inequality fails for all $N \ge 3$) in `Papers/arxiv_2407_15684/StrongCorrelation.lean`.

## Source & Attribution

- **Title**: *A refinement of the Šidák-Khatri inequality and a strong Gaussian correlation conjecture*
- **Author(s)**: Rotem Assouline, Arnon Chor, and Shay Sadovsky
- **Copyright**: Copyright © 2024 Rotem Assouline, Arnon Chor, and Shay Sadovsky (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2407.15684> (`arXiv:2407.15684v1`, compiled TeX in `Arxiv-Note.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind; see Section 5 of <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Modifications / Adaptation Notice**: The Lean 4 formalization (`Papers/arxiv_2407_15684.lean`, `Papers/arxiv_2407_15684/*.lean`, and `README.md`) is an AI-generated adaptation translating and proving the mathematical definitions, lemmas, propositions, theorems, remarks, and examples from `arXiv:2407.15684v1` in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers.arxiv_2407_15684` and its supporting `PaperLib` modules are proved completely and `sorry`-free under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.

Tehranchi's strong Gaussian correlation conjecture and its probabilistic formulation are open conjectures and are defined as `Prop` predicates (`ProbabilityTheory.TehranchiGaussianCorrelationConjecture` and `Papers.arxiv_2407_15684.ProbStrongGaussianCorrelationConjecture`) rather than assumed globally; their unconditional equivalence and their conditional deduction from an asymptotic bound are proved as theorems.

## Formalized Results

| Paper Reference (`Arxiv-Note.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 1 (Eqs. (1)–(2)) | `HasGaussianLaw.refined_sidak_single`, `HasGaussianLaw.refined_sidak_prod`, `HasGaussianLaw.refined_sidak_ratio_le`, `HasGaussianLaw.iSup_refined_sidak_ratio_le`, `HasGaussianLaw.sidak_khatri_le`, `refined_sidak_fin_two_witness` | `Papers.arxiv_2407_15684.ProbabilisticSidak` |
| Conjecture 2 (Eq. (4)) | `ProbStrongGaussianCorrelationConjecture`, `probStrongGaussianCorrelationConjecture_iff_measureReal` | `Papers.arxiv_2407_15684.Defs` |
| Theorem 3 (Eq. (5)) | `stdGaussian_mul_le_convexHull_union_mul_inter_slab`, `stdGaussian_mul_le_convexHull_union_mul_inter_slab_of_isCompact`, `stdGaussian_mul_le_convexHull_union_mul_inter_slab_inner` | `Papers.arxiv_2407_15684.RefinedSidak` |
| Conjecture 4 (Eq. (6)) | `ProbabilityTheory.TehranchiGaussianCorrelationConjectureAt`, `ProbabilityTheory.TehranchiGaussianCorrelationConjecture` | `PaperLib.Probability.GaussianCorrelation.Tehranchi` |
| Theorem 5 | `stdGaussian_mul_le_add_mul_inter_of_isUnconditional`, `stdGaussian_uncond_fin_two_witness` | `Papers.arxiv_2407_15684.StrongCorrelation` |
| Theorem 6 | `tehranchiGaussianCorrelationConjecture_of_asymptotic`, `tehranchiGaussianCorrelationConjecture_of_asymptotic_forall` | `Papers.arxiv_2407_15684.StrongCorrelation` |
| Section 2 Support Function ($h_K(x) = \sup_{y \in K} \langle x, y \rangle$) | `Convex.supportFun`, `Convex.supportFun_add`, `supportFun_inter_lt_min_fin_two` | `PaperLib.Geometry.Convex.LpMinkowski.Basic`, `Papers.arxiv_2407_15684.Equivalence` |
| Proposition 7 | `tehranchi_implies_probStrong`, `probStrong_implies_tehranchi`, `tehranchiGaussianCorrelationConjecture_iff_probStrongGaussianCorrelationConjecture` | `Papers.arxiv_2407_15684.Equivalence` |
| Lemma 9 & Remarks 11 | `lift_convexHull_of_prodMeasure`, `lift_add_of_prodMeasure`, `stdGaussian_lift_convexHull_slab`, `stdGaussian_lift_add_slab`, `not_convexHull_product_eq_disk_slab` | `Papers.arxiv_2407_15684.RefinedSidak` |
| Remark 10 | `HasGaussianLaw.refined_sidak_rescaled_ratio_le`, `HasGaussianLaw.confidence_rectangle_level_ge` | `Papers.arxiv_2407_15684.ProbabilisticSidak` |
| Theorem 12 (Karlin–Rinott) | `MeasureTheory.HasFourFunctions.lintegral_mul_le`, `karlin_rinott_lintegral_euclideanSpace`, `karlin_rinott_integral_euclideanSpace` | `PaperLib.MeasureTheory.Integral.KarlinRinott`, `Papers.arxiv_2407_15684.StrongCorrelation` |
| Remark 13 (symmetric product measures) | `measure_euclideanSpace_pi_mul_le_add_mul_inter_of_isUnconditional` | `Papers.arxiv_2407_15684.StrongCorrelation` |
| Example 14 | `uncondCrossRectK`, `uncondCrossRectT`, `stdGaussian_convexHull_union_mul_inter_lt_of_three_le`, `uncondCrossRect_union_le_and_oneDim_lt_of_three_le` | `Papers.arxiv_2407_15684.StrongCorrelation` |
