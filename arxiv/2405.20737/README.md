# Regular Subgradients of Marginal Functions with Applications to Calculus and Bilevel Programming

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Le Phuoc Hai, Felipe Lara, and Boris S. Mordukhovich, *Regular Subgradients
of Marginal Functions with Applications to Calculus and Bilevel Programming* (`arXiv:2405.20737v2`).

## Formalization Notes

The notes below record four minor statement discrepancies encountered while formalizing
Le Phuoc Hai, Felipe Lara, and Boris S. Mordukhovich, *Regular Subgradients of Marginal Functions
with Applications to Calculus and Bilevel Programming*, `arXiv:2405.20737v2` (updated
2025-02-04, `main.tex`). None of these items affect the validity of
the paper's main theorems in Sections 3, 4, 5, and 6 once the intended hypotheses or index order
used in the authors' own proofs are restored. Each item below cites the location in
`arXiv:2405.20737v2`, the machine-checked counterexample to the literal wording, and the repaired
Lean 4 statement.

---

### 1. Example 3.5 (`main.tex` lines 676–710, specifically line 690)

- **Compiled statement (`arXiv:2405.20737v2`)**: For $X = Y = \mathbb{R}$,
  $\varphi(x, y) = |x| - y$, and
  $$G(x) = \begin{cases} \{x\} & \text{if } x > 0, \\ (-\infty, 0] & \text{if } x = 0, \\ \emptyset & \text{otherwise}, \end{cases}$$
  line 690 writes that $G$ is locally nearly-isolated calm at $(\bar{x}, \bar{y}) = (0, 0)$
  "for every $L > 0$".
- **Note**: For every $\gamma > 0$ and $0 < u < \gamma$, the unique point
  $y = u \in G(u) \cap \mathbb{B}(0, \gamma)$ satisfies $|y - 0| = |u - 0| > 0$, so the modulus
  inequality $|y - 0| \le L |u - 0|$ holds if and only if $L \ge 1$ and fails for $0 < L < 1$.
  Because Definition 3.2 quantifies existentially over $L > 0$, both local
  and semilocal nearly-isolated calmness hold at $(0, 0)$ with modulus $L = 1$, leaving all
  subsequent coderivative and marginal subdifferential calculations in Example 3.5 intact.
- **Counterexample**:
  `Papers.arxiv_2405_20737.not_isLocallyNearlyIsolatedCalmAtWith_example35G_of_lt_one`
  (`Estimates.lean`).
- **Amended statements**:
  `Papers.arxiv_2405_20737.isLocallyNearlyIsolatedCalmAtWith_example35G_iff` (`↔ 1 ≤ L`),
  `Papers.arxiv_2405_20737.isLocallyNearlyIsolatedCalmAt_example35G`, and
  `Papers.arxiv_2405_20737.isSemilocallyNearlyIsolatedCalmAt_example35G` (`Estimates.lean`).

---

### 2. Lemma 5.5, equation `(5.5)` (Section 5, `main.tex`)

- **Compiled statement (`arXiv:2405.20737v2`)**: For any function $f : X \to \mathbb{R}$ on a
  normed space $X$ and any $0 \ne \lambda \in \mathbb{R}$, equation `(5.5)` asserts
  $$(x^*, -\lambda) \in \widehat{N}\big((\bar{x}, f(\bar{x})); \mathrm{gph}\, f\big) \Longleftrightarrow x^* \in \widehat{\partial}(\lambda f)(\bar{x}).$$
- **Note**: The implication $(\Longleftarrow)$ holds for arbitrary $f : X \to \mathbb{R}$ and
  every $\lambda \in \mathbb{R}$, whereas $(\Longrightarrow)$ requires continuity of $f$ at
  $\bar{x}$: the proof of `(5.5)` applies the local normal-cone estimate at $(x, f(x))$ for every
  $x \in \mathbb{B}(\bar{x}, \delta)$, which requires $|f(x) - f(\bar{x})|$ to be small when
  $\|x - \bar{x}\|$ is small. For the lower semicontinuous function $f : \mathbb{R} \to \mathbb{R}$
  given by $f(0) = 0$ and $f(x) = 1$ ($x \ne 0$), the point $(0, 0)$ is isolated in
  $\mathrm{gph}\, f$, so $(0, 1) \in \widehat{N}((0, 0); \mathrm{gph}\, f)$ (corresponding to
  $x^* = 0$ and $\lambda = -1 \ne 0$), while $(-f)(x) - (-f)(0) = -1$ for all $x \ne 0$ prevents
  $0 \in \widehat{\partial}(-f)(0)$. In Corollary 5.6, where Lemma 5.5 is applied, the inner map
  $g$ is assumed calm at $\bar{x}$ and is therefore continuous at $\bar{x}$.
- **Counterexamples**:
  `Papers.arxiv_2405_20737.not_iff_frechetNormalCone_graph_without_continuousAt` (for
  $\lambda \ne 0$ without continuity) and
  `Papers.arxiv_2405_20737.not_iff_frechetNormalCone_graph_at_zero_of_continuousAt` (showing
  continuity alone does not extend `(5.5)` to $\lambda = 0$ on $f(x) = \sqrt{|x|}$, whereas
  calmness does) in `ScalarChainCalculus.lean`.
- **Amended statements**:
  `Papers.arxiv_2405_20737.mem_frechetSubdiff_mul_imp_mem_frechetNormalCone_graph`,
  `Papers.arxiv_2405_20737.mem_frechetNormalCone_graph_iff_mem_frechetSubdiff_mul_of_continuousAt`,
  and
  `Papers.arxiv_2405_20737.mem_frechetNormalCone_graph_iff_mem_frechetSubdiff_mul_of_isMapCalmAt`
  (`ScalarChainCalculus.lean`).

---

### 3. Corollary 5.6, equations `(5.8)`–`(5.9)` (Section 5, `main.tex`)

- **Compiled statement (`arXiv:2405.20737v2`)**: Under calmness of $g : X \to \mathbb{R}$ at
  $\bar{x}$ and condition $(Q_2)$ at $(\bar{x}, \bar{y}, h(\bar{y}))$ with $\bar{y} = g(\bar{x})$,
  equations `(5.8)`–`(5.9)` write the $\lambda \ge 0$ branch of $\widehat{\partial}(h \circ g)(\bar{x})$
  and $\widehat{\partial}^\infty(h \circ g)(\bar{x})$ as
  $\bigcup_{\lambda \in \widehat{\partial} h(\bar{y}),\, \lambda \ge 0} \lambda \widehat{\partial} g(\bar{x})$
  (and similarly for $\widehat{\partial}^\infty h(\bar{y})$).
- **Note**: In Case 1 ($\lambda = 0$) of the proof of Corollary 5.6, coderivative scalarization under
  calmness of $g$ yields $\widehat{D}^* g(\bar{x})(0) = \{0\}$, so $\lambda = 0$ always contributes
  $\{0\}$. Under standard pointwise scalar multiplication of sets, however,
  $0 \cdot \widehat{\partial} g(\bar{x}) = \emptyset$ whenever
  $\widehat{\partial} g(\bar{x}) = \emptyset$. For $X = \mathbb{R}$, $g(x) = -|x|$, $h \equiv 0$,
  and $\bar{x} = 0$, $g$ is Lipschitz (hence calm at $0$) and $(Q_2)$ holds, yet
  $\widehat{\partial}(h \circ g)(0) = \{0\}$ and $\widehat{\partial}^\infty(h \circ g)(0) = \{0\}$
  while $\widehat{\partial} g(0) = \emptyset$ makes the printed right-hand sides empty.
- **Counterexample**:
  `Papers.arxiv_2405_20737.not_eq_chain_cor_unamended_when_frechetSubdiff_empty`
  (`ScalarChainCalculus.lean`).
- **Amended statements**: `Papers.arxiv_2405_20737.frechetSubdiff_comp_real_eq` and
  `Papers.arxiv_2405_20737.frechetSingularSubdiff_comp_real_eq` (separating $\lambda = 0$ as
  $\{0\}$), together with `Papers.arxiv_2405_20737.frechetSubdiff_comp_real_eq_of_nonempty` and
  `Papers.arxiv_2405_20737.frechetSingularSubdiff_comp_real_eq_of_nonempty` (recovering `(5.8)`
  and `(5.9)` verbatim when $\widehat{\partial} g(\bar{x}) \ne \emptyset$) in
  `ScalarChainCalculus.lean`.

---

### 4. Lemma 6.4, equation `(6.9)` (Section 6, `main.tex`)

- **Compiled statement (`arXiv:2405.20737v2`)**: Lemma 6.4 (citing Proposition 4.1 of Mordukhovich,
  Nam, and Yen, *Optimization* 55 (2006), 685–708) states that if
  $\varphi_1, \varphi_2 : X \to \overline{\mathbb{R}}$ are finite at $\bar{x}$ with
  $\widehat{\partial} \varphi_2(\bar{x}) \ne \emptyset$ and $\bar{x}$ is a local minimizer of
  $\varphi_1 - \varphi_2$, then
  $$\widehat{\partial} \varphi_1(\bar{x}) \subset \widehat{\partial} \varphi_2(\bar{x}).$$
- **Note**: The subscripts $\varphi_1$ and $\varphi_2$ in `(6.9)` are transposed relative to
  Proposition 4.1 of Mordukhovich, Nam, and Yen (2006) and relative to equation `(6.15)` in the
  proof of Theorem 6.6, where the authors apply the inclusion in the
  direction $\widehat{\partial} \varphi_2(\bar{x}) \subset \widehat{\partial} \varphi_1(\bar{x})$.
  On $X = \mathbb{R}$ with $\varphi_1(x) = |x|$, $\varphi_2(x) = 0$, and $\bar{x} = 0$, all
  hypotheses of Lemma 6.4 hold, yet
  $\widehat{\partial} \varphi_1(0) = [-1, 1] \not\subset \{0\} = \widehat{\partial} \varphi_2(0)$.
- **Counterexample**: `Papers.arxiv_2405_20737.not_frechetSubdiff_subset_reverse_lemma64`
  (`BilevelProgramming.lean`).
- **Formalized statement**:
  `Papers.arxiv_2405_20737.frechetSubdiff_subset_of_isLocalMin_erealDomSub`
  (`BilevelProgramming.lean`).

## Source & Attribution

- **Title**: *Regular Subgradients of Marginal Functions with Applications to Calculus and Bilevel Programming*
- **Author(s)**: Le Phuoc Hai, Felipe Lara, Boris S. Mordukhovich
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2405.20737 (`arXiv:2405.20737v2`, updated 2025-02-04); arXiv math.OC (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All definitions, lemmas, theorems, corollaries, remarks, and illustrative examples across Sections
1–6 of `arXiv:2405.20737v2` are formalized in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or omitted
sections. Every paper-specific declaration lives under `namespace Papers.arxiv_2405_20737` and is
re-exported through `Papers/arxiv-2405.20737.lean`.

- **Sections 1–5 (Arbitrary Normed and Seminormed Spaces)**: Marginal functions
  $\mu(x) = \inf_{y \in G(x)} \varphi(x, y)$, solution mappings $M(x)$, regular, upper regular, and
  singular regular subdifferentials, regular normal cones, regular coderivatives, upper
  Lipschitzian selections, local and semilocal nearly-isolated calmness, metric qualification
  conditions $(Q_1)$ and $(Q_2)$, subdifferential estimates, exact calculation formulas, and
  variational calculus rules (generalized composition, product, quotient, reciprocal, sum, and
  chain rules) are proved on general real seminormed and normed vector spaces without completeness
  or finite-dimensionality assumptions.
- **Section 6 (Banach Asplund Spaces & Optimistic Bilevel Programming)**: Limiting normal cones,
  limiting and singular Mordukhovich subdifferentials, product Asplund permanence, normal-cone
  intersection rules, inequality-constraint normals under the Basic Constraint Qualification (BCQ),
  equivalence between BCQ and the Mangasarian–Fromovitz Constraint Qualification (MFCQ) under
  strict differentiability, partial calmness, exact penalization, and necessary optimality
  conditions for optimistic bilevel programs are formalized on general Banach Asplund spaces
  (`VariationalAnalysis.IsAsplundSpace`). Non-vacuity in infinite dimensions is verified on
  $\ell^2(\mathbb{N}) \times \mathbb{R}$ for both nonsmooth and smooth bilevel problem instances.

## Module Structure

| Module | Source Coverage (`arXiv:2405.20737v2`) | Mathematical Contents |
|:--- |:--- |:--- |
| `Preliminaries.lean` | Sections 1 & 2 | `marginalFun`, `solutionMap`, `upperFrechetSubdiff`, `frechetSingularSubdiff`, calmness (`IsCalmOnAt`, `IsERealCalmAt`, `IsIsolatedCalmAt`), coderivative scalarization, Definition 2.1 (`SatisfiesMQC1`, `SatisfiesMQC2`), Lemmas 2.2–2.4 |
| `Estimates.lean` | Section 3 | Definitions 3.1–3.2 (`HasUpperLipschitzSelectionOnAt`, `IsLocallyNearlyIsolatedCalmAt`, `IsSemilocallyNearlyIsolatedCalmAt`), separation from isolated calmness, Theorems 3.3–3.4, Example 3.5 |
| `ExactCalculations.lean` | Section 4 | Theorem 4.1 (smooth cost exact formulas), Examples 4.2–4.3, Theorem 4.4 (nonsmooth cost exact formulas under $(Q_2)$), Example 4.5 on $\mathbb{R}^2$ |
| `VariationalCalculus.lean` | Section 5 (Theorem 5.1 & Corollary 5.2) | Theorem 5.1 (generalized composition rule) and Corollary 5.2 (product, quotient, and reciprocal rules for regular and singular regular subgradients) |
| `ScalarChainCalculus.lean` | Section 5 (Theorems 5.3–5.4, Lemma 5.5, Corollary 5.6) | Theorem 5.3 (sum rule under $(Q_2)$), Theorem 5.4 (chain rule under $(Q_2)$), Lemma 5.5 (epigraph and graph regular normals), Corollary 5.6 (scalar inner-map chain rules) |
| `EpigraphBridges.lean` | Section 6 (Definition 6.1 & `[HuxuAn]`) | Product Asplund permanence (`isAsplundSpace_prod`), epigraphical characterizations of limiting and singular subdifferentials, Banach distance-subdifferential normal-cone bridge |
| `AsplundIntersection.lean` | Section 6 (Lemma 6.5 prerequisite) | General Asplund-space Mordukhovich normal-cone intersection rule (`mordukhovichNormalCone_inter_subset`) under sequential normal compactness and singular qualification |
| `AsplundCalculus.lean` | Section 6 (Lemma 6.5 & Corollary 6.9) | Inequality-system limiting normals under `SatisfiesBCQ`, collapse of `mordukhovichSubdiffReal` at strict Fréchet derivatives, and `satisfiesBCQ_iff_satisfiesMFCQ_of_hasStrictFDerivAt` |
| `BilevelProgramming.lean` | Section 6 | Optimistic bilevel problem `(6.4)`–`(6.8)`, Definition 6.2 (`IsPartiallyCalmAt`), Lemmas 6.3–6.4, Theorem 6.6, Remark 6.8(ii), Corollary 6.9, and $\ell^2(\mathbb{N}) \times \mathbb{R}$ witnesses |

## Selected Main Theorems

- **Marginal Subgradient Estimates (Theorems 3.3 & 3.4)**:
  `frechetSubdiff_marginalFun_subset_iInter_upperFrechetSubdiff`,
  `iUnion_frechetSubdiff_subset_frechetSubdiff_marginalFun`,
  `frechetSingularSubdiff_marginalFun_subset_regularCoderivative_zero`,
  `iUnion_frechetSingularSubdiff_subset_frechetSingularSubdiff_marginalFun`.
- **Exact Marginal Subdifferential Formulas (Theorems 4.1 & 4.4)**:
  `frechetSubdiff_marginalFun_coe_eq_of_hasFDerivAt`,
  `frechetSingularSubdiff_marginalFun_coe_eq_of_hasFDerivAt`,
  `frechetSubdiff_marginalFun_eq_iUnion_of_mqc2`,
  `frechetSingularSubdiff_marginalFun_eq_iUnion_of_mqc2`.
- **Variational Calculus Rules (Theorems 5.1, 5.3, 5.4 & Corollaries 5.2, 5.6)**:
  `frechetSubdiff_comp_coe_eq_add_regularCoderivative_of_hasFDerivAt`,
  `frechetSubdiff_mul_eq`, `frechetSubdiff_div_eq`,
  `frechetSubdiff_add_coe_eq_of_isMapCalmAt_of_mqc2`,
  `frechetSubdiff_comp_eq_biUnion_of_isMapCalmAt_of_mqc2`,
  `frechetSubdiff_comp_real_eq`, `frechetSingularSubdiff_comp_real_eq`.
- **Optimistic Bilevel Programming in Asplund Spaces (Theorem 6.6 & Corollary 6.9)**:
  `bilevel_necessary_optimality_asplund`,
  `bilevel_necessary_optimality_asplund_of_lsc_differentiableAt`,
  `bilevel_necessary_optimality_hasStrictFDerivAt`,
  `bilevel_necessary_optimality_smooth`,
  `bilevel_asplund_infiniteDim_nonsmooth_witness`,
  `bilevel_asplund_infiniteDim_smooth_witness`.
