# Explicit Convergence Rate of The Proximal Point Algorithm under R-Continuity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ba Khiet Le and Michel Théra, *Explicit Convergence Rate of The Proximal Point Algorithm under R-Continuity* (`arXiv:2408.09139v1`).

## Formalization Notes

Reference source: Ba Khiet Le and Michel Théra, *Explicit Convergence Rate of The Proximal Point Algorithm under R-Continuity*, `arXiv:2408.09139v1`, `LT.tex`.

### 1. Closedness of the Graph of $\mathcal{A}_1 + \mathcal{A}_2$ with a Single-Valued Summand (Section 2, Proposition 3(a))

- **Compiled statement and proof (`LT.tex`, lines 434–440)**:
  Proposition 3(a) states that if $\mathcal{A} = \mathcal{A}_1 + \mathcal{A}_2$ where $\mathcal{A}_1, \mathcal{A}_2 : \mathbb{X} \rightrightarrows \mathbb{Y}$ have closed graphs and $\mathcal{A}_2$ is single-valued, then $\mathcal{A}$ has a closed graph. In the proof (line 440), from $x_n \to x$ and $y_n = z_n + \mathcal{A}_2(x_n) \to y$, the text concludes $z_n = y_n - \mathcal{A}_2(x_n) \to y - \mathcal{A}_2(x)$.
- **Note**:
  Even on $\mathbb{X} = \mathbb{Y} = \mathbb{R}$, a single-valued mapping $\mathcal{A}_2$ whose graph is closed in $\mathbb{X} \times \mathbb{Y}$ need not be continuous, so $x_n \to x$ does not imply $\mathcal{A}_2(x_n) \to \mathcal{A}_2(x)$. Define single-valued mappings $f_1, f_2 : \mathbb{R} \to \mathbb{R}$ by
  $$f_1(x) = \begin{cases} 1 & \text{if } x = 0, \\ -x^{-1} & \text{if } x \neq 0, \end{cases} \qquad f_2(x) = \begin{cases} 0 & \text{if } x = 0, \\ x^{-1} & \text{if } x \neq 0. \end{cases}$$
  Both $\mathcal{A}_1 = \mathrm{ofFun}(f_1)$ and $\mathcal{A}_2 = \mathrm{ofFun}(f_2)$ are single-valued everywhere and have closed graphs in $\mathbb{R} \times \mathbb{R}$ (if $x_n \to 0$ and $f_i(x_n) \to y_0$ with $x_n \neq 0$ eventually, then $x_n f_i(x_n) \to 0 \cdot y_0 = 0$, contradicting $x_n f_i(x_n) = \mp 1$). However, for $x_n = (n+1)^{-1} \to 0$, we have $0 = f_1(x_n) + f_2(x_n) \in (\mathcal{A}_1 + \mathcal{A}_2)(x_n)$ for every $n \in \mathbb{N}$, whereas $(\mathcal{A}_1 + \mathcal{A}_2)(0) = \{1\}$ does not contain $0$. Hence $\mathcal{A}_1 + \mathcal{A}_2$ does not have a closed graph.
- **Formalization & repair (`Papers/arxiv_2408_09139/RegularityComparison.lean`)**:
  - Counterexample: `Papers.arxiv_2408_09139.exists_hasClosedGraph_ofFun_not_hasClosedGraph_opAdd`.
  - Amended theorem (assuming `Continuous f₂`): `Papers.arxiv_2408_09139.hasClosedGraph_opAdd_ofFun_of_continuous`.

### 2. Overlapping Case Condition in Example 1 (Section 2, Example 1)

- **Compiled statement (`LT.tex`, lines 411–417)**:
  Example 1 defines $\mathcal{A} : \mathbb{R} \rightrightarrows \mathbb{R}$ by $\mathcal{A}(x) = [0, \infty)$ if $x = 1$, $\{0\}$ if $-1 < x < 1$, and $(-\infty, 0]$ if $x < 0$, and then writes $\mathcal{A}^{-1}(y) = \mathbf{Sign}(y)$ (which corresponds to the third branch being $x = -1$ rather than $x < 0$, while $x < 0$ also overlaps with $-1 < x < 1$ on $(-1, 0)$).
- **Formalization (`Papers/arxiv_2408_09139/RegularityComparison.lean`, `example4Op`)**:
  Implemented via nested `if ... else if ... else if ... else ∅`, so `example4Op` evaluates to $[0, \infty)$ at $x = 1$, $\{0\}$ on $(-1, 1)$, $(-\infty, 0]$ for $x \le -1$ (i.e., $x < 0$ outside $(-1, 1)$), and $\emptyset$ for $x > 1$. This preserves both separation properties: `opInv example4Op` is globally $R$-Lipschitz at $0$ and $R$-Lipschitz on its domain for every modulus $L > 0$ (`example4Op_opInv_isRLipschitzAt_zero`, `example4Op_opInv_isGloballyRLipschitzAt_zero`, `example4Op_opInv_isRLipschitz`), while `example4Op` is not metrically regular at $(1, 0)$ (`example4Op_not_isMetricallyRegularAt`).

## Source & Attribution

- **Title**: *Explicit Convergence Rate of The Proximal Point Algorithm under R-Continuity*
- **Author(s)**: Ba Khiet Le, Michel Théra
- **Copyright**: Copyright © 2024 Ba Khiet Le, Michel Théra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09139v1 (`arXiv:2408.09139v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, remarks, and examples in Sections 1–4 of `LT.tex` (`arXiv:2408.09139v1`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved external hypotheses. All declarations reside inside `namespace Papers.arxiv_2408_09139` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib.Optimization` carriers (`MonotoneOperator.IsRContinuousAt`, `MonotoneOperator.IsMaximalMonotone`, `MonotoneOperator.resolvent`, `TauCeti.subdifferential`, `VariationalAnalysis.IsProperPotential`, `VariationalAnalysis.proximalOp`, and `Metric.infEDist`/`Metric.infDist`).

One statement discrepancy in Proposition 3(a) (where a single-valued operator with a closed graph need not be continuous) and the overlapping third-branch condition in Example 1 (`x < 0` vs. `-1 < x < 1`, disambiguated to `x ≤ -1` via nested `else if`) are documented in `## Formalization Notes`.

## Module Map

| Module | Source Coverage (`LT.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2408_09139.Defs` | Sections 1–2 (Equations (2)–(7), (9), Definitions 1–4, Equations (12)–(13)) | `excess`, `excess_le_ofReal_iff`, `IsRContinuousAt.excess_bound`, `isRContinuousAt_iff_excess_of_isClosed`, `IsRLipschitzAt`, `IsGloballyRLipschitzAt`, `IsRContinuous`, `IsRLipschitz`, `IsGloballyRLipschitz`, `IsMetricallyRegularAt`, `IsGloballyMetricallyRegular`, `IsCalmAt`, `isCalmAt_iff_excess`, `IsMetricallySubregularAt`, `HasClosedGraph`, `HasClosedGraphAtZero`, `IsSetCoercive`, `IsBanachSetPairMonotone` |
| `Papers.arxiv_2408_09139.RegularityComparison` | Section 1 (Equations (8)–(9)) & Section 2 (Remark 1, Proposition 1, Example 1, Proposition 2, Proposition 3, Remark 2, Example 2) | `isMetricallySubregularAt_iff_isCalmAt_opInv`, `IsRLipschitzAt.isCalmAt_zero`, `opNeg`, `isRContinuousAt_opNeg_iff`, `isGloballyRLipschitz_opInv_of_isGloballyMetricallyRegular`, `example4Op`, `example4Op_opInv_isRLipschitzAt_zero`, `example4Op_opInv_isGloballyRLipschitzAt_zero`, `example4Op_opInv_isRLipschitz`, `example4Op_not_isMetricallyRegularAt`, `hasClosedGraph_opInv_iff`, `exists_hasClosedGraph_ofFun_not_hasClosedGraph_opAdd`, `hasClosedGraph_opAdd_ofFun_of_continuous`, `IsLocallyCompactOp`, `hasClosedGraph_opAdd_of_isLocallyCompact`, `IsSetStronglyMonotone.isSetCoercive`, `isBanachSetPairMonotone_iff_isSetPairMonotone`, `example10B`, `example10C`, `example10_isSetPairStronglyMonotone` |
| `Papers.arxiv_2408_09139.RContinuityProperties` | Section 3 (Theorems 4–8, Propositions 9–10) | `IsRContinuousAt.opAdd`, `IsRContinuousAt.opSub`, `isRContinuousAt_zero_of_hasClosedGraphAtZero_of_locallyCompact`, `IsRContinuousAt.hasClosedGraphAtZero`, `hoffman_consistency_of_isRContinuousAt_opInv`, `isGloballyRLipschitz_opInv_ofFun_linearMap`, `isGloballyRLipschitz_opInv_toEuclideanLin`, `isGloballyRLipschitz_opInv_add_comp_matrix`, `isGloballyRLipschitz_opInv_opAdd_of_isSetCoercive` |
| `Papers.arxiv_2408_09139.ProximalPointRate` | Section 4 (PPA iteration (16), (18)–(19), Theorem 11, Lemmas 12–13, Remark 4, Theorem 14) | `ppaSeq`, `ppaSeq_linear_rate_of_isGloballyRLipschitzAt_opInv`, `tendsto_mul_self_of_antitoneOn_integrableOn`, `tendsto_nat_mul_of_antitone_summable`, `exists_summable_nonneg_not_tendsto_nat_mul`, `ppaSeq_subdifferential_rate`, `ppaSeq_subdifferential_rate_nonvacuous`, `ppaSeq_subdifferential_rate_euclidean2_witness` |
