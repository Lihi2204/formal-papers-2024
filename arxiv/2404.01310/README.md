# Qualitative Lipschitz to bi-Lipschitz decomposition (`arXiv:2404.01310`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of David Bate's preprint *"Qualitative Lipschitz to bi-Lipschitz
decomposition"* (`arXiv:2404.01310`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and no external axioms.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing David Bate,
*"Qualitative Lipschitz to bi-Lipschitz decomposition"* (`arXiv:2404.01310`, source file
`qual-bilip.tex`).

### 1. Omitted Finiteness Assumption in the David-Condition Lemma (`qual-bilip.tex`, lines 101–134)

- **Source location**: `qual-bilip.tex`, `\begin{lemma} ... \end{lemma}` and its proof (lines 101–134,
  `arXiv:2404.01310`).
- **Note**: Under the standing assumptions that $(X, d)$ and $(Y, \rho)$ are
  complete metric spaces and $s > 0$, the Lemma assumes $0 < \kappa < \lambda \le 1$,
  $0 < \xi < 1$, $f \colon V \subset X \to Y$ satisfies $D(\lambda, \kappa, \xi)$ on $S \subset V$,
  $x, y \in S$, $r = d(x, y)/4$,
  $\mathcal{H}^s(B(f(x), \kappa r)) \ge \mathcal{H}^s(B(f(y), \kappa r))$, and
  \[
    \mathcal{H}^s\bigl(f(V \cap B(x, r)) \cap f(V \cap B(y, r))\bigr)
    \le (1 - \xi)\,\mathcal{H}^s\bigl(B(f(x), \kappa r)\bigr),
  \]
  and concludes that $\rho(f(x), f(y)) \ge (\lambda - \kappa) d(x, y)/4$. In the proof, the
  term $\xi \mathcal{H}^s(B(f(x), \kappa r))$ is subtracted from
  $\mathcal{H}^s(B(f(x), \lambda r) \cap B(f(y), \lambda r))$, which is indeterminate when
  $\mathcal{H}^s(B(f(x), \kappa r)) = \infty$ (and
  $\mathcal{H}^s(f(V \cap B(x, r)) \cap f(V \cap B(y, r))) = \infty$).
- **Counterexample on complete metric spaces**: Let $s = 1$, let $Y = \mathbb{R}^2$ with the
  Euclidean metric, and let $X = \mathbb{R}^2 \times \mathbb{R}$ with the product maximum metric
  $d((p_1, t_1), (p_2, t_2)) = \max(\|p_1 - p_2\|_2, |t_1 - t_2|)$. Both $(X, d)$ and $(Y, \rho)$
  are complete metric spaces, and $f \colon X \to Y$ defined by $f(p, t) = p$ is $1$-Lipschitz.
  Take $V = X$, $x = (0, 0)$, $y = (0, 4)$, $S = \{x, y\}$, $\kappa = 1/4$, $\lambda = 1/2$, and
  $\xi = 1/2$. Then $d(x, y) = \mathrm{diam}(S) = 4$ and $r = d(x, y)/4 = 1$. For every $z \in S$
  and every $0 < r' < 4$, we have $f(V \cap B_X(z, r')) = B_Y(0, r') \supseteq B_Y(0, r'/2)$, so
  \[
    \mathcal{H}^1\bigl(B_Y(f(z), \lambda r') \setminus f(V \cap B_X(z, r'))\bigr)
    = \mathcal{H}^1(\emptyset) = 0 < \frac{1}{2} \xi \mathcal{H}^1\bigl(B_Y(0, \kappa r')\bigr),
  \]
  verifying $D(1/2, 1/4, 1/2)$ on $S$. Moreover,
  $\mathcal{H}^1(B_Y(f(x), 1/4)) = \mathcal{H}^1(B_Y(f(y), 1/4)) = \infty$, and
  \[
    \mathcal{H}^1\bigl(f(V \cap B_X(x, 1)) \cap f(V \cap B_X(y, 1))\bigr)
    = \mathcal{H}^1\bigl(B_Y(0, 1)\bigr) = \infty
    \le \frac{1}{2} \cdot \infty = (1 - \xi)\,\mathcal{H}^1\bigl(B_Y(f(x), 1/4)\bigr).
  \]
  However, $\rho(f(x), f(y)) = \rho(0, 0) = 0 < 1/4 = (\lambda - \kappa) d(x, y)/4$. This
  counterexample is formalized and machine-checked in
  `Papers.arxiv_2404_01310.exists_counterexample_unrepaired_davidCondition_lemma` in
  `Papers/arxiv_2404_01310/Decomposition.lean`.
- **Amended formalization and impact on the Main Theorem**: Adding the sharp finiteness
  assumption
  \[
    \mathcal{H}^s\bigl(f(V \cap B(x, r)) \cap f(V \cap B(y, r))\bigr) < \infty
  \]
  (or the stronger assumption $\mathcal{H}^s(B(f(x), \kappa r)) < \infty$) makes the Lemma valid in
  $[0, \infty]$ without subtraction; both amended versions are proved in
  `Papers.arxiv_2404_01310.davidCondition_lemma` and
  `Papers.arxiv_2404_01310.davidCondition_lemma_of_ball_lt_top`. In the proof of the Main
  Theorem (`qual-bilip.tex`, line 213), $f$ is injective on $V_3$ and $B(x, r) \cap B(y, r) = \emptyset$
  for $r = d(x, y)/4$, so $f(V_3 \cap B(x, r)) \cap f(V_3 \cap B(y, r)) = \emptyset$ has measure
  $0 < \infty$, and the Main Theorem holds without modification.

## Source & Attribution

- **Title**: *Qualitative Lipschitz to bi-Lipschitz decomposition*
- **Author(s)**: David Bate
- **Copyright**: Copyright © 2024 David Bate (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01310 (`arXiv:2404.01310v2`); arXiv math.MG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Let $(X, d)$ and $(Y, \rho)$ be complete metric spaces and let $s > 0$. Bate proves that if
$f \colon X \to Y$ is Lipschitz, $\mathcal{H}^s(X) < \infty$, and for $\mathcal{H}^s$-almost every
$x \in X$ there exists $\lambda_x \in (0, 1]$ such that
\[
  \limsup_{r \to 0^+} \frac{\mathcal{H}^s\bigl(B(f(x), \lambda_x r) \setminus f(B(x, r))\bigr)}{(2 \lambda_x r)^s}
  < \frac{1}{2} \Theta_*^s(Y, f(x)),
\]
where $\Theta_*^s(S, y) := \liminf_{r \to 0^+} \mathcal{H}^s(B(y, r) \cap S) / (2r)^s$ is the lower
$s$-dimensional Hausdorff density, then there exists a countable Borel decomposition
$X = N \cup \bigcup_{i \in \mathbb{N}} X_i$ into pairwise disjoint Borel sets with
$\mathcal{H}^s(N) = 0$ such that $f|_{X_i}$ is bi-Lipschitz for every $i \in \mathbb{N}$.

All results in the source preprint are formalized under standard Lean axioms:
- Every formalizable definition, lemma, proof step, and theorem in `qual-bilip.tex` is included,
  together with concrete intended-domain witnesses.
- The quantitative David-condition lemma (`davidCondition_lemma`) is formalized with the sharp
  finiteness hypothesis $\mathcal{H}^s(f(V \cap B(x, r)) \cap f(V \cap B(y, r))) < \infty$
  required to avoid indeterminate $\infty - \infty$ subtraction; see
  `## Formalization Notes` and `exists_counterexample_unrepaired_davidCondition_lemma` for a
  complete-metric-space counterexample to the unguarded statement.

## Module & Source Correspondence

| Source Location (`qual-bilip.tex`) | Mathematical Content | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Preamble (lines 51–52) | Bi-Lipschitz restriction and global bi-Lipschitz predicate | `IsBiLipschitzOn`, `IsBiLipschitz`, `isBiLipschitzOn_iff_exists_inverse_lipschitz` | `Papers.arxiv_2404_01310.Defs` |
| Preamble (lines 53–69) | Upper and lower $s$-dimensional Hausdorff densities $\Theta^{*,s}(S, x)$, $\Theta_*^s(S, x)$ | `upperHausdorffDensity`, `lowerHausdorffDensity`, `lowerHausdorffDensity_le_upperHausdorffDensity` | `Papers.arxiv_2404_01310.Defs` |
| Definition (lines 92–97) | Quantitative David condition $D(\lambda, \kappa, \xi)$ on $S \subseteq V$ | `DavidCondition`, `davidCondition_iff`, `DavidCondition.mono` | `Papers.arxiv_2404_01310.Defs` |
| Lemma (lines 101–134) | Quantitative bi-Lipschitz lower bound from $D(\lambda, \kappa, \xi)$ (with finiteness guard) and counterexample without finiteness | `davidCondition_lemma`, `davidCondition_lemma_of_ball_lt_top`, `exists_counterexample_unrepaired_davidCondition_lemma` | `Papers.arxiv_2404_01310.Decomposition` |
| Proof Step 1 (lines 137–177) | Restriction of the David hypothesis to Borel subsets $V \subseteq X$ and positive-measure image property | `ae_david_hyp_restrict`, `hausdorffMeasure_image_pos_of_pos` | `Papers.arxiv_2404_01310.Decomposition` |
| Proof Step 2 (lines 179–194) | Almost-everywhere finite fibers and positive-measure injective compact-section Borel subset $V_3 \subseteq V_1$ | `exists_measurableSet_injOn_hausdorffMeasure_pos` | `Papers.arxiv_2404_01310.Decomposition` |
| Proof Step 3 (lines 195–216) | Quantitative David sub-levels $S_i$, diameter localization $S'$, and closure bi-Lipschitz Borel piece $W \subseteq V_1$ | `exists_measurableSet_biLipschitzOn_hausdorffMeasure_pos` | `Papers.arxiv_2404_01310.Decomposition` |
| Theorem (lines 71–84, 217) | Qualitative Lipschitz-to-bi-Lipschitz countable Borel decomposition and intended-domain tent-map witness | `qualitative_lipschitz_bilipschitz_decomposition`, `qualitative_lipschitz_bilipschitz_decomposition_witness` | `Papers.arxiv_2404_01310.Decomposition` |
| Root umbrella | Public re-export of all paper definitions and theorems | `Papers.arxiv_2404_01310` | `Papers.arxiv_2404_01310` |
