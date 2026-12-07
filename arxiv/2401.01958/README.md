# Constrained Quantization for the Cantor Distribution with a Family of Constraints (`arXiv:2401.01958`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Items below record mathematical discrepancies found in the compiled LaTeX source
(`March3.2024.Constrained_quantization_for_the_Cantor_distribution_with_a_family_of_constraints.tex`,
`arXiv:2401.01958v2`, 2024-03-03) together with Lean counterexamples and amended statements in
`namespace Papers.arxiv_2401_01958`.

---

### 1. Horizontal-Axis Conditioning in Lemma 4 (Section 2, lines 308–332)

- **Source statement**: For a constrained optimal set $\alpha_n = \{(a_j, b_j) : 1 \le j \le n\} \subseteq \bigcup_{j=1}^n S_j$ of $n$-points for $P$ and the first-coordinate projection $\pi : \mathbb{R}^2 \to \mathbb{R}$, $\pi(x, y) = x$, Lemma 4 displays
  $$(a_j, b_j) = U_n^{-1}\bigl(E(X : X \in \pi(M((a_j, b_j) \mid \alpha_n)))\bigr),$$
  where $M((a_j, b_j) \mid \alpha_n)$ denotes the planar Voronoi region of $(a_j, b_j)$ with respect to $\alpha_n$.
- **Note**: Every point $(a_q, b_q) \in \alpha_n \subseteq \bigcup_{j=1}^n S_j$ lies on a line of slope $1$. For any finite set $\alpha_n$ of points on lines of slope $1$ and any $x \in \mathbb{R}$, the vertical line $\{x\} \times \mathbb{R}$ intersects the planar Voronoi region $M((a_q, b_q) \mid \alpha_n)$ (as $y \to \pm \infty$, the squared distance $(x - a_q)^2 + (y - b_q)^2$ is minimized by the element with maximal or minimal $b_q$). Consequently $\pi(M((a_q, b_q) \mid \alpha_n)) = \mathbb{R}$ for every $(a_q, b_q) \in \alpha_n$, so $U_n^{-1}(E(X : X \in \pi(M((a_q, b_q) \mid \alpha_n)))) = U_n^{-1}(E[X]) = U_n^{-1}(1/2) = (\frac{n-1}{2n}, \frac{n+1}{2n})$ independently of $j$, which fails whenever $n \ge 2$. In the proof of Lemma 4 (lines 316–330), the integral is instead taken over the horizontal-axis slice $\{x \in \mathbb{R} : (x, 0) \in M((a_q, b_q) \mid \alpha_n)\} = \pi(M((a_q, b_q) \mid \alpha_n) \cap (\mathbb{R} \times \{0\}))$, where the planar Cantor distribution is supported.
- **Lean counterexample & amended statements**:
  - Counterexample (`Papers/arxiv_2401_01958/VoronoiBridge.lean`): `image_euclideanFst_planarVoronoiRegion_pair_inv` and `image_euclideanFst_planarVoronoiRegion_of_isConstrainedOptimalSet` prove that for every constrained optimal set $\alpha_n$ ($n \ge 1$) and every $p \in \alpha_n$, `euclideanFst '' planarVoronoiRegion α_n p = Set.univ` ($\mathbb{R}$). In particular, for $n = 2$ and $\alpha_2 = \{U_2^{-1}(1/6), U_2^{-1}(5/6)\}$, both Voronoi projections equal $\mathbb{R}$, whereas $U_2^{-1}(1/6) \ne U_2^{-1}(5/6)$.
  - Amended statements (`Papers/arxiv_2401_01958/VoronoiBridge.lean`): `eq_cantorConstraintInv_condMean_of_isConstrainedOptimalSet` and `eq_cantorConstraintInv_condMean_image_of_isConstrainedOptimalSet` prove $p = U_n^{-1}(E[X \mid (X, 0) \in M(p \mid \alpha_n)])$.

---

### 2. Exponent of the $D(P)$-Dimensional Constrained Quantization Coefficient in Theorem 7 (Section 3, lines 537–550)

- **Source statement**: Definition 1 (Eq. (2), line 235) defines the $\kappa$-dimensional constrained quantization coefficient for $\kappa > 0$ as
  $$\lim_{n \to \infty} n^{\frac{2}{\kappa}}(V_n(P) - V_\infty(P)),$$
  and Theorem 6 (lines 494–534) proves that the constrained quantization dimension of $P$ is $D(P) = 2$. Theorem 7 (lines 537–539) states:
  > *The $D(P)$-dimensional constrained quantization coefficient for $P$ is infinity.*
- **Note**: Substituting $\kappa = D(P) = 2$ into Definition 1 (Eq. (2)) gives the exponent $2 / D(P) = 2 / 2 = 1$, so the $D(P)$-dimensional constrained quantization coefficient is
  $$\lim_{n \to \infty} n^{2/2}(V_n(P) - V_\infty(P)) = \lim_{n \to \infty} n\Bigl(V_n(P) - \frac{3}{16}\Bigr) = \frac{1}{2},$$
  which is finite and nonzero rather than $+\infty$. The proof of Theorem 7 (lines 541–549) instead evaluates $\lim_{n \to \infty} n^2(V_n(P) - 3/16) = +\infty$, which uses the exponent $2 / \kappa = 2$ corresponding to $\kappa = 1$ (and also prints $2\ell(n)$ in place of $2^{\ell(n)}$ on line 545).
- **Lean counterexample & amended statements**:
  - Counterexample / disproof (`Papers/arxiv_2401_01958/QuantizationDimension.lean`): `tendsto_constrainedQuantizationCoeffSeq_two` and `not_tendsto_constrainedQuantizationCoeffSeq_two_atTop` prove that `constrainedQuantizationCoeffSeq planarCantorMeasure cantorConstraintSeg 2 n = n ^ (2 / 2) * (V_n(P) - 3/16)` converges to $1/2$ as $n \to \infty$ and therefore does not tend to $+\infty$.
  - Repaired $D(P)$-dimensional coefficient theorem (`Papers/arxiv_2401_01958/QuantizationDimension.lean`): `hasConstrainedQuantizationCoeff_two` proves `HasConstrainedQuantizationCoeff planarCantorMeasure cantorConstraintSeg 2 (1 / 2)`.
  - Quadratic-rate divergence theorem (`Papers/arxiv_2401_01958/QuantizationDimension.lean`): `tendsto_sq_mul_constrainedQuantizationError_sub_atTop` proves $\lim_{n \to \infty} n^2(V_n(P) - 3/16) = +\infty$.

## Source & Attribution

- **Title**: *Constrained quantization for the Cantor distribution with a family of constraints*
- **Author(s)**: Megha Pandey, Mrinal Kanti Roychowdhury
- **Copyright**: Copyright © 2024 Megha Pandey, Mrinal Kanti Roychowdhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.01958 (`arXiv:2401.01958v2`); arXiv math.DS (2024-03-03)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of Pandey and Roychowdhury (`arXiv:2401.01958v2`, 2024-03-03) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The classical Cantor probability measure $P$ on $\mathbb{R}$ is embedded onto the horizontal axis of $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), and constrained quantization is analyzed with respect to the countable family of line segments
$$S_j = \Bigl\{(x, y) \in \mathbb{R}^2 : -\frac{1}{j} \le x \le 1 \text{ and } y = x + \frac{1}{j}\Bigr\} \qquad (j \ge 1).$$

All definitions and theorems are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin 2)`, `ℝ`, `TauCeti.cantorStieltjesFunction.measure`, `cantorSet`, `cantorCylinder`, `cantorWordVal`, `cantorDim`) inside `namespace Papers.arxiv_2401_01958` and exported by [`Papers/arxiv_2401_01958.lean`](Papers/arxiv_2401_01958/).

---

## Module & Source Mapping

| Module | Paper Section | Formalized Results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2401_01958/Defs.lean) | Section 1 (Definition 1, Eq. (1), Eq. (2), Eq. (3)) & Section 2 (Eq. (7)) | Constrained/unconstrained distortion, quantization errors $V_n(P)$, optimal sets, limiting error $V_\infty(P)$, dimension $D(P)$, $\kappa$-dimensional coefficient, constraints $S_j$, bijections $U_j$, binary words, conditional means, and dyadic codebooks $\alpha_n(I)$. |
| [`VoronoiBridge.lean`](Papers/arxiv_2401_01958/VoronoiBridge.lean) | Section 2: Lemmas 1–4 & Remark 5 | Reduction of planar constrained distortion on $\bigcup_{j=1}^n S_j$ to one-dimensional unconstrained quantization via $U_n$, positivity of Voronoi region measures, $n$-point cardinality of optimal sets, horizontal-slice conditional-mean characterization of optimal points, and endpoint bounds. |
| [`SelfSimilarity.lean`](Papers/arxiv_2401_01958/SelfSimilarity.lean) | Section 1 (pp. 3–4) & Section 2 (Lemmas 1–2, Remark 3, Lemma 6) | Self-similarity identity $P = \frac{1}{2} P \circ T_1^{-1} + \frac{1}{2} P \circ T_2^{-1}$, uniqueness of the self-similar Borel probability measure, basic-interval integration, variance $V = 1/8$, conditional means $a(\sigma)$, and Carl's finite binary-word sums. |
| [`DyadicCodebooks.lean`](Papers/arxiv_2401_01958/DyadicCodebooks.lean) | Section 2 (Proposition 7, Corollary 8) & Section 3 (Proposition 1) | Single-point constrained optimal set $\{(-1/4, 3/4)\}$ with $V_1(P) = 5/4$, count $\binom{2^{\ell(n)}}{n - 2^{\ell(n)}}$ of dyadic refinement optimal sets, distortion decomposition $V(P; \alpha_n(I)) = V(P; U_n(\alpha_n(I))) + A$, and closed-form offset $A$ at $n = 2^k$. |
| [`DyadicConvexity.lean`](Papers/arxiv_2401_01958/DyadicConvexity.lean) | Section 3 (auxiliary convexity for Proposition 2) | Piecewise-linear interpolation, antitonicity, and self-similar convexity $18 \, f(n_1 + n_2) \le f(n_1) + f(n_2)$ of the dyadic unconstrained distortion formula. |
| [`OptimalSets.lean`](Papers/arxiv_2401_01958/OptimalSets.lean) | Section 3: Proposition 2, Theorem 4, Proposition 5 | Graf--Luschgy unconstrained optimality of $U_n(\alpha_n(I))$, constrained optimality of $\alpha_n(I)$ and closed-form $n$th constrained quantization error $V_n(P)$ for all $n \ge 1$, and dyadic-power error $V_{2^k}(P) = \frac{1}{16}(2^{3-2k} + 2^{3-k} + 9^{-k} + 3)$. |
| [`QuantizationDimension.lean`](Papers/arxiv_2401_01958/QuantizationDimension.lean) | Section 3: Theorems 6–7 | Limiting error $V_\infty(P) = 3/16$, constrained quantization dimension $D(P) = 2$, quadratic rate $\lim_{n \to \infty} n^2(V_n(P) - 3/16) = +\infty$, and repaired $D(P)$-dimensional coefficient $\lim_{n \to \infty} n^{2/2}(V_n(P) - 3/16) = 1/2$. |

---
