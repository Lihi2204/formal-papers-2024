# The Distance Function to a Finite Set is a Topological Morse Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Charles Arnal's paper *"The distance
function to a finite set is a topological Morse function"* (`arXiv:2407.15578v1`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom axioms or
imported megatheorems.

## Formalization Notes

- **Theorem 1.2 (`X.Nonempty` convention)**: In Lean, `X.Nonempty` is stated explicitly where needed because Mathlib totalizes `Metric.infDist p ∅ = 0`, which is constant and therefore fails to be a topological Morse function whenever `0 < n` (witnessed by `Papers.arxiv_2407_15578.TopologicalMorse.not_isTopMorse_infDist_empty`).
- **Lemma 2.3 (attained maximum vs. existential positivity and salience of $K$ vs. $K^*$)**:
  - While Lemma 2.3 writes $\max_{x \in X} \langle x, w \rangle > 0$ without repeating compactness or finiteness of $X$ in the lemma header (having restricted to finite $X$ in Proposition 2.2), the existential positivity `∃ x ∈ X, 0 < ⟪x, w⟫_ℝ` holds for arbitrary affinely spanning $X$ (`Papers.arxiv_2407_15578.TopologicalMorse.exists_vec_inner_nonpos_and_exists_inner_pos`), and the attained maximum (`IsGreatest`) holds whenever $X$ is compact or finite (`Papers.arxiv_2407_15578.TopologicalMorse.exists_vec_inner_nonpos_and_isGreatest_inner_pos` and `Papers.arxiv_2407_15578.TopologicalMorse.exists_vec_inner_nonpos_and_isGreatest_inner_pos_of_finite`).
  - In the proof of Lemma 2.3 (`main.tex`, line 331), the source prose states that $K^*$ is salient and deduces from Rockafellar's duality theorem that $C := K^*$ has nonempty interior. In fact, salience holds for $K = \{w \in \mathbb{R}^m : \langle w, x \rangle \ge 0 \;\forall x \in X\}$ (because $w, -w \in K$ forces $X \subseteq w^\perp$, contradicting $\mathrm{Aff}(X) = \mathbb{R}^m$), which then yields nonemptiness of the interior of its dual $C = K^*$ as used in the remainder of the proof ($K^*$ itself need not be salient, as witnessed by `Papers.arxiv_2407_15578.TopologicalMorse.not_isSalient_bidual_planarThreePointCloud` on $X = \{(-1, 0), (1, 0), (0, 1)\} \subset \mathbb{R}^2$).
- **Proposition 2.2 (intermediate inequality and rays through $0$)**:
  - In the proof of Proposition 2.2 (`main.tex`, lines 287–306), when $p_m > 0$ and $x \in \Pi_X(p)$, line 287 writes $\langle p - p_m e_m, x \rangle \ge \lambda \|p - p_m e_m\|$ by applying Inequality (3) to $p - p_m e_m$. Because Inequality (3) asserts $\max_{x' \in X} \langle p - p_m e_m, x' \rangle \ge \lambda \|p - p_m e_m\|$ while $x \in \Pi_X(p)$ maximizes $\langle p, x' \rangle = p_m \langle e_m, x' \rangle + \langle p - p_m e_m, x' \rangle$, a specific $x \in \Pi_X(p)$ need not satisfy $\langle p - p_m e_m, x \rangle \ge \lambda \|p - p_m e_m\|$ (for example, on $X = \{(0, 1, 0), (0, -1, 0), (\tfrac{4}{5}, 0, -\tfrac{3}{5}), (-\tfrac{4}{5}, 0, -\tfrac{3}{5})\} \subset \mathbb{R}^3$ with $e_3 = (0, 0, 1)$ and $p = (\tfrac{1}{2}\delta, \delta^3, \delta)$ for small $\delta > 0$, where $\Pi_X(p) = \{(0, 1, 0)\}$). The Lean proof establishes the uniform bound $\langle P - p, p - x \rangle \ge C \|p\|$ unconditionally by using the proposition's hypothesis $0 \in \mathrm{Conv}(X)$ ($0 \le \langle p, x \rangle$) when $p_m \ge (\lambda / (2 R)) \|p - p_m e_m\|$ and comparing $x$ with a margin-attaining point $x' \in X$ when $p_m < (\lambda / (2 R)) \|p - p_m e_m\|$.
  - Strict monotonicity of $d_X$ along segments $[p', p'']$ that may contain $0$ (`main.tex`, line 305) is established directly by applying the segment slope bound on the two disjoint subsegments corresponding to $[0, 1/3]$ and $[2/3, 1]$.

## Source & Attribution

- **Title**: *The distance function to a finite set is a topological Morse function*
- **Author**: Charles Arnal (Université Paris-Saclay, CNRS, Inria, Laboratoire de Mathématiques
  d'Orsay)
- **Copyright**: Copyright © 2024 Charles Arnal, retained under the Creative Commons Attribution 4.0
  International license.
- **Source**: [https://arxiv.org/abs/2407.15578v1](https://arxiv.org/abs/2407.15578v1), formalized from
  version `arXiv:2407.15578v1` (2024-07-22).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full
  legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original paper is provided under `CC BY 4.0` without warranties
  of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2407_15578/` (together
  with `Papers/arxiv_2407_15578.lean`, and `README.md`) are an AI-generated
  formalization adapted from `arXiv:2407.15578v1`, translating and mechanizing its mathematical
  definitions, lemmas, propositions, and theorems in Lean 4. No endorsement by or affiliation with
  the original author is implied.

## Scope & Main Results

Every compiled definition, lemma, proposition, and theorem in `arXiv:2407.15578v1` is formalized
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Topological Morse functions on $\mathbb{R}^n$** (`Papers.arxiv_2407_15578.TopologicalMorse.IsTopRegularPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsTopCriticalPoint`, `Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsTopMorse`): Marston Morse's topological normal-form definitions on open subsets
  and globally on `EuclideanSpace ℝ (Fin n)`, together with homological proofs that no
  non-degenerate topological critical point is topologically regular
  (`Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPointOn.not_isTopRegularPointOn`) and that the topological
  Morse index is uniquely determined (`Papers.arxiv_2407_15578.TopologicalMorse.IsNondegTopCriticalPointOn.index_unique`).
- **Generalized distance gradient and differential critical points**
  (`Papers.arxiv_2407_15578.TopologicalMorse.nearestPoints`, `Papers.arxiv_2407_15578.TopologicalMorse.convNearestProj`,
  `Papers.arxiv_2407_15578.TopologicalMorse.distGenGrad`, `Papers.arxiv_2407_15578.TopologicalMorse.IsDiffCriticalPoint`,
  `Papers.arxiv_2407_15578.TopologicalMorse.IsDiffCriticalValue`): nearest-point projections $\Pi_X(z)$, metric projection
  $\sigma_X(z)$ onto $\overline{\mathrm{Conv}(\Pi_X(z))}$, Lieutier's generalized gradient
  $\nabla d_X(z)$, characterization of differential critical points via
  $z \in X \cup \mathrm{Conv}(\Pi_X(z))$, and the one-dimensional directional segment slope lower
  bound (`Papers.arxiv_2407_15578.TopologicalMorse.exists_mem_segment_nearestPoints_inner_le_infDist_sub`).
- **Conic separation and quantitative directional margins**
  (`Papers.arxiv_2407_15578.TopologicalMorse.interior_inter_innerDual_nonempty`,
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_vec_inner_nonpos_and_exists_inner_pos`,
  `Papers.arxiv_2407_15578.TopologicalMorse.exists_vec_inner_nonpos_and_isGreatest_inner_pos_of_finite`): Lemma 2.4
  ($\mathring{C} \cap C^* \neq \emptyset$ when $\mathring{C} \neq \emptyset$ and $C^* \neq \{0\}$)
  and Lemma 2.3 (existence of a half-space vector $v \neq 0$ with strictly positive directional
  inner-product maximum on $\{w \neq 0 : \langle v, w \rangle \le 0\}$).
- **Local normal forms on equidistant point clouds**
  (`Papers.arxiv_2407_15578.TopologicalMorse.isNondegTopCriticalPoint_infDist_of_not_exists_inner_nonpos`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_infDist_of_exists_inner_nonpos`): Propositions 2.1 and 2.2,
  constructed via radial and perspective maps and Brouwer's invariance of domain.
- **Main Theorem (Theorem 1.2)** (`Papers.arxiv_2407_15578.TopologicalMorse.isTopMorse_infDist`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopMorse_and_classification_infDist`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopCriticalPoint_infDist_iff`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isTopRegularPoint_infDist_iff`,
  `Papers.arxiv_2407_15578.TopologicalMorse.isNondegTopCriticalPoint_infDist_iff`): for every finite nonempty set
  $X \subseteq \mathbb{R}^n$, $d_X(p) = \mathrm{infDist}(p, X)$ is a topological Morse function,
  together with necessary and sufficient characterizations of its topological regular points,
  topological critical points, and exact Morse indices ($0$ on $X$ and
  $\dim \mathrm{Span}(\Pi_X(z) - z)$ at non-separated convex-hull differential critical points
  outside $X$). Note that `X.Nonempty` is made explicit because Mathlib totalizes
  `Metric.infDist p ∅ = 0`, which is constant and therefore not topologically Morse in positive
  dimension (`Papers.arxiv_2407_15578.TopologicalMorse.not_isTopMorse_infDist_empty`).

## Module Structure

| Module | Contents & Source Correspondence (`arXiv:2407.15578v1`) |
|:--- |:--- |
| `Papers/arxiv_2407_15578.lean` | Top-level umbrella re-exporting all modules in `Papers/arxiv_2407_15578/` |
| `Papers/arxiv_2407_15578/TopologicalMorse.lean` | Definition 1.1: topological regular/critical/non-degenerate points, `IsTopMorse`, and homological index uniqueness |
| `Papers/arxiv_2407_15578/DistanceGradient.lean` | Section 1 & Section 2 preliminaries: $\Pi_X(z)$, $\sigma_X(z)$, $\nabla d_X(z)$, differential critical points/values, and segment slope lower bound |
| `Papers/arxiv_2407_15578/ConicSeparation.lean` | Lemmas 2.3 and 2.4, directional sphere margins, bidual non-salience witness, and planar $\mathbb{R}^2$ witnesses |
| `Papers/arxiv_2407_15578/LocalMaximum.lean` | Proposition 2.1: full-index topological critical point via radial chart and invariance of domain, plus equilateral planar witness |
| `Papers/arxiv_2407_15578/RegularPoints.lean` | Proposition 2.2: topological regularity under closed half-space separation via perspective chart and invariance of domain, plus three-point planar witness |
| `Papers/arxiv_2407_15578/SubspaceLift.lean` | Section 2 (proof of Theorem 1.2): orthogonal subspace reduction to $\mathrm{Span}(\Pi_X(z) - z)$ and closed-form Pythagorean coordinate lifts |
| `Papers/arxiv_2407_15578/OuterRegularity.lean` | Section 2 (proof of Theorem 1.2): global radial square homeomorphism, index-$0$ criticality on $X$, and topological regularity at differential regular points |
| `Papers/arxiv_2407_15578/MainTheorem.lean` | Theorem 1.2, `iff` classifications, empty-set sharpness, and non-general-position witnesses in $\mathbb{R}^2$ and $\mathbb{R}^3$ |
