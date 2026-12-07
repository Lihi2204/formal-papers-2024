# A Model Problem for First Order Mean Field Games with Discrete Initial Data

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **P. Jameson Graber and Brady Zimmerman**, *A Model Problem for First Order Mean Field Games with Discrete Initial Data*, `arXiv:2405.01424v2` (`GraberZimmerman7-24-2024.tex`, 2024-07-24; published in *Involve* 19 (2026), 121–143).

## Formalization Notes

Source examined: P. Jameson Graber and Brady Zimmerman, *A Model Problem for First Order Mean Field Games with Discrete Initial Data*, `arXiv:2405.01424v2` (`GraberZimmerman7-24-2024.tex`, dated `2024-07-24`; published in *Involve* 19 (2026), 121–143, DOI: `10.2140/involve.2026.19.121`).

All counterexamples below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical measure-theoretic and Euclidean carriers of the paper.

---

### 1. Proposition 2.5 (label `pr:Ej`, `GraberZimmerman7-24-2024.tex` lines 237–239) — Positive-Weight Hypothesis for Support-Fiber Equality

- **Source statement**: For an equilibrium coupling $\pi$ with final density $f$,
  $$E_j = \{y : (x_j, y) \in \mathrm{supp}\,\pi\}, \qquad \int_{E_j} f = \int_{E_j} f_j = a_j.$$
- **Statement note**: In Section 1 (lines 140–150), the standing assumption on the initial empirical weights is $a_1 + \cdots + a_n = 1$ with $a_j \ge 0$, whereas strict positivity $a_j > 0$ for all $j$ is introduced later in Theorem 2.8 (label `thm:wellposed`, line 296). While the inclusion $\{y : (x_j, y) \in \mathrm{supp}\,\pi\} \subseteq E_j$ and the mass identities $\int_{E_j} f = \int_{E_j} f_j = a_j$ hold for all $a_j \ge 0$, the reverse inclusion $E_j \subseteq \{y : (x_j, y) \in \mathrm{supp}\,\pi\}$ requires $a_j > 0$: when $a_j = 0$, $E_j = \mathrm{argmin}_y ((x_j - y)^2 + f(y))$ is a nonempty singleton (so its interior is empty and the closure-of-interior step on lines 244–246 does not apply), while $\pi(\{x_j\} \times \mathbb{R}) = m(\{x_j\}) = a_j = 0$ forces $\{y : (x_j, y) \in \mathrm{supp}\,\pi\} = \emptyset$.
- **Counterexample (`Papers/arxiv_2405_01424/Reformulation.lean`)**:
  `Papers.arxiv_2405_01424.exists_isEquilibriumPair_minimizerSet_ne_support_fiber` constructs the two-point configuration $x = (0, 1)$ (`StrictMono x`) with weight vector $a = (1, 0)$ (`MeasureTheory.IsWeightVec a.ofLp`) and equilibrium pair $(\pi, f)$ at $C = ((3/4)^{2/3}, 0)$, showing `minimizerSet (x 1) f ≠ {y | (x 1, y) ∈ π.support}`.
- **Amended statements (`Papers/arxiv_2405_01424/Reformulation.lean`)**:
  - `Papers.arxiv_2405_01424.IsEquilibriumPair.support_fiber_subset_minimizerSet` (unconditional inclusion $\{y : (x_j, y) \in \mathrm{supp}\,\pi\} \subseteq E_j$),
  - `Papers.arxiv_2405_01424.IsEquilibriumPair.setIntegral_minimizerSet_eq_weight`, `IsEquilibriumPair.setIntegral_parabola_eq_weight`, and `IsEquilibriumPair.bubbleMassMap_equilibriumMinCost_eq` (mass identities $\int_{E_j} f = \int_{E_j} f_j = a_j$ for all weight vectors $a_j \ge 0$),
  - `Papers.arxiv_2405_01424.IsEquilibriumPair.minimizerSet_eq_support_fiber` (equality $E_j = \{y : (x_j, y) \in \mathrm{supp}\,\pi\}$ under `0 < a j`).

---

### 2. Theorem 3.11 (label `thm:derivatives`, `GraberZimmerman7-24-2024.tex` lines 510–534) — Minus Sign on Adjacent Off-Diagonal Partial Derivatives

- **Source statement**: For every $C \in \mathbb{G}$,
  $$\frac{\partial F_j(C)}{\partial C_{j-1}} = \frac{f_j(\alpha_j)}{2(x_j - x_{j-1})}, \qquad \frac{\partial F_j(C)}{\partial C_{j+1}} = \frac{f_j(\beta_j)}{2(x_{j+1} - x_j)}, \qquad \frac{\partial F_j(C)}{\partial C_i} = 0 \text{ if } i \notin \{j-1, j, j+1\}.$$
- **Statement note**: Increasing a neighboring height $C_{j-1}$ or $C_{j+1}$ expands the neighboring parabola and moves the shared boundary $\alpha_j = \gamma_{j-1, j}$ rightward (or $\beta_j = \gamma_{j, j+1}$ leftward), decreasing $F_j(C) = \int_{\alpha_j}^{\beta_j} f_j(y)\,dy$. In Equations (3.10)–(3.11) (label `DFj`, lines 524 and 531), differentiating the cubic primitive from Proposition 3.8 dropped a minus sign; notably, the proof of Lemma 5.1 in Section 5 (lines 782–783) already uses the negative signs on the off-diagonal terms, and Jacobian symmetry $\frac{\partial F_i}{\partial C_j} = \frac{\partial F_j}{\partial C_i}$ in Remark 3.12 continues to hold because both adjacent off-diagonal derivatives carry the minus sign.
- **Counterexample (`Papers/arxiv_2405_01424/Derivatives.lean`)**:
  `Papers.arxiv_2405_01424.exists_mem_bubbleDomain_offDiag_partialDeriv_neg` evaluates $n = 2$, $x = (0, 1)$, and $C = (1, 1) \in \mathbb{G}$, where $\frac{f_0(\beta_0)}{2(x_1 - x_0)} = \frac{f_1(\alpha_1)}{2(x_1 - x_0)} = \frac{3}{8} > 0$ while the actual partial derivatives $\frac{\partial F_0}{\partial C_1}(1, 1)$ and $\frac{\partial F_1}{\partial C_0}(1, 1)$ equal $-\frac{3}{8}$, giving a counterexample to the unsigned formula.
- **Amended statements (`Papers/arxiv_2405_01424/Derivatives.lean`)**:
  `Papers.arxiv_2405_01424.hasPartialDeriv_bubbleMass_pred`, `Papers.arxiv_2405_01424.hasPartialDeriv_bubbleMass_succ`, `Papers.arxiv_2405_01424.hasPartialDeriv_bubbleMass_of_nonadj`, and `Papers.arxiv_2405_01424.hasFDerivAt_bubbleMassMap`.

---

### 3. Remark 3.12 (label `rem:potential`, `GraberZimmerman7-24-2024.tex` line 545) — Exact $C^2$ Regularity of the Potential $\Phi$ on $\mathbb{G}$

- **Source statement**: Symmetry $\frac{\partial F_i(C)}{\partial C_j} = \frac{\partial F_j(C)}{\partial C_i}$ on $\mathbb{G}$ implies that "there exists a smooth function $\Phi : \mathbb{G} \to \mathbb{R}$ such that $F(C) = \nabla \Phi(C)$ for all $C \in \mathbb{G}$."
- **Statement note**: Across hypersurfaces inside $\mathbb{G}$ where two adjacent bubbles transition from separated ($f_j(\gamma_{j, j+1}) < 0$) to overlapping ($f_j(\gamma_{j, j+1}) > 0$), the map $F : \mathbb{G} \to \mathbb{R}^n$ is $C^1$ (`ContDiffOn ℝ 1`) and piecewise smooth, but its first partial derivatives have distinct left and right derivatives, so $F$ is not $C^2$ on $\mathbb{G}$. Consequently, the convex potential $\Phi(C) = \frac{1}{2} \int_{\mathbb{R}} (f^{(C)}(y))^2\,dy$ satisfying $\nabla \Phi = F$ has exact regularity $C^2$ (`ContDiffOn ℝ 2`) on $\mathbb{G}$, and no potential $\Phi$ on $\mathbb{G}$ with $\nabla \Phi = F$ can be $C^3$ (or $C^\infty$) in general. All downstream arguments in Remark 5.3 and Section 6 use only $\nabla \Phi = F$ and $C^2$ / strict convexity of $\Phi$.
- **Verified counterexamples (`Papers/arxiv_2405_01424/Derivatives.lean`)**:
  `Papers.arxiv_2405_01424.not_exists_contDiffOn_three_potential` and `Papers.arxiv_2405_01424.not_exists_contDiffOn_infty_potential` prove on $x = (0, 2)$ around the touching point $C_0 = (1, 1) \in \mathbb{G}$ that $t \mapsto \frac{\partial F_0}{\partial C_0}(t, 1)$ has left derivative $1$ and right derivative $\frac{7}{8}$ at $t = 1$, ruling out any `ContDiffOn ℝ 3` or `ContDiffOn ℝ ∞` potential $\Phi$ with $\nabla \Phi = F$ on $\mathbb{G}$.
- **Amended statements (`Papers/arxiv_2405.01424/Derivatives.lean`)**:
  `Papers.arxiv_2405_01424.hasGradientAt_bubblePotential`, `Papers.arxiv_2405_01424.contDiffOn_two_bubblePotential`, and `Papers.arxiv_2405_01424.exists_contDiffOn_two_potential`.

---

### Minor Typographical Conventions Noted in Formalization

- **Section 1, lines 146–150**: The displayed indicator cases for $\delta_{x_j}(A)$ transpose $x_j \notin A$ and $x_j \in A$ and write $N$ for $n$; line 151 immediately clarifies that the first marginal of $\pi$ is $m = \sum_{j=1}^n a_j \delta_{x_j}$ (`MeasureTheory.finiteProbMeasure x a.ofLp`).
- **Section 3.1, Definition 3.3 (label `G`, line 346)**: $\mathbb{G} = \{C_j : F(C_j) > 0 \text{ for } j = 1, \dots, n\}$ denotes $\{C \in \mathbb{R}^n : F_j(C) > 0 \text{ for } j = 1, \dots, n\}$ (`Papers.arxiv_2405_01424.bubbleDomain`).
- **Section 5, Lemma 5.1 (label `MONOTONE`, line 767)**: The parenthetical explanation $(F(C) - F(\tilde{C}))(C - \tilde{C}) > 0$ for strict monotonicity on $\mathbb{G}$ implicitly assumes $C \neq \tilde{C}$ (as used in line 773 with $v \neq 0$ and in Theorem 5.2 line 806 with $C_1 \neq C_2$), matching the canonical predicate `GameTheory.IsStrictlyMonotoneOperatorOn`.

## Source & Attribution

- **Title**: *A Model Problem for First Order Mean Field Games with Discrete Initial Data*
- **Author(s)**: P. Jameson Graber, Brady Zimmerman
- **Copyright**: Copyright © 2024 P. Jameson Graber, Brady Zimmerman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.01424 (`arXiv:2405.01424`, version `arXiv:2405.01424v2`, 2024-07-24); DOI: https://doi.org/10.2140/involve.2026.19.121; Involve 19 (2026) 121-143
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All definitions, lemmas, propositions, corollaries, theorems, and mathematical remarks in Sections 1–5 are formalized in `namespace Papers.arxiv_2405_01424`, together with the Section 6 Newton initial-guess bound (`newtonInitialGuess`, `bubbleMass_newtonInitialGuess_le`) and the four-atom benchmark instance of Example 1 (`example1Positions`, `example1Weights`, `existsUnique_bubbleMassMap_eq_example1`, `existsUnique_isNashEquilibrium_example1`). The empirical Newton iteration plots and random numerical experiments in Section 6 and the narrative conclusion in Section 7 contain no additional mathematical theorems.
- **Statement discrepancies**: Three minor statement discrepancies in `arXiv:2405.01424v2` — the positive-weight hypothesis $a_j > 0$ needed for $E_j = \{y : (x_j, y) \in \mathrm{supp}\,\pi\}$ in Proposition 2.5, the minus signs on the adjacent off-diagonal partial derivatives in Theorem 3.11, and the exact $C^2$ (rather than $C^3$/$C^\infty$) regularity of the potential $\Phi$ on $\mathbb{G}$ in Remark 3.12 — are documented with verified counterexamples and sharp amended theorems in `## Formalization Notes`.

## Mathematical Overview

Given strictly ordered initial positions $x_1 < \cdots < x_n$ in $\mathbb{R}$ and a discrete empirical probability measure $m = \sum_{j=1}^n a_j \delta_{x_j}$ (`MeasureTheory.finiteProbMeasure x a.ofLp`), representative agents minimize the quadratic-plus-congestion cost $J(x_0, y, f) = (x_0 - y)^2 + f(y)$ against the terminal continuous probability density $f$. A Nash equilibrium is a probability coupling $\pi$ (`TauCeti.IsCoupling`) on $\mathbb{R} \times \mathbb{R}$ with marginals $m$ and $f(y)\,dy$ concentrated on optimal moves $y \in \mathrm{argmin}\,J(x, \cdot, f)$.

1. **Finite-dimensional reduction (Section 2)**: Any Nash equilibrium density takes the piecewise-quadratic upper-envelope form $f^{(C)}(y) = \max\{0, C_1 - (y - x_1)^2, \dots, C_n - (y - x_n)^2\}$ at $C_j = \min_y J(x_j, y, f)$, with active intervals $E_j^{(C)} = \{y : f_j^{(C)}(y) = f^{(C)}(y)\}$ carrying mass $F_j(C) = \int_{E_j^{(C)}} f^{(C)}(y)\,dy = a_j$. Conversely, any solution to $F(C) = a$ induces a Nash equilibrium coupling via interior transport pushforward, and the coupling $\pi$ is uniquely determined by $f$.
2. **Active-interval geometry, coercivity, and continuity (Section 3)**: On the effective domain $\mathbb{G} = \{C \in \mathbb{R}^n : \forall j,\, F_j(C) > 0\}$, each $E_j^{(C)} = [\alpha_j(C), \beta_j(C)]$ is determined solely by nearest-neighbor parabola intersections $\gamma_{j-1, j}$ and $\gamma_{j, j+1}$, showing that $\mathbb{G}$ is open, convex, and nonempty. Moreover, $F$ is continuous on all of $\mathbb{R}^n$, coercive on $\mathbb{R}^n_{\ge 0}$, and $C^1$ on $\mathbb{G}$ with symmetric tridiagonal Jacobian $DF(C)$ realized as the gradient of the convex potential $\Phi(C) = \frac{1}{2} \int_{\mathbb{R}} (f^{(C)}(y))^2\,dy$.
3. **Existence and uniqueness (Sections 4–5)**: Applying Brouwer's fixed-point theorem (`TauCeti.brouwerFixedPoint_compactConvex_continuousOn`) to a retracted step map on a truncated $\ell^1$ simplex yields existence of $C \in \mathbb{G}$ solving $F(C) = a$ whenever $a_j > 0$ for all $j$. Positive definiteness of the tridiagonal Jacobian quadratic form implies strict monotonicity of $F$ on $\mathbb{G}$ (`GameTheory.IsStrictlyMonotoneOperatorOn`), strict convexity of $\Phi$ on $\mathbb{G}$, uniqueness of $C$ solving $F(C) = a$, and existence and uniqueness of the Nash equilibrium coupling $\pi$ and density $f$.

## Module Structure

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2405_01424/Defs.lean`](Papers/arxiv_2405_01424/Defs.lean) | Sections 1, 2, 3.1 | `IsContinuousPdf`, `costJ`, `minCost`, `minimizerSet`, `IsEquilibriumPair`, `IsNashEquilibrium`, `bubbleParabola`, `bubbleDensity`, `bubbleSet`, `bubbleMass`, `bubbleMassMap`, `bubbleLeft`, `bubbleRight`, `bubbleLength`, `bubbleDomain`, `parabolaIntersection`, Lemma 3.1, Corollary 3.4 |
| [`Papers/arxiv_2405_01424/Reformulation.lean`](Papers/arxiv_2405_01424/Reformulation.lean) | Section 2 | `equilibriumMinCost`, Lemma 2.2, Proposition 2.3, Corollary 2.4, Proposition 2.5 + zero-weight counterexample, `bubbleTransportMap`, `bubbleEquilibriumMeasure`, converse pushforward synthesis & coupling uniqueness |
| [`Papers/arxiv_2405_01424/Structure.lean`](Papers/arxiv_2405_01424/Structure.lean) | Sections 3.1, 3.3, 3.4 | Lemma 3.5, Corollary 3.6 (`isOpen_bubbleDomain`, `convex_bubbleDomain`), Lemma 3.7 (`bubbleDomain_nonempty`), Lemma 3.13 & coercivity on $\mathbb{R}^n_{\ge 0}$, Lemma 3.14 (`isOpen_emptyBubbleConfigSet`), Theorem 3.15 (`continuous_bubbleMassMap`) |
| [`Papers/arxiv_2405_01424/Derivatives.lean`](Papers/arxiv_2405_01424/Derivatives.lean) | Section 3.2 | Proposition 3.8, Remark 3.9, Proposition 3.10, Theorem 3.11 + off-diagonal sign counterexample, `contDiffOn_one_bubbleMassMap`, Remark 3.12 (`bubblePotential`, `hasGradientAt_bubblePotential`, `contDiffOn_two_bubblePotential`) + $C^3$/$C^\infty$ sharpness |
| [`Papers/arxiv_2405_01424/Existence.lean`](Papers/arxiv_2405_01424/Existence.lean) | Section 4 | Lemma 4.1 (`exists_isFixedPt_of_compact_convex`), `fixedPointStepL`, `l1Simplex`, `l1SimplexRetract` (on `EuclideanSpace.l1Norm`), Theorem 4.2 (`exists_bubbleMassMap_eq`) |
| [`Papers/arxiv_2405_01424/WellPosedness.lean`](Papers/arxiv_2405_01424/WellPosedness.lean) | Sections 2, 5, 6 | Lemma 5.1 (`isStrictlyMonotoneOperatorOn_bubbleMassMap`), Theorem 5.2 (`bubbleMassMap_eq_unique`), Theorem 2.8 (`existsUnique_bubbleMassMap_eq`, `existsUnique_isNashEquilibrium`), Remark 5.3 (`strictConvexOn_bubblePotential`, `existsUnique_isMinOn_bubblePotential_sub_inner`), `newtonInitialGuess`, Example 1 |
| [`Papers/arxiv_2405_01424.lean`](Papers/arxiv_2405_01424/) | Umbrella | Re-exports all modules of `Papers.arxiv_2405_01424` |
