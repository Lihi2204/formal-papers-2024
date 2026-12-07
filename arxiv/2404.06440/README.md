# Degree of 1-Dimensional Tropical Prevariety (`arXiv:2404.06440`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Dima Grigoriev, *"Degree of 1-dimensional tropical prevariety"* (`arXiv:2404.06440`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Overview

This formalization covers all compiled definitions, lemmas, propositions, theorems, corollaries, and remarks in `min-plus_Hilbert-2.tex` (`arXiv:2404.06440`):

- **Tropical polynomials, min-plus prevarieties, tropical independence, and Hilbert functions** (Introduction & Section 1): min-plus polynomials over `MinTropical (WithTop ℝ)`, equivalence between min-plus prevarieties and finite unions of rational-normal polyhedra, tropical independence and certificate coefficient uniqueness, congruence classes $E(V)$, potential existence for tropically nonsingular strict-diagonal matrices, and tropical matrix rank characterization.
- **Polyhedra and zero-dimensional prevarieties** (Section 2): tropical nonsingularity of co-ordered Gram matrices, equality $TH_V(k) = t(k)$ for rational-normal polyhedra, eventual polynomiality of $TH_V(k)$ of degree $\dim V$, repaired exact monomial counts on rational and irrational planar lines, union bounds, and stabilization $TH_V(k) = |V|$ for finite point sets.
- **Existence of tropical degree in dimension 1** (Section 3): prevariety dimension $\dim V$, 1-dimensional polyhedral cover and linear upper bounds, lifted polyhedron edge lemma, active-edge graph connectedness bound, repaired strictly convex edge perturbation $f^{(r)}$, weak supermultiplicativity limit lemma, and existence of $\deg T(V) = \lim_{k\to\infty} TH_V(k)/k$ (and $\deg T^{(\Box)}(V)$) in arbitrary ambient dimension $n$.
- **Tropical box degree of a star** (Section 4): general $\mathbb{R}^n$ star upper bound, 2-dimensional peeling polygon and repaired dynamic-edge length bound, greedy peeling recursion, halving-tail independence of peeled monomials, the exact formula $\deg T^{(\Box)}(V) = \max\{\sum_{p_l>0} p_l, -\sum_{p_l<0} p_l\} + \max\{\sum_{q_l>0} q_l, -\sum_{q_l<0} q_l\}$ in $\mathbb{R}^2$ and its extension $\deg T^{(\Box)}(V) = \sum_{i=1}^n \max\{\sum_{p_{ji}>0} p_{ji}, -\sum_{p_{ji}<0} p_{ji}\}$ to primitive stars in $\mathbb{R}^n$, and failure of additivity under unions.

Five minor quantitative/sign discrepancies in the compiled source statements are documented with counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv-2404.06440.lean`](Papers/arxiv_2404_06440/) (`Papers.arxiv_2404_06440`): Root module re-exporting all submodules.
- [`Basic.lean`](Papers/arxiv_2404_06440/Basic.lean): Tropical polynomials (`TropPoly`, `tropEval`, `tropDegree`, `tropMonomial`), min-plus prevarieties vs. rational-normal polyhedral unions (`isMinPlusPrevariety_iff_isRationalNormalPolyhedralUnion`), tropical independence and certificate uniqueness (`TropIndependentOn`, `certificate_coeffs_unique`, `tropIndependentOn_iff_not_proper_subset_comb`), and tropical Hilbert functions (`tropHilbert`, `tropHilbertBox`).
- [`TropRank.lean`](Papers/arxiv_2404_06440/TropRank.lean): Congruence classes `E(V)` (`congruent_minimal_rep_card_le`, `exists_open_cube_inj_congruence`), separating potentials (`exists_potentials_of_strict_min_diag`), and tropical matrix rank (`tropRank`, `tropIndependentOn_iff_exists_tropRank_eq`, `max_indep_eq_sup_tropRank`).
- [`MonomialCounting.lean`](Papers/arxiv_2404_06440/MonomialCounting.lean): Co-ordered vector families (`coOrdered_sum_dot_lt`), exact line lattice class counting (`lineOrbitCount`, `card_image_line_eq`), eventual polynomiality of graded semigroup Hilbert functions (`exists_polynomial_card_linear_image_le`), hyperplane avoidance (`exists_mem_ball_forall_ne_zero`), weak supermultiplicativity convergence (`exists_tendsto_div_of_supermult_bddAbove`), and univariate piecewise-linear breakpoint lemmas (`strictlyConvex_piecewise_min_breakpoints`, `concave_tail_halving_strict_min`).
- [`Polyhedron.lean`](Papers/arxiv_2404_06440/Polyhedron.lean): Monomial equivalence modulo `vectorSpan ℝ V`, Gram matrix tropical nonsingularity (`isTropNonsingular_coOrdered_gram`), `tropHilbert_eq_equivClassCount`, eventual polynomiality (`tropHilbert_eventually_polynomial_of_rationalPolyhedron`), rational and irrational planar lines (`tropHilbert_line_interval_eq`, `tropHilbert_irrational_line_eq`), polyhedral union bounds (`tropHilbert_union_between_polynomials`), and finite point sets (`tropHilbert_finite_eq_card`).
- [`Degree.lean`](Papers/arxiv_2404_06440/Degree.lean): Prevariety dimension (`tropPrevarietyDim`), 1-dimensional polyhedral cover and linear upper bounds, lifted polyhedron edge lemma (`adjacent_segment_disjoint_liftedPolyhedron`), and active-edge graph connectedness (`connectedComponents_activeEdgeGraph_le`).
- [`DegreeLimit.lean`](Papers/arxiv_2404_06440/DegreeLimit.lean): General-position perturbation, repaired strictly convex edge perturbation (`edge_subpoly_strictlyConvex_breakpoints`), supermultiplicativity for 1D prevarieties (`exists_supermult_indep_of_dim_one`), existence of `degT(V)` and `degTBox(V)` (`exists_tendsto_tropHilbert_div`, `exists_tendsto_tropHilbertBox_div`), and eventual linear leading-coefficient characterization.
- [`StarGeometry.lean`](Papers/arxiv_2404_06440/StarGeometry.lean): Star prevarieties (`starRay`, `starPrevariety`, `starBound`), general $\mathbb{R}^n$ box upper bound (`tropHilbertBox_starPrevariety_le`), peeling polygon `P_k(c)`, repaired dynamic-edge length bound (`sum_edgeLen_lt_starConst`), and boundary-interval classification (`starPolyhedron_cases`).
- [`Star.lean`](Papers/arxiv_2404_06440/Star.lean): Greedy peeling recursion (`starPeelAux`, `starPeelPoints`), halting threshold and cardinality bounds (`starPeel_halting_bounds`, `card_starPeelPoints_ge`), independence of peeled monomials (`starPeelPoints_indep`), exact 2D star box degree (`star_tropDegreeBox`, `tropDegreeBoxReal_starPrevariety`), and non-additivity remarks (`star_tropDegreeBox_not_additive`).
- [`StarHigherDim.lean`](Papers/arxiv_2404_06440/StarHigherDim.lean): Extension of the exact tropical box-degree formula $\deg T^{(\Box)}(V) = \mathrm{starBound}$ to primitive stars $V \subset \mathbb{R}^n$ in arbitrary ambient dimension (`star_tropDegreeBox_higherDim`, `tropDegreeBoxReal_starPrevariety_higherDim`).
- [`Errata.lean`](Papers/arxiv_2404_06440/Errata.lean): Compiling counterexamples for the compiled source discrepancies documented in `## Formalization Notes`.

## Formalization Notes

Compiled source: `min-plus_Hilbert-2.tex` (`arXiv:2404.06440`, Dima Grigoriev, *Degree of 1-dimensional tropical prevariety*).

### 1. Monomial Equivalence Class Count on a Rational Planar Line

- **Location**: Section 2, Proposition 2.5 (`min-plus_Hilbert-2.tex`, lines 321–329).
- **Note**: For an interval $V$ of a rational line $\{p X_1 + q X_2 = r\} \subset \mathbb{R}^2$ with $\gcd(p, q) = 1$, the paper states $t_V(k) = (|p| + |q|)(k - 1) + 1$. This formula miscounts equivalence classes in two ways:
  1. For small $k$, $t_V(k)$ cannot exceed $|M_k| = \binom{k+2}{2} = (k+1)(k+2)/2$.
  2. When $p$ and $q$ have opposite signs, the effective lattice slope parameter is $m := \max(|p|, |q|, |p + q|) = \max(|p|, |q|) < |p| + |q|$.
- **Counterexamples**:
  - For $(p, q, r) = (2, 3, 0)$ and $k = 1$, $(|2| + |3|)(1 - 1) + 1 = 1$, whereas the three monomials $1, X_1, X_2 \in M_1$ are pairwise inequivalent along $2X_1 + 3X_2 = 0$, so $t_V(1) = 3$ (`erratum_prop_line_small_k` in [`Errata.lean`](Papers/arxiv_2404_06440/Errata.lean)).
  - For $(p, q, r) = (1, -1, 0)$ and any $k \ge 1$ with $k \ne 2$, $V = \{X_1 - X_2 = 0\}$ identifies $(i_1, j_1) \sim (i_2, j_2) \iff i_1 + j_1 = i_2 + j_2$, giving $t_V(k) = k + 1 \ne 2k - 1 = (|1| + |-1|)(k - 1) + 1$ (`erratum_prop_line_opposite_signs` in [`Errata.lean`](Papers/arxiv_2404_06440/Errata.lean)).
- **Formalization**: Setting $m = \max(|p|, |q|, |p + q|)$, the exact sharp count for all $k \ge 0$ is $(k + 1)(k + 2)/2$ for $k \le m - 1$ and $m k + 1 - (m - 1)(m - 2)/2$ for $k \ge m$, proved in `tropHilbert_line_interval_eq` ([`Polyhedron.lean`](Papers/arxiv_2404_06440/Polyhedron.lean)).

### 2. Monomial Count on a Line with $\mathbb{Q}$-Linearly Independent Coefficients

- **Location**: Section 2, Remark 2.6(2) (`min-plus_Hilbert-2.tex`, line 345).
- **Note**: For $\mathbb{Q}$-linearly independent $p, q \in \mathbb{R}$, the paper states $t_V(k) = k(k + 1)/2$. However, $M_k = \{(i_1, i_2) \in \mathbb{Z}_{\ge 0}^2 : i_1 + i_2 \le k\}$ has cardinality $\binom{k+2}{2} = (k + 1)(k + 2)/2$ rather than $\binom{k+1}{2} = k(k + 1)/2$.
- **Counterexample**: For $(p, q, r) = (1, \sqrt{2}, 0)$ and $k = 0$, $M_0 = \{(0, 0)\}$ has $t_V(0) = 1 \ne 0 = 0 \cdot 1 / 2$ (`erratum_remark_irrational_line` in [`Errata.lean`](Papers/arxiv_2404_06440/Errata.lean)).
- **Formalization**: $t_V(k) = (k + 1)(k + 2)/2$ for all $k \ge 0$, proved in `tropHilbert_irrational_line_eq` ([`Polyhedron.lean`](Papers/arxiv_2404_06440/Polyhedron.lean)).

### 3. Sign of the Edge Perturbation in $f^{(r)}$

- **Location**: Section 3, proof of Theorem 3.1, equation `(9)` (`min-plus_Hilbert-2.tex`, lines 492–495 and 530).
- **Note**: Equation `(9)` (`\label{92}`) defines $b_{ij} := (r - p) a_{i_1, j_1} + p a_{i_2, j_2} + \varepsilon p(r - p)$ with $\varepsilon > 0$ (and computes $t_p = \varepsilon(r - 2p - 1) / \langle (i_1 - i_2, j_1 - j_2), w \rangle$). Because $p \mapsto \varepsilon p(r - p)$ is strictly concave for $\varepsilon > 0$ ($p(r - p) > 0$ for $1 \le p \le r - 1$), every interior interpolated monomial lies strictly above $r f$ everywhere on $V$ and never attains the minimum of $f^{(r)}$.
- **Counterexample**: For any $r \ge 2$, $1 \le p \le r - 1$, and $\varepsilon > 0$, the perturbed linear function with $+\varepsilon p(r - p)$ is strictly greater than $\min_{0 \le q \le r} ((r - q)L_1(x) + q L_2(x))$ at every point $x$ (`concave_edge_perturbation_not_minimal` in [`DegreeLimit.lean`](Papers/arxiv_2404_06440/DegreeLimit.lean)).
- **Formalization**: Replacing $+\varepsilon p(r - p)$ by $-\varepsilon p(r - p)$ yields a strictly convex coefficient sequence in $p$, producing $r$ distinct strict-minimum breakpoints at $t_p = \varepsilon(2p - r + 1) / \langle (i_1 - i_2, j_1 - j_2), w \rangle$ for $0 \le p < r$, proved in `edge_subpoly_strictlyConvex_breakpoints` and `exists_supermult_indep_of_dim_one` ([`DegreeLimit.lean`](Papers/arxiv_2404_06440/DegreeLimit.lean)).

### 4. Non-Strict Inequality in the Dynamic Edge Length Bound

- **Location**: Section 4, Lemma 4.3(i) (`min-plus_Hilbert-2.tex`, line 1199).
- **Note**: Defining $C(V) := \lceil \sum_{1 \le l \le m} \sqrt{u_l^2 + v_l^2} \rceil$, Lemma 4.3(i) asserts that when no dynamic edge of $P_k(c)$ contains an inner integer point, the sum of dynamic edge lengths is strictly less than $C$. When $\sqrt{u_l^2 + v_l^2}$ is an integer, a dynamic edge between consecutive lattice points on $\{u_l x + v_l y = c\}$ has Euclidean length equal to $\sqrt{u_l^2 + v_l^2} = C$.
- **Counterexample**: For the single ray $(u_1, v_1) = (-3, -4)$ on $[0, 5]^2$ at $c_1 = -12$, $C = \lceil \sqrt{(-3)^2 + (-4)^2} \rceil = 5$; the dynamic edge from $(0, 3)$ to $(4, 0)$ contains no inner integer point and has Euclidean length $5 = C$ (`erratum_lemma_edges_strict` in [`Errata.lean`](Papers/arxiv_2404_06440/Errata.lean)).
- **Formalization**: Replacing strict `< C` by `< C + 1` (equivalently $\le C$) holds unconditionally, proved in `sum_edgeLen_lt_starConst` ([`StarGeometry.lean`](Papers/arxiv_2404_06440/StarGeometry.lean)).

### 5. Axis-Aligned Lower Endpoint in Greedy Peeling

- **Location**: Section 4, Corollary 4.4 (`min-plus_Hilbert-2.tex`, lines 1209 and 1218; symmetrically line 1222).
- **Note**: Corollary 4.4 states that for $u_l \ge 0, v_l < 0$, the line $\{u_l x + v_l y = c\}$ is active at some step of the greedy peeling construction for all $v_l C \ge c \ge u_l C + v_l k$ (justified on line 1209 by multiplying $x_0 < C$ by $u_l$ to conclude $c_l < u_l C + v_l k$). When $u_l = 0$ (so $v_l = -1$), multiplying $x_0 < C$ by $u_l = 0$ yields only $c_l \le -k$, and the lower endpoint $c = u_l C + v_l k = -k$ lies on the static top edge $\{y = k\}$ of $[0, k]^2$, which contains no points in $(0, k)^2$ and is never active (symmetrically $c = u_l k$ when $u_l = -1, v_l = 0$).
- **Counterexample**: For $(u_1, v_1) = (0, -1)$ and $k \ge C$, $u_1 C + v_1 k = -k$ cannot support a dynamic edge in $[0, k]^2$ and never appears as an active level in `starPeelSteps` (`erratum_cor_set_axis_endpoint` in [`Errata.lean`](Papers/arxiv_2404_06440/Errata.lean)).
- **Formalization**: At halting ($k \ge C$), $c_{\mathrm{final}, l} \le u_l C + v_l k$ for $u_l \ge 0, v_l < 0$, $c_{\mathrm{final}, l} \le (u_l + v_l)(k - C)$ for $u_l, v_l < 0$, and $c_{\mathrm{final}, l} \le u_l k + v_l C$ for $u_l < 0, v_l \ge 0$ (`starPeel_halting_bounds` in [`Star.lean`](Papers/arxiv_2404_06440/Star.lean)), which yields the exact linear lower bound $|W| \ge k B - D$ (`card_starPeelPoints_ge` in [`Star.lean`](Papers/arxiv_2404_06440/Star.lean)).

## Source & Attribution

- **Title**: *Degree of 1-dimensional tropical prevariety*
- **Author(s)**: Dima Grigoriev
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2404.06440 (`arXiv:2404.06440v2`); arXiv math.AG (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
