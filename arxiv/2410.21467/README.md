# Generator Subadditive Functions for Mixed-Integer Programs (`arXiv:2410.21467`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified between compiled statements in `main.tex` (`arXiv:2410.21467`) and their exact mathematical formulations:

1. **Unbounded primal omission in Proposition 1 and Proposition 2 (Section 1, `main.tex:322–351`)**:
   - Proposition 1 (`\label{prop:strongSubadditiveLinear}`, `main.tex:322–328`) and Proposition 2 (`\label{prop:generatorLinear}`, `main.tex:340–351`) state strong subadditive duality and dual attainment for feasible rational linear mixed-integer programs without assuming boundedness ($z^* > -\infty$).
   - When the primal is feasible but unbounded ($z^* = -\infty$), weak duality implies that no subadditive dual feasible function $f$ (and hence no well-defined generator subadditive function $F_\alpha$) can exist. In this case, the strong duality optimal-value equality $z^* = \rho^* = -\infty$ still holds vacuously in $\mathbb{R} \cup \{\pm\infty\}$, while dual attainment fails.
   - Formalized via `linearMIP_strong_duality_gap` (unconditional optimal-value equality), `linearMIP_strong_duality_attainment` and `linearMIP_optimal_generator` (under $z^* \neq \bot$), and the unbounded counterexample `erratum_linearMIP_unbounded_no_dual_feasible` ($\min \{ -x_2 : x_1 - x_2 = 1,\, x \in \mathbb{Z}_+^2 \}$) in `Papers/arxiv_2410_21467/LinearMIPDuality.lean`.

2. **Bounded conic dual attainment and threshold boundary in Section 4.1 (`main.tex:1298–1322`)**:
   - In Section 4.1, `main.tex:1298–1308` states that the conic dual of the bounded integer-hull relaxation has an optimal solution with $\alpha^* = 10445$, and states that for $\omega \in [3, 5]$, $F_{10445}(\omega) = -3 + \omega - \sqrt{1 - (\omega - 4)^2}$ (evaluating to $2$ at $\omega = 5$), and for $\omega \in (5, 6)$, $F_{10445}(\omega) = 2 + 10445(\omega - 5)$.
   - Every feasible $(\alpha, \beta)$ for the bounded conic dual satisfies $5\alpha - \beta < 2$ (`example_bounded_conicDual_lt_two`) with supremum $2$ (`example_bounded_conicDual_sSup_eq_two`), so the supremum $2$ is unattained and no finite optimal $\alpha^*$ exists. At $\alpha = 10445$, the best dual objective and $F_{10445}(5)$ equal $10446 - \sqrt{10444^2 + 1} < 2$ (`example_bounded_conicDual_at_10445`).
   - Because the unconstrained maximizer of $10444 y_1 - y_2$ on the unit disk $y_1^2 + y_2^2 \le 1$ is $(y_1, y_2) = (10444 / \sqrt{10444^2 + 1}, -1 / \sqrt{10444^2 + 1})$, this point already satisfies $4(1) + y_1 \le \omega$ whenever $\omega \ge \omega_0 := 4 + 10444 / \sqrt{10444^2 + 1} < 5$. Consequently, the branch transition occurs at $\omega_0$ rather than at $5$.
   - Formalized with the exact threshold $\omega_0$ in `exampleGenFun10445_of_three_le_le_threshold` and `exampleGenFun10445_of_threshold_le_lt_six`, together with the counterexample `erratum_exampleGenFun10445_five_lt_two` in `Papers/arxiv_2410_21467/NumericalIllustration.lean`.

3. **Typographical sign/max error in the $\omega \ge 6$ formula for $F_{10445}(\omega)$ (Section 4.1, `main.tex:1324–1328`)**:
   - For $\omega \ge 6$, `main.tex:1325` writes $y_2^* = -\sqrt{(x^*)^2 - (y_1^* - 4)^2}$ instead of $-\sqrt{(x^*)^2 - (\omega - 4x^*)^2}$, and `main.tex:1327` writes the outer combination over $\{\lceil x' \rceil, \lfloor x' \rfloor\}$ as $\max\{\dots\}$ rather than $\min\{\dots\}$. Because $F_\alpha(\omega) = \alpha^\top \omega - \sup_{(x,y) \in \mathcal{M}^\le(\omega)} \dots$, maximizing over $x^*$ corresponds to taking the minimum of the two candidate branch values (matching the plotted curve in `figure.tex`).
   - Formalized with `min` (and clamped boundary bounds) in `exampleGenFun10445_of_six_le` and `exampleGenFun10445_of_six_le_interior`, together with the $\omega = 13$ counterexample `erratum_exampleGenFun10445_printed_max_false_at_13` ($F_{10445}(13) = 1 - \sqrt{7} < 4 - \sqrt{8} = \max\{\dots\}$) in `Papers/arxiv_2410_21467/NumericalIllustration.lean`.

4. **Integrality restriction in the disjunctive conic representation of $\mathrm{conv}(\mathcal{M}^\le(b))$ (Section 4.2.1, `main.tex:1371`)**:
   - The displayed disjunctive conic formula in `main.tex:1371` writes $(x, y) \in K \cap (\mathbb{Z}^{n_1} \times \mathbb{R}^{n_2})$ on the outer set, whereas convex combinations $\sum_{u \in \mathcal{U}} \lambda^u u$ with $\lambda^u \in \mathbb{R}_+$ and $\sum_{u \in \mathcal{U}} \lambda^u = 1$ lie in $K$ without necessarily having integral $x$-coordinates.
   - Formalized with the ambient conic membership $(x, y) \in K$ in `disjunctiveConicHull_eq_convexHull_sliceLe`, together with the two-point counterexample `erratum_disjunctive_integrality_counterexample` ($\mathcal{U} = \{0, 1\}$, $\lambda^0 = \lambda^1 = 1/2$, $x = 1/2 \notin \mathbb{Z}$) in `Papers/arxiv_2410_21467/Illustrations.lean`.

5. **Omitted nonnegativity $0 \le \delta_\iota^q$ in the clustering reformulations (Section 4.3, `main.tex:1444–1474`)**:
   - The big-$M$ reformulation (`\label{eq:reformulation}`, `main.tex:1444–1455`) and the lifted block-conic reformulation (`\label{eq:rereformulation}`, `main.tex:1458–1474`) declare $\delta_\iota^q \in \mathbb{R}$ without enforcing $0 \le \delta_\iota^q$. Without nonnegativity on $\delta_\iota^q$, every unassigned point-cluster pair ($\zeta_\iota^q = 0$) satisfies $\|\chi^q - \xi_\iota\|_2 \le \delta_\iota^q + M$ with $\delta_\iota^q = \|\chi^q - \xi_\iota\|_2 - M < 0$ whenever $\|\chi^q - \xi_\iota\|_2 < M$.
   - Formalized with $0 \le \delta_\iota^q$ restored in `clusteringBigMFeasible`, `clusteringBlockFeasible`, `clusteringBigMOptVal_eq_origOptVal`, `clusteringBlockOptVal_eq_origOptVal`, and `clusteringBlock_blockPrimalOptVal_eq`, together with the literal-statement counterexample `erratum_clustering_unconstrained_delta_counterexample` ($\xi = (0, 0, 1)$, $M = 1$, $Q = 2$, achieving objective $-1 < 0$) in `Papers/arxiv_2410_21467/Illustrations.lean`.

## Source & Attribution

- **Title**: *Generator Subadditive Functions for Mixed-Integer Programs*
- **Author(s)**: Gustavo Ivan Angulo Olivares, Burak Kocuk, Diego Moran Ramirez
- **Copyright**: Copyright © 2024 Gustavo Ivan Angulo Olivares, Burak Kocuk, Diego Moran Ramirez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.21467 (`arXiv:2410.21467v2`); DOI: https://doi.org/10.1007/s11590-025-02211-7; Springer Mathematics Journals (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of *Generator Subadditive Functions for Mixed-Integer Programs* (`arXiv:2410.21467`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and `PaperLib` conic/subadditive foundations (`ProperCone`, `Subadditive`, `secondOrderCone`).

### Formalized Results

1. **Core Definitions (`Papers/arxiv_2410_21467/Defs.lean`)**:
   - Equality-constrained mixed-integer programs (`eq:genX_MIP`) over additive submonoids $\mathcal{M} \subseteq \mathbb{Z}^{n_1} \times \mathbb{R}^{n_2}$, right-hand side sets $\Omega$ and $\Omega^\le$, slices $\mathcal{M}^\le(\omega)$, and Lagrangian relaxations $\mathcal{L}(\alpha)$ (`eq:genX_MIP_lagrange`).
   - Generator subadditive functions $F_\alpha : \Omega^\le \to \mathbb{R} \cup \{-\infty\}$ (`eq:generator`), subadditive functions $\mathcal{F}_{\mathcal{D}}$, upper directional derivatives $\bar{f}$, integral generating sets $\mathcal{I}(\mathcal{M})$, the subadditive dual (`eq:dual_genX_MIP`), conic inequalities $\succeq_K$, and $K$-nondecreasing functions.
2. **Weak Lagrangian Duality & Convex-Hull Sections (`Papers/arxiv_2410_21467/LagrangianConvexHull.lean`)**:
   - Weak Lagrangian duality (`eq:LagrangianWeakDuality`) and Geoffrion equivalence (`GeoffrionsTheoremHolds`).
   - Face-integer-hull identities (`lemFintegerhull`), linear minimization invariance over convexified slices (`thm:opt_convX_equals_X`), the exact Lagrangian–generator identity (`eq:generator`), and weak generator duality (`eq:GenSadWeakDuality`).
3. **Subadditive Duality & Strong Generator Duality (`Papers/arxiv_2410_21467/LagrangianAndGenerators.lean`)**:
   - Invariance of subadditive dual feasibility across integral generating sets (`lem:IntGenSet-indifferent`), weak subadditive duality (`prop:weakDual`), and value-function optimality on $\Omega$.
   - Dual feasibility of well-defined generator subadditive functions (`prop:generator`) and strong duality via generator subadditive functions (`thm:strong+generator`) assuming a strong conic representation dual.
4. **Rational Linear MIP Subadditive Duality (`Papers/arxiv_2410_21467/LinearMIPDuality.lean`)**:
   - Subadditive dual for equality-constrained linear MIPs (`eq:subadditiveDualLinear`) and weak duality.
   - Strong subadditive duality (`prop:strongSubadditiveLinear`, proved under standard Lean axioms via Meyer's theorem and LP duality), optimal generator subadditive functions (`prop:generatorLinear`), and active-variable reduced generator representation (`prop:generatorLinear-withE`).
5. **Conic Mixed-Integer Duality & Product-Cone Equivalence (`Papers/arxiv_2410_21467/ConicSubadditiveDuality.lean`)**:
   - Equality-form reduction for conic MIP strong subadditive duality (`prop:strongDual`) and complementary slackness (`cor:complSlack`), via the inequality-form conic MIP subadditive duality theorem proved in `PaperLib.Optimization.Conic.SubadditiveDuality`.
   - Upper directional derivative bounds (`g_bar_ineq`), cone inequality equivalence (`lem:f iff f-bar`), and product-cone subadditive dual equivalence (`prop:Dual equivalence`) for $\mathcal{M} = (K_1 \cap \mathbb{Z}^{n_1}) \times K_2$.
6. **Block Structure & $(R, G)$-Finitely Generated Conic Duals (`Papers/arxiv_2410_21467/BlockAndOrbitDuality.lean`)**:
   - Block-structured generator reduction (`prop:generatorLinear-withE-block`) in both supremum and maximum-attainment forms.
   - Pure-integer $(R, G)$-finitely generated conic monoid action and subadditive dual equivalence (`eq:dualGeneric_(R,G)fg`).
7. **Numerical Lorentz-Cone Illustration (`Papers/arxiv_2410_21467/NumericalIllustration.lean`)**:
   - Second-order cone numerical example (`eq:illustrationConicMIP`, `eq:genFunction`): unique optimal solution $(1, 1, 0)$, $\Omega = \{0\} \cup [3, 5] \cup [6, \infty)$, $\Omega^\le = \mathbb{R}_+$, continuous dual feasibility, unit-disk generation, exact integer hull at $b = 5$, and closed-form evaluation of $F_{10445}$ and its relaxation $F'_{10445}$ across all five regimes (`0`, `(0, 3)`, `[3, ω₀]`, `[ω₀, 6)`, and `[6, ∞)`).
8. **Structural Illustrations & Clustering Reformulation (`Papers/arxiv_2410_21467/Illustrations.lean`)**:
   - Disjunctive conic hull representation for conic mixed-integer sets with finitely many integer fibers (`sec:finitely_many_fibers`, `eq:conv_equals_union`).
   - Packing conic set boundedness characterization (`prop:boundedPacking`).
   - Objective and feasibility equivalence for the Euclidean clustering big-$M$ and block-conic-MIP reformulations (`eq:reformulation`, `eq:rereformulation`), including explicit block matrix instantiation inside `BlockAndOrbitDuality`.
