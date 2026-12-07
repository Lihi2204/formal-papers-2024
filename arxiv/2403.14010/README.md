# When are Lossy Energy Storage Optimization Models Convex?

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Feras Al Taha and Eilyan Bitar, *"When are Lossy Energy Storage Optimization Models Convex?"* (`arXiv:2403.14010v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All theorems in Feras Al Taha and Eilyan Bitar, *"When are Lossy Energy Storage Optimization Models Convex?"* (`arXiv:2403.14010v2`), hold as stated. The following minor notational and standing-hypothesis conventions were made explicit during formalization:

1. **Zero-indexed horizon (`Formulation.tex`, Eqs. `(1)`–`(5)`; `Reformulation.tex`, Eqs. `(6)`–`(8)`)**:
   - In the source text, power variables $u_t, \underline{u}_t, \overline{u}_t$ are indexed by $t \in \{0, \dots, T-1\}$ while energy variables $x_t, \underline{x}_t, \overline{x}_t$ are indexed by $t \in \{1, \dots, T\}$. In Lean, both profiles are represented on `Fin T`, so coordinate $k : \mathrm{Fin}\ T$ corresponds to power stage $t = k$ and energy stage $t = k + 1$.

2. **Explicit standing parameter hypotheses (`Reformulation.tex`, Theorems `lem:phi`, `thm:xset`, and `thm:cvx_cond`)**:
   - Section II introduces the standing storage parameter assumptions $\Delta > 0$, $\eta^c \in (0, 1]$, $\eta^d \in (0, 1]$, $\lambda \in (0, 1]$, and $\underline{u}, \overline{u}, \underline{x}, \overline{x} \succeq 0$. While Theorems 1–3 in Section III omit repeating these bounds in their local theorem statements, the Lean statements include the exact parameter hypotheses needed for each conclusion (for instance, $\Delta \ne 0$ for invertibility of $A$, and $0 < \eta^c, 0 < \eta^d, \eta^d \le 1/\eta^c$ for convexity of $\phi^{-1}$ and $c \circ \phi^{-1}$).

3. **Multi-period completion of Theorem 3 (`Reformulation.tex`, `thm:cvx_cond`)**:
   - The proof of Theorem 3 in `Reformulation.tex` presents the two-case inequality for $T = 1$ and notes that $T > 1$ follows coordinate-wise. The Lean proof formalizes the full multi-period argument for every $T \in \mathbb{N}$ via finite induction over coordinates in `Fin T`.

4. **Horizon $T = 0$ convention for peak shaving (`Reformulation.tex`, Table I(a))**:
   - The peak shaving objective $\max_{t \in \{0, \dots, T-1\}} |u_t + \ell_t|$ implicitly assumes $T \ge 1$ so the index set is nonempty. In `peakShavingCost`, the degenerate case $T = 0$ is defined to be $0$, preserving convexity and coordinate-wise monotonicity for all $T \in \mathbb{N}$.

## Source & Attribution

- **Title**: *When are Lossy Energy Storage Optimization Models Convex?*
- **Author(s)**: Feras Al Taha, Eilyan Bitar
- **Copyright**: Copyright © 2024 Feras Al Taha, Eilyan Bitar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14010 (`arXiv:2403.14010v2`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, equations, theorems, optimization equivalences, and benchmark examples in the compiled preprint (`arXiv:2403.14010v2`), isolated inside `namespace Papers.arxiv_2403_14010` and exported via `Papers/arxiv-2403.14010.lean` under standard Lean axioms:

1. **Discrete-Time Lossy Storage Dynamics (`Defs.lean`, `Dynamics.lean`)**:
   - Element-wise positive and negative parts $x^+ = \max\{0, x\}$ and $x^- = \min\{0, x\}$, recursive state-of-charge trajectory $x_{t+1} = \lambda x_t + \Delta(\eta^c u_t^+ + (1/\eta^d) u_t^-)$ (Eq. 1), lower-triangular accumulation matrix $A$, subdiagonal shift matrix $L$, explicit inverse $A^{-1} = \frac{1}{\Delta}(I - \lambda L)$ (Eq. 3), and closed-form power-to-energy mapping $\phi(u) = A(\eta^c u^+ + (1/\eta^d) u^-) + b$ (Eq. 2).
   - **Theorem 1 (`lem:phi`, Eq. 6)**: Concavity of $\phi$ on $\mathbb{R}^T$ (`concaveOn_powerToEnergy`), explicit piecewise-affine inverse $\phi^{-1}(x) = \frac{1}{\eta^c}(A^{-1}(x - b))^+ + \eta^d(A^{-1}(x - b))^-$ bundled as a bijection `powerEnergyEquiv : (Fin T → ℝ) ≃ (Fin T → ℝ)`, and convexity of $\phi^{-1}$ on $\mathbb{R}^T$ (`convexOn_energyToPower`).
   - **Section II convexity cases & Figure 1**: Convexity of $\mathbb{U}$ in the lossless ($\eta^c = \eta^d = 1$), charging-only ($u \ge 0$), and discharging-only ($u \le 0$) regimes, together with a formal proof that $\mathbb{U}$ is nonconvex for the two-period example of Figure 1 (`not_convex_feasiblePowerSet_fig1`).

2. **Polyhedral Structure & Equivalent Reformulation (`PolytopeReformulation.lean`)**:
   - **Theorem 2 (`thm:xset`, Eq. 8)**: Exact equivalence between the feasible energy profile set $\mathbb{X} = \{x \mid -\underline{u} \le \phi^{-1}(x) \le \overline{u},\ \underline{x} \le x \le \overline{x}\}$ (Eq. 7) and the half-space system $\{x \mid -(1/\eta^d)\underline{u} \le A^{-1}(x - b) \le \eta^c \overline{u},\ \underline{x} \le x \le \overline{x}\}$ (`feasibleEnergySet_eq_halfspaceEnergySet`), establishing that $\mathbb{X}$ is a convex polyhedron (`TauCeti.IsConvexPolyhedron`), convex (`Convex ℝ`), compact (`IsCompact`), and a convex polytope (`Convex.IsPolytope`, and `Convex.IsCompactPolyhedron` when nonempty).
   - **Optimization Equivalence (Eq. 4 & Eq. 9)**: Restricted bijection `feasiblePowerEnergyEquiv : feasiblePowerSet ... ≃ feasibleEnergySet ...`, equality of optimal values (`sInf_image_feasiblePowerSet_eq`), and exact correspondence of global minimizers (`isMinOn_feasiblePowerSet_iff`, `isMinOn_feasibleEnergySet_iff`).

3. **Sufficient Convexity Conditions & Benchmark Applications (`ConvexityConditions.lean`)**:
   - **Definition 1 & Theorem 3 (`thm:cvx_cond`)**: Coordinate-wise monotonicity on a subset (`CoordinateWiseMonotoneOn`) and proof for arbitrary horizon $T \in \mathbb{N}$ that if $c : \mathbb{R}^T \to \mathbb{R}$ is convex and coordinate-wise nondecreasing on $[0, \infty)$, then $c \circ \phi^{-1}$ is convex on $\mathbb{R}^T$ (`convexOn_comp_energyToPower`).
   - **Table I & Section III-A Examples (a)–(e)**: Convexity of $c \circ \phi^{-1}$ for peak shaving ($\ell \ge 0$), load balancing ($\ell \ge 0$), power regulation ($r \le 0$), and energy arbitrage under both $p_t^{\mathrm{buy}} \ge \max\{0, p_t^{\mathrm{sell}}\}$ and the weaker condition $(1/\eta^c) p_t^{\mathrm{buy}} \ge \eta^d p_t^{\mathrm{sell}}$; non-necessity counterexample showing an energy arbitrage cost where $c \circ \phi^{-1}$ is convex even though $c$ is not coordinate-wise nondecreasing on $[0, \infty)$; and nonconvexity counterexample for power smoothing.

## Statement-to-Declaration Map

| Source Item | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Notation ($x^+, x^-$) | `vecPosPart`, `vecNegPart` | `Papers/arxiv-2403.14010/Defs.lean` |
| Eq. (1) (`eq:dyn`) | `stateTrajectory`, `stateTrajectory_succ_eq_powerToEnergy` | `Defs.lean`, `Dynamics.lean` |
| Eq. (2) (`eq:phi_map`) | `storageMatrix`, `storageOffset`, `powerToEnergy` | `Papers/arxiv-2403.14010/Defs.lean` |
| Eq. (3) (matrix inverse) | `lowerShiftMatrix`, `storageMatrixInv`, `storageMatrix_mul_inv`, `storageMatrixInv_mul_self`, `inv_storageMatrix` | `Defs.lean`, `Dynamics.lean` |
| Eq. (4)–(5) (`eq:opt`, `eq:uset`) | `feasiblePowerSet`, `convex_feasiblePowerSet_of_lossless`, `convex_feasiblePowerSet_nonneg`, `convex_feasiblePowerSet_nonpos` | `Defs.lean`, `Dynamics.lean` |
| Figure 1 (`fig:feas_set`) | `not_convex_feasiblePowerSet_fig1`, `isCompactPolyhedron_feasibleEnergySet_fig1` | `Dynamics.lean`, `PolytopeReformulation.lean` |
| Theorem 1 (`lem:phi`, Eq. 6) | `concaveOn_powerToEnergy`, `energyToPower`, `energyToPower_left_inv`, `energyToPower_right_inv`, `powerEnergyEquiv`, `convexOn_energyToPower` | `Defs.lean`, `Dynamics.lean` |
| Eq. (7) & Eq. (9) (`eq:xset`, `eq:opt_reform`) | `feasibleEnergySet`, `feasiblePowerEnergyEquiv`, `sInf_image_feasiblePowerSet_eq`, `isMinOn_feasiblePowerSet_iff`, `isMinOn_feasibleEnergySet_iff` | `Defs.lean`, `PolytopeReformulation.lean` |
| Theorem 2 (`thm:xset`, Eq. 8) | `halfspaceEnergySet`, `feasibleEnergySet_eq_halfspaceEnergySet`, `isConvexPolyhedron_feasibleEnergySet`, `convex_feasibleEnergySet`, `isCompact_feasibleEnergySet`, `isCompactPolyhedron_feasibleEnergySet`, `isPolytope_feasibleEnergySet` | `Defs.lean`, `PolytopeReformulation.lean` |
| Definition 1 | `CoordinateWiseMonotoneOn`, `coordinateWiseMonotoneOn_iff_update` | `Papers/arxiv-2403.14010/Defs.lean` |
| Theorem 3 (`thm:cvx_cond`) | `convexOn_comp_powerEfficiencyInv`, `convexOn_comp_energyToPower` | `Papers/arxiv-2403.14010/ConvexityConditions.lean` |
| Table I (a) Peak shaving | `peakShavingCost`, `convexOn_peakShavingCost`, `coordinateWiseMonotoneOn_peakShavingCost`, `convexOn_peakShavingCost_comp_energyToPower` | `Defs.lean`, `ConvexityConditions.lean` |
| Table I (b) Load balancing | `loadBalancingCost`, `convexOn_loadBalancingCost`, `coordinateWiseMonotoneOn_loadBalancingCost`, `convexOn_loadBalancingCost_comp_energyToPower` | `Defs.lean`, `ConvexityConditions.lean` |
| Table I (c) Power regulation | `powerRegulationCost`, `convexOn_powerRegulationCost`, `coordinateWiseMonotoneOn_powerRegulationCost`, `convexOn_powerRegulationCost_comp_energyToPower` | `Defs.lean`, `ConvexityConditions.lean` |
| Table I (d) & Sec. III-A Energy arbitrage | `energyArbitrageCost`, `convexOn_energyArbitrageCost_of_le`, `coordinateWiseMonotoneOn_energyArbitrageCost`, `convexOn_energyArbitrageCost_comp_energyToPower`, `not_coordinateWiseMonotoneOn_energyArbitrageCost_example` | `Defs.lean`, `ConvexityConditions.lean` |
| Table I (e) Power smoothing | `powerSmoothingCost`, `not_convexOn_powerSmoothingCost_comp_energyToPower_example` | `Defs.lean`, `ConvexityConditions.lean` |
