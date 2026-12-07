# Joint Spectrum Partitioning and Power Allocation for Energy Efficient Semi-Integrated Sensing and Communications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Joint Spectrum Partitioning and Power Allocation for Energy Efficient Semi-Integrated Sensing and Communications*
- **Author(s)**: Ammar Mohamed Abouelmaati, Sylvester Aboagye, Hina Tabassum
- **Copyright**: Copyright © 2024 Ammar Mohamed Abouelmaati, Sylvester Aboagye, Hina Tabassum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18187 (`arXiv:2404.18187v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of the analytical results in:

> Ammar Mohamed Abouelmaati, Sylvester Aboagye, and Hina Tabassum,
> *Joint Spectrum Partitioning and Power Allocation for Energy Efficient Semi-Integrated Sensing and Communications*,
> `arXiv:2404.18187v1` (2024).

All definitions, lemmas, and theorems live inside `namespace Papers.arxiv_2404_18187` and build on canonical `Mathlib`, `TauCeti`, and `PaperLib` optimization and convex-analysis infrastructure.

## Modules

- [`Papers.arxiv_2404_18187`](Papers/arxiv_2404_18187/): Top-level umbrella module re-exporting all five modules below.
- [`Papers.arxiv_2404_18187.SystemModel`](Papers/arxiv_2404_18187/SystemModel.lean): System model, one-way communication and two-way radar path-loss laws ($\mathcal{L}_c, \mathcal{L}_r$), cascaded channel power gains, AWGN variance, SNR/SCNR formulas, radar mutual information and communication data rates, aggregate weighted utility $\mathcal{A}$, total power $\mathcal{B}$, energy efficiency $EE$, algebraic reductions to $\mathcal{M}$ and $\mathcal{K}$, and the Section IV 2-clutter `benchmarkNetwork`.
- [`Papers.arxiv_2404_18187.ConcavityAndHessian`](Papers/arxiv_2404_18187/ConcavityAndHessian.lean): Explicit $2 \times 2$ Hessians $H_{\mathcal{M}}$ (Eq. (10)) and $H_{\mathcal{K}}$ (repaired Eq. (11)), negative semidefiniteness, Hessian-based joint concavity of $\mathcal{M}$ via `TauCeti.convexOn_of_hasFDerivAt_gradient` and of $\mathcal{K}$ via `Convex.concaveOn_shannonRatePerspective_Ioi_of_hessian`, counterexample disproof `printedRateHessian_ne_hessianMatrix` for the printed Eq. (11) typo, and joint concavity and continuity on `posOrthant`.
- [`Papers.arxiv_2404_18187.ConvexOptimization`](Papers/arxiv_2404_18187/ConvexOptimization.lean): Standard-form convex formulation of Eq. (9), joint convexity of constraints and objective, local-to-global optimality, compactness of the feasible set and global attainment under positive QoS, power-budget (`Writeup.tex:367`) and QoS-threshold (`Writeup.tex:428`) monotonicity, concrete Section IV Slater witness (`benchmarkNetwork_hasStdSlater`), and Boyd–Vandenberghe KKT characterization.
- [`Papers.arxiv_2404_18187.EnergyEfficiency`](Papers/arxiv_2404_18187/EnergyEfficiency.lean): Fractional energy efficiency problem Eq. (13), uniform positive denominator bounds on `feasibleSet net`, global attainment and budget/QoS monotonicity, non-concavity (`not_concaveOn_energyEfficiency`) and non-convexity (`not_convexOn_energyEfficiency`) of the fractional objective on `posOrthant`, parametric Dinkelbach subproblem Eq. (14), concavity and global attainment of every subproblem, and unconditional `benchmarkNetwork` non-vacuity witnesses.
- [`Papers.arxiv_2404_18187.DinkelbachConvergence`](Papers/arxiv_2404_18187/DinkelbachConvergence.lean): KKT optimality of parametric subproblems Eq. (14), convexity, strict antitonicity, two-sided slope bounds, and Lipschitz continuity of $F(\eta)$, exact Dinkelbach root characterization $F(\eta^\star) = 0$, Algorithm 1 monotonicity, global convergence, Crouzeix–Ferland–Schaible linear convergence rate, finite $\delta$-termination, and unconditional `benchmarkNetwork` trajectory witness (`benchmarkNetwork_exists_isEEAlgorithmSeq_and_opt`).

## Formalization Notes

Three minor, repairable typographical discrepancies in `Writeup.tex` (`arXiv:2404.18187v1`) were identified, documented with explicit Lean witnesses/repairs, and resolved faithfully:

1. **Printed Hessian $H_{\mathcal{K}}$ in Eq. (11) (`Writeup.tex:242-248`, `arXiv:2404.18187v1`)**:
   The printed $2 \times 2$ Hessian matrix for $\mathcal{K}(x, q) = W x \log_2(1 + \frac{d q}{e x})$ omits the overall bandwidth factor $W$ and relabels the communication constants $(d, e)$ as $(a, b)$. We prove `Papers.arxiv_2404_18187.printedRateHessian_ne_hessianMatrix` (and the concrete Section IV witness `Papers.arxiv_2404_18187.printedRateHessian_ne_hessianMatrix_benchmark`) showing that the printed matrix disagrees with `Optimization.hessianMatrix` of $\mathcal{K}$ whenever $W \ne 1$, and formalize the exact repaired Hessian `Papers.arxiv_2404_18187.rateHessian` along with `Papers.arxiv_2404_18187.hessianMatrix_rateFun_eq_rateHessian` and the concavity of $\mathcal{K}$.
2. **Weighted sum objective notation in Eqs. (9) and (12) (`Writeup.tex:201,256`, `arXiv:2404.18187v1`)**:
   Eqs. (9) and (12) write the weighted objective schematically as $\sum_{s=1}^3 \Gamma_s \tau_s \log_2(1 + \gamma_s)$, omitting the bandwidth factor $W$ and using a single symbol $\gamma_2$ for user 2 even though `Writeup.tex:191` defines $I_2 = I_2^d + I_2^u$ with separate SNR $\gamma_2^d$ and SCNR $\gamma_2^u$ (used explicitly in constraints $\mathbf{C}_2$ and $\mathbf{C}_3$). The formalization defines `SemiISaCNetwork.aggregateUtility` consistently as $\Gamma_1 I_1 + \Gamma_2 (I_2^d + I_2^u) + \Gamma_3 I_3$ (`Writeup.tex:189-195`).
3. **Algorithm 1 pseudocode notation (`Writeup.tex:281-286`, `arXiv:2404.18187v1`)**:
   Line 281 prints `$\eta)j = 0, F(\eta) > 0$` (parenthesis typo for $\eta_0 = 0$ and $F(\eta_0) > 0$), line 284 increments $j \leftarrow j + 1$ before evaluating $(P_j, \tau_j)$ and updating $\eta_j$, and line 285 writes $\mathcal{B}(P_j, \tau_j)$ even though Eq. (12) defines $\mathcal{B}(\mathbf{P})$ as a function of $\mathbf{P}$ alone. `Papers.arxiv_2404_18187.IsEEAlgorithmSeq` formalizes the intended Dinkelbach iteration cleanly with $\eta_0 = 0$, $(P_{k+1}, \tau_{k+1})$ solving subproblem Eq. (14) at $\eta_k$, and $\eta_{k+1} = \mathcal{A}(P_{k+1}, \tau_{k+1}) / \mathcal{B}(P_{k+1})$.

Note also that the numerical simulation curves and empirical benchmark comparisons in Section IV (`Writeup.tex:346-428`, Figs. 2–6) are empirical plots rather than proved mathematical theorems; the analytical monotonicity claims with respect to power budget $P_{\max}$ (`Writeup.tex:367`) and minimum QoS thresholds $(R_r, R_c)$ (`Writeup.tex:428`) are proved formally, along with explicit Slater feasibility, attainment, and Dinkelbach convergence witnesses for the Section IV network parameters (`benchmarkNetwork`).
