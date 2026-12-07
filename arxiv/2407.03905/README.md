# Formalization of `arXiv:2407.03905v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical models, moment closures, conservation laws, bifurcations, steady-state length distributions, size-dependent critical clearances, dynamic aging-and-damage clearance monotonicity, weighted connectome graph-Laplacian transport, and therapeutic clearance/dosing results from Georgia S. Brennan and Alain Goriely, *A network aggregation model for the dynamics and treatment of neurodegenerative diseases at the brain scale* (`arXiv:2407.03905v1`).

## Source & Attribution

- **Title**: *A network aggregation model for the dynamics and treatment of neurodegenerative diseases at the brain scale*
- **Author(s)**: Georgia S. Brennan, Alain Goriely
- **Copyright**: Copyright © 2024 Georgia S. Brennan, Alain Goriely (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03905 (`arXiv:2407.03905v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations reside inside `namespace Papers.arxiv_2407_03905`, compile with zero `sorry`s, and are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture axioms.
- **Computational/empirical figures outside deductive scope**: Numerical ODE trajectories, empirical parameter sweeps, contour plots of `M_max`, structural brain connectome simulations, and time-series visualizations (Figures 3–18 of the source manuscript; Figures 1–2 are schematic cascade diagrams) are empirical/numerical and not formalized as numerical simulations; all analytical equations, stability thresholds, bifurcation structures, and monotonicity mechanisms underlying them are formalized deductively.
- **Printed formula repairs**: Several displayed formulas in `arXiv:2407.03905v1` contain algebraic, factor, or indexing discrepancies (for instance, omitted `m^2` in `\eqref{PP1}`–`\eqref{m}`, omitted `+ 2 k_n m_0^2` in `\eqref{M}`, linear-vs-quadratic saturation in `\eqref{eq:fp_agg2}`, missing `k_2 m_0^2` in the linearized eigenvalue `\nu_1`, factor-of-`2` misplacement in `\eqref{eq:Lcrit}`, rational approximations printed as exact critical clearances for `i λ_0` and `λ_0 / i`, omitted Kronecker delta in the printed graph Laplacian, node-indexed diffusivity `\rho_j` in `\eqref{eq:brainwide_M}`, and off-by-one summation indices in Section 4.1). In every case the formalization proves the sound analytical version, verifies standard-axiom counterexamples to the misprinted formulas in [`ErrataCounterexamples.lean`](Papers/arxiv_2407_03905/ErrataCounterexamples.lean), and records each discrepancy in [Formalization Notes](#formalization-notes).

## Module Overview

Entry module: [`Papers/arxiv_2407_03905.lean`](Papers/arxiv_2407_03905/).

| Module | Source Section | Contents |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2407_03905/Defs.lean) | Sections 2–4 | Saturation functions `satFactor`/`linearSatFactor`, moments `aggNumber`/`aggMass`, ODE predicates (`IsVitroMicroSol`, `IsVivoLocalSol`, `IsVivoMomentSol`, `IsDynamicClearanceSol`, `IsNetworkAggregationSol`), steady-state profiles `steadyProfile`/`steadyMassFactor`, `connectomeLaplacian`, `intervalClearance`, `drugClearanceProfile` |
| [`Microscopic.lean`](Papers/arxiv_2407_03905/Microscopic.lean) | Section 2.1 | Microscopic moment closure (`vitro_moment_closure`), monomer-aggregate mass conservation (`vitro_mass_conservation`), exact `2×2` linearized ODE solution (`vitroLinear_explicit_sol`, `vitroLinear_sol_unique`), analytical halftime `tauLin` and `tauLinApprox` scaling/comparisons |
| [`LocalClearance.lean`](Papers/arxiv_2407_03905/LocalClearance.lean) | Section 2.2 (Part 1) | Size-independent local moment closure (`vivo_moment_closure_general`, `vivo_moment_closure`), quadratic-saturation equilibria (`vivoMoment_equilibria_iff`), linear-saturation consistency of `\eqref{eq:fp_agg2}` (`paperAggEq_solves_linearSat`), Jacobian eigenvalues and transcritical exchange at `critClearance` (`vivoMoment_trivial_stability`), `(C1)`–`(C3)` characterization (`vivo_steady_state_iff`), constant clearance |
| [`SizeDependent.lean`](Papers/arxiv_2407_03905/SizeDependent.lean) | Sections 2.2 (Part 2) & 2.3 | Existence/uniqueness and monotonicity of `linearCritClearance` (`λ_i = i λ_0`) and exact quadratic root `invCritClearance` (`λ_i = λ_0 / i`), exact telescoping `steadyMassFactor`, first-order asymptotic slope `6`, dynamic clearance monotonicity/equilibria/moment closure/`Tendsto` to basal `μ_i` |
| [`NetworkTransport.lean`](Papers/arxiv_2407_03905/NetworkTransport.lean) | Sections 2.4 & 3 | Out-Laplacian and `SimpleGraph.WeightedGraph` spectral bridge, network mass conservation, homogeneous reduction, network moment closure under size-independent `ρ_0`, aducanumab kinetic inhibition (`critClearance_drug_lt`, `aducanumab_therapeutic_window`) and enhanced clearance |
| [`TherapeuticStrategies.lean`](Papers/arxiv_2407_03905/TherapeuticStrategies.lean) | Sections 4.1 & 4.2 | Repaired interval-clearance moment closure (`intervalClearance_moment_closure`), exact steady-state mass (`intervalSteadyMass`) and shift monotonicity (`intervalClearance_steadyMass_lt_shift`), geometric closed form (`geomWeightedSum_closedForm`), leading-order interval comparisons, periodic dosing integrals and `B → 0⁺` constant-supply limit |
| [`Witnesses.lean`](Papers/arxiv_2407_03905/Witnesses.lean) | Sections 2.1–2.4 | Joint non-vacuity witnesses for `IsVitroMicroSol`, `IsVivoLocalSol` (steady and decaying), stationary `IsDynamicClearanceSol`, and `IsNetworkAggregationSol` on `weightedK2` (homogeneous steady and non-stationary diffusing pure-transport) |
| [`DynamicWitness.lean`](Papers/arxiv_2407_03905/DynamicWitness.lean) | Section 2.3 | Non-stationary global dynamic-clearance witness (`exists_dynamicClearanceSol_decreasing_witness`) built via Banach contraction and compact forward trapping |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2407_03905/ErrataCounterexamples.lean) | Sections 2.1–4.1 | Formal standard-axiom counterexamples to printed formula discrepancies |

## Reused Mathematical Foundations

- `PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus` (`WeightedGraph.formalLaplacian`, `Matrix.outLaplacian`, constant-vector and row/column balance lemmas)
- `PaperLib.Combinatorics.WeightedLaplacian.AlgebraicConnectivity` (`SimpleGraph.WeightedGraph`, `weightedK2`, spectral diagonalization and kernel characterization)
- `PaperLib.Analysis.ODE.AutonomousFlow` (`ODE.le_of_hasDerivWithinAt_nonpos_of_gt`, `ODE.existsUnique_globalForward_of_compactTrapping`)

## Formalization Notes

This section records typographical, algebraic, and indexing discrepancies observed in Georgia S. Brennan and Alain Goriely, *A network aggregation model for the dynamics and treatment of neurodegenerative diseases at the brain scale* (`arXiv:2407.03905v1`, `drug_model_paper.tex`), together with the repaired statements and formal standard-axiom counterexamples verified in [`ErrataCounterexamples.lean`](Papers/arxiv_2407_03905/ErrataCounterexamples.lean).

1. **Omitted $m^2$ factor in microscopic moment equations (`\eqref{PP1}`–`\eqref{m}`, `drug_model_paper.tex:211-220`, `arXiv:2407.03905v1`)**:
   The microscopic master equations `\eqref{eq:vitro1}` include $m^2$ in the secondary nucleation rate $k_2 \sigma(m) m^2 M$ of $\mathrm{d}p_2/\mathrm{d}t$, matching the subsequent linearization `\eqref{M1}` (`a = k_2 m_0^2 K_m / (K_m + m_0^2)` at `drug_model_paper.tex:239`), whereas `\eqref{PP1}`–`\eqref{m}` print $k_2 \sigma(m) M$ without $m^2$.
   - *Counterexamples*: `Papers.arxiv_2407_03905.vitroMomentPrinted_counterexample` and `Papers.arxiv_2407_03905.vitroMomentPrinted_fails_of_ne_one` (`ErrataCounterexamples.lean`).
   - *Formalized version*: `IsVitroMomentSol` (`Defs.lean`) and `vitro_moment_closure` (`Microscopic.lean`) retain the `m t ^ 2` factor.

2. **Duplicated $t$ factor in the linearized asymptotic exponential (`drug_model_paper.tex:242-245`, `arXiv:2407.03905v1`)**:
   Displayed Equation `(8)` prints `e^{t(a+\sqrt{ab}) t}` with a duplicated time variable `t`, whereas `\eqref{M1}` and `\eqref{taulin}` (`drug_model_paper.tex:249`) use the single-power exponential growth rate $a + \sqrt{ab}$.
   - *Formalized version*: `vitroLinearDomM` and `vitroLinear_dom_asymptotic` (`Microscopic.lean`) use `Real.exp ((a + Real.sqrt (a * b)) * t)`.

3. **Linear-vs-quadratic saturation mismatch in `\eqref{eq:fp_agg2}` (`drug_model_paper.tex:283, 304-309`, `arXiv:2407.03905v1`)**:
   System `\eqref{eqn:moments}` uses quadratic saturation $\sigma(M) = K_M / (K_M + M^2)$, while the printed equilibrium `\eqref{eq:fp_agg2}` solves the corresponding steady-state equations with linear saturation $\sigma(M) = K_M / (K_M + M)$.
   - *Counterexample*: `Papers.arxiv_2407_03905.paperAggEq_not_quadratic_eq` (`ErrataCounterexamples.lean`).
   - *Formalized version*: `paperAggEq_solves_linearSat` verifies `\eqref{eq:fp_agg2}` under `linearSatFactor`, while `vivoMoment_equilibria_iff`, `vivoAggMassEq`, and `vivoAggNumEq` (`Defs.lean`, `LocalClearance.lean`) give the exact equilibria under quadratic `satFactor`.

4. **Missing $k_2 m_0^2$ term in the printed linearized eigenvalue (`drug_model_paper.tex:327`, `arXiv:2407.03905v1`)**:
   Line 327 prints $\nu_1 = \sqrt{2 k_+ m_0} - \lambda$ as the leading eigenvalue of the zero-equilibrium linearization of `\eqref{eq:vivo4M}`, omitting $k_2 m_0^2$; the actual largest eigenvalue is $k_2 m_0^2 + \sqrt{k_2 m_0^3 (k_2 m_0 + 2 k_+)} - \lambda = \lambda_{\mathrm{crit}} - \lambda$.
   - *Counterexamples*: `Papers.arxiv_2407_03905.printed_linear_eigenvalue_ne_zero` and `Papers.arxiv_2407_03905.printed_linear_eigenvalue_false` (`ErrataCounterexamples.lean`).
   - *Formalized version*: `vivoMoment_jacobian_eigenvalues` and `vivoMoment_trivial_stability` (`LocalClearance.lean`).

5. **Summation start index and rescaled/typographical symbols in `\eqref{Mfp}` and $p_2^*$ (`drug_model_paper.tex:358, 363-364, 679-680`, `arXiv:2407.03905v1`)**:
   Equation `\eqref{Mfp}` prints $\sum_{k=1}^\infty k \Delta_k p_2^*$ starting at $k=1$, while line 360 defines $\Delta = \sum_{k=2}^\infty k \Delta_k$ starting at $k=2$. In addition, lines 363–364 and 679–680 substitute the rescaled Table 1 value $K_M = 2.3 \times 10^{-5}$ ($\sqrt{2.3 \times 10^{-5}} = \sqrt{23}/1000$) directly as a literal constant and print $k_p$ for $k_+$.
   - *Formalized version*: `aggMass` (`Defs.lean`) sums over $i \ge 2$, and `vivo_steady_state_iff` (`LocalClearance.lean`) keeps general symbolic parameters $K_M > 0$ and $k_+ > 0$.

6. **Misplaced factor of $2$ inside the square root of `\eqref{eq:Lcrit}` (`drug_model_paper.tex:384`, `arXiv:2407.03905v1`)**:
   Equation `\eqref{eq:Lcrit}` prints $\lambda_{\mathrm{crit}} = k_2 m_0^2 + \sqrt{2 k_2 m_0^3 (k_2 m_0 + k_+)}$ instead of `\eqref{eq:agg_crit_cl}`, $k_2 m_0^2 + \sqrt{k_2 m_0^3 (k_2 m_0 + 2 k_+)}$. For all $k_2, m_0 > 0$ and $k_+ \ge 0$, the printed expression strictly exceeds `critClearance` and violates steady-state existence condition `SteadyCond3`.
   - *Counterexamples*: `Papers.arxiv_2407_03905.printedLcrit_gt_critClearance` and `Papers.arxiv_2407_03905.printedLcrit_not_steadyCond3` (`ErrataCounterexamples.lean`).
   - *Formalized version*: `critClearance` (`Defs.lean`) and `constClearance_steadyCond3_iff` (`LocalClearance.lean`).

7. **Rational formula printed for linearly increasing critical clearance $\lambda_i = i \lambda_0$ (`drug_model_paper.tex:405`, `arXiv:2407.03905v1`)**:
   Line 405 prints $\lambda_{0,\mathrm{crit}} = (k_+ k_2 m_0^3 - 1) / (k_+ m_0 - k_2 m_0^2)$, whereas the exact steady-state threshold solving `(C1)`–`(C3)` is the unique positive root `linearCritClearance` of $k_2 m_0^2 \Delta(\lambda_0) = 2 \lambda_0 + 2 k_+ m_0$.
   - *Counterexample*: `Papers.arxiv_2407_03905.printedLinearCrit_counterexample` (`ErrataCounterexamples.lean`, exhibiting parameter choices where the printed formula is negative, strictly smaller than `linearCritClearance`, strictly larger than `linearCritClearance`, or coincides at unit parameters).
   - *Formalized version*: `existsUnique_linearClearance_crit` and `linearCritClearance_spec` (`SizeDependent.lean`).

8. **Rational approximation in `\eqref{eq:lcrit_decreasing_cl}` for inverse-size critical clearance $\lambda_i = \lambda_0 / i$ (`drug_model_paper.tex:412`, `arXiv:2407.03905v1`)**:
   Equation `\eqref{eq:lcrit_decreasing_cl}` prints $2 a (a + 4 k_2 m_0^2) / (a + k_2 m_0^2)$ where $a = 2 k_+ m_0$, which is a rational first-order approximation as $k_2 \to 0^+$ rather than the exact root of the quadratic threshold equation from `steadyMassFactor`. Using $\varepsilon = k_2 m_0^2 / a$, the printed formula overestimates `invCritClearance` and violates `SteadyCond3` when $5 \varepsilon < 1$, and underestimates `invCritClearance` when $1 < 5 \varepsilon$.
   - *Counterexamples*: `Papers.arxiv_2407_03905.printedInvCrit_quad_identity` and `Papers.arxiv_2407_03905.printedInvCrit_vs_invCritClearance` (`ErrataCounterexamples.lean`).
   - *Formalized version*: `invCritClearance`, `invClearance_cond2_and_cond3_iff`, and `invCritClearance_firstOrder_tendsto` (`SizeDependent.lean`).

9. **Omitted Kronecker delta in the graph Laplacian (`drug_model_paper.tex:474`, `arXiv:2407.03905v1`)**:
   Line 474 prints $L_{ij} = -A_{ij} + \sum_{j=1}^V A_{ij}$, omitting $\delta_{ij}$ on the degree sum (and reusing dummy index $j$). Without $\delta_{ij}$, the matrix annihilates neither constant vectors nor column sums.
   - *Counterexample*: `Papers.arxiv_2407_03905.printedLaplacian_counterexample` (`ErrataCounterexamples.lean`).
   - *Formalized version*: `connectomeLaplacian` (`Defs.lean`) includes the diagonal Kronecker delta and matches `Matrix.outLaplacian` (`NetworkTransport.lean`).

10. **Node-indexed diffusivity $\rho_j$ and unstated size-independence in `\eqref{eq:brainwide_M}`–`\eqref{Mj}` (`drug_model_paper.tex:507-518`, `arXiv:2407.03905v1`)**:
    In `\eqref{super_general_system}`, the diffusivity $\rho_i$ depends on aggregate size $i$, whereas the moment equations `\eqref{eq:brainwide_M}`–`\eqref{Mj}` print a node-indexed scalar factor $-\rho_j \sum_k L_{jk} M_k$. Moment closure of the transport operator requires size-independent diffusivity $\rho_i = \rho_0$. (Additionally, `\eqref{eq:ics}` at `drug_model_paper.tex:498` prints $m_i(0)$ instead of $m_j(0)$.)
    - *Counterexample*: `Papers.arxiv_2407_03905.networkMomentClosure_counterexample` (`ErrataCounterexamples.lean`).
    - *Formalized version*: `network_moment_closure` (`NetworkTransport.lean`) under uniform `ρ_0`.

11. **Figure 12 caption numerical critical clearances (`drug_model_paper.tex:590`, `arXiv:2407.03905v1`)**:
    The caption to Figure 12 (`fig:toxic_equi`, `drug_model_paper.tex:587-594`) lists $\lambda_{\mathrm{crit}} = 12750$ and $\tilde{\lambda}_{\mathrm{crit}} = 8750$ under `\eqref{eq:agg_crit_cl}` with Table 1 parameters (`drug_model_paper.tex:193-203`) and $\tilde{k}_2 = 0.5 k_2$, whereas Figure 5 (`fig:constant_cl_L0var`, `drug_model_paper.tex:319-324`) and `\eqref{eq:agg_crit_cl}` give $\lambda_{\mathrm{crit}} \approx 12705.36$ (printed as `12705`) and $\tilde{\lambda}_{\mathrm{crit}} \approx 8534.01$.

12. **Summation index shift in `\eqref{eq:vivo4Minterval}` (`drug_model_paper.tex:636-645`, `arXiv:2407.03905v1`)**:
    Equation `\eqref{eq:cl_interval}` (`drug_model_paper.tex:625`) applies enhanced clearance $\lambda_{\mathrm{drug}}$ on $n_0 \le i \le n_1$, while `\eqref{eq:vivo4Minterval}` sums over $n_1 \le i \le n_2$.
    - *Counterexample*: `Papers.arxiv_2407_03905.intervalMomentPrinted_counterexample` (`ErrataCounterexamples.lean`).
    - *Formalized version*: `intervalClearance_moment_closure` (`TherapeuticStrategies.lean`) sums over `Finset.Icc n0 n1`.

13. **Off-by-one boundary index and unstated regime condition in geometric interval targeting (`drug_model_paper.tex:675, 684-710`, `arXiv:2407.03905v1`)**:
    - The displayed geometric interval identity at `drug_model_paper.tex:687-689` prints the upper endpoint of $\sum_{k=n_1}^{n_2} k (a/(a+\lambda))^k$ with index $n_2$ rather than $n_2 + 1$; counterexample `Papers.arxiv_2407_03905.printedIntervalFormula_offByOne_counterexample`, exact formula `geomWeightedSum_closedForm` (`TherapeuticStrategies.lean`).
    - The inequality comparing equal-width intervals `∑_{k=n_1}^{n_2} k \Delta_k > ∑_{k=n_3}^{n_4} k \Delta_k` does not hold unconditionally for all parameters when $a / \lambda$ is large (`Papers.arxiv_2407_03905.geomIntervalRemoval_counterexample`); it holds under explicit small-ratio / monotonic-weight conditions (`geomIntervalRemoval_strictAnti` and `leadingOrderInterval_strictAnti_explicit` in `TherapeuticStrategies.lean`).

14. **Omitted $+ 2 k_n m_0^2$ primary-nucleation mass source in `\eqref{M}` (`drug_model_paper.tex:297`, `arXiv:2407.03905v1`)**:
    In the size-independent local moment system `\eqref{eq:vivo4M}`, equation `\eqref{P}` (`drug_model_paper.tex:294`) retains the primary-nucleation dimer source $+ k_n m_0^2$, whereas `\eqref{M}` (`drug_model_paper.tex:297`) omits the corresponding dimer mass source $+ 2 k_n m_0^2$ that arises from summing $i \, \mathrm{d}p_i/\mathrm{d}t$ in `\eqref{eq:vivo4}` (and is present in the subsequent moment systems `\eqref{eq:vivo6}`, `\eqref{Mj}`, and `\eqref{eq:vivo4Minterval}`). While both agree under the Section 2.2 assumption $k_n = 0$, they disagree whenever $k_n \ne 0$ and $m_0 \ne 0$.
    - *Counterexample*: `Papers.arxiv_2407_03905.vivoMomentPrinted_counterexample` (`ErrataCounterexamples.lean`).
    - *Formalized version*: `IsVivoMomentSol` (`Defs.lean`) and `vivo_moment_closure` (`LocalClearance.lean`) include $+ 2 k_n m_0^2$ for arbitrary $k_n \in \mathbb{R}$.
