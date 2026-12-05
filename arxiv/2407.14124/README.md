# Formalization of `arXiv:2407.14124`

Lean 4 formalization of Matias Vistnes, Vijay Venu Vadlamudi, and Oddbjørn Gjerde, *A Fast and Scalable Iterative Solution of a Socio-Economic Security-Constrained Optimal Power Flow with Two-Stage Post-Contingency Control* (`arXiv:2407.14124v1`, 2024).

## Formalization Notes

The following mathematical and notational discrepancies appear in the compiled source preprint Matias Vistnes, Vijay Venu Vadlamudi, and Oddbjørn Gjerde, *A Fast and Scalable Iterative Solution of a Socio-Economic Security-Constrained Optimal Power Flow with Two-Stage Post-Contingency Control*, `arXiv:2407.14124v1` (2024). Each item below is verified by a compiling counterexample on a concrete network satisfying all standing assumptions of the paper, together with the amended formulation proved in `Papers/arxiv_2407_14124/`.

### 1. Scalar Active Power Balance Equation (`arXiv:2407.14124v1`, Eq. (3), Subsection III-A, p. 2)

- **Compiled statement**: Immediately below Eq. (2), where net nodal active power injection is written $\bm{u}_g - (\bm{\overline{h}}_d - \bm{u}_d)$ with nominal demand $\bm{\overline{h}}_d$ and load shedding $\bm{u}_d$, Eq. (3) states
  $$\sum_{g \in \mathcal{G}} u_g - \sum_{d \in \mathcal{D}} u_d = 0,$$
  omitting the nominal demand sum $\sum_{d \in \mathcal{D}} \overline{h}_d$.
- **Counterexample**: In [`literalEq2b_not_solvable_twoBusGrid`](Papers/arxiv_2407_14124/SCOPFFormulation.lean) (`Papers/arxiv_2407_14124/SCOPFFormulation.lean`), on the reference-connected two-bus network `twoBusGrid` with a single generator at bus `0`, a single load at bus `1` of nominal demand `5`, and zero load shedding (`u_d = 0`), literal Eq. (3) forces `u_g = 0`. Total net nodal injection then equals `-5 ≠ 0`, so no DC voltage-angle vector $\bm{\theta}$ solves $\bm{B} \bm{\theta} = \bm{P}$.
- **Formalization**: System-wide power balance requires total generation to equal total served demand:
  $$\sum_{g \in \mathcal{G}} u_g = \sum_{d \in \mathcal{D}} (\overline{h}_d - u_d),$$
  formalized as `IsPowerBalanced` and proved necessary and sufficient for DC power flow solvability on every reference-connected network in [`exists_dcAngles_iff_isPowerBalanced`](Papers/arxiv_2407_14124/SCOPFFormulation.lean).

### 2. Method IV Direct PTDF Row Matrix Product (`arXiv:2407.14124v1`, Eq. (14), Subsection III-B.1, p. 3)

- **Compiled statement**: Eq. (14) defines row $m$ of the post-contingency PTDF matrix $\bm{\varphi}^k \in \mathbb{R}^{B \times (N-1)}$ via
  $$\bm{\varphi}^k[m,:] = \left(\bm{\Phi}^k[m,:] \cdot \bm{\Psi}^k\right)^\mathsf{T},$$
  where $\bm{\Phi}^k \in \mathbb{R}^{B \times (N-1)}$ is the post-contingency branch-to-bus incidence matrix and $\bm{\Psi}^k \in \mathbb{R}^{B \times B}$ is the diagonal branch susceptance matrix. Whenever $B \neq N - 1$, multiplying a $1 \times (N - 1)$ row vector on the right by a $B \times B$ matrix is dimensionally undefined.
- **Counterexample**: In [`triangleGrid_method4_dim_mismatch`](Papers/arxiv_2407_14124/DCPowerFlow.lean) (`Papers/arxiv_2407_14124/DCPowerFlow.lean`), on the connected three-bus triangle grid `triangleGrid`, the number of branches is $B = 3$ while the number of non-reference buses is $N - 1 = 2 \neq 3$.
- **Formalization**: Scaling row $m$ of $\bm{\Phi}^k$ by the $m$-th diagonal branch susceptance $\Psi^k_{m,m}$, equivalently taking row $m$ of the product $\bm{\Psi}^k \bm{\Phi}^k$ (`PowerGrid.method4PTDFRow` in `Papers/arxiv_2407_14124/DCPowerFlow.lean`), yields exact agreement with $\bm{\varphi}^k = \bm{\Psi}^k \bm{\Phi}^k (\bm{H}^k)^{-1} \bm{H}^k$ in [`PowerGrid.method4PTDFRow_eq_contReducedPTDFMatrix_row`](Papers/arxiv_2407_14124/DCPowerFlow.lean).

### 3. Method I Intermediate Vector Scalar Factor (`arXiv:2407.14124v1`, Eqs. (15)–(16), Subsection III-B.2, p. 3)

- **Compiled statement**: For outaging branch $l$ between non-reference buses $i$ and $j$, Eq. (16) defines the intermediate vector
  $$\bm{\delta} = \frac{x_l}{H^0[i,j]}\left(\bm{X}^0[:,i] - \bm{X}^0[:,j]\right),$$
  and Eq. (15) updates pre-contingency angles $\bm{\theta}' = \bm{X}^0 \bm{P}^k$ via $\bm{\theta}^k = \bm{\theta}' + \frac{\theta'_i - \theta'_j}{(H^0[i,j])^{-1} + \delta_i - \delta_j} \bm{\delta}$. When $l$ is the unique non-ground branch between buses $i$ and $j$, $H^0[i,j] = -1/x_l$, so $x_l / H^0[i,j] = -x_l^2$, reversing the sign (and introducing an extraneous factor of $x_l^2$) even at unit reactance $x_l = 1$.
- **Counterexample**: In [`literalEq13Eq14_counterexample_triangleGrid`](Papers/arxiv_2407_14124/RadialSeparation.lean) (`Papers/arxiv_2407_14124/RadialSeparation.lean`), on the unit-reactance triangle grid `triangleGrid 1 1 1` outaging branch `2` (`1 → 2`) under balanced injection `P = ![-1, 1, 0]`, all standing assumptions hold (`IsRefConnected`, `IsPostRefConnected 2`, distinct non-reference endpoints `1 ≠ 2`, $H^0[1,2] = -1 \neq 0$, nonzero literal denominator `-5/3`), yet literal Eqs. (15)–(16) give `3/5` at bus `1` whereas the exact post-contingency voltage angle (`method2Angles` = `method1Angles`) is `1`.
- **Formalization**: Replacing $x_l / H^0[i,j]$ with $-1 / (x_l H^0[i,j]) = -b_l / H^0[i,j]$ (`PowerGrid.repairedEq14Delta`, which equals $1$ whenever $l$ is the unique branch between $i$ and $j$) or formulating the rank-one update directly via `PowerGrid.immlReactanceDenom` (`PowerGrid.method1Angles` in `Papers/arxiv_2407_14124/ShermanMorrisonPTDF.lean`, which also handles reference-bus endpoints and parallel branches) recovers exact agreement with Method II (`PowerGrid.repairedEq13Angles_eq_method1Angles` and `PowerGrid.method1Angles_eq_method2Angles`).

### 4. Method III Streamlined PTDF Row Factors (`arXiv:2407.14124v1`, Eqs. (20)–(21), Subsection III-B.2, p. 3)

- **Compiled statement**: For outaging branch $l = (i,j)$ and monitored branch $m = (p,q)$, Eqs. (20)–(21) write
  $$\bm{\varphi}^k[m,:] = x_m\left(\left(\bm{X}^0[p,:] - \bm{X}^0[q,:]\right) - \alpha\left(\bm{X}^0[i,:] - \bm{X}^0[j,:]\right)\right),$$
  $$\alpha = \frac{X^0[p,i] - X^0[p,j] - X^0[q,i] + X^0[q,j]}{x_l^{-1} + (X^0[i,j] - X^0[i,i]) - (X^0[j,j] - X^0[j,i])}.$$
  Here Eq. (20) multiplies by reactance $x_m$ rather than susceptance $b_m = 1/x_m$, Eq. (21) writes $1/x_l$ instead of $x_l$ in the denominator, and for $m = l$ the outaged row of $\bm{\varphi}^k$ is zero because $\Psi^k_{l,l} = 0$.
- **Counterexample**: In [`literalEq18Eq19_counterexample_triangleGrid`](Papers/arxiv_2407_14124/RadialSeparation.lean) (`Papers/arxiv_2407_14124/RadialSeparation.lean`), on the uniform reactance-`2` triangle grid `triangleGrid 2 2 2` outaging branch `2` (`1 → 2`) and monitoring active branch `0` (`1 → 0`), all standing assumptions hold (`IsRefConnected`, `IsPostRefConnected 2`, nonzero literal denominator `-5/6`), yet literal Eqs. (20)–(21) evaluate at bus `1` to `8/5` whereas the exact post-contingency PTDF entry (`contReducedPTDFMatrix` = `method4PTDFRow` = `method3PTDFRow`) is `1`.
- **Formalization**: Using susceptance $b_m = 1/x_m$ in Eq. (20), reactance $x_l$ in the leading denominator term of Eq. (21), and $0$ for $m = l$ (`PowerGrid.method3Alpha` and `PowerGrid.method3PTDFRow` in `Papers/arxiv_2407_14124/ShermanMorrisonPTDF.lean`) yields exact agreement with Method IV across all branches (`PowerGrid.method3PTDFRow_eq_method4PTDFRow` and `PowerGrid.methods_one_two_three_four_equiv`).

## Source & Attribution

- **Title**: *A Fast and Scalable Iterative Solution of a Socio-Economic Security-Constrained Optimal Power Flow with Two-Stage Post-Contingency Control*
- **Author(s)**: Matias Vistnes, Vijay Venu Vadlamudi, Oddbjørn Gjerde
- **Copyright**: Copyright © 2024 Matias Vistnes, Vijay Venu Vadlamudi, Oddbjørn Gjerde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14124 (`arXiv:2407.14124v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2407_14124.lean` and `Papers/arxiv_2407_14124/*.lean` live inside `namespace Papers.arxiv_2407_14124` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**: DC power flow modeling and reference-bus susceptance reduction; graph-connectivity characterization of susceptance positive definiteness and invertibility; rank-one post-contingency susceptance updates; Sherman–Morrison contingency power flow and streamlined PTDF row algorithms (Methods I and III) and their exact four-way equivalence with direct linear solves (Methods II and IV); single-outage radial system separation via zeroed-cut-off-bus reference-island operators; probabilistic two-stage Corrective SCOPF (C-SCOPF), Preventive SCOPF (P-SCOPF), and pre-contingency SCOPF formulations; linear programming split-variable and piecewise-linear generator cost equivalences; feasible-set convexity, compactness, and global minimum attainment; the optimal-value hierarchy `SCOPF ≤ C-SCOPF ≤ P-SCOPF` with strict separation; comparative-statics sensitivity results in contingency probabilities, Value of Lost Load (VOLL), and load-shedding policy cap `Γ`; and the iterative cutting-plane C-SCOPF decomposition algorithm with Method I/III screening, overload ranking, finite termination in at most $(2|\mathcal{K}| + 1)|\mathcal{B}|$ iterations, and exact objective equality to the direct C-SCOPF problem.
- **Empirical case-study benchmarks**: Wall-clock solver timings and numerical simulation plots reported for large IEEE and Nordic test grids in Section V are empirical benchmarks rather than mathematical theorems; the analytical regimes illustrated in Figs. 4–7 are formalized via general comparative-statics theorems and closed-form parametric grid analyses.
- **Formalization notes**: Mathematical and typographical discrepancies identified in `arXiv:2407.14124v1` are documented with compiling counterexamples and exact repairs in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2407_14124.lean`](Papers/arxiv_2407_14124/): Umbrella module re-exporting all six submodules.
- [`Papers/arxiv_2407_14124/DCPowerFlow.lean`](Papers/arxiv_2407_14124/DCPowerFlow.lean): Directed DC power grid carrier (`PowerGrid`), nodal and reduced susceptance matrices, PTDF matrices, connectivity characterization (`IsRefConnected`) of positive definiteness and invertibility, single-branch contingency rank-one updates, direct linear contingency methods (Methods II and IV), single-outage radial islanding harmonicity, and 2-, 3-, and 4-bus benchmark networks.
- [`Papers/arxiv_2407_14124/ShermanMorrisonPTDF.lean`](Papers/arxiv_2407_14124/ShermanMorrisonPTDF.lean): Inverse Matrix Modification Lemma (Sherman–Morrison) contingency power flow and PTDF row formulas (Methods I and III), sharp non-islanding invertibility equivalence (`immlCapDenom_ne_zero_iff_isPostRefConnected`), and four-way equivalence (`methods_one_two_three_four_equiv`).
- [`Papers/arxiv_2407_14124/RadialSeparation.lean`](Papers/arxiv_2407_14124/RadialSeparation.lean): Single-outage radial system-separation operators (`refIslandSusceptanceMatrix`, `liftedRefIslandInvSusceptanceMatrix`, `islandedPTDFRow`), exact post-contingency flow recovery on disconnected islands, and compiling counterexamples to literal Eqs. (15)–(16) and Eqs. (20)–(21).
- [`Papers/arxiv_2407_14124/SCOPFFormulation.lean`](Papers/arxiv_2407_14124/SCOPFFormulation.lean): Active power balance (`IsPowerBalanced`), post-contingency DC voltage-angle recovery (`exists_dcAngles_postBranchFlows`), two-stage C-SCOPF (`CSCOPFParams`, `CSCOPFSchedule`, `IsCSCOPFFeasible`), Preventive SCOPF (`IsPSCOPFFeasible`), pre-contingency SCOPF (`IsBaseSCOPFFeasible`), and radial-separation feasibility (`fourBusRadialSeparation_cscopf_feasible`).
- [`Papers/arxiv_2407_14124/SCOPFAnalysis.lean`](Papers/arxiv_2407_14124/SCOPFAnalysis.lean): Linear programming split-variable reformulation (`sInf_lpSplitObjective_eq_optValCSCOPF`), convex piecewise-linear generator cost equivalence (`exists_segmentDispatch_eq_plantPiecewiseCost`), feasible-set convexity and compactness, minimum attainment, optimal-value hierarchy (`scopf_hierarchy_le`, `triangleHierarchy_strict_separation`), and comparative-statics sensitivity theorems (`postCENS_antitone_and_baseCost_mono_voll`, `cscopf_gamma_saturation_of_sum_demand_le`, `triangleSensitivity_gamma_regimes`, `triangleSensitivity_voll_three_regimes`).
- [`Papers/arxiv_2407_14124/CuttingPlaneAlgorithm.lean`](Papers/arxiv_2407_14124/CuttingPlaneAlgorithm.lean): Active branch thermal cut sets (`ActiveCutSet`), relaxed master problem (`IsMasterFeasible`, `masterOptVal`), pre-iteration radial-separation handling (`IsSeparationHandled`), Method I/III contingency screening (`screenedShortFlows`) and overload ranking (`exists_sorted_contingency_list`), exact cut generation (`method3CutRow_dotProduct_eq_postBranchFlows`), finite termination and exact objective recovery (`cuttingPlane_finite_termination`, `masterOptVal_eq_optValCSCOPF_of_feasible`), and an end-to-end execution witness (`fourBusRadialCuttingPlane_witness`).
