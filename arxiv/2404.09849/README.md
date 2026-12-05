# Steering opinion dynamics through control of social networks (`arXiv:2404.09849v1`)

Lean 4 formalization of Andrew Nugent, Susana N. Gomes, and Marie-Therese Wolfram, *"Steering opinion dynamics through control of social networks"* (`arXiv:2404.09849v1`), proving every compiled definition, assumption, lemma, proposition, theorem, and appendix derivation under standard Lean axioms.

## Formalization Notes

- **Formalization notes:** Two minor boundary/degree-ratio discrepancies in `main.tex` (Lemma 3.1 strict inequality when $D(t_0) = 0$ or $k_i(t_0) = 1$, and the missing factor $k_i^{\mathrm{out}}(t)/k_i(t)$ in Equation `(22)`) are documented below with formal counterexamples and adjusted formulations.
- **Computational plots:** The Monte-Carlo experiments and 4th-order Runge–Kutta Forward–Backward Sweep figures in Sections 3.1–3.3 and Appendices C–D (`Figures/*.pdf`, `Figures/*.png`) illustrate numerical trajectories rather than formal mathematical claims; the analytical speed-independent failure trajectory of Appendix C (`main.tex:823–835`) and the Pontryagin maximisation principle of Appendix B (`main.tex:760–795`) are formalized in full.

Mathematical discrepancies identified while formalizing Andrew Nugent, Susana N. Gomes, and Marie-Therese Wolfram, *"Steering opinion dynamics through control of social networks"* (`arXiv:2404.09849v1`) against the compiled source `main.tex`:

1. **Lemma 3.1 (bounds on distance travelled, `main.tex:281–291`, `arXiv:2404.09849v1`) — Boundary strict inequality when $D(t_0) = 0$ or $k_i(t_0) = 1$:**
   - **Original claim:** Under Assumption 1 on $\phi$ and edge-erasure control $u_{ij}(t) = u^-$ ($s(u^-) = \mathcal{S} > 0$, $\ell(u^-) = 0$) for all $j \neq i$ and $t \geq t_0$, the statement asserts the strict inequality
     $$|x_i(t) - x_i(t_0)| < \frac{D(t_0)(k_i(t_0) - 1)}{\mathcal{S}}$$
     without requiring $D(t_0) > 0$ or $k_i(t_0) > 1$ (whereas the proof at `main.tex:303` derives the non-strict inequality $\leq$).
   - **Counterexample (`Papers.arxiv_2404_09849.lemma31_strict_ineq_counterexample` in `Papers/arxiv_2404_09849/ControllabilityBasic.lean`):** On $N = 2$ with $x(0) = (-1, 1)$ ($D(0) = 2 > 0$) and empty initial network ($w_{ij}(0) = 0$ for $i \neq j$, so $k_0(0) = 1$), both sides equal $0$ for every $t \geq 0$, giving a counterexample to strict inequality.
   - **Adjusted formulation (`Papers.arxiv_2404_09849.abs_sub_le_of_erase_control` and `Papers.arxiv_2404_09849.abs_sub_lt_of_erase_control` in `Papers/arxiv_2404_09849/ControllabilityBasic.lean`):** Non-strict inequality $|x_i(t) - x_i(t_0)| \leq D(t_0)(k_i(t_0) - 1)/\mathcal{S}$ holds unconditionally for all $t \geq t_0$, and strict inequality holds whenever $D(t_0) > 0$ and $k_i(t_0) > 1$. All downstream results in Section 3.1 (including Theorem 3.1) hold without modification.

2. **Equation `(22)` (`main.tex:416–417`, `arXiv:2404.09849v1`) — Missing degree-ratio factor $k_i^{\mathrm{out}}(t) / k_i(t)$ in $dV/dt$:**
   - **Original claim:** Differentiating $V(t) = \frac{1}{2}(\bar{x}(t) - x^*)^2$ with $\bar{x}(t) = \frac{\sum_{i=1}^N k_i^{\mathrm{out}}(t) x_i(t)}{\sum_{i=1}^N k_i^{\mathrm{out}}(t)}$ is written at `main.tex:416–417` as
     $$\frac{dV}{dt} = \frac{\bar{x}(t) - x^*}{\sum_{i=1}^N k_i^{\mathrm{out}}} \left( \sum_{i=1}^N \sum_{j=1}^N w_{ij}\phi(x_j - x_i)(x_j - x_i) + (x_i - \bar{x}) f(u_{ji}, w_{ji}) \right),$$
     omitting the factor $k_i^{\mathrm{out}}(t) / k_i(t)$ in front of the opinion-interaction sum.
   - **Counterexample (`Papers.arxiv_2404_09849.instantaneousCostDeriv_ne_balanced_example` in `Papers/arxiv_2404_09849/InstantaneousControl.lean`):** On $N = 2$ with valid network $w = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, $x = (-1/2, 1/2)$, $x^* = 0$, $u = 0$, and $\phi(r) = e^{-r}$, we have $k_0^{\mathrm{out}} = 2 \neq 1 = k_0$ and $k_1^{\mathrm{out}} = 1 \neq 2 = k_1$, so the exact derivative `instantaneousCostDeriv` differs from the expression `instantaneousCostDerivBalanced` in Equation `(22)`.
   - **Adjusted formulation (`Papers.arxiv_2404_09849.hasDerivWithinAt_instantaneousCost` and `Papers.arxiv_2404_09849.instantaneousCostDeriv_eq_paper_of_outDegree_eq_inDegree` in `Papers/arxiv_2404_09849/InstantaneousControl.lean`):** `hasDerivWithinAt_instantaneousCost` establishes the exact quotient-rule identity with $\frac{k_i^{\mathrm{out}}(t)}{k_i(t)} w_{ij}(t) \phi(|x_j(t) - x_i(t)|)(x_j(t) - x_i(t))$, and `instantaneousCostDeriv_eq_paper_of_outDegree_eq_inDegree` proves that Equation `(22)` holds verbatim whenever $k_i^{\mathrm{out}}(t) = k_i(t)$ for all $i \in \Lambda$ (in particular, for symmetric networks). Because the control-dependent term $\sum_{i,j} (x_i - \bar{x}) f(u_{ji}, w_{ji})$ is unaffected, the instantaneous control law `(23)` (`instantaneousControl`) remains exact (`instantaneousControl_minimizes_control_term`).

## Source & Attribution

- **Title**: *Steering opinion dynamics through control of social networks*
- **Author(s)**: Andrew Nugent, Susana N. Gomes, Marie-Therese Wolfram
- **Copyright**: Copyright © 2024 Andrew Nugent, Susana N. Gomes, Marie-Therese Wolfram (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09849 (`arXiv:2404.09849v1`); arXiv physics.soc-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations live in `namespace Papers.arxiv_2404_09849` and are re-exported by `Papers/arxiv_2404_09849.lean`:

1. `Papers/arxiv_2404_09849/Defs.lean` — In/out-degrees, opinion and network domain predicates, coupled opinion-network ODE system (`IsControlledODESolution`), Assumptions 1–2, bounded-confidence and exponential kernels, memory and logistic weight controls, and population extrema (`minOpinion`, `maxOpinion`, `opinionDiameter`).
2. `Papers/arxiv_2404_09849/OpinionFlow.lean` — Finite-family differential barrier principle (`finite_barrier_le_zero`), monotonicity of population extrema, global existence and forward box invariance of `[-1, 1]^N` (`opinionTrajectory`), uniqueness of solutions, and finite-horizon Grönwall weight-perturbation bounds.
3. `Papers/arxiv_2404_09849/ModelFormulation.lean` — Consensus predicates (Definition 2.2), target-in-interval characterization (Proposition 2.1), root threshold `r^* > 0` (Definition 2.3), `r`-chains (Definition 2.4), impossibility of closing gaps above `r^*` (Proposition 2.2), and standing initial-opinion admissibility (Assumption 3).
4. `Papers/arxiv_2404_09849/ControllabilityBasic.lean` — Empty and non-empty networks (Definition 3.1), uncontrollability for interior targets (Proposition 3.1), edge-erasure displacement bounds and sharpness counterexample (Lemma 3.1), and exponential node-tracking estimates.
5. `Papers/arxiv_2404_09849/EmptyNetworkControl.lean` — Two-agent switching limit `F(T₁₂, T₂₁)`, continuity in each switching time (Lemma A.1), global controllability from empty initial networks (Proposition 3.2), and a non-degenerate `N = 3` intended-domain witness.
6. `Papers/arxiv_2404_09849/NonEmptySwitching.lean` — Explicit `d₁` and `d₂` bounds, post-`T_R` switching control, exponential convergence over a spanning parent forest to `{a, b}`, continuity of `G(T_{ab}, T_{ba})` (Lemma A.2), and intermediate-value existence of consensus switching times.
7. `Papers/arxiv_2404_09849/NonEmptyGathering.lean` — Subset invariance barriers, edge-erasure freeze steps, and inductive prefix/suffix chain-gathering lemmas on non-empty networks.
8. `Papers/arxiv_2404_09849/NonEmptyBandMarch.lean` — Iterative diameter-reduction marches (`march_left_to_band`, `march_right_to_band`), middle-agent connection, and post-`T_R` switching handoff.
9. `Papers/arxiv_2404_09849/NonEmptyNetworkControl.lean` — Global controllability from non-empty initial networks under `S > D(0) max {d₁, d₂, 4(N-1)/R}` (Theorem 3.1) and a concrete `N = 3` intended-domain witness.
10. `Papers/arxiv_2404_09849/InstantaneousControl.lean` — Out-degree-weighted mean opinion, consensus equivalence (Proposition 3.3), exact time derivative of `V(t) = \frac{1}{2}(\bar{x}(t) - x^*)^2` and asymmetric-network discrepancy witness, instantaneous control optimality and convex-combination sign property, and the Appendix C speed-independent closed-loop failure trajectory.
11. `Papers/arxiv_2404_09849/OptimalControl.lean` — Admissible controls `\mathcal{U}_{\mathrm{ad}}`, finite-horizon quadratic cost `\mathcal{C}(u)`, control theory Hamiltonian, state and co-state partial derivatives verifying the adjoint system, Pontryagin optimality conditions (`SatisfiesPontryaginConditions`) with a non-degenerate witness, Appendix B cubic factorization and interior extremum exclusion, and global bang-bang optimality.

## Source Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2404_09849.*`) | Module |
|:--- |:--- |:--- |
| System `(1a)–(2)` (`L41–50`, `L396`) | `inDegree`, `outDegree`, `opinionDrift`, `IsControlledODESolution` | `Defs.lean` |
| Assumption 1 (`L54–61`) | `IsInteractionFunction` | `Defs.lean` |
| Bounded confidence & Def. 2.1 (`L65–75`) | `boundedConfidence`, `not_continuousOn_boundedConfidence`, `IsSmoothedBoundedConfidence`, `piecewiseSmoothedBoundedConfidence` | `Defs.lean` |
| Assumption 2 & Eq. `(4)` (`L79–97`) | `IsControlFunction`, `memoryControl`, `isControlFunction_memoryControl` | `Defs.lean` |
| Remark 2.1 & Eq. `(5)` (`L99–105`) | `logisticControl`, `logisticControl_zero_right`, `logisticControl_one_right` | `Defs.lean` |
| Forward invariance & monotonicity (`L91`, `L134`) | `opinionTrajectory`, `isBoundedOpinion_opinionTrajectory`, `eq_opinionTrajectory_of_isControlledODESolution`, `monotoneOn_minOpinion`, `antitoneOn_maxOpinion`, `antitoneOn_opinionDiameter` | `OpinionFlow.lean` |
| Definition 2.2 (`L109–125`) | `ReachesConsensus`, `ReachesConsensusAt`, `reachesConsensus_iff_tendsto_opinionDiameter` | `ModelFormulation.lean` |
| Proposition 2.1 (`L127–135`) | `reachesConsensusAt_iff_mem_Icc` | `ModelFormulation.lean` |
| Definition 2.3 (`L139–147`) | `phiRoots`, `rStar`, `rStar_pos`, `lt_rStar_of_isSmoothedBoundedConfidence` | `ModelFormulation.lean` |
| Definition 2.4 (`L149–151`) | `IsRChain` | `ModelFormulation.lean` |
| Proposition 2.2 (`L153–158`) | `not_reachesConsensus_of_gap_gt_rStar` | `ModelFormulation.lean` |
| Assumption 3 (`L161–167`) | `IsAdmissibleInitial` | `ModelFormulation.lean` |
| Proposition 3.1 (`L181–215`) | `exists_uncontrollable_initial` | `ControllabilityBasic.lean` |
| Definition 3.1 (`L221–223`) | `IsEmptyNetwork`, `IsNonEmptyNetwork` | `ControllabilityBasic.lean` |
| Proposition 3.2 (`L225–269`) | `exists_control_reachesConsensusAt_of_empty`, `controllability_empty_intended_witness` | `EmptyNetworkControl.lean` |
| Lemma 3.1 (`L281–305`) | `abs_sub_le_of_erase_control`, `abs_sub_lt_of_erase_control`, `lemma31_strict_ineq_counterexample` | `ControllabilityBasic.lean` |
| Theorem 3.1 (`L309–370`) | `chainBoundD1`, `targetBoundD2`, `exists_control_reachesConsensusAt_of_nonEmpty`, `controllability_nonEmpty_intended_witness` | `NonEmptySwitching.lean`, `NonEmptyNetworkControl.lean` |
| Proposition 3.3 (`L400–410`) | `degreeWeightedMean`, `tendsto_degreeWeightedMean_of_reachesConsensusAt`, `reachesConsensusAt_iff_tendsto_degreeWeightedMean` | `InstantaneousControl.lean` |
| Eqs. `(21)–(25)` (`L413–471`) | `instantaneousCost`, `hasDerivWithinAt_instantaneousCost`, `instantaneousCostDeriv_ne_balanced_example`, `instantaneousControl`, `instantaneousControl_minimizes_control_term`, `exists_offDiag_pos_instantaneousControl_of_ne`, `maxTargetDist_le_one_add_abs`, `networkEnergy` | `InstantaneousControl.lean` |
| Eqs. `(26)–(30)` (`L478–527`) | `IsAdmissibleControl`, `costFunctional`, `controlHamiltonian`, `adjointDriftP`, `adjointDriftQ`, `SatisfiesPontryaginConditions`, `bangBangOptimalControl`, `controlHamiltonian_le_bangBangOptimalControl`, `exists_satisfiesPontryaginConditions_witness` | `OptimalControl.lean` |
| Lemma A.1 (`L595–676`) | `twoAgentLimit`, `continuousOn_twoAgentLimit_left`, `continuousOn_twoAgentLimit_right` | `EmptyNetworkControl.lean` |
| Lemma A.2 (`L678–758`) | `nonEmptyLimit`, `continuousOn_nonEmptyLimit_left`, `continuousOn_nonEmptyLimit_right` | `NonEmptySwitching.lean` |
| Appendix B (`L760–795`) | `pointwiseHamiltonian_eq_cubic`, `not_interior_maximizer_cubicExtremum`, `pointwiseHamiltonian_le_max_endpoints` | `OptimalControl.lean` |
| Appendix C (`L823–835`) | `appendixC_weight_drift_eq_zero_for_all_speeds`, `appendixC_closedLoop_failure_for_all_speeds` | `InstantaneousControl.lean` |
