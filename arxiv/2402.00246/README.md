# A Diffusion-Based Approach for Simulating Forward-in-Time State-Dependent Speciation and Extinction Dynamics

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical framework, stochastic-process transformation results,
GeoSSE diffusion equations, stationary-frequency differential equations, and worked parameter
regimes in Albert C. Soewongsono and Michael J. Landis, *A Diffusion-Based Approach for Simulating
Forward-in-Time State-Dependent Speciation and Extinction Dynamics* (`arXiv:2402.00246v2`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled source
`main.tex` (`arXiv:2402.00246v2`) during formalization in Lean 4,
together with compiling counterexamples on genuine GeoSSE carriers satisfying the paper's standing
assumptions and the corresponding amended statements.

1. **Section 2.4, Eqs. (12)–(13) (`main.tex` lines 385–408; repeated in Section 2.6, lines
   688–707): summation bounds in $E_i^+$ and $D_i^-$.**
   - *Source statement*: In Eq. (12), the local-extinction gain sum is written over ancestral
     ranges $j \in S$ satisfying $|j \setminus i| = 1$ without requiring $i \subseteq j$. In
     Eq. (13), the dispersal loss sum for $|i| < |R|$ writes the inner sum over
     $\ell \in R \setminus \{k\}$ rather than $\ell \in R \setminus i$.
   - *Analysis and counterexamples*:
     - Without $i \subseteq j$, in the two-region GeoSSE model $R = \{A, B\}$ with $i = \{A\}$, the
       disjoint singleton range $j = \{B\} \in S$ satisfies $|\{B\} \setminus \{A\}| = 1$ and
       contributes $N_{\{B\}} e_B \Delta t$ to $E_{\{A\}}^+$, which differs from the paper's
       explicit two-region formula $E_{\{A\}}^+ = N_{\{A,B\}} e_B \Delta t$ (`main.tex` line 494
       and line 1325). Verified in `literalExtinctionGainRate_twoRegion_counterexample`
       (`GeoSSESimulation.lean`).
     - With $\ell \in R \setminus \{k\}$ instead of $\ell \in R \setminus i$, in the three-region
       GeoSSE model $R = \{A, B, C\}$ on the size-$2$ range $i = \{A, B\}$ ($|i| = 2 < 3$),
       internal dispersal terms $(d_{AB} + d_{BA}) N_{\{A,B\}} \Delta t$ between regions already in
       $i$ are counted as losses from $\{A, B\}$ without any corresponding gain in $\{A, B, C\}$,
       violating anagenetic species-count conservation $\sum_{i \in S} D_i^+ = \sum_{i \in S} D_i^-$.
       Verified in `literalDispersalLossRate_threeRegion_counterexample`
       (`GeoSSESimulation.lean`).
   - *Adjusted formulation*: `extinctionGainRate` includes $i \subseteq j$ alongside $|j \setminus i| = 1$,
     and `dispersalLossRate` sums over $\ell \in R \setminus i$, matching all explicit two-region
     formulas (`main.tex` lines 494–518 and 1325–1350) and satisfying
     `sum_dispersalGainRate_eq_sum_dispersalLossRate` for arbitrary finite region sets.

2. **Section 2.6, Eq. (23) (`main.tex` lines 728–730): net clade diversification term in
   $\lim_{N \to \infty} \mu_{\Pi_i}$.**
   - *Source statement*: Substituting $\mu_i = N(\hat{\mathbb{P}}_i^+ - \hat{\mathbb{P}}_i^-)$ and
     $\sigma_i^2 = N(\hat{\mathbb{P}}_i^+ + \hat{\mathbb{P}}_i^-)$ into Lemma 3, Eq. (8),
     Section 2.6 states
     $\lim_{N \to \infty} \mu_{\Pi_i} = \hat{\mathbb{P}}_i^+ - \hat{\mathbb{P}}_i^-$.
   - *Analysis and counterexample*: The second term
     $\frac{\Pi_i}{N} \sum_{j \in S} (-\mu_j + \sigma_j^2 / N)$ of Lemma 3, Eq. (8) converges as
     $N \to \infty$ to $-\Pi_i \sum_{j \in S} (\hat{\mathbb{P}}_j^+ - \hat{\mathbb{P}}_j^-)$ rather
     than $0$ whenever net per-lineage clade diversification is nonzero. For positive symmetric
     two-region rates $(w_A, w_B, e_A, e_B, d_{AB}, d_{BA}, b^A_B) = (2, 2, 1, 1, 1, 1, 1)$ at
     $\Pi = (1/3, 1/3, 1/3)$, the exact $N \to \infty$ limit for $\{A\}$ is $5/9$, whereas
     $\hat{\mathbb{P}}_{\{A\}}^+ - \hat{\mathbb{P}}_{\{A\}}^- = 4/3$
     (`eq22_drift_limit_counterexample` in `StationaryConditions.lean`).
   - *Adjusted formulation*: `tendsto_stateFrequency_mean_atTop` establishes the exact limit
     $(\hat{\mathbb{P}}_i^+ - \hat{\mathbb{P}}_i^-) - \Pi_i \sum_{j \in S}
     (\hat{\mathbb{P}}_j^+ - \hat{\mathbb{P}}_j^-)$, and
     `tendsto_stateFrequency_mean_eq_reducedFreqDrift_iff` characterizes equality with
     $\hat{\mathbb{P}}_i^+ - \hat{\mathbb{P}}_i^-$ via $\Pi_i = 0$ or zero net clade
     diversification $\sum_{j \in S} (\hat{\mathbb{P}}_j^+ - \hat{\mathbb{P}}_j^-) = 0$ (which
     holds automatically at every solution of $\hat{\mathbb{P}}_j^+ = \hat{\mathbb{P}}_j^-$).

3. **Section 2.6, Lemma 4 (`main.tex` lines 764–781): order comparison between
   $\Phi_{\mathrm{total}, i}$ and non-uniform $\hat{\Pi}_i$.**
   - *Source statement*: Lemma 4 states that for stationary frequencies $\{\hat{\Pi}_i\}_{i \in S}$
     and positive GeoSSE rate parameters satisfying $\hat{\mathbb{P}}_i^+ = \hat{\mathbb{P}}_i^-$,
     the unweighted state fluxes $\Phi_{\mathrm{total}, i}$ satisfy
     $\Phi_{\mathrm{total}, i} = \Phi_{\mathrm{total}, j}$ if $\hat{\Pi}_i = \hat{\Pi}_j$,
     $\Phi_{\mathrm{total}, i} > \Phi_{\mathrm{total}, j}$ if $\hat{\Pi}_i > \hat{\Pi}_j$, and
     $\Phi_{\mathrm{total}, i} < \Phi_{\mathrm{total}, j}$ if $\hat{\Pi}_i < \hat{\Pi}_j$.
   - *Analysis and counterexamples*: Because $\Phi_{\mathrm{total}, i}$ weights every contributing
     state equally rather than by $\hat{\Pi}_k$, this order correspondence holds for uniform
     stationary distributions $\hat{\Pi}_i = 1 / |S|$ (where
     $\hat{\mathbb{P}}_i^+ - \hat{\mathbb{P}}_i^- = \frac{1}{|S|} \Phi_{\mathrm{total}, i}$), as in
     Section 3.2 Example 5, but does not hold in general for non-uniform stationary distributions:
     - *Equality branch*: For $(w_A, w_B, e_A, e_B, d_{AB}, d_{BA}, b^A_B) = (1, 1, 2, 2, 1, 3, 1)$
       and $\hat{\Pi} = (1/2, 1/4, 1/4)$, all standing positivity, symmetry, simplex, and
       stationary balance conditions $\hat{\mathbb{P}}_i^+ = \hat{\mathbb{P}}_i^-$ hold with
       $\hat{\Pi}_{\{B\}} = \hat{\Pi}_{\{A,B\}} = 1/4$, while $\Phi_{\mathrm{total}, \{B\}} = 0 \neq
       -1 = \Phi_{\mathrm{total}, \{A,B\}}$ (`lemma_system_counterexample_eq_branch` in
       `StationaryConditions.lean`).
     - *Strict-inequality branch*: For
       $(w_A, w_B, e_A, e_B, d_{AB}, d_{BA}, b^A_B) = (4, 4, 8, 13, 81/11, 16, 8)$ and
       $\hat{\Pi} = (11/20, 4/20, 5/20)$, all standing conditions hold with
       $\hat{\Pi}_{\{A,B\}} > \hat{\Pi}_{\{B\}}$, while
       $\Phi_{\mathrm{total}, \{A,B\}} = -62/11 < -5 = \Phi_{\mathrm{total}, \{B\}}$
       (`lemma_system_counterexample_gt_branch` in `StationaryConditions.lean`).
   - *Adjusted formulation*: `lemma_system_repaired` proves the stationary balance equivalence
     $\hat{\mu}_{\Pi_i}(\hat{\Pi}) = 0 \iff \hat{\mathbb{P}}_i^+(\hat{\Pi}) =
     \hat{\mathbb{P}}_i^-(\hat{\Pi})$, vanishing of the exact large-$N$ drift limit at any balanced
     $\hat{\Pi}$, and $\Phi_{\mathrm{total}, i} = \Phi_{\mathrm{total}, j} = 0$ for uniform
     stationary frequencies $\hat{\Pi}_i = 1 / |S|$.

4. **Section 2.7, Lemma 5 (`main.tex` lines 793–858) and Appendix 7.4 (lines 1517–1533):
   determinant condition $\mathrm{denom}_A > 0$ for equilibrium existence and asymptotic stability.**
   - *Source statement*: Lemma 5 and Appendix 7.4 state that for positive two-region GeoSSE rates,
     the reduced affine ODE $\Pi' = M \Pi + r$ has general solution
     $C_1 \nu_1 e^{\lambda_1 t} + C_2 \nu_2 e^{\lambda_2 t} + K$ with $K_1 = \mathrm{num}_A /
     \mathrm{denom}_A$, and that as $t \to \infty$ the exponential terms approach $0$ so
     $\lim_{t \to \infty} \Pi(t) = K$.
   - *Analysis and counterexamples*: Under positive rates, $\lambda_1 < 0$ always holds and
     $\lambda_1 \lambda_2 = \det M = \mathrm{denom}_A$, so $\mathrm{denom}_A$ need not be positive
     when within-region speciation rates exceed dispersal and extinction rates:
     - For $(w_A, w_B, e_A, e_B, d_{AB}, d_{BA}, b^A_B) = (4, 4, 1, 1, 1, 6, 1) > 0$,
       $\mathrm{denom}_A = 0$ and $\lambda_2 = 0$, and $M K + r = 0$ has no solution
       (`lemma_solve_counterexample_denomA_zero` in `TwoRegionStationaryODE.lean`).
     - For $(w_A, w_B, e_A, e_B, d_{AB}, d_{BA}, b^A_B) = (10, 10, 1, 1, 1, 1, 1) > 0$,
       $\mathrm{denom}_A = -128 < 0$, $\lambda_2 = 8 > 0$, $\hat{\Pi}_{\{A,B\}} = -1/2 < 0$, and
       trajectories from $(1/2, 1/4)$ diverge as $t \to \infty$ rather than converging to $K$
       (`lemma_solve_counterexample_denomA_neg` in `TwoRegionStationaryODE.lean`).
   - *Adjusted formulation*: `lemma_solve_general_solution` proves existence and uniqueness of the closed
     form whenever $\mathrm{denom}_A \neq 0$; `eigenvalue2_lt_zero_iff` and
     `lemma_solve_tendsto_stationary` prove $\lambda_2 < 0 \iff \mathrm{denom}_A > 0$ and establish
     global convergence $\lim_{t \to \infty} \Pi(t) = K$ under $\mathrm{denom}_A > 0$; and
     `denomA_pos_and_stationary_third_of_reducedFreqDrift_zero` verifies that every uniform-balance
     parameter set in Example 5 automatically satisfies $\mathrm{denom}_A > 0$.

5. **Section 2.2, Lemma 1 and Eq. (1) (`main.tex` lines 138–168 and Appendix 7.1, lines
   1215–1235): multivariate transformation domain.**
   - *Formalization note*: Eq. (1) writes $X = g(\sum_i n_i) = \sum_i h(n_i)$; on state spaces with
     $|S| \ge 2$, twice-differentiable solutions of that simultaneous functional identity satisfy
     $h'' = 0$ (`eq1_second_partial_zero_of_nontrivial`), which would exclude nonlinear quotients
     such as the state frequencies $\Pi_i(n) = n_i / \sum_j n_j$ analyzed in Lemma 3. By contrast,
     Lemma 1's transformed infinitesimal mean and variance formulas (Eqs. (2)–(3)) hold for
     arbitrary $C^2$ observables $X$ on open subsets of $\mathbb{R}^S$ without the Eq. (1)
     restriction (`stochastic_transform_mean_variance` and
     `stochastic_transform_mean_variance_on` in `StochasticTransform.lean`).

6. **Appendix 7.6, Table 2 (`main.tex` lines 1694–1700; applied in Steps 3–4, lines 1644–1646):
   endemic occupancy condition in within-region speciation rows 1–3.**
   - *Source statement*: In Table 2, the first three "Within region speciation" rows state the
     occupancy condition "If $N_{\{A\}}(t) \neq 0,\; N_j(t) = 0,\; \forall j \in S \setminus \{\{A\}\}$"
     (and analogously for $\{B\}$ and $\{C\}$), while Step 4 (`main.tex` line 1646) repeats the
     Table 2 rejection filter until every geographic range is occupied ($\forall i \in S, N_i(t) > 0$).
   - *Analysis and counterexample*: When total species richness satisfies $\sum_{i \in S} N_i(t) \le 1$
     (as at $t = 0$ in Example 6), $N_{\{r\}}(t) \neq 0$ implies $N_j(t) = 0$ for all $j \neq \{r\}$,
     so literal Table 2 (`IsLiteralTable2AllowedDiff`) coincides with general single-event
     admissibility (`isLiteralTable2AllowedDiff_iff_of_sum_le_one` and
     `ex_bias_small_not_literal_table2_allowed` in `GeoSSESimulation.lean`). Prior to reaching
     Step 4's stopping condition $\forall i \in S, N_i(t) > 0$, however, multi-endemic states arise:
     starting from Example 6's single-species state $N_0 = \mathbf{1}_{\{A,B\}}$ (`main.tex` line
     1614), one between-region speciation event (accepted by literal Table 2) reaches
     $N_1 = \mathbf{1}_{\{A\}} + \mathbf{1}_{\{B\}}$ where empty ranges remain ($N_1(\{C\}) = 0$),
     and from $N_1$ the valid within-region speciation event $N_1 \to N_1 + \mathbf{1}_{\{A\}}$
     (`GeoSSESingleEvent.withinSpec`) has step difference $\mathbf{1}_{\{A\}}$ rejected by
     `IsLiteralTable2AllowedDiff` because $N_1(\{B\}) = 1 \neq 0$ while
     $N_1(\{A,B\}) = N_1(\{A,C\}) = N_1(\{A,B,C\}) = 0$
     (`literalTable2_multiEndemic_counterexample` in `GeoSSESimulation.lean`).
   - *Adjusted formulation*: Alongside the verbatim predicate `IsLiteralTable2AllowedDiff`,
     `IsTable2AllowedDiff` requires $N_{\{r\}}(t) \neq 0$ without requiring $N_j(t) = 0$ for
     $j \neq \{r\}$ in rows 1–3, so every discrete three-region GeoSSE single-event reaction
     satisfies `IsTable2AllowedDiff N (stepDiff N N')` (`isTable2AllowedDiff_stepDiff_of_singleEvent`)
     while agreeing with `IsLiteralTable2AllowedDiff` whenever $\sum_{i \in S} N_i \le 1$.

## Source & Attribution

- **Title**: *A Diffusion-Based Approach for Simulating Forward-in-Time State-Dependent Speciation and Extinction Dynamics*
- **Author(s)**: Albert C. Soewongsono, Michael J. Landis
- **Copyright**: Copyright © 2024 Albert C. Soewongsono, Michael J. Landis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.00246 (`arXiv:2402.00246v2`); arXiv q-bio.PE (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2402_00246/` live inside `namespace Papers.arxiv_2402_00246`
and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no custom axioms, external megatheorems, or conditional conjecture hypotheses.

- **Analytical scope**: Every theorem, lemma, analytical derivation, worked algebraic example, and
  appendix proof in `arXiv:2402.00246v2` is formalized on canonical `Mathlib` and `PaperLib`
  carriers (`ProbabilityTheory.diffusionGenerator`,
  `ProbabilityTheory.multivariateDiffusionGenerator`,
  `ProbabilityTheory.IsMartingaleProblemSolution`, `ProbabilityTheory.IsItoProcess`,
  `ProbabilityTheory.gaussianReal`, `MeasureTheory.Measure`, `Matrix`, and `Finset`). Statement
  discrepancies in `arXiv:2402.00246v2` are documented in `## Formalization Notes` alongside compiling
  counterexamples and sharp amended theorems.
- **Empirical simulation boundary**: Monte Carlo phylogenetic tree trajectories simulated with
  BEAST2/MASTER and empirical sample Welch $t$-test / $F$-test summary statistics in Section 3.1
  (Table 1 and Figures 5–8) are numerical simulation benchmarks rather than mathematical theorems;
  the underlying Euler–Maruyama Gaussian step law, exact step mean and variance, three-region
  parameter regimes (Examples 1–4), and discrete MASTER single-event reaction semantics and Table 2
  path-difference admissibility (Appendices 7.5–7.6, Example 6) are formalized.

## Module Map

| Module | Contents | Source Sections (`arXiv:2402.00246v2`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_00246/Defs.lean` | Core carriers for transformed diffusion drift/variance, single-step ClaSSE jump measures, state frequencies $\Pi_i = N_i / N$, BiSSE rates, $n$-region GeoSSE range states `RangeState R` and rate bundles `GeoSSERates R`, event gain/loss rates, reduced drift, total flux, and `TwoRegion` / `ThreeRegion` | Sections 2.2–2.4, 2.6 |
| `Papers/arxiv_2402_00246/StochasticTransform.lean` | Theorem 1 (`ito_transformation_formula` and `ito_transformation_isItoProcess`), Lemma 1 (`stochastic_transform_mean_variance` and `stochastic_transform_mean_variance_on`), Lemma 2 (`infinitesimal_mean_variance_count`), Lemma 3 (`stateFrequency_infinitesimal_mean_variance`), and BiSSE infinitesimal moments (`bisse_infinitesimal_mean_variance`) | Sections 2.2–2.3, Appendices 7.1–7.3 |
| `Papers/arxiv_2402_00246/GeoSSESimulation.lean` | Explicit 2-region GeoSSE event rates, general dispersal conservation (`sum_dispersalGainRate_eq_sum_dispersalLossRate`), Section 2.4 summation-bound counterexamples, Gaussian Euler–Maruyama step moments, 3-region Examples 1–4, discrete single-event GeoSSE reaction transitions, literal (`IsLiteralTable2AllowedDiff`) vs. general (`IsTable2AllowedDiff`) Table 2 admissibility, pre-saturation counterexample, and Example 6 (`ex_bias_small_not_single_event`) | Sections 2.4–2.5, Appendices 7.5–7.6 |
| `Papers/arxiv_2402_00246/TwoRegionStationaryODE.lean` | Lemma 5 (`lemma_solve_general_solution`, `eigenvalue2_lt_zero_iff`, `lemma_solve_tendsto_stationary`) with spectral decomposition of the $2 \times 2$ reduced ODE matrix $M$, $\mathrm{denom}_A \le 0$ counterexamples, Section 2.8 $\varepsilon$-stationary mixing time (`exists_stationary_mixing_time`), and Section 3.3 benchmark verification (`diversitreeComparisonRates1_stationary`) | Sections 2.7–2.8, Section 3.3, Appendix 7.4 |
| `Papers/arxiv_2402_00246/StationaryConditions.lean` | Frequency-scaled GeoSSE rate identities, large-$N$ variance and drift limits (`tendsto_stateFrequency_variance_atTop`, `tendsto_stateFrequency_mean_atTop`), Lemma 4 (`lemma_system_repaired`) with non-uniform flux counterexamples, and Example 5 disjoint two-region rate regimes converging to $(1/3, 1/3, 1/3)$ (`ex3ParamRates_equal_stat`, `ex3ParamRates_tendsto_and_mixing`) | Section 2.6, Section 3.2 |
