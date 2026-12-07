# Generalized Measures of Population Synchrony

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, examples, algorithms, and analytical dynamical models in Francis C. Motta, Kevin McGoff, Breschine Cummins, and Steven B. Haase, *Generalized Measures of Population Synchrony* (`arXiv:2406.15987v1`).

## Formalization Notes

All entries below apply to the compiled source `manuscript_asynchrony.tex` (`arXiv:2406.15987v1`), with formal counterexamples and amended statements proved in [`Errata.lean`](Papers/arxiv_2406_15987/Errata.lean).

### 1. Compact-Interval Uniform Synchrony Value (`exp:compact_interval`, line 378)

- **Source statement**: For a uniform distribution $\pi$ on $[a, b] \subset \mathbb{R}$ ($a < b$), Example 1 gives $\mathrm{Var}(\pi) = (b - a)^2 / 12$ and writes $F(\pi) = (\sqrt{3} - 1)/3$.
- **Note**: Because $\nu_{([a,b],|\cdot|)} = (b - a) / 2$ and $\mathrm{Var}(\pi)^{1/2} = (b - a) / (2\sqrt{3})$, the exact synchrony is
  $$F(\pi) = 1 - \frac{1}{\sqrt{3}} = \frac{\sqrt{3} - 1}{\sqrt{3}} = \frac{3 - \sqrt{3}}{3} \approx 0.42265,$$
  whereas $(\sqrt{3} - 1)/3 \approx 0.24402$ omits the factor $\sqrt{3}$ in the denominator.
- **Counterexample and formalization**: `erratum_uniformIcc_synchrony_ne` (and `erratum_uniformIcc_zero_one_ne` on $[0, 1]$) and `repaired_uniformIcc_synchrony` in [`Errata.lean`](Papers/arxiv_2406_15987/Errata.lean) (from `populationSynchrony_uniformIcc` in [`Examples.lean`](Papers/arxiv_2406_15987/Examples.lean)).

### 2. Constant Synchrony of the Moving Arc on $S^1$ (`ssec:boundary`, line 816)

- **Source statement**: For the uniform distribution $\pi(t)$ on $[t, t + 1/8]$ modulo $1$ in $S^1 \cong [0, 1)$, Section 6.2.3 writes $F(\pi(t)) = 95/96$ for all $t$.
- **Note**: As verified in Example 1 with $b - a = 1/8$, the Fréchet variance is $\mathrm{Var}(\pi(t)) = (1/8)^2 / 12 = 1/768$ and $\nu_{(S^1, d)} = \sqrt{3}/6 = 1/\sqrt{12}$. Hence
  $$F_{(S^1, d)}(\pi(t)) = 1 - \frac{\sqrt{1/768}}{\sqrt{1/12}} = 1 - \frac{1}{8} = \frac{7}{8} = 0.875 \neq \frac{95}{96}.$$
- **Counterexample and formalization**: `erratum_arcUniform_synchrony_ne` and `repaired_arcUniform_synchrony` in [`Errata.lean`](Papers/arxiv_2406_15987/Errata.lean) (from `populationSynchrony_arcUniformMeasure` in [`Dynamics.lean`](Papers/arxiv_2406_15987/Dynamics.lean)).

### 3. Two Pseudocode Indexing/Sign Details in Algorithm H.1 (`alg:empirical_circle_candidate_barycenters`, Appendix H, lines 1993 and 1998–1999)

Proposition 8 and the proof derivations in Appendix H (lines 1971–1976) are mathematically sound; only two details in the pseudocode listing of Algorithm H.1 diverge from Appendix H:

1. **Loop upper bound (`j ← 1 to M - 2`, line 1993)**: With `ax` of length $M$ containing $0$, the sorted antipodal points, and $1$, there are $M - 1$ partition subintervals `[ax[j], ax[j + 1]]` ($j = 1, \dots, M - 1$). Stopping at `j = M - 2` skips the final subinterval `[ax[M - 1], 1]`. On the valid empirical sample `sampleThreePoints = [1/8, 3/4, 7/8]`, the unique barycenter $11/12$ lies in the final subinterval $[5/8, 1]$, so omitting `j = M - 1` causes every remaining candidate to have squared $W_2$ distance strictly greater than the true variance $7/288$ (`erratum_algorithmH1_loop_cutoff`).
2. **Missing absolute value in the wrap test (lines 1998–1999)**: Appendix H (lines 1971–1973) uses $|x_k - (a(x_i) + a(x_j))/2| > 1/2$, whereas lines 1998–1999 write `x - (s + e)/2 >= 0.5` without absolute value. When $x_k \le s$ and $(s + e)/2 - x_k \ge 1/2$, the signed difference $x_k - (s + e)/2$ is negative and fails the test. On the valid empirical sample `signErratumSample = [1/20, 1/4, 13/20, 13/20, 13/20, 13/20]`, the minimum $13/20$ (achieving $W_2^2 = 4/75$) lies in the non-terminal interval $[11/20, 3/4]$ (`j = 3 ≤ M - 2 = 3`), where `1/20 - 13/20 = -3/5 < 1/2` omits the `+1` wrap contribution and discards the true barycenter (`erratum_algorithmH1_missing_abs`).

- **Formalization**: Processing all $M - 1$ subintervals of `antipodalPartition x` and testing `|x_i - (s + e)/2| > 1/2` (`empiricalCircleCandidates` in [`EmpiricalCircle.lean`](Papers/arxiv_2406_15987/EmpiricalCircle.lean)) restores exactness (`repaired_algorithmH1_barycenter` in [`Errata.lean`](Papers/arxiv_2406_15987/Errata.lean)), preserving the `≤ 2n + 1` candidate bound of Proposition 8.

## Source & Attribution

- **Title**: *Generalized Measures of Population Synchrony*
- **Author(s)**: Francis C. Motta, Kevin McGoff, Breschine Cummins, Steven B. Haase
- **Copyright**: Copyright © 2024 Francis C. Motta, Kevin McGoff, Breschine Cummins, Steven B. Haase (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15987 (`arXiv:2406.15987v1`); arXiv q-bio.PE (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: All mathematical definitions, propositions, lemmas, examples, LP/algorithmic characterizations, and analytical dynamical calculations in Sections 2–5, Section 6.2, and Appendices A–F and H of `manuscript_asynchrony.tex` (`arXiv:2406.15987v1`) are formalized in Lean 4 inside `namespace Papers.arxiv_2406_15987`.
- **Empirical / simulation scope**: Experimental runtime benchmarks (Section 6.1, Figs. 1–2), numerical Monte Carlo oscillator trajectories (Section 6.2.1, Fig. 3), illustrative and empirical plots (Appendix G, Fig. G.1; Appendix I, Fig. I.1), and rounded *P. falciparum* microscopy tables and curves (Section 6.2.3, Figs. 6–7, Appendix J) are computational/experimental observations outside the formalized mathematical statements.
- **Formalization notes**: Three minor formula and pseudocode discrepancies identified during formalization (Example 1, Section 6.2.3, and Algorithm H.1) are documented with formal counterexamples and amended theorems in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2406_15987/Errata.lean).

## Source-to-Module Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Definition 1 (`def:asynchrony`, `eq:synchrony`, `eq:norm_const`) | [`Defs.lean`](Papers/arxiv_2406_15987/Defs.lean) | `frechetVariance`, `syncNormConst`, `populationSynchrony`, `populationAsynchrony`, `exists_frechetBarycenter`, `frechetVariance_eq_iInf_wassersteinEDist_sq`, `syncNormConst_pos_of_nontrivial`, `populationSynchrony_map_isometryEquiv` |
| Section 3.1, Proposition 1 (`prop:continuity`, Appendix A) | [`Properties.lean`](Papers/arxiv_2406_15987/Properties.lean) | `continuous_frechetVariance`, `continuous_populationSynchrony`, `tendsto_populationSynchrony_of_tendsto` |
| Section 3.2, Proposition 2 (`prop:vardelta`, Appendix B) | [`Properties.lean`](Papers/arxiv_2406_15987/Properties.lean) | `exists_maximizer_frechetVariance`, `exists_populationSynchrony_eq_zero`, `frechetVariance_eq_zero_iff`, `populationSynchrony_mem_Icc`, `populationSynchrony_eq_one_iff` |
| Section 3.3, Proposition 3 (`prop:metric_rescale`, Appendix C) | [`Properties.lean`](Papers/arxiv_2406_15987/Properties.lean) | `RescaledMetric`, `frechetVariance_rescaledMetric`, `syncNormConst_rescaledMetric`, `populationSynchrony_rescaledMetric` |
| Section 3.4, Proposition 4 (`prop:approximability`, Appendix D) | [`Properties.lean`](Papers/arxiv_2406_15987/Properties.lean) | `abs_sqrt_frechetVariance_sub_le`, `abs_syncNormConst_sub_le`, `abs_populationSynchrony_sub_le` |
| Section 4, Example 1 (`exp:compact_interval`) | [`Examples.lean`](Papers/arxiv_2406_15987/Examples.lean) | `frechetVariance_Icc_le`, `frechetVariance_Icc_eq_iff`, `syncNormConst_Icc`, `uniformIccMeasure`, `frechetVariance_uniformIcc`, `populationSynchrony_uniformIcc` |
| Section 4, Example 2 (`exp:compact_subset_Rn`) | [`Examples.lean`](Papers/arxiv_2406_15987/Examples.lean) | `hypercube`, `isCompact_hypercube`, `frechetVariance_hypercube_le`, `hypercubeCornersUniform`, `frechetVariance_hypercubeCornersUniform`, `syncNormConst_hypercube` |
| Section 4, Example 3, Proposition 5 (`prop:circle_var_max`) | [`Examples.lean`](Papers/arxiv_2406_15987/Examples.lean) | `dist_unitAddCircle_coe`, `frechetVariance_haarAddCircle`, `frechetVariance_unitAddCircle_le`, `frechetVariance_unitAddCircle_eq_iff`, `syncNormConst_unitAddCircle` |
| Section 4, Example 4, Proposition 6 (`prop:finite_cyclic_var_max`, Appendix E) | [`DiscreteCircles.lean`](Papers/arxiv_2406_15987/DiscreteCircles.lean) | `DiscreteCircleSet`, `discreteCircleUniform`, `one_dotProduct_rowCirculant_mulVec`, `exists_lt_of_sum_eq_mul_of_exists_ne`, `frechetVariance_discreteCircleSet_le`, `syncNormConst_discreteCircleSet_sq_closed`, `abs_populationSynchrony_sub_discreteCircle_lt`, `circulant_four_nonunique_maximizer`, `eq_uniform_of_isUnit_rowCirculant` |
| Section 4, Example 5 (`exp:discrete_circle_general`) | [`DiscreteCircles.lean`](Papers/arxiv_2406_15987/DiscreteCircles.lean) | `GeneralDiscreteCircleSet`, `dist_generalDiscreteCircle_eq`, `frechetVariance_generalCircleThree_unif`, `syncNormConst_generalCircleThree_sq`, `populationSynchrony_generalCircleThree_unif` |
| Section 5.1, Proposition 7 (`prop:finite_state_lp_problem`, Appendix F) | [`FiniteLP.lean`](Papers/arxiv_2406_15987/FiniteLP.lean) | `sqDistMatrixFin`, `probabilityMeasureEquivProbVec`, `IsFiniteLPFeasible`, `IsFiniteLPOptimal`, `IsStandardFiniteLPFeasible`, `IsStandardFiniteLPOptimal`, `isStandardFiniteLPOptimal_iff`, `exists_isDualOptimal_of_isStandardFiniteLPOptimal` |
| Section 5.2, Proposition 8 (`prop:complexity_empirical_circle`, Appendix H) | [`EmpiricalCircle.lean`](Papers/arxiv_2406_15987/EmpiricalCircle.lean) | `empiricalCircleMeasure`, `wassersteinEDist_sq_empiricalCircle`, `antipodalPoint`, `convexOn_integral_dist_sq_empiricalCircle`, `empiricalCircleCandidates`, `empiricalCircleCandidates_card_le`, `frechetVariance_empiricalCircle_eq_inf'`, `prop_complexity_empiricalCircle` |
| Section 6.2 (`sec:synchloss_var`, `sec:replication`, `ssec:boundary`) | [`Dynamics.lean`](Papers/arxiv_2406_15987/Dynamics.lean) | `populationSynchrony_phaseShift_constVelocity`, `greischarMatrix`, `populationSynchrony_greischarMeasure_one`, `populationSynchrony_greischarMeasure_add_four`, `tendsto_populationSynchrony_greischarMeasure_uniform_one`, `populationSynchrony_arcUniformMeasure`, `populationSynchrony_map_discretizeFour_interior`, `populationSynchrony_map_discretizeFour_symmetric`, `le_populationSynchrony_map_discretizeFour` |
| Formalization notes and repairs | [`Errata.lean`](Papers/arxiv_2406_15987/Errata.lean) | `erratum_uniformIcc_synchrony_ne`, `repaired_uniformIcc_synchrony`, `erratum_arcUniform_synchrony_ne`, `repaired_arcUniform_synchrony`, `erratum_algorithmH1_loop_cutoff`, `erratum_algorithmH1_missing_abs`, `repaired_algorithmH1_barycenter` |
