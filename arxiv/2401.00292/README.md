# Interval Representations of Pareto Optimal Outcomes for Large-Scale Bi- and Tri-Criteria MIP Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 formalization of the multi-objective mixed-integer programming (MOMIP) interval-representation framework (`Chute` / `Chute1` / `Chute2` and `FindUpperShell`) from Filcek and Miroforidis (`arXiv:2401.00292v1`, submitted 2023-12-30), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All discrepancies below refer strictly to the compiled TeX source (`INFORMATICA_Filcek_Miroforidis_2023.tex`, ending at `\end{document}`) of `arXiv:2401.00292v1` (submitted 2023-12-30).

1. **`FindUpperShell` loop guard allows $\lambda'_l = 0$ (Section 4.1, Algorithm `FindUpperShell`, line 6 and paragraph immediately following the algorithm)**
   - **Compiled source text**: In Algorithm `FindUpperShell`, line 6 breaks out of the coordinate-decrement loop only when $\lambda'_l - \frac{\delta}{k-1} < 0$, and the paragraph immediately following the algorithm states: *"The exit condition of the 'while' loop ensures that $\lambda'_l > 0,\ l = 1,\ldots,k$."*
   - **Note**: When $\lambda'_l = \frac{\delta}{k - 1}$, the strict inequality $\lambda'_l - \frac{\delta}{k-1} < 0$ is false, so the algorithm executes the decrement $\lambda'_l := \lambda'_l - \frac{\delta}{k - 1} = 0$ and invokes $\mathrm{ChebRLX}(X'_0(\mu), \lambda')$ with a zero coordinate weight $\lambda'_l = 0$. At $\lambda'_l = 0$, the augmented Chebyshev objective may yield weakly Pareto optimal solutions in a single-objective limit where $\rho$ is absent, and literally violates $\lambda'_l > 0$.
   - **Witnesses**:
     - Abstract MOMIP counterexample (`k = 3`, $\lambda = (1/2, 1/8, 3/8) > 0$, $\sum \lambda_l = 1$, $\gamma = 2$, $\bar{l} = 0$): `MOMIPProblem.exists_raw_probe_not_pos` in `Papers/arxiv_2401_00292/SurrogateAndChute.lean` constructs the raw probe vector $w = (3/4, 0, 1/4)$ with $w_1 = 0$.
     - Bounded standard 0-1 MOMKP counterexample: `erratum1_momkp_raw_probe_zero` in `Papers/arxiv_2401_00292/MOMKPExamples.lean` exhibits the same raw probe $w_1 = 0$ on `triCriteriaMOMKP` (`n = 3, m = 2, k = 3`).
   - **Formalization**: Replace the strict break condition $\lambda'_l - \frac{\delta}{k - 1} < 0$ in line 6 of `FindUpperShell` with the non-strict condition $\lambda'_l - \frac{\delta}{k - 1} \le 0$ (`probeGuard true` in `SurrogateAndChute.lean`). Proved in `MOMIPProblem.findUpperShellLoop_probes_pos` and `MOMIPProblem.findUpperShell_probes_pos`: every queried probing vector satisfies $0 < w_l$ for all $l$ and $\sum_l w_l = 1$.

2. **`FindUpperShell` unguarded upper-bound assignment can exceed $y^*_{\bar{l}}$ (Section 4.1, Algorithm `FindUpperShell`, lines 1 and 13, and following paragraphs)**
   - **Compiled source text**: Line 1 of Algorithm `FindUpperShell` initializes $U_{\bar{l}}(S^{\bar{l}}_U, \lambda) := y^*_{\bar{l}}$. Line 13 sets $U_{\bar{l}}(S^{\bar{l}}_U, \lambda) := f_{\bar{l}}(x)$ unconditionally whenever $x \in S^{\bar{l}}_U$ fulfills the location conditions of Lemma 1, and the second paragraph following the algorithm states: *"Otherwise, an upper bound better than $y^*_{\bar{l}}$ is returned as well as the upper shell."*
   - **Note**: Because elements $x$ of a surrogate upper shell solve $\mathrm{ChebRLX}(X'_0(\mu), \lambda')$ over the relaxed feasible set $X'_0(\mu) \supseteq X_0$, an infeasible relaxed solution $x \in X'_0(\mu) \setminus X_0$ can achieve $f_{\bar{l}}(x) > y^*_{\bar{l}}$ while still satisfying $L_{\bar{l}} \le f_{\bar{l}}(x)$ and $f_l(x) \le L_l$ for $l \neq \bar{l}$. Assigning $U_{\bar{l}} := f_{\bar{l}}(x)$ without capping by $y^*_{\bar{l}}$ (the fallback initialized in line 1) can therefore return an upper bound strictly worse than $y^*_{\bar{l}}$.
   - **Witness**: `erratum2_momkp_raw_upperBound_gt_yStar` in `Papers/arxiv_2401_00292/MOMKPExamples.lean` constructs a standard 3-item, 2-constraint, bi-criteria 0-1 MOMKP (`erratum2MOMKP`) with $y^* = (11, 11) > (10, 10) = \hat{y}$, $\rho = 1/1000$, $\lambda = (1/2, 1/2)$, $\gamma = 2$, and optimal incumbent $e_1$, where raw `FindUpperShell` (`findUpperShellRaw`) returns $U_0 = 20 > 11 = y^*_0$, while the capped version returns $U_0 = 11$.
   - **Formalization**: Replace the assignment inside line 13 with $U_{\bar{l}}(S^{\bar{l}}_U, \lambda) := \min(y^*_{\bar{l}}, f_{\bar{l}}(x))$ (`findUpperShell` with `capUpper = true`). Proved in `MOMIPProblem.findUpperShellLoop_snd_le_yStar` and `MOMIPProblem.findUpperShell_sound`: under the relaxation solver hypotheses, $f_{\bar{l}}(x^{P_{opt}}(\lambda)) \le U_{\bar{l}} \le y^*_{\bar{l}}$ holds whenever $f_{\bar{l}}(x^{P_{opt}}(\lambda)) \le y^*_{\bar{l}}$ (for instance when $\hat{y}_{\bar{l}} \le y^*_{\bar{l}}$).

## Source & Attribution

- **Title**: *A general framework for providing interval representations of Pareto optimal outcomes for large-scale bi- and tri-criteria MIP problems*
- **Author(s)**: Grzegorz Filcek, Janusz Miroforidis
- **Copyright**: Copyright © 2024 Grzegorz Filcek, Janusz Miroforidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.00292v1 (`arXiv:2401.00292v1`, submitted 2023-12-30); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2401.00292v1` (compiled TeX `INFORMATICA_Filcek_Miroforidis_2023.tex` ending at `\end{document}`, excluding `%`-commented draft blocks).
- **Scope boundary**: All mathematical definitions, scalarization characterizations, parametric lower/upper bound theorems, relaxation lemmas, finite termination and invariant proofs for `FindUpperShell`, soundness of `Chute`/`Chute1`/`Chute2`, the 0-1 MOMKP embedding and finite-domain solver, and concrete bi- and tri-criteria MOMKP witnesses are formalized from Sections 2–5. Empirical runtime tables (`Time S_U (s)` from Gurobi 10.0.0 on the Beasley OR-Library 500-variable benchmark files, which are not bundled in the arXiv source) and the informal black-box `Suboptimal` subgradient stopping heuristic are outside formal scope; `Chute2` is parameterized over any valid surrogate multiplier vector $\tilde{\mu} \ge 0$, $\tilde{\mu} \neq 0$.

## Section-to-Module Map

| Paper section / items | Lean module | Main formalized declarations |
|:--- |:--- |:--- |
| Section 2 (Equations (1)–(3)) | `Papers.arxiv_2401_00292.MOMIPAndChebyshev` | `MOMIPProblem`, `domain`, `feasibleSet`, `Dominates`, `IsParetoOptimal`, `paretoSet`, `paretoFront`, `augChebObj`, `isGeoffrionProperlyEfficient_iff_exists_isMinOn_augChebObj`, `linearizedFeasible`, `isMinOn_augChebObj_iff_isMinOn_linearized` |
| Section 3 (Lemma 1, Equations (4)–(5)), Section 4.1 (Lemmas 2–3), Section 5.5 | `Papers.arxiv_2401_00292.ShellsAndBounds` | `IsLowerShell`, `IsUpperShell`, `combineLowerShells`, `combineUpperShells`, `lowerBoundCoord`, `lowerBoundCoord_le`, `IsUpperBoundSource`, `lemma1_upperBound_of_upperShell`, `upperBoundCoord`, `le_upperBoundCoord`, `intervalRepr`, `outcome_mem_intervalRepr`, `paretoSuboptGap`, `lemma2_not_dominated_of_isMinOn_relaxation`, `lemma3_isUpperShell_singleton_of_paretoOptimal_relaxation` |
| Section 4 (Section 4.1, Algorithm `FindUpperShell`, Equation (6), Algorithm `Chute`) | `Papers.arxiv_2401_00292.SurrogateAndChute` | `IsValidSurrogateMultipliers`, `surrogateFeasibleSet`, `surrogate_weak_duality`, `surrogate_dual_le_primal`, `probeStep`, `probeGuard`, `findUpperShellLoop`, `findUpperShell`, `findUpperShellRaw`, `findUpperShellLoop_fuel_indep`, `findUpperShellLoop_probes_sum_one`, `findUpperShell_probes_pos`, `findUpperShell_sound`, `chute`, `chute1`, `chute2`, `chute_isLowerShell`, `chute_isUpperShell`, `outcome_mem_chute_intervalRepr`, `exists_raw_probe_not_pos` |
| Section 5 (Equation (7), Sections 5.3–5.5) | `Papers.arxiv_2401_00292.MOMKPExamples` | `MOMKPInstance`, `MOMKPInstance.toMOMIP`, `toMOMIP_feasibleSet_finite`, `surrogateSet`, `solveOnFinset`, `solveMOMKP`, `gammaNonmono_chute1_strict_worsening`, `chute2_strictly_tighter_than_chute1`, `triCriteria_chute_witness`, `erratum1_momkp_raw_probe_zero`, `erratum2_momkp_raw_upperBound_gt_yStar` |
| Umbrella entrypoint | `Papers.arxiv_2401_00292` | Public re-export of all four modules |
