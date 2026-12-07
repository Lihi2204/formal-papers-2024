# Asymptotic Lower Bounds for the Feedback Arc Set Problem in Random Graphs

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Harvey Diamond, Mark Kon, and Louise Raphael, *Asymptotic Lower Bounds for the Feedback Arc Set Problem in Random Graphs* (`arXiv:2409.16443`, publication date `2025-07-09`).

## Source & Attribution

- **Title**: *Asymptotic Lower Bounds for the Feedback Arc Set Problem in Random Graphs*
- **Author(s)**: Harvey Diamond, Mark Kon, Louise Raphael
- **Copyright**: Copyright © 2025 Harvey Diamond, Mark Kon, Louise Raphael (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16443 (`arXiv:2409.16443v3`, publication date `2025-07-09`); DOI: https://doi.org/10.61091/jcmcc128-17; *Journal of Combinatorial Mathematics and Combinatorial Computing* 128:267–277, November 2025 (compiled source `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2409_16443/*.lean` and [`Papers/arxiv_2409_16443.lean`](Papers/arxiv_2409_16443/)) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes all mathematical definitions, constructions, equations, intermediate bounds, lemmas, theorems, and corollaries in the compiled source `main.tex` (Abstract and Sections 1–5) inside `namespace Papers.arxiv_2409_16443`.
- **Formalization Notes**:
  - **Left-tail deviation regime in Theorem 2.2**: Following Section 2 (`main.tex:150`, $k < M / 2$) and Hoeffding's left-tail inequality (`main.tex:160–166`), the deviation parameter in Theorem 2.2 (`Papers.arxiv_2409_16443.measureReal_rawBackwardLeEvent_le_exp`) is taken non-negative (`0 ≤ t`).
  - **Valid edge-count sequences in Corollary 3.1.1**: In `Papers.arxiv_2409_16443.tendsto_measureReal_fasGeEvent_one` and `Papers.arxiv_2409_16443.tendsto_measureReal_fasGtEvent_one`, edge-count sequences `M : ℕ → ℕ` are required to satisfy `0 < M n ∧ M n ≤ n.choose 2` eventually as $n \to \infty$ so that the model $G(n, M(n))$ is eventually nonempty and the ratio $\frac{n \log n}{M(n)}$ involves genuine division by a positive edge count.
  - **Section 4 empirical figure comparisons**: Section 4 compares the theoretical lower-bound curve $M\left(\frac{1}{2} - \sqrt{\frac{\log n}{\Delta_{av}}}\right)$ and the half-deviation heuristic curve $M\left(\frac{1}{2} - \frac{1}{2}\sqrt{\frac{\log n}{\Delta_{av}}}\right)$ against digitized algorithmic plots from K. Hanauer's Master's thesis (`hanauer_red1.jpg`, `hanauer_red2.jpg`, `hanauer_low_density_red.jpg`, `hanauer50_p_red.jpg`). The analytic curves and their midpoint/ordering relations are formalized in [`AsymptoticBounds.lean`](Papers/arxiv_2409_16443/AsymptoticBounds.lean); the visual curve overlays carry no additional theorem obligation.

## Module Map & Source Correspondence

| Source location (`arXiv:2409.16443`) | Mathematical content | Lean declarations (`namespace Papers.arxiv_2409_16443`) | Module |
|:--- |:--- |:--- |:--- |
| Section 1 (`L81, L99–101, L116`) & Section 2 (`L125–135`) | Adjacency matrix $A(D)$, upper/lower triangular counts $X(A)$ and $Y(A)$, vertex permutation conjugation $P^T A P$ (using Mathlib's `Equiv.Perm.permMatrix`), two-stage upper-triangular relocation construction, uniform random oriented model $G(n, M)$, and tournament specialization $M = \binom{n}{2}$ | `adjMatrix_mapEquiv_eq_transpose_mul_mul`, `forwardArcCount_id_eq_sum_adjMatrix`, `backwardArcCount_id_eq_sum_adjMatrix`, `fromUpperLocations`, `upperLocations`, `relocatedLocations`, `orientedErdosRenyiSet`, `orientedErdosRenyiMeasure`, `ncard_orientedErdosRenyiSet_backwardArcCount_eq`, `ncard_orientedErdosRenyiSet`, `orientedErdosRenyiMeasure_choose_two_eq_uniformTournamentMeasure`, `map_mapEquiv_perm_orientedErdosRenyiMeasure` | [`Formulation.lean`](Papers/arxiv_2409_16443/Formulation.lean) |
| Section 2 (`L131, L150, L164, L171`) | Exact $\mathrm{Bin}(M, 1/2)$ distribution of $\mathbf{Y}$, expectation $E[\mathbf{Y}] = M/2$, and variance $\mathrm{Var}(\mathbf{Y}) = M/4$ | `hasLaw_backwardArcCount_orientedErdosRenyiMeasure`, `hasLaw_cast_backwardArcCount_orientedErdosRenyiMeasure`, `integral_backwardArcCount_orientedErdosRenyiMeasure`, `variance_backwardArcCount_orientedErdosRenyiMeasure` | [`Formulation.lean`](Papers/arxiv_2409_16443/Formulation.lean) |
| Section 2, Lemma 2.1 (`L138–146`) | Permutation union identity $E^* = E$ and factorial bound $\Pr(\mathbf{Y}^* \le k) \le n! \Pr(\mathbf{Y} \le k)$ | `fasLeEvent`, `rawBackwardLeEvent`, `mem_fasLeEvent_iff_exists_perm_of_isLoopless`, `fasLeEvent_inter_isLoopless_eq_iUnion`, `measureReal_fasLeEvent_le_factorial_mul` | [`BasicInequalities.lean`](Papers/arxiv_2409_16443/BasicInequalities.lean) |
| Section 2, Theorem 2.2 (`L154–168`) | Hoeffding's left-tail inequality and binomial tail bound $\Pr(\mathbf{Y} \le M(1/2 - t)) \le \exp(-2 M t^2)$ | `hoeffding_inequality_sum_le`, `binomial_half_measureReal_le_exp`, `measureReal_rawBackwardLeEvent_le_exp` | [`BasicInequalities.lean`](Papers/arxiv_2409_16443/BasicInequalities.lean) |
| Section 2, Remark (`L171–179`) | Normal-scale tail inequality $\Pr(\mathbf{Y} - M/2 \le -s \sqrt{M/4}) \le \exp(-s^2/2)$ | `measureReal_backwardArcCount_sub_half_le_neg_mul_sqrt` | [`BasicInequalities.lean`](Papers/arxiv_2409_16443/BasicInequalities.lean) |
| Section 3, Equation (1) (`L186–188`) | Combined factorial-exponential bound $\Pr(\mathbf{Y}^* \le M(1/2 - t)) \le n! \exp(-2 M t^2)$ | `measureReal_fasLeEvent_le_factorial_mul_exp` | [`BasicInequalities.lean`](Papers/arxiv_2409_16443/BasicInequalities.lean) |
| Section 3, Proof of Theorem 3.1 (`L196–200`) | Stirling's upper bound $\log(n!) \le n \log n - n + \frac{1}{2}\log(2\pi n) + \frac{1}{12n}$, constant rounding $\sqrt{2\pi n}\exp(-n + \frac{1}{12n}) \le 3\sqrt{n}e^{-n}$, and intermediate upper-tail inequalities | `log_factorial_le_stirling_upper`, `factorial_le_sqrt_two_pi_mul_exp`, `sqrt_two_pi_mul_exp_neg_add_inv_twelve_le_three`, `measureReal_fasLeEvent_fasLowerThreshold_le_stirling_bound`, `measureReal_fasLeEvent_fasLowerThreshold_le_three_mul_sqrt_mul_exp_neg` | [`AsymptoticBounds.lean`](Papers/arxiv_2409_16443/AsymptoticBounds.lean) |
| Abstract (`L70`) & Section 3, Theorem 3.1 (`L190–202`) | Average vertex degree $\Delta_{av} = 2M/n$ and asymptotic lower bound $\Pr\left(\mathbf{Y}^* \ge M\left(\frac{1}{2} - \sqrt{\frac{\log n}{\Delta_{av}}}\right)\right) \ge 1 - 3\sqrt{n}e^{-n}$ | `avgDegree`, `avgDegree_eq_sum_inDegree_add_outDegree_div`, `fasDeviation`, `fasLowerThreshold`, `fasGeEvent`, `fasGtEvent`, `one_sub_three_mul_sqrt_mul_exp_neg_le_measureReal_fasGeEvent`, `one_sub_three_mul_sqrt_mul_exp_neg_le_measureReal_fasGtEvent`, `tendsto_three_mul_sqrt_mul_exp_neg_zero`, `tendsto_one_sub_three_mul_sqrt_mul_exp_neg_one` | [`AsymptoticBounds.lean`](Papers/arxiv_2409_16443/AsymptoticBounds.lean) |
| Section 1 (`L102`) & Section 3, Corollary 3.1.1 (`L206–208`) | Asymptotic concentration $\Pr(\mathbf{Y}^* \ge M(1/2 - \epsilon)) \to 1$ and $\Pr(\mathbf{Y}^* > (M/2)(1 - \epsilon)) \to 1$ when $\frac{n \log n}{M} \to 0$ | `tendsto_measureReal_fasGeEvent_one`, `tendsto_measureReal_fasGtEvent_one` | [`AsymptoticBounds.lean`](Papers/arxiv_2409_16443/AsymptoticBounds.lean) |
| Section 4 (`L211–226`) | Theoretical lower-bound curve, half-deviation heuristic curve, expected edge count of $ER(n, p)$, and concrete non-vacuity witnesses | `fasLowerBoundCurve`, `fasHeuristicCurve`, `erdosRenyiExpectedEdges`, `fasHeuristicCurve_eq_midpoint`, `fasLowerBoundCurve_lt_fasHeuristicCurve_lt_half`, `exists_tournament_sequence_corollary_witness`, `exists_positive_threshold_witness` | [`AsymptoticBounds.lean`](Papers/arxiv_2409_16443/AsymptoticBounds.lean) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2409_16443'
lake exe axioms --module 'Papers.arxiv_2409_16443'
```
