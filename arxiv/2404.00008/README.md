# Best Free Knot Linear Spline Approximation and Its Application to Neural Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2404.00008v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Source inspected: D. K. Pham, V. Peiris, and N. Sukhorukova, *"Best free knot linear spline
approximation and its application to neural networks"*, `arXiv:2404.00008v1`
(`mainArxiv.tex`).

All theorems in Sections 2, 3, and 4 (`\label{thm:cheb}`, the Section 3 MILP reformulations, and
Theorem 4.1 `\label{thm:sufficient}`) hold as stated. Two minor statement discrepancies in the
numerical discussion of Section 5 were identified and verified with
machine-checked proofs in `Papers/arxiv_2404_00008/Benchmarks.lean`:

---

### 1. Subinterval Alternation Claim for $f_2(t) = \sqrt{|t - 0.75|}$ (Section 5, p. 8, line 422)

- **Source location**: `mainArxiv.tex`, Section 5, lines 422–423 (`arXiv:2404.00008v1`):
  > *"For functions $f_1$, $f_2$, $f_3$ and $f_4$ the mixed-integer based models terminated at
  > points that satisfy the sufficient optimality conditions (theorem~\ref{thm:sufficient}). In the
  > case of the function~$f_3$, where the optimal approximation is represented by a single interval,
  > there are four alternating points, while for the functions~$f_1$, $f_2$ and $f_4$ there are
  > three alternating points in each subinterval (the knot $\theta$ is one of the alternating
  > points)."*
- **Mathematical observation**:
  For $f_2(t) = \sqrt{|t - 3/4|}$ on $[-1, 1]$, the knot $\theta = 3/4$ reported in Table 1 is indeed globally optimal, attaining the exact minimum uniform error
  $$E^* = \frac{\sqrt{7}}{16} \approx 0.165359$$
  (matching the `0.165` entry in Table 1). However, on the right subinterval $[3/4, 1]$ of length
  $1/4$, $f_2(t) = \sqrt{t - 3/4}$ has best uniform affine approximation error only
  $1/16 = 0.0625 < \sqrt{7}/16$: specifically, the affine map $g(t) = 2(t - 3/4) + 1/16$ satisfies
  $|f_2(t) - g(t)| \le 1/16$ for all $t \in [3/4, 1]$. Consequently, no affine piece on $[3/4, 1]$
  can equioscillate at three points with amplitude $\sqrt{7}/16$ (at most two extreme points can
  occur on $[3/4, 1]$, e.g. $t = 3/4$ and $t = 1$ for slope $2 - \sqrt{7}/2$). More generally, no
  one-knot linear spline on $[-1, 1]$ can satisfy Theorem 4.1 for $f_2$, in either the continuous
  Chebyshev norm on $[-1, 1]$ or the discretised Chebyshev norm on the step-$10^{-3}$ grid
  `benchmarkGrid`. This also demonstrates that the sufficient optimality conditions of Theorem 4.1
  are not necessary for global optimality.
- **Lean 4 verification (`Papers/arxiv_2404_00008/Benchmarks.lean`)**:
  - Exact global optimality at $\theta = 3/4$:
    `Papers.arxiv_2404_00008.bestOneKnotError_benchmarkF2` (`= √7 / 16`) and
    `Papers.arxiv_2404_00008.isBestOneKnotSpline_benchmarkF2`.
  - Continuous-domain counterexamples to Theorem 4.1 on $f_2$:
    `Papers.arxiv_2404_00008.not_subinterval_three_alternating_benchmarkF2` and
    `Papers.arxiv_2404_00008.not_sufficient_conditions_benchmarkF2`.
  - Discretised ($h = 10^{-3}$) counterexamples to Theorem 4.1 on $f_2$:
    `Papers.arxiv_2404_00008.not_discrete_subinterval_three_alternating_benchmarkF2` and
    `Papers.arxiv_2404_00008.not_discrete_sufficient_conditions_benchmarkF2`.

---

### 2. Interior Pole of $f_5(t) = 1 / (t^{25} + 0.5)$ on $[-1, 1]$ (Section 5, p. 8, line 400)

- **Source location**: `mainArxiv.tex`, Section 5, line 400 and line 478 (`arXiv:2404.00008v1`):
  > *"5. $f_5 = 1/(t^{25}+0.5)$; this is a very complex function for approximating by a continuous
  > piecewise linear function with only two linear pieces. The structure of the approximation
  > drastically changes when the discretisation step is changing."*
- **Mathematical observation**:
  Section 2.1 formulates the continuous problem for continuous functions on
  $[c, d]$. On $[-1, 1]$, the denominator $t^{25} + 1/2$ vanishes at the irrational point
  $t_0 = -(1/2)^{1/25} \in (-1, 0)$, so $f_5$ has a vertical asymptote inside $(-1, 0)$ and is
  unbounded on $[-1, 1]$. By contrast, for every rational number $q \in \mathbb{Q}$, $q^{25} + 1/2
  \ne 0$ (since $2 p^{25} = -r^{25}$ has no nontrivial integer solutions by parity), so $f_5$ is
  finite at every rational discretisation node—including every point of the step-$10^{-3}$ grid
  `benchmarkGrid`—while its discrete maximum grows arbitrarily large as grid points approach $t_0$.
- **Lean 4 verification (`Papers/arxiv_2404_00008/Benchmarks.lean`)**:
  - Existence of the pole in $(-1, 0)$ and unboundedness on $[-1, 1]$:
    `Papers.arxiv_2404_00008.exists_pole_benchmarkF5_Ioo` and
    `Papers.arxiv_2404_00008.unbounded_benchmarkF5_Icc`.
  - Non-vanishing of the denominator at all rational points and on `benchmarkGrid`:
    `Papers.arxiv_2404_00008.benchmarkF5_denom_ne_zero_of_rat` and
    `Papers.arxiv_2404_00008.benchmarkF5_denom_ne_zero_benchmarkGrid`.

## Source & Attribution

- **Title**: *Best free knot linear spline approximation and its application to neural networks*
- **Author(s)**: Vinesha Peiris, Duy Khoa Pham, Nadezda Sukhorukova (listed on the compiled manuscript title line as D. K. Pham, V. Peiris, and N. Sukhorukova)
- **Copyright**: Copyright © 2024 Vinesha Peiris, Duy Khoa Pham, Nadezda Sukhorukova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00008 (`arXiv:2404.00008v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

All mathematical definitions, theorems, mixed-integer linear programming reformulations, sufficient
optimality conditions, and analytical properties of the numerical benchmark suite in
`arXiv:2404.00008v1` (`mainArxiv.tex`) are formalized under standard Lean axioms inside
`namespace Papers.arxiv_2404_00008` (zero external megatheorem axioms and zero open-conjecture
hypotheses):

- **Section 2 — Preliminaries (`Papers/arxiv_2404_00008/Defs.lean`)**:
  Continuous (`eq:free_cont`) and discretised (`eq:free_disc`) free-knot linear spline Chebyshev
  approximation problems; one-internal-knot linear splines, joined two-piece affine equivalence, and
  single-piece vs. two-distinct-piece characterizations; Chebyshev's polynomial alternation theorem
  (`thm:cheb`) and its degree-`1` specialization; single-neuron ReLU knot regimes (`w > 0`, `w < 0`,
  `w = 0`) and one-hidden-layer ReLU networks (`reluHiddenNet`), proving that an `n`-node hidden
  layer produces at most `n` internal knots in `(c, d)` and realizes every `n`-subinterval linear
  spline.
- **Section 3 — Mixed-Integer Linear Programming Approach (`Papers/arxiv_2404_00008/MILP.lean`)**:
  Exact representation of every one-internal-knot linear spline on `[c, d]` as either a pointwise
  maximum (`maxTwoAffine`) or pointwise minimum (`minTwoAffine`) of two affine functions; soundness,
  Big-`M` feasibility characterization, sign-reflection duality, and optimal-value equivalence of
  the Maximum MILP (`eq:maxci`–`eq:max_gr3`) and Minimum MILP (`eq:mindi`–`eq:min_gr3`), proving
  that `min (maxMILPOptValue t f M) (minMILPOptValue t f M)` recovers `bestDiscreteOneKnotError`.
- **Section 4 — Sufficient Optimality Conditions (`Papers/arxiv_2404_00008/Optimality.lean`)**:
  Three-point affine alternation lower bounds, knot-crossing inequalities (`eq:theta1`,
  `eq:theta2`), four-point free-knot de la Vallée Poussin lower bounds, and both branches of the
  sufficient optimality theorem (`thm:sufficient`) in continuous and discretised Chebyshev norms:
  (1) two distinct affine pieces with at least three alternating extreme points on each subinterval
  `[c, θ]` and `[θ, d]`, and (2) a single affine piece with at least four alternating extreme points
  on `[c, d]`.
- **Section 5 — Numerical Experiments (`Papers/arxiv_2404_00008/Benchmarks.lean`)**:
  The `h = 10⁻³` grid `benchmarkGrid` on `[-1, 1]` and all five test functions `f₁, ..., f₅`
  (`tab:res`, `fig:f1`–`fig:f5`): exact global optima and sufficient-condition certificates for
  `f₁(t) = √|t|` (error `1 / 8 = 0.125` at `θ = 0`, including `M = 300` MILP optimality) and
  `f₃(t) = sin(2π t)` (error `1` on a single zero piece, including `M = 10⁴` MILP optimality);
  exact global optimality for `f₂(t) = √|t - 3 / 4|` (error `√7 / 16 ≈ 0.16536` at `θ = 0.75`)
  together with a proof that no one-knot spline satisfies the subinterval three-point alternation
  condition on `f₂`; concavity and strict `min`-branch optimality bounds (`< 9 / 25` vs. `≥ 3 / 2`
  on `maxTwoAffine`) for `f₄(t) = t³ - 3t² + 2`; sharp width-`1` ReLU network lower bounds (`≥ 1 / 2`
  on `f₁` and `≥ 1` on `f₄`, matching the empirical ADAM/ADAMAX errors in Table 1 when no direct
  linear skip term is present); and analysis of the interior pole of `f₅(t) = 1 / (t²⁵ + 0.5)` vs.
  rational-grid regularity. Empirical solver wall-clock timings and stochastic ADAM/ADAMAX training
  trajectories in Table 1 are numerical runtime measurements rather than mathematical theorems.

## Module Mapping

| Paper section (`mainArxiv.tex`) | Lean module | Key declarations (`Papers.arxiv_2404_00008`) |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2404_00008.lean` | Re-exports all modules for `arXiv:2404.00008v1` |
| Section 2 | `Papers/arxiv_2404_00008/Defs.lean` | `freeKnotSpline`, `bestFreeKnotError`, `discreteChebyshevDev`, `oneKnotSpline`, `IsBestOneKnotSpline`, `IsBestDiscreteOneKnotSpline`, `chebyshev_alternation_iff`, `reluHiddenNet`, `card_reluNetInternalKnots_le`, `exists_reluHiddenNet_eq_freeKnotSpline` |
| Section 3 | `Papers/arxiv_2404_00008/MILP.lean` | `maxTwoAffine`, `minTwoAffine`, `exists_oneKnotSpline_eqOn_iff_maxTwoAffine_or_minTwoAffine`, `IsMaxMILPFeasible`, `IsMinMILPFeasible`, `maxMILPOptValue`, `minMILPOptValue`, `min_milpOptValue_eq_bestDiscreteOneKnotError` |
| Section 4 | `Papers/arxiv_2404_00008/Optimality.lean` | `HasAtLeastAlternatingPointsOn`, `affine_lt_at_knot_of_left_cross`, `affine_gt_at_knot_of_right_cross`, `isBestOneKnotSpline_of_sufficient_conditions`, `isBestDiscreteOneKnotSpline_of_sufficient_conditions` |
| Section 5 | `Papers/arxiv_2404_00008/Benchmarks.lean` | `benchmarkGrid`, `benchmarkF1`–`benchmarkF5`, `bestOneKnotError_benchmarkF1`, `maxMILPOptValue_benchmarkF1`, `half_le_norm_reluHiddenNet_one_benchmarkF1`, `bestOneKnotError_benchmarkF2`, `not_subinterval_three_alternating_benchmarkF2`, `bestOneKnotError_benchmarkF3`, `one_le_norm_reluHiddenNet_one_benchmarkF4`, `exists_pole_benchmarkF5_Ioo`, `benchmarkF5_denom_ne_zero_of_rat` |
