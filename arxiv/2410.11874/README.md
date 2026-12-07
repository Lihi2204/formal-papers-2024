# On the Time Complexity Analysis of Numerical Percolation Threshold Estimation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel García Solla, *"On the time complexity analysis of numerical
percolation threshold estimation"* (`arXiv:2410.11874v2`), verified under standard Lean axioms and
exported from `Papers/arxiv_2410_11874.lean` under namespace `Papers.arxiv_2410_11874`.

## Source & Attribution

- **Title:** *On the time complexity analysis of numerical percolation threshold estimation*
- **Author(s):** Daniel García Solla
- **Copyright:** Copyright © 2024 Daniel García Solla (retained under CC BY 4.0).
- **Source:** https://arxiv.org/abs/2410.11874 (`arXiv:2410.11874`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** Pursuant to Section 5 of CC BY 4.0, the original source work is
  provided by the licensor "as-is" and "as-available", without representations or warranties of any
  kind, express, implied, statutory, or other (including warranties of title, merchantability,
  fitness for a particular purpose, non-infringement, accuracy, or absence of defects).
- **Modifications / Adaptation Notice:** This directory contains an AI-generated Lean 4
  formalization adapted from the mathematical statements and proofs of `arXiv:2410.11874`.
  Definitions, theorem statements, and proofs have been translated into Lean 4 and paired with
  reusable supporting modules in `PaperLib`; minor algebraic repairs noted in
  *Formalization Notes* below were made where needed for mechanical verification. Nothing in this
  adaptation implies endorsement by, or affiliation with, the original author.

## Module Structure

- `Papers/arxiv_2410_11874/Defs.lean`: 1D path, 2D Moore/von Neumann, and 3D Moore `SimpleGraph`
  carriers, exact connected-component cluster statistics, site percolation and dual left-to-right
  von Neumann blocking, executable Algorithm 1 (`PercolationState`, `initState`, `dfsHelper`,
  `insertStep`), recalls of shared `PaperLib` declarations, curvature and scalar-field estimators,
  and best-, worst-, and average-case runtime functionals.
- `Papers/arxiv_2410_11874/Preliminaries.lean` (§2): Algorithm 1 DFS and insertion soundness and
  completeness, spanning-cluster merging, `3 n^2 - 2 n = Θ(n^2)` space bound, state-space and
  sequence-space cardinalities and ratio limit `n^(2 n) / 2^(n^2) → 0`, log-linear scaling,
  branching-factor geometric sum and recurrence, exact cluster bounds, hyperbolic curvature
  invariance under offset and scale shifts, Cesàro curvature-family mean, harmonic mean insertion
  time `n^2 H_{n^2 + 1} / (n^2 + 1) = Θ(log n)`, and Gamma and Gaussian CDF identities via
  `TauCeti.lowerIncompleteGamma`, `TauCeti.regularizedGamma`, and `TauCeti.Real.erf`.
- `Papers/arxiv_2410_11874/Methodology.lean` (§3): dihedral symmetries, improper double integral
  `2 / (3 ln^2 p)`, and discrete double series `c1Raw2D p` of the 2D DFS traversal probability
  field, high-occupancy equivalence `c1Raw2D / c0Raw2D → 1`, image-range normalizations, Stirling
  second-kind occupancy moment `Ê(i) = E(i)` with polynomial evaluations for `i = 0..10`, discrete
  stopping-time tail-sum expectation, best-case runtime `T_best(n) = Θ(n log n)`, and general
  `M`-cell continuous and discrete worst-case and model average-case complexity theorems.
- `Papers/arxiv_2410_11874/OneDim.lean` (§4.1–§4.4): 1D estimators, exact 1D cluster count and
  average cluster size `c(n, k) = n / (n - k + 1)`, exact 1D termination time `n H_n = Θ(n log n)`
  and partial coupon-collector expectation `n (H_n - H_{n - k})`, 1D worst-case complexity
  `Θ(n^2)`, and 1D exact and probabilistic average-case complexity `Θ(n log n)`.
- `Papers/arxiv_2410_11874/OneDimEstimators.lean` (§4.4): continuous (`ĉ_0`) and discrete (`ĉ_1`,
  including its explicit `ln + arctan` definite integral) 1D estimator regime limits and limiting
  complexity ratio `2 / 3`, together with the complex power-law exponent characterization.
- `Papers/arxiv_2410_11874/TwoDimCluster.lean` (§5.1): exact 2D Moore edge and triangle counts,
  exact average cluster sizes `c(n, 2)` and `c(n, 3)`, and exact subquadratic limit `c(n, k_n) → 1`
  for `k_n = o(n^2)`.
- `Papers/arxiv_2410_11874/TwoDimDuality.lean` (§5.2): exact Moore–von Neumann grid duality
  `percolates n m S ↔ ¬ vonNeumannBlocksLR n m (univ \ S)`, square terminal states `p(n, j)` for
  `j < n`, `j = n` (Mertens' Motzkin formula), `j = n^2 - n`, and `j > n^2 - n`, full and best-case
  2D coupon-collector expectations, and exact `(n, 2)` strip formula `2^(2 n - k) binom(n, 2 n - k)`
  with its Gould-sequence, signed-Stirling-first, and Gamma representations.
- `Papers/arxiv_2410_11874/TwoDimStrip3.lean` (§5.2): exact `(m + 1)`-element blocking-set formula,
  exact `(n, 3)` strip terminal-state formulas (`d = 0..5`), and exact Lagrange interpolants
  `P(2, j)` and `P(3, j)`.
- `Papers/arxiv_2410_11874/TwoDimStrip4.lean` (§5.2): exact `(n, 4)` strip terminal-state formulas
  (`d = 0..6`).
- `Papers/arxiv_2410_11874/TwoDimComplexity.lean` (§5.3–§5.4): 2D worst-case complexity `Θ(n^4)`,
  estimator and insertion-probability regimes, 2D average-case equivalence `T_avg(n, I_n) / I_n → 1`
  for `I_n = O(n^2)` (`Θ(n^2)` when `I_n = Θ(n^2)`), normalized occupancy-ratio limits, and
  principal Lambert-`W_0` threshold equations (`W_0(1) ≈ 0.567143`, `1 - W_0(1) ≈ 0.432857`, and
  `W_0(exp(-1 + e^γ + γ)) - e^γ + 1 ≈ 0.405851`).
- `Papers/arxiv_2410_11874/ThreeDim.lean` (§6): 3D continuous triple integral `-4 / (3 ln^3 p)`,
  exact discrete triple series `c1Raw3DExact p` and 7-region rational identity `c1Raw3DPaper p`,
  four estimator-intersection root enclosures, 3D worst-case complexity `Θ(n^6)`, 3D average-case
  complexity `T_avg(n, I_n) / I_n → 1` for `I_n = O(n^3)` (`Θ(n^3)` when `I_n = Θ(n^3)`), and an
  unconditional `4 × 4` joint witness exercising Algorithm 1 and grid duality.

### Shared `PaperLib` Modules Added

- `PaperLib/Combinatorics/Enumerative/GouldSequence.lean`: Gould's sequence `PaperLib.Nat.gould`,
  odd factorial denominator `PaperLib.Nat.oddFactorialDenom`, and signed Stirling first-kind
  falling-factorial expansion `PaperLib.Nat.descFactorial_eq_sum_pow_mul_signedStirlingFirst`.
- `PaperLib/Combinatorics/Enumerative/BoundedKingPaths.lean`: Motzkin numbers
  `PaperLib.BoundedKingPath.motzkin`, Motzkin paths and meanders, and Mertens' bounded king-path
  enumeration `PaperLib.BoundedKingPath.card_boundedKingPaths_eq_motzkin_sum`.
- `PaperLib/Analysis/SpecialFunctions/PrincipalLambertW.lean`: principal real branch
  `PaperLib.Real.lambertW0`, numerical enclosure of `W_0(1)`, and exact solution of
  `1 - exp(-ξ) = a (1 - ξ)`.
- `PaperLib/Probability/Combinatorics/UniformDistinctOccupancy.lean`: uniform Stirling
  distinct-occupancy distribution `PaperLib.UniformOccupancy.uniformDistinctProb`,
  first/variance/reciprocal moments, and partial and full coupon-collector stopping-time
  expectations and Euler–Mascheroni asymptotics.

## Formalization Notes

During formalization of `arXiv:2410.11874`, six localized algebraic or boundary adjustments were
recorded alongside public standard-axiom counterexamples and verified repairs; none changes any
headline asymptotic complexity bound of the paper:

1. **Sequence-space exponent (`main.tex:263`, `arXiv:2410.11874`):** indexing iterations
   `k = 0, 1, ..., I(n)` contains `I(n) + 1` factors, so `∏_{k=0}^{I(n)} n^2 = (n^2)^(I(n) + 1) =
   n^(2 I(n) + 2)` rather than `n^(2 I(n) + 1)` (witnessed at `n = 3, I = 2` by
   `Papers.arxiv_2410_11874.prod_range_succ_sq_ne_two_mul_add_one` and repaired in
   `Papers.arxiv_2410_11874.card_boundedSeqSpace_eq`).
2. **Branching-factor geometric sum (`main.tex:642`, `arXiv:2410.11874`):**
   `1 + b + b^2 + ... + b^m = (b^(m + 1) - 1) / (b - 1)` rather than `(b^m - 1) / (b - 1)`
   (witnessed at `b = 2, m = 2` by `Papers.arxiv_2410_11874.branching_geom_sum_ne_pow_m` and
   repaired together with the valid `Θ(b^m)` asymptotic in
   `Papers.arxiv_2410_11874.branching_geom_sum_and_isTheta`).
3. **Pointwise versus global curvature scale matching (`main.tex:948, 988`, `arXiv:2410.11874`):**
   at a single fixed argument `k`, the scalar equation `κ(k + α; a, b) = κ(k; a + β, b)` admits
   nonzero real shifts `(α, β)` with `a > 0` and `a + β > 0`
   (`Papers.arxiv_2410_11874.exists_nonzero_pointwise_curvature_scale_match`), whereas the
   intended curve-wide identity holding for all non-singular `k` characterizes `α = 0 ∧ β = 0`
   (`Papers.arxiv_2410_11874.hyperbolicCurvature_global_scale_eq_iff`).
4. **Boundary case `k = n^2` of the Cesàro curvature-family average (`main.tex:1123–1127`,
   `arXiv:2410.11874`):** when `(k - 1) / (n^2 - 1) = 1` (i.e. `k = n^2` for `n ≥ 2`),
   `c(n, n^2, ξ) = n^2` for all `ξ`, so `lim_{U → ∞} (1 / (U - 1)) ∫_1^U c(n, n^2, ξ) dξ = n^2`
   rather than `1` (witnessed at `n = 2, k = 4` by
   `Papers.arxiv_2410_11874.powerClusterFamily_cesaro_boundary_ne_one`), while `1 ≤ k < n^2`
   converges to `1` and `k > n^2` diverges to `+∞`
   (`Papers.arxiv_2410_11874.powerClusterFamily_cesaro_mean`).
5. **Closed form of 1D probabilistic iteration cost `T_iter(n, i)` (`main.tex:2266`,
   `arXiv:2410.11874`):** all nine evaluations at `main.tex:2256–2264` hold verbatim, and the exact
   generating expression is `1 - (1 + 1 / n)^i / (n + 1) + (n! / n^i) * S(i, n + 1)` (simplifying
   to `1 - (1 + 1 / n)^i / (n + 1)` for `0 ≤ i ≤ n`), whereas `main.tex:2266` shifts the sequence
   index by one to `1 - n (1 + 1 / n)^i / (n + 1)^2` and omits the `j = n + 1` Stirling boundary
   term for `i > n` (witnessed by `Papers.arxiv_2410_11874.probIterCost1D_ne_shifted_formula` and
   repaired in `Papers.arxiv_2410_11874.probIterCost1D_exact_and_evaluations`). Both the summed
   expression at `main.tex:2271–2306` and the exact probabilistic sum `∑_{i=0}^{⌊n H_n⌋}
   T_iter(n, i)` converge in ratio to `1` against `n H_n`
   (`Papers.arxiv_2410_11874.probAvgCase_complexity_1D`), confirming `T_avg(n) = Θ(n log n)`.
6. **3D discrete scalar-field triple series (`main.tex:3692–3696`, `arXiv:2410.11874`):** because
   the exponent `|x| + |y| + |z| + |x - y| + |x + y|` factors in `z` rather than being invariant
   under `x ↔ z` (`Papers.arxiv_2410_11874.dfsScalarField3D_factor_and_symmetries`), the full
   triple series equals `c1Raw3DExact p = c1Raw2D p * (1 + p) / (1 - p)` (`= 201 / 35` at
   `p = 1 / 2`, satisfying `lim_{p → 1⁻} c1Raw3DExact p / c0Raw3D p = 1`), whereas the 7-region
   decomposition at `main.tex:3693–3695` sums identically to the printed rational function
   `c1Raw3DPaper p` at `main.tex:3696` (`= 3667 / 1085` at `p = 1 / 2`); both identities, their
   separation at `p = 1 / 2`, their range normalizations, and their identical asymptotic limits in
   §6.3 are proved in `Papers.arxiv_2410_11874.tsum_dfsScalarField3D_exact_and_seven_region` and
   `Papers.arxiv_2410_11874.avgCase_complexity_3D`.
