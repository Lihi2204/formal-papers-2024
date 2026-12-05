# On the Existence of Monge Solutions to Multi-Marginal Optimal Transport with Quadratic Cost and Uniform Discrete Marginals

- **Authors**: Pedram Emami, Brendan Pass
- **Source**: `arXiv:2401.12417` (`v1`, submitted `2024-01-22`; LaTeX source `Wasserstein_Barycenter.tex`)
- **Umbrella module**: [`Papers/arxiv_2401_12417.lean`](Papers/arxiv_2401_12417/) (`Papers.arxiv_2401_12417`)
- **Axioms**: standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s and zero external axioms.

## Formalization Notes

- **Distinct-support hypothesis in Theorem 1**: In Section 3, the source paper states Theorem 1 for $2$-empirical marginals $\mu_i = \frac{1}{2}(\delta_{x_i^1} + \delta_{x_i^2}) \in E_2$ ("uniform empirical measures with two-point supports", and in the Abstract "uniformly supported on $m$ points"). When the first marginal degenerates to a single Dirac mass ($x_1^1 = x_1^2$) while some other marginal has two distinct support points, no deterministic transport map from $\mu_1$ to the remaining marginals can exist. Accordingly, `hasMongeSolution_twoPointSupport` explicitly assumes `μ 0 ∈ strictEmpiricalMeasures 2 d` (requiring the first marginal to have two distinct support points) while allowing arbitrary `μ i ∈ empiricalMeasures 2 d` for all $i$. This hypothesis is proven sharp in `hasMongeSolution_empiricalMeasures_two_iff`. By contrast, Corollary 1 (`exists_empirical_isWassersteinBarycenter_twoPointSupport`) holds for arbitrary `μ i ∈ empiricalMeasures 2 d` without any distinct-support restriction.
- **Cost normalization in Example 1**: Equation (2) defines the multi-marginal quadratic cost as $c(x_1,\dots,x_N) = \sum_{i,j=1}^N \|x_i - x_j\|^2$ (`quadraticMultiCost`), which counts each unordered pair $\{i, j\}$ twice, whereas the numerical values reported in Example 1 (`68.027` optimal cost and `68.065` minimal Monge cost) correspond to the halved sum $\frac{1}{2}\sum_{i,j=1}^N \|x_i - x_j\|^2 = \sum_{1 \le i < j \le N} \|x_i - x_j\|^2$ (`halfQuadraticMultiCost`), whose exact rational values are `102041290439 / 1500000000 ≈ 68.0275` and `13612991851 / 200000000 ≈ 68.0650`. Both normalizations have the same optimal couplings and Monge solutions (`Defs.lean`), and `Counterexample.lean` certifies optimality for both `quadraticMultiCost` and `halfQuadraticMultiCost`.

## Source & Attribution

- **Title**: *On the existence of Monge solutions to multi-marginal optimal transport with quadratic cost and uniform discrete marginals*
- **Author(s)**: Pedram Emami, Brendan Pass
- **Copyright**: Copyright © 2024 Pedram Emami, Brendan Pass (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12417 (`arXiv:2401.12417`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, equations, counterexamples, theorems, and corollaries in the Abstract and Sections 1–3 of `Wasserstein_Barycenter.tex`, including:

- Core formulations of multi-marginal optimal transport, Monge plans, quadratic cost normalizations ($\sum_{i,j} \|x_i - x_j\|^2$, $\frac{1}{2}\sum_{i,j} \|x_i - x_j\|^2$, and $-\|\sum_i x_i\|^2$), coordinatewise centering invariance, equal-weight `2`-Wasserstein barycenters, and the forward and converse Agueh–Carlier bridges between optimal multi-couplings and Wasserstein barycenters (`Defs.lean`).
- The explicit `(N, d, m) = (3, 2, 3)` counterexample (`Example 1`), global Kantorovich LP duality certification of the 6-atom optimal coupling (exact halved cost `102041290439 / 1500000000 ≈ 68.0275`), exhaustive certification of the minimal Monge cost over all `(3!)^2 = 36` permutation plans (`13612991851 / 200000000 ≈ 68.0650`), non-existence of a `3`-empirical Wasserstein barycenter, and extension to all `N ≥ 3`, `d ≥ 2`, and `m ≥ 3` (`Counterexample.lean`).
- Existence of a Monge solution (`Theorem 1`) and a `2`-empirical Wasserstein barycenter (`Corollary 1`) for `2`-empirical marginals in arbitrary dimension `d` and arbitrary marginal count `N ≥ 1`, together with sharp iff characterization when the first marginal has two distinct support points and non-uniqueness of barycenters in `E_2` for `d ≥ 2` (`TwoPointSupport.lean`).
- Minimality of the parameters `(N, d, m) = (3, 2, 3)`: Birkhoff–von Neumann existence of Monge solutions for `N = 2` and arbitrary costs, constant-speed `W_2`-geodesic convexity of `E_m` via empirical displacement interpolation, and one-dimensional (`d = 1`) comonotone Monge optimality, uniqueness on strict `m`-empirical marginals, and barycentric convexity of `E_m` (`MinimalityRegimes.lean`).

Section 4 (Discussion, including empirical frequency observations from random trials and Figure 1, plotting error histograms in $\mathbb{R}^3$) contains only numerical observations and open questions with no mathematical statements or proofs, and is outside the formal scope.

## Mathematical Carriers

All definitions and theorems operate on canonical shared types:

- **Ambient Euclidean space and measures**: Points lie in `EuclideanSpace ℝ (Fin d)`, empirical measures are built from `TauCeti.Probability.empiricalFiniteMeasure` and `MeasureTheory.Measure.dirac` (with `ProbabilityTheory.uniformOn` characterization on strict `m`-point supports), and multi-marginal couplings use `TauCeti.Measure.IsMultiCoupling`.
- **Wasserstein space and barycenters**: Wasserstein distances and Fréchet means use `TauCeti.wassersteinEDist 2`, `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))`, and `TauCeti.IsFrechetBarycenter 2`.
- **Birkhoff–von Neumann and discrete couplings**: Two-marginal discrete couplings and permutation decompositions use `MeasureTheory.IsDiscreteCoupling`, `MeasureTheory.optimalEmpiricalPerm`, `doublyStochastic ℝ (Fin m)`, and `exists_eq_sum_perm_of_mem_doublyStochastic` from `PaperLib.MeasureTheory.OptimalTransport.BirkhoffMatching`.

## Module Organization and Source Mapping

| Module | Paper Sections & Labels | Principal Formalized Content |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2401_12417/Defs.lean) | Abstract, Sec. 1–3 (Equations (1), (2), and (3)) | `empiricalMeasure`, `empiricalMeasures` ($E_m$), `strictEmpiricalMeasures`, `uniformOn` equivalence, `mongePlan`, `IsMongeMultiCoupling`, `permMultiPlan` permutation bijection, `IsOptimalMultiCoupling`, `IsMongeSolution`, `HasMongeSolution`, `quadraticMultiCost` / `halfQuadraticMultiCost` / `negSumSqMultiCost` equivalences, translation invariance, `IsWassersteinBarycenter`, `IsBarycentricallyConvex`, and Agueh–Carlier forward/backward bridges |
| [`Counterexample.lean`](Papers/arxiv_2401_12417/Counterexample.lean) | Abstract, Sec. 1–2 (Example 1, Equation (4)) | Explicit `(3, 2, 3)` marginals `counterexampleMarginals`, 6-atom optimal plan `counterexamplePlan` with exact rational Kantorovich dual certificate, `minimalMongePlan` and exhaustive 36-plan lower bound `minimalMongeCost_le_of_isMongeMultiCoupling`, failure of Monge solutions and $3$-empirical barycenters, and embedding/padding extension to all `N ≥ 3`, `d ≥ 2`, `m ≥ 3` |
| [`TwoPointSupport.lean`](Papers/arxiv_2401_12417/TwoPointSupport.lean) | Sec. 3 (Theorem 1, Corollary 1) | Centering reduction (`centeredHalfDiff`, `twoPointMean`), sign-maximizing plan `twoPointOptimalPlan`, Monge optimality `hasMongeSolution_twoPointSupport`, sharp iff characterization `hasMongeSolution_empiricalMeasures_two_iff`, $2$-empirical barycenter existence `exists_empirical_isWassersteinBarycenter_twoPointSupport`, and non-uniqueness of barycenters in $E_2$ for `d ≥ 2` |
| [`MinimalityRegimes.lean`](Papers/arxiv_2401_12417/MinimalityRegimes.lean) | Abstract, Sec. 1 (positive regimes `N = 2` and `d = 1`) | Birkhoff–von Neumann Monge existence `hasMongeSolution_finTwo_of_strictEmpiricalMeasures` for `N = 2` and arbitrary costs, constant-speed `W_2` geodesic `empiricalDisplacementInterpolant` and geodesic convexity of $E_m$, and `d = 1` comonotone optimality `isOptimalMultiCoupling_quadraticMultiCost_comonotoneMultiPlan`, uniqueness, Monge existence, and barycentric convexity of $E_m$ |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2401_12417
```
