# Formalization of *Hierarchical Cubes: Gibbs Measures and Decay of Correlations* (`arXiv:2406.06249v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay of
correlations* (`arXiv:2406.06249v2`).

None.

## Source & Attribution

- **Title**: *Hierarchical Cubes: Gibbs Measures and Decay of Correlations*
- **Author(s)**: Sabine Jansen, Jan Philipp Neumann
- **Copyright**: Copyright © 2024 Sabine Jansen, Jan Philipp Neumann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06249 (`arXiv:2406.06249v2`); DOI: https://doi.org/10.1007/s10955-024-03375-9; J. Stat. Phys. 191 (2024) (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, lemmas, propositions, theorems,
corollaries, examples, and mathematical remarks in Sabine Jansen and Jan Philipp Neumann,
*Hierarchical cubes: Gibbs measures and decay of correlations* (`arXiv:2406.06249v2`), in Lean 4
under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms, zero megatheorems, and zero external conjecture hypotheses.

All declarations live strictly inside `namespace Papers.arxiv_2406_06249`, built on canonical
`TauCeti` dyadic cube primitives (`TauCeti.dyadicCube`), `TauCeti` independence pushforward lemmas,
and `PaperLib` Bernoulli product measure infrastructure (`ProbabilityTheory.bernoulliProdMeasure`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Cubes.lean` | Hierarchical dyadic cubes `HierCube d` on `[0, ∞)^d`, inclusion order, and dyadic tree (`parent`, `iterParent`, `children`) |
| `InfiniteProducts.lean` | Convergence, monotonicity, and disjoint-union factorization for `ℝ≥0` and `ℝ≥0∞` infinite products |
| `CubeNeighborhoods.lean` | Intersecting sets `intersectBlocks`, ancestor/descendant cones `blocksAbove`/`blocksBelow`, and `IsNonOverlap` (`Δ`) |
| `HierarchicalMetric.lean` | Join semilattice `SemilatticeSup (HierCube d)`, lowest common scale `lsc`, and ultrametric `hierDist` |
| `PartitionFunction.lean` | Grand-canonical partition function `partitionFn`, recurrence `eq:pfr`, and scale monotonicity |
| `EffectiveActivity.lean` | Effective activity `effActivity` (`\widehat{z}`), finite-volume product identity (`lem:finite-pf`), and infinite-volume extension (`lem:infinite-pf`) |
| `GibbsDefinition.lean` | GNZ Gibbs measures `IsGibbsMeasure` (`def:gibbs`), multivariate GNZ equation, and equivalence with single-site DLR equations |
| `TopDown.lean` | Top-down conditional property `IsTopDownMeasure` and ancestor-ray summability (`lem:rhohat-summable`, `lem:topdown-sol`) |
| `HierarchicalMeasure.lean` | Maximal-block construction `hierMeasure` (`lem:hierarchical`) and `Measure.dirac ∅` collapse when non-summable |
| `MandelbrotPercolation.lean` | Mandelbrot percolation `mandelbrotPercolation` (`prop:mandelbrot`) and non-Gibbsianity for `p ∈ (0, 1]` |
| `Existence.lean` | Existence and uniqueness theorems (`thm:existence`, `thm:existence-hom`), top-down characterization (`lem:topdown`, `lem:rhohat-to-z`, `lem:pf-as-product`), and pair covariance (`lem:covariance-explicit`) |
| `DyadicIntervalExample.lean` | `d = 1` dyadic interval partition example with infinite partition function and distinct activities sharing `topDownProb` |
| `PressureAsymptotics.lean` | Pressure `pressure`, stability threshold `stabilityThreshold`, series equivalence (`lem:gamma-series-summand-equivalence`), and correlation-factor asymptotics (`lem:R-asymptotics-general`) |
| `DecayGeneral.lean` | General homogeneous pair decorrelation (`thm:decay-hom-general`), gas-phase exponential decay, sub-configuration mixing, and Hausdorff/sup-norm vs. `lsc` converse examples |
| `ParametricPressure.lean` | Parametric activity `z(μ, J, α)`, parametric pressure `paramPressure`, and monotonicity/continuity |
| `TruncatedGibbsConvergence.lean` | Truncated finite-volume Gibbs measures `truncGibbsMeasure` (`P_Λ^{(n)}`), void limit (`lem:convergence-void-weak`), and finite-PF limit (`lem:convergence-F-void`) |
| `ParametricPhaseTransition.lean` | Critical potential `critPotential`, phase trichotomy `(a)-(c)`, coupling thresholds `J₁ ≤ J₂` `(1)-(3)`, and coexistence non-vacuity (`J ≥ 3`) |
| `DecayParametric.lean` | Critical correlation asymptotics (`thm:decay-hom-parametric`) and stretched-exponential decorrelation at `μ = μ_c` |
| `FragmentationCondensation.lean` | Fragmentation (`prop:fragmentation`, `cor:fragmentation-hom`), condensation (`prop:condensation`), `dirac ∅` remark, and weak convergence on `HierCube d → Bool` |
