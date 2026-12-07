# A Riemannian Covariance for Manifold-Valued Data (`arXiv:2410.06164v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems, corollaries,
and proofs of:

> Meshal Abuqrais and Davide Pigoli, *"A Riemannian covariance for manifold-valued data"*,
> `arXiv:2410.06164v1` (`arXiv:2410.06164`, `math.ST`, 2024), https://arxiv.org/abs/2410.06164.

All declarations in `Papers/arxiv_2410_06164/` live inside `namespace Papers.arxiv_2410_06164`
and are verified under **Standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
no external axioms or megatheorems.

## Source & Attribution

- **Title**: *A Riemannian covariance for manifold-valued data*
- **Author(s)**: Meshal Abuqrais, Davide Pigoli
- **Copyright**: Copyright © 2024 Meshal Abuqrais, Davide Pigoli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06164 (`arXiv:2410.06164v1`, `arXiv:2410.06164`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Mathematical Content

Sections 2–4 and Appendix A are formalized in full, together with non-Euclidean witnesses covering
the spherical geometry of Section 5.1:

- Background injectivity-radius, canonical ball logarithm, Karcher first variation, variable-base
  Riemannian logarithm, normal orthonormal frame, and empirical Fréchet barycenter
  strong-consistency infrastructure (`PaperLib.Geometry.Riemannian.{BallLogarithm,VariableBaseLog}`
  and `TauCeti.MeasureTheory.Measure.FrechetMean.{Basic,Empirical,Stability}`).
- Definitions 3.1, 3.2, and 3.4, Equation (2), transpose symmetries, and the Section 3.3
  paired-sample estimators and geodesic reference-point constructions (`Defs.lean`).
- Propositions 3.3 and 3.5, Equation (2) recovery at Fréchet barycenters, the Section 3.1
  common-mean inner-product identity, vanishing covariance and correlation under stochastic
  independence, finite-sample Cauchy–Schwarz and `[-1, 1]` bounds, strict positivity of
  self-covariance under Riemannian volume densities on positive-dimensional compact Riemannian
  manifolds, and Lemma 4.1 (`Properties.lean`).
- Lemma 4.2, Theorem 4.3, and Corollary 4.4 (`Consistency.lean`).
- Standing volume-density specializations of Corollary 4.4, existence and convergence of empirical
  Fréchet barycenters and total variances, and Proposition 4.5 for both pooled and marginal
  empirical Fréchet barycenters (`SampleMeans.lean`).
- Proposition 4.6 for sample geodesic midpoints of distinct population Fréchet means in an open
  geodesically convex set (`MidpointSampleMeans.lean`).
- Weighted geodesic average continuity, Fréchet total variance positivity under volume densities,
  and strong consistency at fixed and plug-in empirical Fréchet-variance-weighted geodesic averages
  from Section 4 (`WeightedSampleMeans.lean`).
- Concrete compact connected smooth Riemannian manifold models verifying joint satisfiability of
  all hypotheses and sharpness of correlation endpoints `-1` and `1` on the flat circle
  (`Witnesses.lean`), together with curved positive-curvature midpoint and variance-weighted
  strong consistency and full-sphere uniform Fréchet mean non-uniqueness on the round `2`-sphere
  (`SphereWitness.lean`).
- **Empirical simulation note**: Section 5 presents numerical Monte Carlo plots comparing empirical
  `Rcorr` and distance correlation on $\mathbb{S}^2$ and $\mathrm{SO}(3)$ alongside a 25-subject
  clinical vectorcardiogram table; `SphereWitness.lean` instantiates the Section 5.1 curved
  $\mathbb{S}^2$ regime formally.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_06164/Defs.lean` | `HasRiemannianDensity`, `comparisonDomain`, `selfComparisonDomain`, `IsCompactlySupportedInBall` (Def. 3.1); `pennecCrossCovMatrix` (Eq. 2), `riemannianCrossCovMatrix`, `rcov`, `trace_riemannianCrossCovMatrix_eq_rcov` (Def. 3.2); `riemannianCrossCorrMatrix`, `rcorr` (Def. 3.4); `pooledEmpiricalMeasure`, `sampleCrossCovMatrix`, `sampleRcov`, `sampleCrossCorrMatrix`, `sampleRcorr` (§3.3); `IsGeodesicallyConvexOpen`, `geodesicPoint`, `geodesicMidpoint`, `geodesicWeightedPoint` (§§3.3, 4). |
| `Papers/arxiv_2410_06164/Properties.lean` | `rcov_self_eq_frechetPower_sub_norm_sq`, `rcov_self_eq_frechetPower_of_isFrechetBarycenter`, `rcov_self_eq_iInf_frechetPower_of_isFrechetBarycenter`, `rcov_self_eq_frechetPower_of_unique_isFrechetBarycenter`, `riemannianCrossCovMatrix_eq_pennecCrossCovMatrix_of_isFrechetBarycenter` (Prop. 3.3, Eq. 2 & App. A.1); `rcov_eq_integral_inner_of_isFrechetBarycenter` (§3.1); `rcov_sq_le_mul_rcov_self`, `abs_rcorr_le_one`, `rcorr_mem_Icc`, `rcorr_mem_Icc_and_denom_pos_of_hasRiemannianDensity` (Prop. 3.5 & App. A.2); `rcov_eq_zero_of_indepFun`, `rcorr_eq_zero_of_indepFun`; `sampleRcov_sq_le_mul_sampleRcov_self`, `sampleRcorr_mem_Icc` (§3.3); `riemannianVolume_singleton_eq_zero`, `rcov_self_pos_of_hasRiemannianDensity`; `exists_isMin_and_isMax_frechetPower` (Lemma 4.1 & App. A.3). |
| `Papers/arxiv_2410_06164/Consistency.lean` | `ae_eventually_mem_eball_and_tendsto_riemannianBallLog`, `ae_tendsto_orthonormalBasis_riemannianBallLog` (Lemma 4.2 & App. A.4); `ae_tendsto_sampleCrossCovMatrix`, `ae_tendsto_sampleCrossCovMatrix_normalOrthonormalBasis`, `ae_tendsto_sampleRcov` (Theorem 4.3); `ae_tendsto_sampleCrossCorrMatrix`, `ae_tendsto_sampleCrossCorrMatrix_normalOrthonormalBasis`, `ae_tendsto_sampleRcorr` (Corollary 4.4). |
| `Papers/arxiv_2410_06164/SampleMeans.lean` | `ae_tendsto_sampleCrossCorrMatrix_of_hasRiemannianDensity`, `ae_tendsto_sampleRcorr_of_hasRiemannianDensity` (Corollary 4.4); `nonempty_frechetBarycenters_two`, `ae_tendsto_empiricalFrechetBarycenter`, `ae_tendsto_empiricalFrechetPower_two`; `ae_tendsto_pooledFrechetBarycenter_paired`, `ae_tendsto_sampleCrossCovMatrix_pooledFrechetMean`, `ae_tendsto_sampleRcov_pooledFrechetMean`, `ae_tendsto_sampleCrossCorrMatrix_pooledFrechetMean_of_hasRiemannianDensity`, `ae_tendsto_sampleRcorr_pooledFrechetMean_of_hasRiemannianDensity`, `ae_tendsto_sampleRcov_and_sampleRcorr_marginalFrechetMean_of_hasRiemannianDensity` (Prop. 4.5). |
| `Papers/arxiv_2410_06164/MidpointSampleMeans.lean` | `ae_eventually_mem_and_tendsto_geodesicMidpoint_sampleFrechetMeans`, `ae_eventually_eq_geodesicMidpoint_of_isGeodesicSegment`, `ae_tendsto_sampleCrossCovMatrix_sampleMidpoint`, `ae_tendsto_sampleRcov_sampleMidpoint`, `ae_tendsto_sampleCrossCorrMatrix_sampleMidpoint`, `ae_tendsto_sampleRcorr_sampleMidpoint`, and volume-density variants (Prop. 4.6). |
| `Papers/arxiv_2410_06164/WeightedSampleMeans.lean` | `IsGeodesicallyConvexOpen.continuousOn_geodesicWeightedPoint`, `frechetTotalVariance_pos_of_hasRiemannianDensity`, `ae_tendsto_geodesicWeightedPoint_sampleFrechetMeans`, `ae_tendsto_sampleCrossCovMatrix_sampleWeightedPoint`, `ae_tendsto_sampleRcov_sampleWeightedPoint`, `ae_tendsto_sampleCrossCorrMatrix_sampleWeightedPoint`, `ae_tendsto_sampleRcorr_sampleWeightedPoint`, `ae_tendsto_geodesicWeightedPoint_empiricalFrechetVariance`, `ae_tendsto_sampleRcov_frechetVarianceWeightedPoint_of_hasRiemannianDensity`, `ae_tendsto_sampleRcorr_frechetVarianceWeightedPoint_of_hasRiemannianDensity` (§4). |
| `Papers/arxiv_2410_06164/Witnesses.lean` | `exists_distinctMeans_riemannianCovariance_witness` and `exists_commonMean_negOne_rcorr_witness` on a compact connected smooth Riemannian circle (`AddCircle (4 : ℝ)`). |
| `Papers/arxiv_2410_06164/SphereWitness.lean` | `exists_curvedSphere_riemannianCovariance_witness`, `nonvacuity_uniformSphere_frechetBarycenters_eq_univ`, and `nonvacuity_curvedSphere_varianceWeighted_consistency` on the round unit `2`-sphere (`WithMetric s2Metric`). |
| `Papers/arxiv_2410_06164.lean` | Public umbrella module re-exporting all submodules of `Papers.arxiv_2410_06164`. |

## Formalization Notes

All numbered definitions, propositions, lemmas, theorems, and corollaries of `arXiv:2410.06164v1`
hold as stated under the paper's standing Section 2.2 and Section 3 conventions. Impact on paper
theorems: none.

### Standing Conventions and Domain of Comparison

- **Riemannian volume densities and non-degeneracy**: Sections 2.2 (lines 255–257) and 3 (line 310)
  assume that `M`-valued random variables have laws absolutely continuous with respect to the
  Riemannian volume measure (`HasRiemannianDensity I M P X`) on an $n$-dimensional manifold with
  coordinates $x^1, \ldots, x^n$ (`0 < Module.finrank ℝ E`). Under these standing assumptions,
  `rcov_self_pos_of_hasRiemannianDensity` and `frechetTotalVariance_pos_of_hasRiemannianDensity`
  discharge strict positivity of population self-covariances and Fréchet total variances, ensuring
  non-zero normalizing denominators in Definition 3.4, Corollary 4.4, Proposition 4.5,
  Proposition 4.6, and the Section 4 variance-weighted estimators (`SampleMeans.lean`,
  `MidpointSampleMeans.lean`, `WeightedSampleMeans.lean`). General forms parameterized directly by
  `0 < rcov` are also provided in `Consistency.lean` for distributions without volume densities.
- **Equivalence of comparison domains on compact manifolds**: `comparisonDomain` (Definition 3.1)
  uses inclusion of the closed measure support `(P.map X).support` in the open injectivity ball
  `Metric.eball p (injectivityRadiusAt I M p)`, which is proved equivalent on compact boundaryless
  Riemannian manifolds to concentric sub-injectivity ball support `IsCompactlySupportedInBall`
  (`exists_isCompactlySupportedInBall_iff_mem_selfComparisonDomain` in `Defs.lean`).

### Variable-Base Tangent Coordinates and Proof Details

- **Coordinate-free traces vs. local orthonormal frames**: As noted in Section 3.1 (lines 354–356),
  $\Sigma_p(X, Y)$ and $\mathcal{R}_p(X, Y)$ depend on an identification $T_p M \cong \mathbb{R}^n$,
  whereas their traces $\mathrm{Rcov}_p(X, Y)$ and $\mathrm{Rcorr}_p(X, Y)$ are basis-independent
  (`trace_riemannianCrossCovMatrix_eq_rcov`, `trace_sampleCrossCovMatrix`). For variable base points
  $p_N \to p$ in Lemma 4.2, Theorem 4.3, Corollary 4.4, and Propositions 4.5–4.6, matrix convergence
  is proved for every smooth local orthonormal frame `IsLocalFrameOn` around `p` (and specialized to
  the canonical radially parallel-transported frame `normalOrthonormalBasis`), while `sampleRcov`
  and `sampleRcorr` converge without any frame choice.
- **Proof-step algebra in Theorem 4.3**: In the preprint's proof of Theorem 4.3, Equation (3) omits
  the centering product $-E[\log_p X^i]E[\log_p Y^j]$ before recombining the sample means at the end
  of the proof, and line 520 writes $E[|\log_p X_k^i|] \le E[\|\log_p X_k\|^{1/2}]$ instead of
  bounding by the first Fréchet moment $\mathcal{F}_{1,X}(p)$ (or the sub-injectivity ball radius
  $r$). The statement of Theorem 4.3 remains 100% true and is proved directly via Etemadi's strong
  law of large numbers and Heine–Cantor uniform normal-coordinate perturbation in `Consistency.lean`.

### Sample-Size Indexing and Non-Vacuity Witnesses

- **0-based `Finset.range` indexing**: Following `TauCeti.Probability.empiricalMeasure` (which
  averages `X 0, …, X n` over `Finset.range (n + 1)`), sample estimators at `n : ℕ` pair
  `empiricalMeasure · n` and `pooledEmpiricalMeasure · n` with `sampleRcov · (n + 1)` and
  `sampleRcorr · (n + 1)`.
- **Curved and flat manifold witnesses**: `Witnesses.lean` verifies sharpness of both correlation
  endpoints `-1` and `+1` on `AddCircle (4 : ℝ)`, and `SphereWitness.lean` verifies curved
  positive-curvature (`HasConstantSectionalCurvature 1`) strong consistency for both geodesic
  midpoints and plug-in empirical Fréchet-variance-weighted points together with the Section 2.2
  example showing `frechetBarycenters 2 = Set.univ` for the uniform distribution on $\mathbb{S}^2$.
