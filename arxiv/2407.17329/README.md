# Low Dimensional Representation of Multi-Patient Flow Cytometry Datasets Using Optimal Transport (`arXiv:2407.17329v1`)

Lean 4 formalization of the mathematical theory in Erell Gachon, Jérémie Bigot, Elsa Cazelles, Audrey Bidet, Jean-Philippe Vial, Pierre-Yves Dumas, and Aguirre Mimoun, *Low dimensional representation of multi-patient flow cytometry datasets using optimal transport for minimal residual disease detection in leukemia* (`arXiv:2407.17329v1`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Low dimensional representation of multi-patient flow cytometry datasets using optimal transport for minimal residual disease detection in leukemia*
- **Author(s)**: Erell Gachon, Jérémie Bigot, Elsa Cazelles, Audrey Bidet, Jean-Philippe Vial, Pierre-Yves Dumas, Aguirre Mimoun
- **Copyright**: Copyright © 2024 Erell Gachon, Jérémie Bigot, Elsa Cazelles, Audrey Bidet, Jean-Philippe Vial, Pierre-Yves Dumas, Aguirre Mimoun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17329 (`arXiv:2407.17329v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all mathematical definitions, objective functionals, and Proposition 1 in Section 2 (*Materials and Methods*), together with the metric, moment-preservation, cost-contraction, range, and kernel-embedding properties of Linearized Optimal Transport, discrete barycentric projections, silhouette scores, Kernel Mean Embeddings, and Random Fourier Features. Empirical cytometry data analyses and plots in Section 3 (*Results*, HIPC and DATAML-Bordeaux cohorts) are experimental evaluations and are out of scope.

## Module Map

| Source Section | Lean Module | Key Declarations (`Papers.arxiv_2407_17329`) |
|:--- |:--- |:--- |
| Section 2.1, 2.4.1–2.4.2 (Eqs. (1)–(7)) | `Papers/arxiv_2407_17329/Defs.lean` | `empiricalCloudMeasure`, `discreteSimplexMeasure`, `wasserstein2Dist`, `wasserstein2Sq`, `mongeTransportSqCost`, `IsDiscreteCouplingMatrix`, `kantorovichCouplingObj`, `wassersteinBarycenterObj`, `varyingWeightBarycenterObj`, `meanMeasure`, `voronoiCell`, `laguerreCell`, `kMeansQuantizationObj` |
| Section 2.4.2 (Proposition 1) | `Papers/arxiv_2407_17329/Quantization.lean` | `voronoiQuantizationWeights`, `discreteSimplexMeasure_voronoiQuantizationWeights_eq`, `prop1_inner_min_le`, `prop1_inner_min_eq`, `prop1_min_eq`, `prop1_solution_injective`, `prop1_solution_weights`, `prop1_nonvacuity_witness` |
| Section 2.4.3, 2.6, 2.7 (Eqs. (10)–(15)) | `Papers/arxiv_2407_17329/LinearizedOTAndKME.lean` | `lotLogMap`, `norm_lotLogMap_eq_wasserstein2Dist`, `lotDist`, `wasserstein2Dist_map_le_lotDist`, `barycentricMapping`, `barycentricMapping_expectation_eq`, `barycentricMapping_sq_cost_le`, `silhouetteScore`, `silhouetteScore_mem_Icc`, `rkhsKernelMeanEmbedding`, `rkhsMMD`, `rkhsMMD_eq_zero_iff`, `rffFeatureMap`, `rffMeanEmbedding`, `inner_rffFeatureMap_eq_sum_cos`, `rffMeanEmbedding_empiricalCloudMeasure` |
| Root export | `Papers/arxiv_2407_17329.lean` | Re-exports `Defs`, `Quantization`, and `LinearizedOTAndKME` |

## Formalization Notes

- **Explicit regularity and dimension conventions in Proposition 1 (`Quantization.lean`)**: The paper leaves several standard standing assumptions implicit in Proposition 1. In Lean, these are stated explicitly: `1 ≤ d`, `1 ≤ N`, `1 ≤ K`, each `μ i` is a probability measure (`IsProbabilityMeasure (μ i)`) with finite second moment (`TauCeti.HasFiniteMoment 2 (μ i)`), and each `μ i` is absolutely continuous with respect to Lebesgue measure (`μ i ≪ volume`).
- **Injective centers in the K-means quantization objective (`Quantization.lean`)**: Because `voronoiCell x k` is defined as a closed Voronoi cell (Eq. (7)), duplicate centers (`x k = x k'` for `k ≠ k'`) produce identical cells and cause the sum `∑ k, meanMeasure μ (voronoiCell x k) • Measure.dirac (x k)` in `kMeansQuantizationObj` to double-count mass (total mass exceeding `1`, making the extended Wasserstein distance `∞` and its `ENNReal.toReal` value `0`). Accordingly, `prop1_min_eq` takes the infimum of `kMeansQuantizationObj μ x` over pairwise distinct tuples `Function.Injective x`, and proves equality with both the infimum of `varyingWeightBarycenterObj` and `(TauCeti.wassersteinQuantizationError 2 K (meanMeasure μ)).toReal ^ 2`.
- **Infimum formulation and conditional minimizer characterization (`Quantization.lean`)**: Proposition 1 is formalized via `sInf` (`prop1_min_eq`) together with conditional characterizations of any global minimizer `(a, x)` (`prop1_solution_injective` showing `Function.Injective x`, and `prop1_solution_weights` showing `(a i).weights k = (μ i (voronoiCell x k)).toReal`), rather than proving general existence of a global minimizer. Non-vacuity of the minimizer hypotheses is verified constructively by `prop1_nonvacuity_witness`.
- **Shared-support specialization of the barycentric mapping (`LinearizedOTAndKME.lean`)**: Following Eq. (12) of the paper—where the reference barycenter and the quantized measures share the same `K`-point support `x`—`barycentricMapping`, `barycentricMapping_expectation_eq`, and `barycentricMapping_sq_cost_le` are stated for a square coupling matrix `P : Matrix (Fin K) (Fin K) ℝ` on a shared support `x : Fin K → EuclideanSpace ℝ (Fin d)` with strictly positive reference weights (`∀ k, 0 < abar.weights k`).
- **Unnormalized Random Fourier Feature scaling (`LinearizedOTAndKME.lean`)**: Following the unnormalized feature map formula in Section 2.7 of the paper (omitting the `1 / √m` Monte Carlo normalization factor), `rffFeatureMap` maps `x` to the concatenation of `sin ⟪ω r, x⟫_ℝ` and `cos ⟪ω r, x⟫_ℝ`, so `inner_rffFeatureMap_eq_sum_cos` yields the unnormalized cosine sum `∑ r : Fin m, Real.cos ⟪ω r, x - y⟫_ℝ`.
