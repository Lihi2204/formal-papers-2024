# Spectral Toolkit of Algorithms for Graphs: Technical Report (2) (`arXiv:2407.07096`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Spectral Toolkit of Algorithms for Graphs: Technical Report (2)*
- **Author(s)**: Peter Macgregor, He Sun
- **Copyright**: Copyright © 2024 Peter Macgregor, He Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07096 (`arXiv:2407.07096v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, exact analytical formulas, concentration bounds,
importance-sampling guarantees, similarity-graph Laplacian identities, and edge-sparsification
results from Peter Macgregor and He Sun, *Spectral Toolkit of Algorithms for Graphs: Technical
Report (2)* (`arXiv:2407.07096`). All theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

Sections 5 and Appendix A (C++ and Python API usage listings), the empirical benchmark figures and
wall-clock timing tables of Section 6, and the C++ software engineering discussion of Section 7 are
non-theorem documentation outside the mathematical formalization scope; the quantitative average
relative error metric of Section 6.1 and the general bucket-width remark of Section 7 are
formalized.

## Modules and Formalized Results

All declarations live inside `namespace Papers.arxiv_2407_07096` and build on canonical
`Mathlib`, `TauCeti`, and `CslibFrontier` carriers (`Cslib.Probability.IsLocalitySensitive`,
`Cslib.Probability.p2StableHash`, `Cslib.Probability.p2StableProb`,
`Cslib.DataStructure.NearNeighbor`, `Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.coin`,
`Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_mul`, `Matrix.laplacian`, and `TauCeti.Real.erf`).

- [`Papers/arxiv_2407_07096.lean`](Papers/arxiv_2407_07096/): Top-level re-export module.
- [`Papers/arxiv_2407_07096/Defs.lean`](Papers/arxiv_2407_07096/Defs.lean):
  - Kernel-function axioms (`IsKernelFunction`, `main.tex:476-481`) and verification of the
    Gaussian (`isKernelFunction_gaussianKernel`, `main.tex:484`), exponential
    (`isKernelFunction_exponentialKernel`, `main.tex:485`), and logistic
    (`isKernelFunction_logisticKernel`, `main.tex:486`) kernels, with strict monotonicity and
    bandwidth sharpness (`not_isKernelFunction_gaussianKernel_of_neg`).
  - Empirical kernel density (`kernelDensity`, `main.tex:474`), `[0, 1]` range bounds, self-query
    lower bound `k(0) / n ≤ K(x_i)` (`kernelDensity_self_ge`, matching STAG's default
    `min_mu = 1 / n` at `main.tex:838`), and isometry/translation invariance.
  - Finite-domain `PMF` expectation and variance API (`pmfExpect`, `pmfVariance`,
    `pmfExpect_pi_sum`, `pmfVariance_pi_sum`, `pmfVariance_iid_avg`).
- [`Papers/arxiv_2407_07096/LSH.lean`](Papers/arxiv_2407_07096/LSH.lean) (Sections 2 & 7):
  - Euclidean random-projection hash family `h_{a, b}(x) = ⌊(⟨x, a⟩ + b) / 4⌋` (`stagLSHHash`,
    `stagLSHMeasure`, `stagCollisionProb`, `main.tex:355, 379, 383`).
  - Half-normal PDF characterization (`gaussianReal_map_abs_eq_withDensity_halfNormalPDF`,
    `main.tex:385`) and exact collision-probability integral (`stagCollisionProb_eq_integral`,
    `measureCollisionProb_stagLSHHash_eq_integral`, `main.tex:383`).
  - Exact closed-form evaluation in terms of `TauCeti.Real.erf` (`stagCollisionProb_eq_closedForm`,
    `measureCollisionProb_stagLSHHash_eq_closedForm`, `main.tex:388`) and general bucket-width
    extension (`p2StableProb_eq_erf_sub`, `main.tex:1073-1075`).
  - Strict monotonicity and `(r, c * r, p(r), p(c * r))`-locality sensitivity
    (`isLocalitySensitive_stagLSH`, `main.tex:325-335`).
  - `K`-fold AND boosting (`stagAndCollisionProb_eq`, `main.tex:415`), `(K, L)` `E2LSH` AND-OR
    boosting (`stagE2LSHCollisionProb_eq`, `main.tex:419`), sensitivity preservation and arbitrary
    gap amplification (`isLocalitySensitive_stagLSH_and`, `isLocalitySensitive_stagE2LSH`,
    `exists_stagE2LSH_gap`), and Euclidean approximate near-neighbor query guarantee
    (`rho_stagLSH_lt_one`, `measureReal_query_stagLSH_eq_none_le`).
  - Concrete `EuclideanSpace ℝ (Fin 2)` witness with `K = 6`, `L = 50` (`stagLSH_witness_fin2`,
    `main.tex:422`).
- [`Papers/arxiv_2407_07096/KDE.lean`](Papers/arxiv_2407_07096/KDE.lean) (Sections 3, 5.3 & 6.1):
  - Uniform random-sampling KDE baseline (`sampleKernelDensity`, `pmfExpect_sampleKernelDensity`),
    multiplicative Chernoff bound (`sampleKernelDensity_chernoff`), and simultaneous `m`-query
    `(1 ± ε)`-approximation guarantee with `O(ε⁻² μ⁻¹ log(m / δ))` samples
    (`sampleKernelDensity_multiQuery_guarantee`, `main.tex:538-540`).
  - CKNS dyadic level sets (`cknsClosedLevelSet`, `cknsPartitionLevelSet`), disjointness, coverage
    characterization, and distance ordering across levels (`cknsClosedLevelSet_dist_le`,
    `cknsPartitionLevelSet_dist_lt`, `main.tex:553-558`).
  - Exact expectation (`pmfExpect_cknsRawEstimator`, `pmfExpect_cknsEstimator_partition`),
    unbiasedness (`pmfExpect_cknsEstimator_unbiased`, `main.tex:569`), `2^(-L)` truncation bias
    bounds (`cknsEstimator_truncation_bias_bounds`), exact variance
    (`pmfVariance_cknsRawEstimator`), variance bound `2^(offset + 1) / n * K(q)`
    (`pmfVariance_cknsEstimator_le`), and `R`-repetition variance reduction
    (`pmfVariance_cknsEstimator_repeated_le`, `main.tex:570, 857`).
  - Average relative error metric (`avgRelativeError`, `avgRelativeError_nonneg`,
    `avgRelativeError_eq_zero_iff`, `avgRelativeError_le_of_approx`, `main.tex:973`) and concrete
    `EuclideanSpace ℝ (Fin 2)` witness (`kde_ckns_witness_fin2`).
- [`Papers/arxiv_2407_07096/SpectralClustering.lean`](Papers/arxiv_2407_07096/SpectralClustering.lean) (Section 4):
  - Kernel similarity graphs (`SimilarityGraph`, `SimilarityGraph.ofKernel`, `main.tex:616-617`),
    exact Laplacian self-loop invariance (`laplacian_fullKernelMatrix_eq_combLaplacian`), and exact
    degree–KDE proportionality `deg_F(i) = n * K(x_i)`
    (`fullKernelDegree_eq_card_mul_kernelDensity`, `ofKernel_weightedDegree_add_self`,
    `main.tex:636, 639`).
  - MS edge-sampling scores from Equation (1) (`msEdgeSamplingScore`, `weightedEdgeSamplingScore`,
    `main.tex:632`): exact sum `2 * n` over ordered pairs (`sum_msEdgeSamplingScore`,
    `sum_weightedEdgeSamplingScore`) and `n` over undirected support edges
    (`sum_edgeFinset_weightedEdgeSamplingScore`).
  - Expected edge sparsity `≤ C * n` under `q_e ≤ C * score(e)` (`pmfExpect_sampledEdgeCount_le`,
    `main.tex:638`) and exact unbiasedness of edge-reweighted sparsifiers for edge weights,
    degrees, and Laplacian quadratic forms (`pmfExpect_sampledSimilarityGraph_weight`,
    `pmfExpect_sampledSimilarityGraph_weightedDegree`,
    `pmfExpect_sampledSimilarityGraph_laplacian_quad`).
  - Dirichlet quadratic-form identities, positive semidefiniteness, `[0, 2]` normalized Laplacian
    spectrum (`normLaplacian_eigenvalues_mem_Icc`, `main.tex:612`), cluster zero-eigenvectors
    (`normLaplacian_mulVec_clusterIndicator`), connectedness of Gaussian similarity graphs
    (`gaussianSimilarityGraph_connected`), and concrete `EuclideanSpace ℝ (Fin 2)` witness
    (`spectralClustering_witness_fin2`).

## Formalization Notes

- **Bandwidth nonnegativity (`main.tex:484-485`, `arXiv:2407.07096`)**: Section 3 introduces the
  Gaussian kernel `k(x) = exp(-a x^2)` and exponential kernel `k(x) = exp(-a |x|)` for a bandwidth
  parameter `a` without explicitly stating `a ≥ 0`. When `a < 0`, both kernels exceed `1` at
  `x = 1`, violating the `[0, 1]` range condition
  (`Papers.arxiv_2407_07096.not_isKernelFunction_gaussianKernel_of_neg`,
  `Papers.arxiv_2407_07096.not_isKernelFunction_exponentialKernel_of_neg`). We state the validity
  theorems under the sharp hypothesis `0 ≤ a` (and strict monotonicity under `0 < a`).
- **CKNS estimator normalization, dyadic-boundary overlap, and truncation (`main.tex:555, 562-569`,
  `arXiv:2407.07096`)**:
  1. The displayed CKNS estimator at `main.tex:567` omits the `1 / n` factor present in the
     definition of `K(q)` at `main.tex:474`, so its expectation equals `n * K(q)` rather than
     `K(q)` (`Papers.arxiv_2407_07096.cknsRawEstimator_unnormalized_counterexample`). Dividing by
     `n` (`cknsEstimator`) restores the matching normalization.
  2. Defining `ℒ_i` with closed inequalities `2^(-i) ≤ k(‖q - x_j‖) ≤ 2^(-i+1)` (`main.tex:555`)
     places boundary values `k = 2^(-i)` in both `ℒ_i` and `ℒ_{i+1}`, double-counting them in
     expectation (`Papers.arxiv_2407_07096.cknsClosedLevelSet_overlap_counterexample`). Using
     half-open dyadic bands `[2^(-i), 2^(-i+1))` for `i ≥ 2` and `[2^(-1), 1]` for `i = 1`
     (`cknsPartitionLevelSet`) yields pairwise-disjoint levels and strict distance ordering
     (`Papers.arxiv_2407_07096.cknsPartitionLevelSet_dist_lt`).
  3. Summing only over levels `1 ≤ i ≤ L` omits points with `k(‖q - x_j‖) < 2^(-L)`
     (`Papers.arxiv_2407_07096.cknsPartitionLevelSet_truncation_counterexample`). Under full
     coverage (`k(‖q - x_j‖) ≥ 2^(-L)`), the normalized partitioned estimator is strictly unbiased
     (`Papers.arxiv_2407_07096.pmfExpect_cknsEstimator_unbiased`); in general, its additive
     truncation bias lies in `[0, 2^(-L)]`
     (`Papers.arxiv_2407_07096.cknsEstimator_truncation_bias_bounds`).
- **Gaussian projection dimension (`main.tex:379`, `arXiv:2407.07096`)**: Section 2.1 writes
  `a ∈ ℝ^d` drawn from a standard "`n` dimensional normal distribution", an evident typographic
  slip for `d` dimensions. Our formalization works over any finite-dimensional real inner product
  space `E` using `ProbabilityTheory.stdGaussian E`.
