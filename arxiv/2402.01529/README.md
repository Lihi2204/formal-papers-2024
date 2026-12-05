# Big data applications on small quantum computers (`arXiv:2402.01529`)

Lean 4 formalization of the mathematical definitions, equations, and algorithms contained in the
staged source (`main.tex`) of *"Big data applications on small
quantum computers"* (`arXiv:2402.01529`). All formalized results are proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Big data applications on small quantum computers*
- **Author(s)**: Boniface Yogendran, Daniel Charlton, Miriam Beddig, Ioannis Kolotouros, Petros Wallden
- **Copyright**: Copyright © 2024 Boniface Yogendran, Daniel Charlton, Miriam Beddig, Ioannis Kolotouros, Petros Wallden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01529 (`arXiv:2402.01529`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

This formalization covers all mathematical definitions, equations, and algorithms present in
`main.tex`, built on canonical `Mathlib` (`EuclideanSpace`,
`Matrix.IsHermitian`, `PMF`) and `CslibFrontier` (`Cslib.Quantum.Qubits`, `Cslib.Quantum.Circuit`,
`Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.Gate.cnot`,
`Cslib.Probability.PMF.pi`, `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge`) carriers:

| Module | Source sections | Main formalized definitions & theorems |
| :--- | :--- | :--- |
| `Papers.arxiv_2402_01529.Coresets` | §2.1 (`main.tex:128-142`), App. A.1 (`main.tex:361-466`) | `datasetCost`, `weightedCost`, `IsEpsCoreset` (Def. 1), `IsEpsCoreset.approx_minimizer`, `sqEuclidDist` (Eq. 6), `bestCentroidCandidate` (Alg. 1), `bflProb` (Eq. 7), `sum_bflProb_eq_one`, `importance_sampling_unbiased`, `bfl_sensitivity_bound`, `epsCoreset_failure_prob_le`, `exists_epsCoreset_of_sensitivity`, `bfl_kmeans_coreset_concentration`, `bfl_kmeans_coreset_nonvacuity` |
| `Papers.arxiv_2402_01529.QuantumVQA` | §2.2 (`main.tex:143-160`), Fig. 2 (`main.tex:202-216`) | `PauliOp`, `pauliStringMatrix`, `pauliStringMatrix_opNorm_eq_one`, `pauliHamiltonian` (Eq. 3), `expectationValue`, `expectationValue_isHermitian_spectral`, `variational_lower_bound_hermitian`, `vqe_circuit_variational_lower_bound`, `groundState_attains_min`, `abs_expectationValue_pauliHamiltonian_le`, `ryGate`, `rzGate`, `vqeAnsatzCircuit` (Fig. 2) |
| `Papers.arxiv_2402_01529.TwoMeansHamiltonian` | §2.3 (`main.tex:161-177`), App. A.2 (`main.tex:468-512`) | `clusterCentroid`, `twoMeansCost`, `clusterCost_centroid_le`, `clusterCost_centroid_eq`, `pauliZAt`, `twoMeansHamiltonian` (Eq. 5), `twoMeansHamiltonian_eq_diagonal`, `twoMeansCost_eq_of_balanced`, `twoMeansCost_le_iff_energy_ge_of_balanced`, `twoMeansCost_of_centered`, `all_positive_maximizer_is_trivial` (Fig. 4(A)), `normalizeWeights`, `twoMeansHamiltonian_normalizeWeights`, `centerFeatures`, `sum_centerFeatures_eq_zero` |
| `Papers.arxiv_2402_01529.DivisiveClustering` | App. B (`main.tex:515-573`) | `DivisiveState`, `SplitOracle`, `minSplitOracle`, `divisiveStep`, `divisiveRun` (Alg. 3 `algo-DS`), `DivisiveInvariant`, `divisiveRun_terminates_exact`, `divisiveRun_leaves_partition`, `divisiveRun_nonvacuity` |

**Scope notes:**
- In `main.tex`, the three subsections of Section 3
  (`main.tex:182-190`: Divisive Clustering, 3-Means Clustering, Gaussian Mixture Model Clustering)
  contain only headings without body text (as also reflected by unresolved references to
  `\eqref{eq:total_cost_div}` at `main.tex:245` and `\eqref{eq:hamiltonian}` at `main.tex:290`).
  Unstated derivations absent from the staged source are not reconstructed or formalized.
- Section 4 (`main.tex:191-323`, Table 1) reports empirical CUDA Quantum VQE, COBYLA, and
  Scikit-learn numerical simulations rather than mathematical theorems; the 4-qubit parameterized
  circuit diagrammed in Figure 2 (`main.tex:202-216`) is formalized in `QuantumVQA.lean`.

## Formalization Notes

The following discrepancies in `main.tex` (`arXiv:2402.01529`) were
encountered during formalization, each paired with a compiled witness theorem proved under
standard Lean axioms:

1. **2-Means cost function sign (`eq:2_means_cost_function`, `main.tex:166`)**: The source prints a
   minus sign between the two cluster sums (`∑_{i ∈ S₀} ‖x_i - μ₀‖² - ∑_{i ∈ S₁} ‖x_i - μ₁‖²`),
   which can take strictly negative values and is not symmetric under swapping the two cluster
   labels (`Papers.arxiv_2402_01529.literalTwoMeansCostEq4_negative_and_asymmetric`). The
   formalization uses the standard additive 2-means objective
   `Papers.arxiv_2402_01529.twoMeansCost`.
2. **Sign orientation of the 2-means Hamiltonian (`eq:hamiltonian-2means`, `main.tex:174`)**: The
   exact computational-basis eigenvalue of `H_{2-Means} = (1/2) ∑_{i<j} w_i w_j (x_i · x_j) (Z_i Z_j - I)`
   on `|s⟩` is `-⟪M₀, M₁⟫` (`Papers.arxiv_2402_01529.twoMeansHamiltonian_eq_diagonal`). For
   balanced partitions (`W₀ = W₁`), the weighted 2-means cost is a strictly decreasing affine
   function of `-⟪M₀, M₁⟫` (`Papers.arxiv_2402_01529.twoMeansCost_eq_of_balanced`), so optimal
   2-means clustering maximizes `H_{2-Means}` (equivalently, prepares the ground state of
   `-H_{2-Means}`). Directly minimizing `H_{2-Means}` selects a trivial degenerate partition on
   centered separated clusters
   (`Papers.arxiv_2402_01529.twoMeansHamiltonian_minimization_fails_counterexample`).
3. **Importance-sampling normalization in Eq. 7 and Algorithm 2 (`eq:prob_eq`, `main.tex:411`, and
   `algo-BFL16-coreset`, `main.tex:445,451`)**:
   - Eq. 7 defines a probability distribution summing to `1`
     (`Papers.arxiv_2402_01529.sum_bflProb_eq_one`) under positive clustering cost and full
     centroid coverage (`∀ b ∈ B, 0 < ω(b)`). If any centroid in `B` is nearest to no point in `X`,
     Eq. 7 sums strictly below `1`
     (`Papers.arxiv_2402_01529.sum_bflProb_lt_one_counterexample`).
   - Algorithm 2 (`main.tex:445`) defines `sum_dist` using unsquared distances `∑ min √D(x, b)`
     while dividing `min_dist²` by `2 * sum_dist` at `main.tex:451`; this fails to sum to `1` even
     when all centroids are covered
     (`Papers.arxiv_2402_01529.algo2UnsquaredProb_sum_ne_one_counterexample`). The unbiasedness,
     sensitivity, and concentration results are proved for Eq. 7 (`bflProb`).
4. **Per-feature normalization geometry (`main.tex:472`)**: Subtracting feature means yields
   zero-mean vectors (`Papers.arxiv_2402_01529.sum_centerFeatures_eq_zero`), and scaling
   positive weights by their maximum places weights in `(0, 1]` while scaling `H_{2-Means}` by a
   positive scalar (`Papers.arxiv_2402_01529.twoMeansHamiltonian_normalizeWeights`). In
   dimension `d ≥ 2`, however, per-feature mean subtraction and max division does not ensure unit
   Euclidean distance from the origin
   (`Papers.arxiv_2402_01529.feature_max_norm_exceeds_one_counterexample`).
5. **Divisive clustering loop guard (`algo-DS`, `main.tex:547`)**: While the prose (`main.tex:519`)
   specifies running until `singleton_clusters = m` (i.e. `< m`), the pseudocode loop condition at
   `main.tex:547` writes `singleton_clusters ≤ coreset_size`. After `2 * m - 1` iterations,
   `singleton_clusters = m` and `i = 2 * m - 1 = hc.length`, so entering another iteration accesses
   `hc[i]` out of bounds (`Papers.arxiv_2402_01529.algo3_le_loop_condition_out_of_bounds`).
