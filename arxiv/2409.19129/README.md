# Formalization of `arXiv:2409.19129`: Bayesian Spanning Forest Clustering Consistency

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yu Zheng, Leo L. Duan, and Arkaprava Roy, *"Consistency of Graphical Model-based Clustering: Robust Clustering using Bayesian Spanning Forest"* (`arXiv:2409.19129`, `arXiv math.ST (2026)`).

## Source & Attribution

- **Title**: *Consistency of Graphical Model-based Clustering: Robust Clustering using Bayesian Spanning Forest*
- **Author(s)**: Yu Zheng, Leo L. Duan, Arkaprava Roy
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.19129 (`arXiv:2409.19129v4`); arXiv math.ST (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace & build entry point**: Every declaration resides inside `namespace Papers.arxiv_2409_19129` and is exported through [`Papers/arxiv-2409.19129.lean`](Papers/arxiv_2409_19129/).
- **Source coverage**: All mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, and proofs in `main_bj.tex` (Main Paper Sections 2–5 and Supplementary Sections S1–S2) are formalized. Supplementary Section S3 (`main_bj.tex:1906–2070`) consists purely of Monte Carlo simulation experiments and empirical tables rather than mathematical theorems and is not formalized.
- **Statement discrepancies and repairs**: Four compiled statement discrepancies in Lemma 2.1, Theorem 4.2, and Theorem 4.4 are witnessed by formal counterexamples on canonical carriers and repaired in full; see [Formalization Notes](#formalization-notes).
- **Joint non-vacuity witnesses**: Concrete non-degenerate instantiations verify joint consistency of assumptions and conclusions across `LabeledPartition.fig2bWitness` (`Fin 5`), `singularRankOneCov_*` (rank-deficient covariance on `EuclideanSpace ℝ (Fin 2)`), `gaussian_mixture_consistency_witness` (`EuclideanSpace ℝ (Fin 2)`), `misclassificationRate_gaussian_witness` (`EuclideanSpace ℝ (Fin 1)`), and `objectValued_consistency_witness` (`IsRiemannianManifold 𝓘(ℝ, ℝ) ℝ`).

## Module Map

| Module | Paper Sections | Key Formalized Contents |
| :--- | :--- | :--- |
| [`Asymptotics.lean`](Papers/arxiv_2409_19129/Asymptotics.lean) | §2.1 | `AsympLe` ($\precsim$), `AsympEquiv` ($\asymp$), `LittleO` ($o(\cdot)$), algebraic & squeeze API |
| [`Notation.lean`](Papers/arxiv_2409_19129/Notation.lean) | §§2.1, 2.3, 3.3, 5.1, S2 | `LabeledPartition`, relabeling `K!` fiber theorem, `Refines`, $W_{ij}$ cells, `hammingDist`, `fig2bWitness` |
| [`LaplacianSpectrum.lean`](Papers/arxiv_2409_19129/LaplacianSpectrum.lean) | §§2.1, 2.3, 5.2, S1, S2 | Directed & symmetric matrix-tree theorems, Erratum 1 counterexample, `charpoly` perturbation, Weyl bound |
| [`GaussianChernoff.lean`](Papers/arxiv_2409_19129/GaussianChernoff.lean) | §§4.1, S2 | `tailbound_chiSquared` (`lem:tailbound`), Gaussian difference laws, singular-PSD Rayleigh tail bounds |
| [`DeterminantRatios.lean`](Papers/arxiv_2409_19129/DeterminantRatios.lean) | §§5.2, S2 | Lemmas 5.5 (`lem:ratio_det1`), 5.6 (`lem:ineq_L_n`), 5.7 (`lem:ratio_det2`), Weyl exponential bound |
| [`BSFModel.lean`](Papers/arxiv_2409_19129/BSFModel.lean) | §§2.2–2.3, 3.1–3.2, 5.1, S2 | Cluster weights, `bsfPosterior`, `oraclePartition`, `IsClusteringConsistent`, `SatisfiesAssump1/2`, nice sets, Gaussian-BSF |
| [`PairwiseTails.lean`](Papers/arxiv_2409_19129/PairwiseTails.lean) | §§3.1, 4.1, S2 | `Measure.pi` laws & union bounds, metric & bi-Lipschitz Riemannian tails, 1D Gaussian Fréchet barycenter uniqueness |
| [`SingleRatio.lean`](Papers/arxiv_2409_19129/SingleRatio.lean) | §S2 | Single-partition weight ratio bounds (Eqs. S2.2, S2.7), refinement counting, measurability |
| [`Consistency.lean`](Papers/arxiv_2409_19129/Consistency.lean) | §§3.2, S2 | Lemma 3.3 (`lem:subset`), Theorem 3.4 (`thm:main`), Theorem 3.5 (`thm:main2`) |
| [`ConsistencyExp.lean`](Papers/arxiv_2409_19129/ConsistencyExp.lean) | §§3.2, 4.1, S2 | Refined-counting Gaussian-BSF consistency for diverging $K_{0,n} = o(\sqrt{n})$ under $(K_{0,n} + 1 + \iota)^n$ |
| [`MisclassificationRate.lean`](Papers/arxiv_2409_19129/MisclassificationRate.lean) | §§3.3, 4.2, S2 | Lemma 3.6 (`lem:mis_rate`), Theorem 3.7 (`thm:expected_misclass_rate_bound`), Theorem 4.5 (`thm:mis_class_for_Gaussian`) |
| [`GaussianExamples.lean`](Papers/arxiv_2409_19129/GaussianExamples.lean) | §§4.1, S2 | Erratum 2 counterexamples, repaired Theorem 4.2, Corollary 4.3, Remark 10 (Miller example), witness |
| [`ObjectValuedExamples.lean`](Papers/arxiv_2409_19129/ObjectValuedExamples.lean) | §§4.1, S2 | Assumption 3 (`assmp:mani`), repaired Theorem 4.4, Remark 11, subcritical & parameter-existence corollaries, witness |
| [`ObjectValuedErrata.lean`](Papers/arxiv_2409_19129/ObjectValuedErrata.lean) | §§4.1, S2 | `symmClusterDet_le_card_mul`, `bsfPosterior_bot`, Errata 3a & 3b counterexamples (`*_disproof`, `*_not_forall`, `*_not_consistent`) |

## Formalization Notes

This document records statement discrepancies identified in the compiled LaTeX source
`main_bj.tex` (`arXiv:2409.19129`, Yu Zheng, Leo L. Duan, and
Arkaprava Roy, *"Consistency of Graphical Model-based Clustering: Robust Clustering using Bayesian
Spanning Forest"*, `arXiv math.ST (2026)`, `CC0 1.0`). Each item below is accompanied by
standard-Lean-axioms (`propext`, `Classical.choice`, `Quot.sound`) counterexample theorems on
canonical mathematical carriers together with repaired positive formulations formalized in
`Papers/arxiv-2409.19129/`.

### 1. Directed Matrix-Tree Orientation (`lem:dir_mat_tree_thm`, `main_bj.tex:282–297`, `157–158`, `1437–1517`)

- **Compiled statement discrepancy**: In Section 2.3 (`main_bj.tex:157–158`, Lemma 2.1 `lem:dir_mat_tree_thm` at `main_bj.tex:282–297`, and Supplementary Section S1 `main_bj.tex:1437–1446`, Figure 2 `main_bj.tex:1483–1517`), the directed graph Laplacian $L_V$ is defined with diagonal entries $\sum_{m \neq i} w_{im}$ (outgoing weight sums) and off-diagonal entries $-w_{ij}$, while $\mathcal{T}_{r_0}$ is described as directed spanning trees oriented *away* from the root $r_0$ (out-arborescences). By Tutte's directed matrix-tree theorem (cited as Chaiken–Kleitman 1978, `chaiken1978matrixtree`), the $(r_0, r_0)$ principal cofactor $|L_V[r_0]|$ of the *outgoing* Laplacian equals the weight sum over $r_0$-rooted **in**-arborescences (edges directed *toward* $r_0$), not out-arborescences.
- **Formal counterexample (`LaplacianSpectrum.lean`)**:
  - `Papers.arxiv_2409_19129.det_submatrix_directedWeightLapMatrix_fin_three` proves the exact 3-vertex outgoing principal cofactor formula $|L_V[0]| = w_{10} w_{20} + w_{10} w_{21} + w_{12} w_{20}$.
  - `Papers.arxiv_2409_19129.exists_pos_weight_det_submatrix_ne_secS1_outArborescence` constructs a strictly positive asymmetric weight matrix $w$ on `Fin 3` whose principal cofactor differs from the Section S1 out-arborescence weight sum $w_{01} w_{02} + w_{01} w_{12} + w_{02} w_{21}$.
- **Formalized repair**: `det_submatrix_directedWeightLapMatrix_eq_arborescenceWeightSum` and `det_submatrix_eraseOrderEmb_directedWeightLapMatrix_eq_arborescenceWeightSum` prove the exact directed matrix-tree identity for $r_0$-rooted in-arborescences. In the symmetric-kernel setting ($w_{ij} = w_{ji}$) adopted from Section 2.3 (`main_bj.tex:319–328`) through Section 5, in-arborescences and out-arborescences have identical weights (`det_submatrix_weightLapMatrix_eq_of_isSymm`, `directedClusterWeight_eq_symmClusterWeight`), so all downstream sections are unaffected.

### 2. Missing $(\sqrt{2\pi})^{p_n}$ Factor in Theorem 4.2 (`thm:GMM_consistency_gen`, `main_bj.tex:651`)

- **Compiled statement discrepancy**: In Theorem 4.2 (`thm:GMM_consistency_gen`, `main_bj.tex:647–661`), the Euclidean Gaussian-BSF kernel uses normalizing constant $\zeta(\sigma_n) = (\sqrt{2\pi}\,\sigma_n)^{-p_n}$ (`main_bj.tex:528, 546, 635`), yet line `651` sets $\rho_n := (\delta_n \lambda_n \sigma_n^{p_n})^{-1}$, omitting the factor $(\sqrt{2\pi})^{p_n}$ relative to $\zeta(\sigma_n) / (\delta_n \lambda_n) = (\delta_n \lambda_n (\sqrt{2\pi}\,\sigma_n)^{p_n})^{-1}$. When $p_n$ grows linearly in $n$, $\log(\sqrt{2\pi})^{p_n}$ shifts the exponent by $\Theta(p_n)$, enabling over-partitioning to the singleton partition $\bot$.
- **Formal counterexample (`GaussianExamples.lean`)**:
  - `Papers.arxiv_2409_19129.erratum2_literal_counterexample_tendsto_one`, `Papers.arxiv_2409_19129.thm_GMM_consistency_gen_literal_disproof`, and `Papers.arxiv_2409_19129.thm_GMM_consistency_gen_literal_not_consistent` exhibit an explicit two-cluster isotropic Gaussian mixture in dimension $p_n = 6(n+1)$ on `EuclideanSpace ℝ (Fin (p n))` with $\Sigma_k = I_{p_n}$, $\mu_{n,0} = 0$, $\mu_{n,1} = (n^2, 0, \dots, 0)$, $\sigma_n = n + 1$, $r \equiv \delta_n \equiv 1$, and $\lambda_n = 4^{-n} \sigma_n^{-p_n}$ (so $\rho_{\mathrm{lit}, n} = 4^n$). Every standing and local hypothesis of Theorem 4.2 holds while $\mathbb{E}_{P_0^{(n)}}[\Pi(\mathcal{V}_n \not\sim \mathcal{V}_n^0 \mid y^{(n)})] \to 1$ (`≠ 0`), refuting both expectation convergence and `IsClusteringConsistent`.
- **Formalized repair (`GaussianExamples.lean`)**: Setting $\rho_n := \zeta(\sigma_n) / (\delta_n \lambda_n) = (\delta_n \lambda_n (\sqrt{2\pi}\,\sigma_n)^{p_n})^{-1}$ restores full validity; both expectation and in-probability forms are proved in `Papers.arxiv_2409_19129.clustering_consistency_GMM_repaired` and `Papers.arxiv_2409_19129.isClusteringConsistent_GMM_repaired`, together with Corollary 4.3 (`exists_params_clustering_consistency_GMM`), Remark 10 (`miller_example_clustering_consistency`, `miller_example_isClusteringConsistent`), and the two-dimensional witness `gaussian_mixture_consistency_witness`.

### 3. Inverted Kernel Normalizer $\zeta(\sigma_n)$ in Theorem 4.4 (`thm:General_Mixture_Consistency`, `main_bj.tex:716, 1819`)

- **Compiled statement discrepancy**: In Theorem 4.4 (`thm:General_Mixture_Consistency`, `main_bj.tex:712–727`, proof `main_bj.tex:1815–1827`), line `716` sets $\rho_n := (\delta_n \lambda_n \zeta(\sigma_n))^{-1}$ and line `1819` writes $a_n = 2\sigma_n^2[n\log(K_{0,n}) + \log(\delta_n \lambda_n \rho_n)]$, inverting $\zeta(\sigma_n)$ relative to Section 3.2 (`main_bj.tex:542–543`, where $+\log(\zeta(\sigma_n))$ corresponds to $\rho_n = \zeta(\sigma_n)/(\delta_n \lambda_n)$).
- **Formal counterexample (`ObjectValuedErrata.lean`)**:
  - `Papers.arxiv_2409_19129.thm_General_Mixture_Consistency_literal_disproof`, `Papers.arxiv_2409_19129.thm_General_Mixture_Consistency_literal_not_forall`, and `Papers.arxiv_2409_19129.thm_General_Mixture_Consistency_literal_not_consistent` construct a two-cluster Gaussian example on $M = \mathcal{Y} = \mathbb{R}$ (`IsRiemannianManifold 𝓘(ℝ, ℝ) ℝ`, geodesic distance $d_g(x, y) = |x - y|$, normalizing constant $\zeta(\sigma_n) = (\sqrt{2\pi}\,\sigma_n)^{-1}$) with $G^0_{n,0} = \mathrm{N}(0, 1)$, $G^0_{n,1} = \mathrm{N}(16^n, 1)$, $r \equiv \delta_n \equiv \lambda_n \equiv 1$, $\sigma_n = 4^n$, $C = 1/2$, and $\nu_n \equiv \nu = 2$. All literal hypotheses `(i)–(vi)` hold while $\mathbb{E}_{P_0^{(n)}}[\Pi(\mathcal{V}_n \not\sim \mathcal{V}_n^0 \mid y^{(n)})] \to 1$ (`≠ 0`), refuting both expectation convergence and `IsClusteringConsistent`.
- **Formalized repair (`ObjectValuedExamples.lean`)**: Restoring $\rho_n := \zeta(\sigma_n) / (\delta_n \lambda_n)$ resolves this inversion.

### 4. $\liminf \nu_n$ Tail-Exponent Gap in Theorem 4.4 (`thm:General_Mixture_Consistency`, `main_bj.tex:721–722, 1855, 1868`)

- **Compiled statement discrepancy**: Even after correcting $\rho_n := \zeta(\sigma_n) / (\delta_n \lambda_n)$, hypothesis `(iv)` (`main_bj.tex:721`) imposes the tail bound $P_{G^0_k}(d(X, \mu_k) > R) \le \exp(-C R^{\nu_n})$ with sample-size-dependent exponent $\nu_n$ satisfying $\nu := \liminf_{n \to \infty} \nu_n > 0$, whereas hypothesis `(v)` (`main_bj.tex:722`) controls $(\log n)^{2/\nu} / [\sigma_n^2 \log(\rho_n)] = o(1)$ using the limit $\nu$ rather than $\nu_n$. In Supplementary Section S2 (`main_bj.tex:1855, 1868`), the proof substitutes $\nu$ for $\nu_n$ in the exponential tail bound, which does not follow when $\nu_n < \nu$ approaches $\nu$ slowly from below.
- **Formal counterexample (`ObjectValuedErrata.lean`)**:
  - `Papers.arxiv_2409_19129.thm_General_Mixture_Consistency_liminf_gap_disproof`, `Papers.arxiv_2409_19129.thm_General_Mixture_Consistency_liminf_gap_not_forall`, and `Papers.arxiv_2409_19129.thm_General_Mixture_Consistency_liminf_gap_not_consistent` exhibit a mixture on $M = \mathcal{Y} = \mathbb{R}$ (`IsRiemannianManifold 𝓘(ℝ, ℝ) ℝ`) with $\nu_n = 2 - 1 / \sqrt{\log \log n}$ for $n \ge 100$ ($\liminf \nu_n = \nu = 2$), a symmetric three-point atomic cluster $G^0_{n,0} = (1 - p_n)\delta_0 + \frac{p_n}{2}\delta_{R_n} + \frac{p_n}{2}\delta_{-R_n}$ with unique 2-Fréchet barycenter $0$, point-mass cluster $G^0_{n,1} = \delta_{e^n}$, $\sigma_n^2 = (\log n \cdot \log \log n) / (n \log 4)$, and $\lambda_n = 4^{-n} \zeta(\sigma_n)$ (giving repaired $\rho_n = 4^n$). All hypotheses `(i)–(vi)` hold while $\mathbb{E}_{P_0^{(n)}}[\Pi(\mathcal{V}_n \not\sim \mathcal{V}_n^0 \mid y^{(n)})] \to 1$ (`≠ 0`), refuting both expectation convergence and `IsClusteringConsistent`.
- **Formalized repair (`ObjectValuedExamples.lean`)**:
  - `Papers.arxiv_2409_19129.clustering_consistency_objectValued_repaired` and `isClusteringConsistent_objectValued_repaired` establish Theorem 4.4 with repaired $\rho_n := \zeta(\sigma_n) / (\delta_n \lambda_n)$ and hypothesis `(v')` requiring $(\log n)^{2/\nu_n} / [\sigma_n^2 \log \rho_n] = o(1)$ alongside $\nu := \liminf_{n \to \infty} \nu_n > 0$.
  - `clustering_consistency_objectValued_of_eventually_ge` (and `isClusteringConsistent_objectValued_of_eventually_ge`) recovers the literal condition `(v)` with exponent $2/\nu$ whenever $\nu \le \nu_n$ eventually (including constant $\nu_n \equiv \nu$ in Remark 11, `main_bj.tex:731–733`), `*_of_subcritical` recovers `(v)` at any subcritical $0 < \nu' < \nu$ whenever $\nu \le \liminf \nu_n$, and `exists_params_clustering_consistency_objectValued` proves the parameter-existence corollary (`main_bj.tex:729`).
