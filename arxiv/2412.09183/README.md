# Dimensionality Reduction Techniques for Global Bayesian Optimisation (`arXiv:2412.09183v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of the mathematical models, covariance kernels,
variational autoencoder objectives, sequential domain reduction equations, algorithmic step
invariants, benchmark test problems, and solver evaluation profiles from **Luo Long, Coralia
Cartis, and Paz Fink Shustin**, *Dimensionality Reduction Techniques for Global Bayesian
Optimisation* (`arXiv:2412.09183v1`).

## Formalization Notes

The notes below record three mathematical formula discrepancies identified while formalizing
`arXiv:2412.09183v1` (*Dimensionality Reduction Techniques for Global Bayesian Optimisation*, by
Luo Long, Coralia Cartis, and Paz Fink Shustin), together with their compiling Lean 4
counterexamples and amended statements in `Papers/arxiv_2412_09183/VariationalAutoencoder.lean`.

---

### 1. Diagonal-Gaussian Reparameterisation Scale vs. Covariance (`main.tex`, line 96, `arXiv:2412.09183v1`)

- **Source statement (`main.tex`, Section 2, line 96, `arXiv:2412.09183v1`)**:
  > "Given $q_{\boldsymbol{\phi}}(\mathbf{z}|\mathbf{x}) = \mathcal{N}(\boldsymbol{\mu}(\mathbf{x}), \boldsymbol{\Sigma}(\mathbf{x}))$, the latent variable $\mathbf{z}$ is sampled as $\mathbf{z} = \boldsymbol{\mu}(\mathbf{x}) + \boldsymbol{\Sigma}(\mathbf{x})\boldsymbol{\xi}, \ \boldsymbol{\xi} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$..."
  where the preceding sentence specifies that the approximate posterior is parameterised with diagonal covariance matrices $\boldsymbol{\Sigma}(\mathbf{x})$.
- **Note**:
  When $\boldsymbol{\xi} \sim \mathcal{N}(\mathbf{0}, \mathbf{I})$ and $\boldsymbol{\Sigma}(\mathbf{x}) = \mathrm{diag}(v_1, \dots, v_d)$ denotes the covariance matrix of $\mathcal{N}(\boldsymbol{\mu}(\mathbf{x}), \boldsymbol{\Sigma}(\mathbf{x}))$, the affine transformation $\mathbf{z} = \boldsymbol{\mu}(\mathbf{x}) + \boldsymbol{\Sigma}(\mathbf{x})\boldsymbol{\xi}$ has covariance $\boldsymbol{\Sigma}(\mathbf{x})^2 = \mathrm{diag}(v_1^2, \dots, v_d^2)$, which differs from $\boldsymbol{\Sigma}(\mathbf{x})$ whenever any diagonal variance satisfies $v_j \notin \{0, 1\}$. To obtain covariance $\boldsymbol{\Sigma}(\mathbf{x})$, $\boldsymbol{\xi}$ must be multiplied by the root-covariance (standard-deviation) matrix $\boldsymbol{\Sigma}(\mathbf{x})^{1/2} = \mathrm{diag}(\sqrt{v_1}, \dots, \sqrt{v_d})$.
- **Counterexample and amended statement in Lean 4**:
  - Counterexample on $\mathbb{R}^2$ ($d = 2$, matching Section 4) with $\boldsymbol{\mu} = \mathbf{0}$ and positive diagonal covariance $\boldsymbol{\Sigma} = 4 \mathbf{I}_2$: `Papers.arxiv_2412_09183.reparam_cov_matrix_ne_diagGaussianLatent` proves that pushing $\mathcal{N}(\mathbf{0}, \mathbf{I}_2)$ forward by $\boldsymbol{\xi} \mapsto 4\boldsymbol{\xi}$ yields $\mathcal{N}(\mathbf{0}, 16 \mathbf{I}_2) \ne \mathcal{N}(\mathbf{0}, 4 \mathbf{I}_2)$.
  - Amended statement: `Papers.arxiv_2412_09183.map_sqrt_cov_stdGaussianLatent` proves that $\xi_j \mapsto \mu_j + \sqrt{v_j}\,\xi_j$ under $\boldsymbol{\xi} \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ has exact distribution $\mathcal{N}(\boldsymbol{\mu}, \mathrm{diag}(v))$.

---

### 2. $\beta$-VAE Modified ELBO Display (`appendix.tex`, lines 273–278, `arXiv:2412.09183v1`)

- **Source statement (`appendix.tex`, Appendix C, lines 273–278, `arXiv:2412.09183v1`)**:
  $$\mathcal{L}(\boldsymbol{\theta}, \boldsymbol{\phi}; \mathbf{x}) = \ln p_{\boldsymbol{\theta}}(\mathbf{x}) - \beta D_{KL}[q_{\boldsymbol{\phi}}(\mathbf{z}|\mathbf{x}) \| p_{\boldsymbol{\theta}}(\mathbf{z}|\mathbf{x})] = \mathbb{E}_{q_{\boldsymbol{\phi}}(\mathbf{z}|\mathbf{x})}[\ln p_{\boldsymbol{\theta}}(\mathbf{x}|\mathbf{z})] - \beta D_{KL}[q_{\boldsymbol{\phi}}(\mathbf{z}|\mathbf{x}) \| p(\mathbf{z})],$$
  for $\beta \ge 0$ (with Table 5 annealing $\beta$ from $0$ to $1$ in increments of $0.1$).
- **Note**:
  Subtracting the unweighted ELBO identity $\ln p_{\boldsymbol{\theta}}(\mathbf{x}) - D_{\mathrm{KL}}(q_{\boldsymbol{\phi}} \,\|\, p_{\boldsymbol{\theta}}(\cdot \mid \mathbf{x})) = \mathbb{E}_{q_{\boldsymbol{\phi}}}[\ln p_{\boldsymbol{\theta}}(\mathbf{x} \mid \mathbf{z})] - D_{\mathrm{KL}}(q_{\boldsymbol{\phi}} \,\|\, p)$ shows that the right-hand side $\mathbb{E}_{q_{\boldsymbol{\phi}}}[\ln p_{\boldsymbol{\theta}}(\mathbf{x} \mid \mathbf{z})] - \beta D_{\mathrm{KL}}(q_{\boldsymbol{\phi}} \,\|\, p)$ minus the middle expression $\ln p_{\boldsymbol{\theta}}(\mathbf{x}) - \beta D_{\mathrm{KL}}(q_{\boldsymbol{\phi}} \,\|\, p_{\boldsymbol{\theta}}(\cdot \mid \mathbf{x}))$ equals
  $$(1 - \beta)\bigl(D_{\mathrm{KL}}(q_{\boldsymbol{\phi}}(\cdot \mid \mathbf{x}) \,\|\, p) - D_{\mathrm{KL}}(q_{\boldsymbol{\phi}}(\cdot \mid \mathbf{x}) \,\|\, p_{\boldsymbol{\theta}}(\cdot \mid \mathbf{x}))\bigr).$$
  For $\beta \ne 1$ (such as the intermediate $\beta \in [0, 1)$ values during $\beta$-annealing in Table 5), the two expressions are unequal whenever $D_{\mathrm{KL}}(q_{\boldsymbol{\phi}} \,\|\, p) \ne D_{\mathrm{KL}}(q_{\boldsymbol{\phi}} \,\|\, p_{\boldsymbol{\theta}}(\cdot \mid \mathbf{x}))$.
- **Counterexample and amended statement in Lean 4**:
  - Counterexample under the paper's Gaussian assumptions: `Papers.arxiv_2412_09183.betaVaeElbo_ne_betaPosteriorDiff_counterexample` (and `betaVaeElbo_ne_betaPosteriorDiff_gaussian` for arbitrary $\beta \ne 1$) proves that for the standard Gaussian prior $p = \mathcal{N}(0, 1)$, unit-variance Gaussian decoder $p_\theta(x \mid z) = \mathcal{N}(x; z, 1)$ at $x = 2$, Gaussian encoder $q = \mathcal{N}(1, 1/2)$ (the exact Bayes posterior), and $\beta = 1/2 \ge 0$, the two expressions take distinct real values.
  - Amended statements: `Papers.arxiv_2412_09183.betaVaeElbo_eq_log_marginal_sub` proves the exact identity
    $$\mathbb{E}_q[\ln p_\theta(x \mid z)] - \beta D_{\mathrm{KL}}(q \,\|\, p) = \ln p_\theta(x) - D_{\mathrm{KL}}(q \,\|\, p_\theta(\cdot \mid x)) + (1 - \beta) D_{\mathrm{KL}}(q \,\|\, p),$$
    and `Papers.arxiv_2412_09183.betaVaeElbo_sub_betaPosteriorDiff` proves the exact $(1 - \beta)$ difference formula.

---

### 3. Soft Triplet Loss Smoothing Limit at $\nu \to 0$ and Negative-Set Boundary (`appendix.tex`, lines 186–198, `arXiv:2412.09183v1`)

- **Source statement (`appendix.tex`, Appendix B.3, lines 186–198, `arXiv:2412.09183v1`)**:
  With negative set $\mathcal{D}_n(\mathbf{x}^{(b)}; \eta) = \{\mathbf{x} \in \mathcal{D} : |f(\mathbf{x}^{(b)}) - f(\mathbf{x})| \ge \eta\}$, soft triplet loss
  $$\mathcal{L}_{s\text{-trip}}(\mathbf{z}_{ijk}) = \ln\bigl(1 + \exp(d_{\mathbf{z}}^+ - d_{\mathbf{z}}^-)\bigr)\,\omega_{ij}\omega_{ik} \times I_{\{|f(\mathbf{x}_i) - f(\mathbf{x}_j)| < \eta \ \& \ |f(\mathbf{x}_i) - f(\mathbf{x}_k)| \ge \eta\}},$$
  negative weight $\omega_{ik} = f_\nu(|f(\mathbf{x}_i) - f(\mathbf{x}_k)| - \eta) / f_\nu(1 - \eta)$, and smoothing function $f_\nu(x) = \tanh(a / (2\nu))$ (with argument $a$), the appendix states that "$\mathcal{L}_{s\text{-trip}}(\mathbf{z}_{ijk})$ approaches the hard triplet loss since $\lim_{\nu \to 0} f_\nu(a) = 1$."
- **Note**:
  1. For $a > 0$, $\tanh(a / (2\nu)) \to 1$ holds as a **right-hand** limit $\nu \to 0^+$ (for positive hyperparameter $\nu > 0$, as in $\nu = 0.2$ on line 301), whereas $\lim_{\nu \to 0^-} \tanh(a / (2\nu)) = -1$.
  2. At the boundary $|f(\mathbf{x}_i) - f(\mathbf{x}_k)| = \eta$ of the negative set $\mathcal{D}_n(\mathbf{x}_i; \eta)$ (where the indicator $I_{\{\dots\}} = 1$), the numerator of $\omega_{ik}$ evaluates to $f_\nu(0) = \tanh(0) = 0$ for every $\nu > 0$, so $\mathcal{L}_{s\text{-trip}}(\mathbf{z}_{ijk}) = 0$ identically rather than converging to $\ln(1 + \exp(d_{\mathbf{z}}^+ - d_{\mathbf{z}}^-))$. Convergence to the unweighted logistic-margin triplet loss holds as $\nu \to 0^+$ under strict negative separation $|f(\mathbf{x}_i) - f(\mathbf{x}_k)| > \eta$ (with $0 < \eta < 1$).
- **Counterexample and amended statement in Lean 4**:
  - Counterexamples: `Papers.arxiv_2412_09183.tendsto_tripletSmooth_nhdsLT_zero` proves $\lim_{\nu \to 0^-} f_\nu(a) = -1$ for $a > 0$, and `Papers.arxiv_2412_09183.exists_boundary_softTripletLoss_eq_zero` constructs a continuous objective $f(\mathbf{x}) = \|\mathbf{x}\|_2^2$ on $[-30, 30]^2 \subseteq \mathbb{R}^2$ at the paper's threshold $\eta = 0.01$ (`appendix.tex`, line 301) with $\mathbf{x}_j \in \mathcal{D}_p(\mathbf{x}_i; \eta)$, $\mathbf{x}_k \in \mathcal{D}_n(\mathbf{x}_i; \eta)$ satisfying $|f(\mathbf{x}_i) - f(\mathbf{x}_k)| = \eta$, and $\ln(1 + \exp(\|\mathbf{z}_i - \mathbf{z}_j\|_2 - \|\mathbf{z}_i - \mathbf{z}_k\|_2)) > 0$, for which `softTripletLoss` equals $0$ for every $\nu > 0$.
  - Amended statements: `Papers.arxiv_2412_09183.tendsto_tripletSmooth_nhdsGT_zero` ($\lim_{\nu \to 0^+} f_\nu(a) = 1$ for $a > 0$) and `Papers.arxiv_2412_09183.tendsto_softTripletLoss_nhdsGT_zero` (right-hand convergence $\nu \to 0^+$ under $0 < \eta < 1$, $|f(\mathbf{x}_i) - f(\mathbf{x}_j)| < \eta$, and strict separation $|f(\mathbf{x}_i) - f(\mathbf{x}_k)| > \eta$).

## Source & Attribution

- **Title**: *Dimensionality Reduction Techniques for Global Bayesian Optimisation*
- **Author(s)**: Luo Long, Coralia Cartis, Paz Fink Shustin
- **Copyright**: Copyright © 2024 Luo Long, Coralia Cartis, Paz Fink Shustin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.09183 (`arXiv:2412.09183v1`, submitted December 12, 2024); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2412_09183` and are proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero
open-conjecture hypotheses:

- **Global optimization, Matérn-$5/2$ Gaussian Process inference, and Expected Improvement**:
  exact global optimum $f^\ast = \inf_{\mathbf{x} \in \mathcal{X}} f(\mathbf{x})$ and Weierstrass
  attainment on compact domains; closed-form modified Bessel $K_{5/2}$ and Matérn-$5/2$ covariance
  kernel on $\mathbb{R}^D$ together with strict positive definiteness proved via inverse-gamma
  Gaussian scale mixtures; exact Gaussian Process posterior mean, variance, standard deviation, and
  conditional Gaussian law with training-point interpolation and Schur-complement strict variance
  positivity off the sample set; and Expected Improvement under both maximization and minimization
  conventions with conditional Gaussian expectation identities, continuity, compactness attainment,
  and automatic novelty of acquisition maximizers.
- **Variational Autoencoders, $\beta$-VAE annealing, latent BO-VAE objective, and soft triplet DML**:
  measure-theoretic Evidence Lower Bound (ELBO) decomposition and Bayes posterior tightness;
  closed-form diagonal-Gaussian Kullback–Leibler divergence, Bochner mean encoding
  $\mathbf{z}_i = \mathbb{E}_{q_{\boldsymbol{\phi}}(\mathbf{z}\mid\mathbf{x}_i)}[\mathbf{z}]$, and
  root-covariance Gaussian reparameterisation; $\beta$-VAE modified ELBO identity and Table 5
  $\beta$-annealing schedule; BO-VAE latent expected objective lower bound, attainment
  characterization, and positive-probability minimizer property; and positive/negative triplet
  partitions, hyperbolic-tangent smoothing weights, soft triplet loss, DML-modified ELBO, and
  right-hand $\nu \to 0^+$ convergence to the hard logistic-margin triplet loss.
- **Sequential Domain Reduction (SDR) and BO-SDR / BO-VAE algorithmic step invariants**:
  coordinate RoI bounds, normalized steps, oscillation indicators, signed square-root
  normalization, panning/oscillation contraction parameters, zooming contraction rates, trimmed RoI
  hyperboxes, and periodic thresholded range updates; affine domain-normalization bijections onto
  $[-a, a]^D$; outer-loop retraining budget counts $L = \lceil B / q \rceil$; monotone
  best-observed value invariants under dataset augmentation for Algorithms 1–4 (`R-BOVAE`,
  `BO-SDR`, `V-BOVAE`, `S-BOVAE`); and a concrete joint instantiation in ambient dimension
  $D = 100$ and latent dimension $d = 2$ on the $100$-dimensional Ackley benchmark.
- **Benchmark test sets, orthogonal low-rank subspaces, REMBO, and Moré–Wild profiles**:
  full-rank $D$-dimensional Ackley, Levy, Rosenbrock, Rastrigin, and Styblinski–Tang objectives,
  $4$-dimensional Shekel-$5$ and Shekel-$7$ low-rank base functions, and their global minima
  (including certified rational enclosures $-39.16617 D \le \inf_{[-5, 5]^D} f_{\mathrm{ST}} \le
  -39.16616 D$, $-10.1533 \le \inf_{[0, 10]^4} f_{\mathrm{S5}} \le -10.1531$, and
  $-10.4030 \le \inf_{[0, 10]^4} f_{\mathrm{S7}} \le -10.4029$); orthogonally rotated
  low-rank functions $f(\mathbf{x}) = h(\mathbf{Q}\mathbf{x})$ with orthonormal effective subspace
  $\mathcal{T}$ of dimension $d_e$, constant orthogonal complement $\mathcal{T}^\perp$ of dimension
  $D - d_e$, projection factorization, and global infimum invariance; REMBO linear random-embedding
  objective equivalence; and Moré–Wild performance and data profiles.

Empirical GPU trajectories and runtime comparisons from Section 4 (`BoTorch` experiments across
repeated runs in Figures 1–3 and Tables 1–2) are numerical benchmark observations rather than
formal mathematical theorems; all mathematical functions, domain transformations, embeddings, and
evaluation profile formulas defining those experiments are formalized. As noted by the authors in
Section 3 (`main.tex`, lines 107–108), regret bounds for BO-VAE with the Matérn-$5/2$ kernel are
left to future work and are outside the scope of the source paper.

## Section-to-Module Mapping

| Source section (`arXiv:2412.09183v1`) | Lean module | Key formalized contents |
|:--- |:--- |:--- |
| Sections 1–2 (`main.tex`, Problem (P), GP & EI preliminaries) | `Papers/arxiv_2412_09183/MaternGP.lean` | `globalOptimum`, `besselK_five_halves`, `matern52Kernel`, `isStrictlyPosDefKernel_matern52Kernel`, `gpPosteriorMean`, `gpPosteriorVar`, `gpPosteriorLaw`, `gpExpectedImprovementMax`, `gpExpectedImprovementMin`, novelty of EI maximizers |
| Sections 2–3, Appendices B.3 & C (`main.tex`, Equation (1) BO-VAE objective; `appendix.tex`, Appendix B.3 Soft and Hard Triplet Losses, Table 5 VAE pre-training details) | `Papers/arxiv_2412_09183/VariationalAutoencoder.lean` | `vaeElbo_eq_log_marginal_sub_klDiv`, `toReal_klDiv_diagGaussianLatent_std`, `integral_id_diagGaussianEuclidean`, `map_sqrt_cov_stdGaussianLatent`, `betaVaeElbo_eq_log_marginal_sub`, `betaAnnealSchedule`, `latentExpectedObj`, `softTripletLoss`, `vaeDmlDatasetElbo` |
| Section 3, Section 4, Appendices B.1 & C (`main.tex`, Algorithm 1 R-BOVAE; `appendix.tex`, Appendix B.1 Sequential Domain Reduction, Algorithm 2 BO-SDR, Algorithm 3 V-BOVAE, Algorithm 4 S-BOVAE) | `Papers/arxiv_2412_09183/DomainReduction.lean` | `sdrInitLower`, `sdrInitUpper`, `sdrRelStep`, `sdrOscillation`, `sdrNormOscillation`, `sdrContractionParam`, `sdrContractionRate`, `sdrNextRange`, `sdrTrimmedBox`, `affineBoxToCube`, `retrainOuterLoops`, `bestObservedMin`, `exists_boSdr_next_iterate`, `exists_boVae_next_latent_iterate`, `exists_hundred_dim_ackley_bovae_sdr_instance` |
| Section 4, Appendices A.1, A.2 & B.2 (`main.tex`, REMBO & Tables 1–2; `appendix.tex`, Table 3 full-rank test set, Appendix A.2 & Table 4 low-rank test set, Appendix B.2 performance and data profiles) | `Papers/arxiv_2412_09183/BenchmarksAndProfiles.lean` | `ackleyFunction`, `levyFunction`, `rosenbrockFunction`, `rastriginFunction`, `styblinskiTangFunction`, `shekel5Function`, `shekel7Function`, `rotatedLowRankFunction`, `effectiveSubspace`, `constantSubspace_eq_orthogonal`, `remboObjective`, `evalsToAccuracy`, `performanceProfile`, `dataProfile` |
| Umbrella re-export | `Papers/arxiv_2412_09183.lean` | Re-exports all four paper modules |
