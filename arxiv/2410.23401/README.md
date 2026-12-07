# Plug-and-Play Superiorization (`arXiv:2410.23401v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and algorithmic guarantees of *Plug-and-play
superiorization* by Jon Henshaw, Aviv Gibali, and Thomas Humphries (`arXiv:2410.23401v2`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing
`arXiv:2410.23401v2` (*Plug-and-play superiorization*, Jon Henshaw, Aviv Gibali, and Thomas
Humphries, `main.tex`), together with their compiling Lean 4
counterexamples and amended theorems.

---

### 1. Weighted-Norm Non-Expansiveness of SIRT and Multi-Subset BI-SART (Section 2.4, Eqs. (10)–(13))

- **Source location**: `arXiv:2410.23401v2`, Section 2.4 (`main.tex`, lines 435–440, Eqs. (10)–(13)):
  > *"It follows that SIRT is both boundedly convergent and non-expansive, and therefore so is the
  > operator $\mathbf{B}_w$ (13), since it represents SIRT applied to a submatrix consisting of rows
  > of $A$ and $b$. Since BI-SART (12) is a composition of these operators together with projection
  > onto the non-negative orthant, which also satisfies both properties, BI-SART satisfies both
  > properties as well. Our proximity function $Pr(x) = \|Ax - b\|$ is also uniformly continuous
  > (cf. [13]), and so therefore BI-SART is strongly perturbation resilient..."*
- **Note**:
  1. For a system matrix $A \in \mathbb{R}^{I \times J}$ with positive row and column absolute sums
     and relaxation parameter $\omega \in (0, 2)$, the SIRT operator
     $\mathbf{S}_\omega(x) = x - \omega D A^T M (Ax - b)$ (Eqs. (10)–(11)) is non-expansive in the
     diagonally weighted norm $\|x\|_{D^{-1}} = \sqrt{x^T D^{-1} x}$ rather than in the unweighted
     Euclidean norm $\|\cdot\|_2$. On finite-dimensional $\mathbb{R}^J$, all norms are
     Lipschitz-equivalent, so single-block SIRT still satisfies both bounded and strong perturbation
     resilience.
  2. In multi-subset BI-SART (Eqs. (12)–(13)), however, each subset block $\mathbf{B}_w$ uses its
     own subset column-sum diagonal matrix $D_{s(w)}$. Because distinct row subsets $s(w)$ induce
     distinct weighted norms $\|\cdot\|_{D_{s(w)}^{-1}}$, the composition
     $\mathbf{P}_T = \mathrm{Proj}_{\mathbb{R}_+^J} \circ \mathbf{B}_W \circ \cdots \circ
     \mathbf{B}_1$ for $\omega \in (0, 2)$ need not be non-expansive in *any* norm on
     $\mathbb{R}^J$, need not be boundedly convergent, and need not satisfy strong perturbation
     resilience (Definition 2), even for a noiseless consistent nonnegative CT system $Ax = 0$ whose
     subsets all have strictly positive row and column sums.
- **Lean counterexamples**:
  - `Papers.arxiv_2410_23401.exists_sirtStep_not_euclidean_nonexpansive`
    (`Papers/arxiv_2410_23401/TomographySIRT.lean`): exhibits the $1 \times 2$ positive matrix
    $A = \begin{pmatrix} 1 & 10 \end{pmatrix}$ with $b = 0$ and $\omega = 19/10 \in (0, 2)$,
    satisfying `HasPosRowColSums A`, for which unweighted Euclidean non-expansiveness fails.
  - `Papers.arxiv_2410_23401.biSart_counterexample_not_nonexpansive`,
    `Papers.arxiv_2410_23401.biSart_counterexample_norm_tendsto_atTop`,
    `Papers.arxiv_2410_23401.biSart_counterexample_no_uniform_eps_output`
    (`Papers/arxiv_2410_23401/TomographySIRT.lean`), and
    `Papers.arxiv_2410_23401.not_isStronglyPerturbationResilient_biSartCounterexample`
    (`Papers/arxiv_2410_23401/PlugAndPlay.lean`): exhibit a $6 \times 3$ nonnegative matrix
    `biSartCounterexampleMatrix` partitioned into $W = 3$ two-row subsets (every subset having
    strictly positive row and column sums), $b = 0$ (consistent nonnegative solution $x^* = 0$), and
    $\omega = 19/10 \in (0, 2)$, proving that `biSartUniform` fails non-expansiveness in every
    norm-equivalent metric, diverges in norm to $+\infty$ along a forward-invariant cone in
    $\mathbb{R}_+^3$, and violates Condition 1 of `IsStronglyPerturbationResilient`.
- **Amended statements**:
  - Single-block SIRT (`sirtStep`) is $D^{-1}$-non-expansive (`diagWeightedDist_sirtStep_le`),
    converges from every $x^0 \in \mathbb{R}^J$ to a global minimizer of the $M$-weighted
    least-squares objective (Eq. (14)) with initial-point-independent residual norm
    (`tendsto_sirtStep_weightedLeastSquares`), and is both bounded and strongly perturbation
    resilient (`isBoundedPerturbationResilient_sirtStep`,
    `isStronglyPerturbationResilient_sirtStep`).
  - Replacing the subset-dependent column scaling $D_{s(w)}$ in Eq. (13) with the shared global
    column-sum matrix $D$ of $A$ (`globalBiSartUniform`, aligning with Censor–Elfving [26]) makes
    every block and $\mathrm{Proj}_{\mathbb{R}_+^J}$ non-expansive in the same global norm
    $\|\cdot\|_{D^{-1}}$ (`diagWeightedDist_globalBiSartUniform_le`), guarantees convergence from
    every $x^0 \in \mathbb{R}^J$ to a nonnegative solution on consistent nonnegative CT systems for
    all $\omega \in (0, 2)$ (`tendsto_globalBiSartUniform_consistent`), and restores both bounded
    and strong perturbation resilience (`isBoundedPerturbationResilient_globalBiSartUniform`,
    `isStronglyPerturbationResilient_globalBiSartUniform`).

---

### 2. Sign of the Structural Similarity Index on Anti-Correlated Nonnegative Images (Section 3.1, Eq. (19))

- **Source location**: `arXiv:2410.23401v2`, Section 3.1 (`main.tex`, lines 466–469, Eq. (19)):
  > *"The SSIM produces a score between 0 and 1, with 1 corresponding to identical images."*
- **Note**: In Eq. (19),
  $$\mathrm{SSIM}(x, y) = \frac{(2\mu_x\mu_y + C_1)(2\sigma_{xy} + C_2)}{(\mu_x^2 + \mu_y^2 + C_1)(\sigma_x^2 + \sigma_y^2 + C_2)},$$
  even when both images $x, y$ have nonnegative pixel intensities and $C_1, C_2 > 0$, the sample
  covariance $\sigma_{xy}$ is negative for anti-correlated images, so $2\sigma_{xy} + C_2 < 0$
  whenever $C_2 < -2\sigma_{xy}$ (as in Wang et al. [28], where the general range of SSIM is
  $[-1, 1]$).
- **Lean counterexample**: `Papers.arxiv_2410_23401.ssim_neg_on_nonneg_images`
  (`Papers/arxiv_2410_23401/TotalVariationMetrics.lean`) evaluates $x = (1, 0)$, $y = (0, 1)$, and
  $C_1 = C_2 = 1/100 > 0$, satisfying $x_j, y_j \ge 0$ and $C_1, C_2 > 0$, and proves
  $\mathrm{SSIM}(x, y) = -49/51 < 0$.
- **Amended statements**: For all $C_1, C_2 > 0$ on nonempty finite pixel domains,
  $\mathrm{SSIM}(x, y) \in (-1, 1]$ unconditionally
  (`Papers.arxiv_2410_23401.ssim_mem_Ioc_neg_one_one`), $\mathrm{SSIM}(x, y) = 1 \iff x = y$
  (`Papers.arxiv_2410_23401.ssim_eq_one_iff`), and for pixelwise nonnegative images
  $\mathrm{SSIM}(x, y) \in [0, 1] \iff 2\sigma_{xy} + C_2 \ge 0$ — in particular whenever
  $\sigma_{xy} \ge 0$ (`Papers.arxiv_2410_23401.ssim_mem_Icc_zero_one_iff_of_nonneg`,
  `Papers.arxiv_2410_23401.ssim_mem_Icc_zero_one_of_cov_nonneg`).

---

### 3. Non-Strict Geometric Series Majorant in `PnP-sup` (Section 2.2, preceding Algorithm 3)

- **Source location**: `arXiv:2410.23401v2`, Section 2.2 (`main.tex`, line 354, preceding
  Algorithm 3):
  > *"...and the fact that $\|\nu_k\| = 1$, $\sum \beta_k < \sum \alpha \gamma^k < \infty$, meeting
  > the requirements on the sequence of iterates given in Definition 1."*
- **Note**: Because $\beta_k = \min\{\alpha \gamma^k, \|v^k\|\}$ (Eq. (7)), if the plug-and-play
  procedure satisfies $\|\Psi(x^k) - x^k\| \ge \alpha \gamma^k$ at every step $k \ge 0$, then
  $\beta_k = \alpha \gamma^k$ for all $k \ge 0$ and the two series are equal rather than strictly
  ordered; summability $\sum_{k=0}^\infty \beta_k = \alpha / (1 - \gamma) < \infty$ and all
  convergence conclusions of Section 2.2 hold unchanged.
- **Lean counterexample**: `Papers.arxiv_2410_23401.exists_pnpSupGeom_tsum_eq`
  (`Papers/arxiv_2410_23401/PlugAndPlay.lean`) shows that for $\alpha > 0$, $\gamma \in (0, 1)$, the
  strongly perturbation resilient contraction $P(x) = \frac{1}{2}x$ on $\mathbb{R}^2$, and the
  constant-shift procedure $\Psi(x) = x + c$ with $\|c\| = \alpha$,
  $\sum_{k=0}^\infty \beta_k = \sum_{k=0}^\infty \alpha \gamma^k$.
- **Formalized statement**: `Papers.arxiv_2410_23401.isAdmissiblePerturbation_pnpSupGeom`
  (`Papers/arxiv_2410_23401/PlugAndPlay.lean`) proves
  $\sum_{k=0}^\infty \beta_k \le \sum_{k=0}^\infty \alpha \gamma^k = \alpha / (1 - \gamma)$ for all
  $\alpha > 0$ and $\gamma \in (0, 1)$, with strict inequality
  $\sum_{k=0}^\infty \beta_k < \sum_{k=0}^\infty \alpha \gamma^k$ if and only if
  $\|\Psi(x^k) - x^k\| < \alpha \gamma^k$ for some $k \in \mathbb{N}$.

## Source & Attribution

- **Title**: Plug-and-play superiorization
- **Authors**: Jon Henshaw, Aviv Gibali, and Thomas Humphries
- **Copyright**: Copyright © 2024–2025 Jon Henshaw, Aviv Gibali, and Thomas Humphries (retained
  under the source license)
- **Source**: https://arxiv.org/abs/2410.23401v2 (formalized version: `arXiv:2410.23401v2`,
  2025-06-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind as set
  forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2410_23401.lean` and
  `Papers/arxiv_2410_23401/*.lean`, together with this `README.md`, constitute an
  AI-generated formal mathematical adaptation and translation of the definitions, algorithms, and
  convergence arguments from `arXiv:2410.23401v2` into Lean 4. No endorsement by, or affiliation
  with, the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, algorithmic frameworks, operator-theoretic properties, image-quality
metrics, and convergence/termination guarantees in Sections 2 and 3 (as well as the hybrid
unrolled-network warm-start superiorization scheme in Section 5) are proved in Lean under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or unproved
assumptions:

- **Perturbation resilience and superiorization framework (Section 2.1)**: convex feasibility
  problems (Eq. (1)), sum-of-distances proximity functions, basic and superiorized iterations
  (Eqs. (2)–(3)), bounded perturbation resilience (Definition 1), $\varepsilon$-compatibility,
  iteration outputs, strong perturbation resilience (Definition 2), Algorithm 1 conventional
  gradient-descent superiorization (including inner-loop backtracking termination and aggregated
  inner-loop perturbation summability), Algorithm 2 adaptive subgradient-level superiorization
  (including desirability numbers and Cegielski's cutter inequality), and a proof of the
  Herman–Garduño–Davidi–Censor sufficient condition for bounded and strong perturbation resilience
  under equivalent-norm non-expansiveness and bounded convergence.
- **Plug-and-play superiorization (Section 2.2, Section 3.2, Section 3.3, Section 5)**: uncontrolled
  plug-and-play iterations (Eq. (4)), damped `PnP-sup` step sizes and directions (Eqs. (5)–(7) and
  Algorithm 3), exact pass-through vs radial damping dichotomy, admissibility and geometric series
  bounds, convergence and finite-time $\varepsilon'$-compatible termination for arbitrary black-box
  procedures $\Psi : E \to E$, comparison against post-processing, residual feedforward ReLU neural
  network denoisers, delayed and periodic `PnP-sup` schedules (Eq. (21)) with adaptive initial step
  size $\alpha = \|v^{k_{\min}}\|$, and hybrid finite unrolled warm-start + `PnP-sup` iterations.
- **Computed tomography forward model, SIRT, and BI-SART (Sections 2.3–2.4)**: Beer–Lambert
  logarithmic attenuation equivalence on continuous attenuation fields (Eq. (8)), low-dose Poisson
  signal-to-noise scaling, row-hyperplane convex feasibility representation of $Ax = b$ (Eq. (9)),
  uniform continuity of the Euclidean residual proximity $\mathrm{Pr}_T(x) = \|Ax - b\|_2$
  (Eq. (16)), $D^{-1}$-weighted non-expansiveness and Censor–Elfving weighted least-squares
  convergence of SIRT (Eqs. (10)–(11) and (14)), ordered-subset BI-SART (Eqs. (12)–(13)), and
  end-to-end CT `PnP-sup` convergence theorems together with a non-degenerate $2 \times 2$ CT
  reconstruction witness.
- **Smoothed 2D total variation and quantitative image metrics (Section 3.1)**: $C^\infty$
  smoothness, everywhere differentiability ($\epsilon \neq 0$), convexity, and $\epsilon \to 0$
  limit of $\epsilon$-smoothed 2D discrete total variation (Eq. (15)), MSE and PSNR monotonicity
  (Eqs. (17)–(18)), SSIM bounds and identity characterization (Eq. (19)), and relative error in
  total variation ($\Delta\mathrm{TV}\%$, Eq. (20)).

**Empirical simulation boundary**: Sections 3.2–6 (including Section 4 *Results*, Section 5
*Discussion*, and Section 6 *Conclusions*) also report numerical experiments on 42 patient CT
datasets from The Cancer Imaging Archive reconstructed in Python with the ASTRA toolbox, a 17-layer
DnCNN architecture trained on simulated sinogram pairs, and the BM3D denoiser (Tables 1–2 and
Figures 2–6). Those empirical runtime, ANOVA, and visual evaluations are numerical simulations
rather than formal mathematical claims and are outside the scope of the formalization. Three
mathematical statement discrepancies noted during formalization (regarding multi-subset
subset-reweighted BI-SART vs global-weight BI-SART in Section 2.4, the sign of SSIM on
anti-correlated nonnegative images in Section 3.1, and non-strict equality in the geometric
majorant sum in Section 2.2) are documented with counterexamples and sharp amended theorems in the
Formalization Notes section above.

## Section-to-Module Mapping

| Paper section | Module | Main formalized contents |
|:--- |:--- |:--- |
| Section 2.1 (Eqs. (1)–(3), Definitions 1–2, Algorithms 1–2), Section 2.4 (resilience criterion) | `Papers/arxiv_2410_23401/PerturbationResilience.lean` | `convexFeasibleSet`, `infDistSumProximity`, `basicIter`, `perturbedIter`, `IsAdmissiblePerturbation`, `IsBoundedPerturbationResilient` (Definition 1), `IsStronglyPerturbationResilient` (Definition 2), `isStronglyPerturbationResilient_of_isEquivNormNonexpansive`, Algorithm 1 & Algorithm 2 |
| Sections 2.3–2.4 (Eqs. (8)–(14)), Section 3.1 (Eq. (16)) | `Papers/arxiv_2410_23401/TomographySIRT.lean` | `intervalIntegrable_ray`, `beerLambert_log_iff`, `rowHyperplane`, `residualProximity`, `sirtStep`, `diagWeightedDist_sirtStep_le`, `tendsto_sirtStep_weightedLeastSquares`, `nonnegOrthantProj`, `biSartUniform`, `globalBiSartUniform`, `tendsto_globalBiSartUniform_consistent` |
| Section 3.1 (Eqs. (15), (17)–(20)) | `Papers/arxiv_2410_23401/TotalVariationMetrics.lean` | `smoothedTV`, `smoothedTVEuclid`, `contDiff_smoothedTVEuclid`, `convexOn_smoothedTVEuclid`, `meanSquaredError`, `psnr`, `ssim`, `deltaTVPercent` |
| Section 2.2 (Eqs. (4)–(7), Algorithm 3), Sections 3.2–3.3 (Eq. (21)), Section 5 | `Papers/arxiv_2410_23401/PlugAndPlay.lean` | `pnpPerturbedPoint`, `pnpSupGeomIter`, `tendsto_pnpSupGeomIter_of_isBoundedPerturbationResilient`, `exists_pos_step_lt_pnpSupGeomIter`, `periodicPnPSupIter`, `hybridUnrolledPnPSupIter`, `annResidualDenoiser`, `tendsto_and_terminates_sirt_pnpSup`, `tendsto_and_terminates_globalBiSart_pnpSup`, `exists_nondegenerate_ct_pnpSup_witness` |
| Umbrella | `Papers/arxiv_2410_23401.lean` | Public re-export of all four modules |
