# Calibrated Computation-Aware Gaussian Processes (`arXiv:2410.08796v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory from *Calibrated Computation-Aware Gaussian
Processes* (`arXiv:2410.08796v2`), proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms and zero megatheorem axioms.

## Formalization Notes

The notes below record a mathematical statement discrepancy and minor proof display typos encountered
while formalizing Disha Hegde, Mohamed Adil, and Jon Cockayne, *Calibrated Computation-Aware
Gaussian Processes* (`arXiv:2410.08796v2`, latest arXiv version `v1`). Every item below refers
strictly to the compiled LaTeX source (`main.tex` and
`supplement.tex`) and is accompanied by amended theorems and machine-checked GP-Gramian
counterexamples under standard Lean axioms inside `namespace Papers.arxiv_2410_08796`.

---

### Note 1: Off-Diagonal Nonvanishing Hypotheses in Proposition 4.2

- **Location (`arXiv:2410.08796v2`)**: `main.tex:393–395` and
  `supplement.tex:367–389` (specifically lines 372 and 384).
- **Source statement**: For a symmetric positive-definite GP Gramian $G = K(X, X) + \sigma^2 I \in
  \mathbb{R}^{d \times d}$ with forward Gauss–Seidel splitting $G = L + U$, the covariance matrix
  $G^{-1} - D_m$ from probabilistic Gauss–Seidel has rank $d - 1$ for all $m \ge 1$, and its null
  space equals $\mathrm{span}(L^\top e_d)$.
- **Note**: For every symmetric positive-definite $G$ on $d \ge 1$ points and all $m \ge 1$,
  $\mathrm{span}(L^\top e_d) \subseteq \ker(G^{-1} - D_m)$ and $\mathrm{rank}(G^{-1} - D_m) \le
  d - 1$ hold unconditionally. However, exact equality requires two off-diagonal coupling conditions
  on $G$ that are invoked implicitly in the proof:
  1. At $m = 1$, `supplement.tex:372` asserts $\mathrm{range}(U^\top) = \mathrm{span}(e_2, \dots,
     e_d)$, which holds if and only if $\mathrm{rank}(U^\top) = d - 1$ (for instance when the
     superdiagonal entries satisfy $G_{i, i+1} \ne 0$ for all $1 \le i \le d - 1$). When $G$ is
     diagonal (e.g. $G = 2 I_d$ arising from the Kronecker kernel $k(x, y) = \delta_{xy}$ on
     distinct training points $X \subset \mathbb{R}$ with $\sigma = 1$), $U = 0$, $D_1 = G^{-1}$,
     and $G^{-1} - D_1 = 0$ has rank $0 \ne d - 1$.
  2. At $m \ge 2$, `supplement.tex:384` argues that "since the last column of $L^\top$ is dense, it
     does not lie in the range of $U^\top L^{-\top}$ (since the first component is nonzero)". The
     first coordinate of $L^\top e_d$ is $L_{d, 1} = G_{1, d}$, so when $\mathrm{rank}(U^\top) =
     d - 1$ one has $L^\top e_d \notin \mathrm{range}(M^\top)$ if and only if the top-right corner
     entry $G_{1, d} \ne 0$. When $G_{1, d} = 0$ (e.g. for a compactly supported or banded strictly
     positive-definite kernel on distinct sites $X \subset \mathbb{R}$), $L^\top e_d$ lies in
     $\mathrm{range}(M^\top)$ and $\mathrm{rank}(G^{-1} - D_2)$ drops strictly below $d - 1$ even
     though the $m = 1$ conclusion holds.
- **Lean counterexamples & amended theorems** (`Papers/arxiv_2410_08796/GaussSeidelProperties.lean`):
  - **Universal inclusion**: `Papers.arxiv_2410_08796.span_gsLower_last_le_ker_inv_sub_gsDowndate`
    proves $\mathrm{span}(L^\top e_d) \le \ker(G^{-1} - D_m)$ and
    $\mathrm{rank}(G^{-1} - D_m) \le d - 1$ for every SPD $G$ on `Fin (n + 1)` and $m \ge 1$.
  - **GP-Gramian counterexample at $m = 1$**:
    `Papers.arxiv_2410_08796.counterexample_prop_gs_properties_m_one` constructs a strictly
    positive-definite covariance kernel $k : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$
    ($k(x, y) = \delta_{xy}$), injective sites $X = (0, 1)$, and $\sigma = 1 > 0$ whose GP Gramian
    $G = K(X, X) + \sigma^2 I = 2 I_2$ satisfies $\mathrm{rank}(G^{-1} - D_1) = 0 \ne 1$ and
    $\ker(G^{-1} - D_1) = \top \ne \mathrm{span}(L^\top e_2)$.
  - **GP-Gramian counterexample at $m = 2$ (passing $m = 1$)**:
    `Papers.arxiv_2410_08796.counterexample_prop_gs_properties_m_two` constructs a strictly
    positive-definite covariance kernel $k : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ (equal to
    $\begin{smallmatrix} 7/4 & 1 & 0 \\ 1 & 7/4 & 1 \\ 0 & 1 & 7/4 \end{smallmatrix}$ on
    $\{0, 1, 2\}$ and $\delta_{xy}$ off $\{0, 1, 2\}$), injective sites $X = (0, 1, 2)$, and
    $\sigma = 1/2 > 0$ whose GP Gramian
    $$G = K(X, X) + \sigma^2 I = \begin{bmatrix} 2 & 1 & 0 \\ 1 & 2 & 1 \\ 0 & 1 & 2 \end{bmatrix}$$
    (`gsTridiagCounterexample`) has nonzero superdiagonal entries and satisfies
    $\mathrm{rank}(G^{-1} - D_1) = 2$ and $\ker(G^{-1} - D_1) = \mathrm{span}(L^\top e_3)$ at
    $m = 1$, whereas $G_{0, 2} = 0$ causes $\mathrm{rank}(G^{-1} - D_2) = 1 \ne 2$ and
    $\ker(G^{-1} - D_2) \ne \mathrm{span}(L^\top e_3)$ at $m = 2$.
  - **Amended theorems**: `Papers.arxiv_2410_08796.prop_gs_properties_one` (for $m = 1$ under
    `(gsStrictUpper G)ᵀ.rank = n`), `prop_gs_properties` (for all $m \ge 1$ under
    `(gsStrictUpper G)ᵀ.rank = n` and `G 0 (Fin.last n) ≠ 0`), and
    `prop_gs_properties_of_superdiag_nonzero` (under `∀ i : Fin n, G i.castSucc i.succ ≠ 0` and
    `G 0 (Fin.last n) ≠ 0`), jointly witnessed on `Fin 3` with `squaredExpKernel 1 1` in
    `exists_cagp_gs_calibrated_fin_three_witness`.

---

### Proof Display Typos and General-Random-Vector Remarks (Non-Formalization notes)

The statement of Theorem 3 (`\label{thm:itergp_calib}`, `main.tex:314–322`) holds unconditionally
for every measurable probabilistic linear solver (PLS) learning procedure $b \mapsto \hat{v}(b)$
acting on $b = y - m_0(X)$ (`Papers.arxiv_2410_08796.thm_itergp_calib` and
`thm_itergp_calib_posDef_of_isStrictlyPosDef` in
`Papers/arxiv_2410_08796/CalibrationTransfer.lean`), because the exact GP residual
$\varepsilon = f(X') - \bar{m}(X')$ is Gaussian and independent of $y$. While formalizing its
supplementary proof (`supplement.tex:148–322`), two harmless cancelling display typos and a sharp
boundary for non-data-only random vectors were noted:

1. **Cross-term sign typo (`supplement.tex:234–235`, `arXiv:2410.08796v2`)**: writes
   $- 2 \mathrm{Cov}(\tilde{C}^{-1}(\bar{m} - f), \tilde{C}^{-1} k(X', X)(\bar{v} - v))$ for the
   variance of a sum (`\label{eq:calib_split}` has a $+$ sign), where the cross-term coefficient is
   $+2$; the cross-covariance vanishes identically in the subsequent lines.
2. **Transposed factor order (`supplement.tex:305`, `arXiv:2410.08796v2`)**: writes
   $- G^{-1} k(X', X) + G^{-1} k(X', X)$ in place of $- k(X', X) G^{-1} + k(X', X) G^{-1}$
   (omitting $\mathrm{Cov}(y, v)$, which equals $I$, and cancelling identically on line 306).
3. **Extension beyond data-only PLS learning procedures (`supplement.tex:203`)**: when $\bar{v}:
   \Omega \to \mathbb{R}^n$ is an arbitrary square-integrable random vector rather than a measurable
   map of $y$, marginal strong calibration of $\bar{v}$ and
   $\mathrm{Cov}(f(X'), \bar{v}) = k(X', X) G^{-1} \mathrm{Cov}(y, \bar{v})$ guarantee zero mean and
   exact covariance $\tilde{k}(X', X')$ (`cagp_first_second_moment_calibrated_of_crossCov`), while
   Gaussianity of the combined error holds under either residual independence
   (`thm_itergp_calib_of_indepResidual`) or joint Gaussianity (`thm_itergp_calib_of_jointGaussian`);
   if $\bar{v}$ is an oracle permitted to read the unobserved residual $\varepsilon$ directly
   (`exists_counterexample_thm_itergp_calib_without_jointGaussian` in
   `Papers/arxiv_2410_08796/SimulationCalibration.lean`, using $k(i, j) = \delta_{ij}$ on
   $\mathcal{D} = \mathbb{N}$ and $\mathbb{P}(Z \le 0) > 1/2$), the combined error is non-Gaussian.

## Source & Attribution

- **Title**: *Calibrated Computation-Aware Gaussian Processes*
- **Author(s)**: Disha Hegde, Mohamed Adil, Jon Cockayne
- **Copyright**: Copyright © 2025 Disha Hegde, Mohamed Adil, Jon Cockayne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08796 (`arXiv:2410.08796v2`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized arXiv version**: `arXiv:2410.08796v2` (latest available version).
- **Namespace**: all paper-specific declarations reside inside `namespace Papers.arxiv_2410_08796`
  and are exported via `Papers/arxiv_2410_08796.lean`.
- **Reusable shared theory**: general strong calibration of rank-deficient Gaussian approximations,
  orthonormal range-null decompositions, affine/independent-sum preservation, linear-Gaussian kernel
  marginalization, and idempotent precision-downdate calibration live in
  `PaperLib/Statistics/Bayesian/StrongCalibration.lean`, while squared-exponential kernels,
  low-rank Woodbury preconditioning, and Ostrowski–Reich Gauss–Seidel spectral convergence are
  imported from `PaperLib/Statistics/GaussianProcess/SquaredExponential.lean`,
  `PaperLib/NumericalAnalysis/LinearAlgebra/LowRankPreconditioning.lean`, and
  `PaperLib/NumericalAnalysis/LinearAlgebra/Splitting.lean`.
- **Non-formalized empirical sections**: Sections 4.2.1 (asymptotic big-$O$ flop prose discussion)
  and Section 5 / Appendix C (synthetic, UCI benchmark, and ERA5 regression experiments and figures)
  contain empirical evaluations without additional mathematical theorems.
- **Formalization notes**: one statement discrepancy in `arXiv:2410.08796v2` — implicit off-diagonal
  nonvanishing conditions in Proposition 4.2 — is repaired and paired
  with machine-checked GP-Gramian counterexamples in `## Formalization Notes` (which also notes two cancelling
  display typos in the supplementary proof of Theorem 3).

## Module Overview

1. `Papers/arxiv_2410_08796/GpModel.lean`: GP observation model, exact GP posterior (`gpPostMean`,
   `gpPostCov`), Bayesian PLS (`bplsDowndate`, `bplsMean`, `bplsCov`, `isStronglyCalibrated_bpls`),
   marginalization trick (`cagpMean`, `cagpCov`, `bind_gpPosterior_eq_cagp`, `cagpAlgorithm`), and
   reparameterized observation model (`corr_cagp_req_prior`, `prop_reparam_obs_model`).
2. `Papers/arxiv_2410_08796/CalibrationTransfer.lean`: cross-covariance condition
   (`crossCovMatrix`, `SatisfiesCrossCovCond`), subspace Woodbury variance cancellation, moment
   calibration (`cagp_first_second_moment_calibrated_of_crossCov`), Theorem 3 strong calibration for
   PLS learning procedures (`thm_itergp_calib`, `thm_itergp_calib_posDef_of_isStrictlyPosDef`,
   `thm_itergp_calib_of_measurable_map`) and random-vector generalizations
   (`thm_itergp_calib_of_indepResidual`, `thm_itergp_calib_of_jointGaussian`,
   `thm_itergp_calib_posDef_of_jointGaussian`), Corollary 4 (`corr_cross`), and Bayesian PLS CAGP
   strong calibration (`isStronglyCalibrated_cagp_bpls`).
3. `Papers/arxiv_2410_08796/SimulationCalibration.lean`: simulation-based calibration (`sbcZScore`,
   `sbcStat`, `sbcAlgorithm`), necessity under strong calibration
   (`isUniform_sbcStat_of_isStronglyCalibrated`, `isUniform_sbcStat_cagp_of_isStronglyCalibrated`,
   `isUniform_sbcStat_cagp_of_isStrictlyPosDef`), non-sufficiency of coordinatewise SBC
   (`exists_sbcStat_isUniform_basis_not_isStronglyCalibrated_fin_two`), and a sharpness witness for
   non-data-only random vectors (`exists_counterexample_thm_itergp_calib_without_jointGaussian`).
4. `Papers/arxiv_2410_08796/ProbabilisticStationary.lean`: probabilistic stationary iterative
   methods (`psimStep`, `psimMean`, `psimCov`), unconditional strong calibration under the inverse
   prior (`isStronglyCalibrated_psim`), Proposition 4.1 (`psimDowndate`, `prop_pim_itergp`,
   `isStronglyCalibrated_cagp_psim`), and forward Gauss–Seidel splitting, downdate sum, and global
   convergence (`gsLower`, `gsStrictUpper`, `gsMean`, `gsDowndate`, `gsDowndate_eq_sum`,
   `tendsto_gsMean`, `tendsto_gsDowndate`).
5. `Papers/arxiv_2410_08796/GaussSeidelProperties.lean`: Gramian nullspace identity and universal
   inclusion (`ker_inv_sub_gsDowndate_eq`, `span_gsLower_last_le_ker_inv_sub_gsDowndate`), repaired
   Proposition 4.2 (`prop_gs_properties_one`, `prop_gs_properties`,
   `prop_gs_properties_of_superdiag_nonzero`), GP-Gramian SPD sharpness counterexamples
   (`counterexample_prop_gs_properties_m_one`, `counterexample_prop_gs_properties_m_two`), Algorithm
   2 (`cagpPlsGs`, `cagpPlsGs_eq`, `cagpAlgorithm_cagpPlsGs_eq`, `isStronglyCalibrated_cagp_gs`),
   and an infinite-domain `Fin 3` squared-exponential GP witness
   (`exists_cagp_gs_calibrated_fin_three_witness`).

## Source-to-Lean Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| `\label{eq:gp_posterior}`, `\label{eq:the_system}` (`main.tex:104-124`, `146-155`, `178-197`) | `Papers.arxiv_2410_08796.gpPostMean`, `gpPostCov`, `posDef_gpPostCov_of_isStrictlyPosDef`, `bplsDowndate`, `bplsMean`, `bplsCov`, `isStronglyCalibrated_bpls`, `cagpMean`, `cagpCov`, `cagpCov_eq_gpPostCov_add`, `gpPostCov_le_cagpCov`, `bind_gpPosterior_eq_cagp` | Arbitrary domain `𝒟`, finite training/test index types `ι`, `κ` (`[Fintype]`/`[Finite]`), covariance kernel `IsCovarianceKernel k` (or `Matrix.IsStrictlyPosDef k` + `Injective X'` for strict `PosDef`), noise `σ ≠ 0`, and injective search-direction map `Function.Injective S.mulVec` for Bayesian PLS; all typeclasses precede explicit arguments and are inferable on bare `#check`. | Exact GP posterior matches `simpleKrigingPredMean`/`simpleKrigingPredCov`, `G v⋆ = y - m₀(X)`, Bayesian PLS with downdate `S (Sᵀ G S)⁻¹ Sᵀ` is strongly calibrated, `G⁻¹` cancels in `cagpCov = gpPostCov + K(X', X)(G⁻¹ - D)K(X, X')`, `gpPostCov ≤ cagpCov` in Loewner order, and `Measure.bind` of `f(X') \mid v` against `N(v̄, G⁻¹ - D)` equals `N(cagpMean, cagpCov)`. | Canonical `EuclideanSpace ℝ ι`, `Matrix ι ι ℝ`, `ProbabilityTheory.nuggetMatrix`, `simpleKrigingPredMean`, `simpleKrigingPredCov`, `multivariateGaussian`, and `IsStronglyCalibrated`. | Jointly inhabited on infinite domain `𝒟 = ℝ` with `squaredExpKernel 1 1` in `exists_cagp_gs_calibrated_fin_three_witness`; `σ ≠ 0` and `(Sᵀ G S).PosDef` guard all matrix inverses. | `GENERALIZES` |
| `\label{alg:cagp}` (`main.tex:199-212`) | `Papers.arxiv_2410_08796.cagpAlgorithm`, `cagpAlgorithm_eq` | Finite training index `[DecidableEq ι]`, arbitrary `𝒟`, `κ`, `k`, `m₀`, `X`, `X'`, `σ`, observation `y : EuclideanSpace ℝ ι`, and solver routine `pls : Matrix ι ι ℝ → EuclideanSpace ℝ ι → Matrix κ ι ℝ → EuclideanSpace ℝ κ × Matrix κ κ ℝ` satisfying `pls G (y - m₀(X)) K(X', X) = (K(X', X) v̄, K(X', X) D K(X, X'))`. | Returns `(m₀(X') + K(X', X) v̄, K(X', X') - K(X', X) D K(X, X')) = (cagpMean k m₀ X' X v̄, cagpCov k X' X D)`. | Canonical `EuclideanSpace`, `Matrix`, `vecOn`, `gramMatrix`, `gramian`, `cagpMean`, `cagpCov`. | Connected directly to `cagpPlsGs` via `cagpAlgorithm_cagpPlsGs_eq` and witnessed on `Fin 3` in `exists_cagp_gs_calibrated_fin_three_witness`. | `FAITHFUL` |
| `\label{def:calib}` (`main.tex:247-256`) | `ProbabilityTheory.IsStronglyCalibrated`, `isStronglyCalibrated_iff_sub_hasLaw`, `isStronglyCalibrated_of_rangeNullBasis`, `isStronglyCalibrated_iff_invSqrt_sub_hasLaw_one` | Measure `P : Measure Ω` on measurable `Ω`, finite index `[Fintype p] [DecidableEq p]`, random target/mean `uStar uBar : Ω → EuclideanSpace ℝ p`, and covariance `SigmaBar : Matrix p p ℝ` (`SigmaBar.PosSemidef` or `SigmaBar.PosDef` for equivalent characterizations). | Quantifies over all orthonormal range-null bases `Matrix.IsRangeNullBasis SigmaBar R N`, requiring `(CFC.sqrt (Rᵀ SigmaBar R))⁻¹ Rᵀ (uBar - uStar) ~ N(0, I_r)` and `Nᵀ (uBar - uStar) = 0` `P`-a.e., proved equivalent to `uBar - uStar ~ N(0, SigmaBar)` and in the full-rank case `(CFC.sqrt SigmaBar)⁻¹ (uBar - uStar) ~ N(0, I)`. | Canonical `Matrix.IsRangeNullBasis`, `CFC.sqrt`, `MeasureTheory.HasLaw`, `ProbabilityTheory.multivariateGaussian` in `PaperLib.Statistics.Bayesian.StrongCalibration`. | Non-vacuous in both singular PSD (`exists_singular_isStronglyCalibrated_fin_two`) and full-rank SPD (`exists_posDef_isStronglyCalibrated_fin_two`) regimes; `(Rᵀ SigmaBar R).PosDef` guards `(CFC.sqrt _)⁻¹`. | `FAITHFUL` |
| `\label{prop:reparam_obs_model}` (`main.tex:294-300`, `supplement.tex:77-128`) | `Papers.arxiv_2410_08796.prop_reparam_obs_model`, `hasLaw_fX'_v`, `reparamNoise_hasLaw`, `gpResidual_hasLaw_and_indep` | Probability space `[IsProbabilityMeasure P]`, `hGP : IsMeanCovGaussianProcess f m₀ k P`, noise law `hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • 1)) P`, independence `IndepFun (f(X' ⊕ X)) ζ P`, and `hσ : σ ≠ 0` (generalizing positive-definite `k` to any covariance kernel with `σ ≠ 0`). | Proves `G⁻¹ ζ ~ N(0, σ² G⁻¹ G⁻¹)` independent of `f`, joint Gaussian law of `(f(X'), v)` with covariance block `G⁻¹`, regular conditional distributions `condDistrib f(X') y P =ᵐ[P.map y] N(gpPostMean, gpPostCov)` and `condDistrib f(X') v P =ᵐ[P.map v] N(m₀(X') + K(X', X) v, gpPostCov)`, and pointwise kernel equality at `v = vStar y`. | Canonical `ProbabilityTheory.IsMeanCovGaussianProcess`, `ProbabilityTheory.condDistrib`, `multivariateGaussian`, `IndepFun`, `HasLaw`. | Verified on infinite domain `𝒟 = ℝ` in `exists_cagp_gs_calibrated_fin_three_witness`; `posDef_gramian` ensures `gramian k X σ` is invertible for `σ ≠ 0`. | `GENERALIZES` |
| `\label{corr:cagp_req_prior}` (`main.tex:304-306`, `supplement.tex:131-133`) | `Papers.arxiv_2410_08796.corr_cagp_req_prior` | `[Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]`, `hGP : IsMeanCovGaussianProcess f m₀ k P`, `hζ : HasLaw ζ (multivariateGaussian 0 (σ ^ 2 • 1)) P`, training independence `IndepFun (f(X)) ζ P`, and `hσ : σ ≠ 0` (zero test-set `κ` or `X'` binders). | Marginal prior law of `v = vStar k X m₀ σ (f(X) + ζ)` under `P` is `multivariateGaussian 0 (gramian k X σ)⁻¹`. | Canonical `HasLaw`, `multivariateGaussian`, `vStar`, `gramian`. | Instantiated in `isStronglyCalibrated_cagp_psim`, `isStronglyCalibrated_cagp_bpls`, and `exists_cagp_gs_calibrated_fin_three_witness`. | `GENERALIZES` |
| `\label{thm:itergp_calib}` (`main.tex:314-322`, `supplement.tex:148-322`) | `Papers.arxiv_2410_08796.thm_itergp_calib`, `thm_itergp_calib_posDef_of_isStrictlyPosDef`, `thm_itergp_calib_of_measurable_map`, `thm_itergp_calib_of_indepResidual`, `thm_itergp_calib_of_jointGaussian`, `thm_itergp_calib_posDef_of_jointGaussian`, `cagp_first_second_moment_calibrated_of_crossCov`, `woodbury_cagpCov_terms_eq_inv` | GP model (`hGP`, `hζ`, `hindep`, `hσ : σ ≠ 0`), deterministic `D` with `((gramian k X σ)⁻¹ - D).PosSemidef`, and measurable PLS learning procedure `vHat` on `b = y - m₀(X)` strongly calibrated for `v⋆(y)` (`Matrix.IsStrictlyPosDef k` + `Injective X'` for full-rank whitened `N(0, I)` law), with zero `HasGaussianLaw` assumption and `\label{cond:cross}` discharged automatically; generalized to arbitrary random vectors `vBar` under residual independence or joint Gaussianity. | Proves `SatisfiesCrossCovCond`, `IsStronglyCalibrated` for `(cagpMean, cagpCov)`, strict positive definiteness and whitened `N(0, I)` error law under `IsStrictlyPosDef k`, subspace Woodbury variance cancellation, and moment calibration for arbitrary square-integrable `vBar` (with sharpness on non-data-only random vectors shown in `exists_counterexample_thm_itergp_calib_without_jointGaussian`). | Canonical `IsStronglyCalibrated`, `HasGaussianLaw`, `TauCeti.covMatrix`, `Matrix.IsStrictlyPosDef`, `CFC.sqrt`. | Instantiated directly in `isStronglyCalibrated_cagp_gs` and `exists_cagp_gs_calibrated_fin_three_witness`; all `[...]` typeclasses precede explicit hypotheses. | `GENERALIZES` |
| `\label{corr:cross}` (`main.tex:329-332`, `supplement.tex:326-342`) | `Papers.arxiv_2410_08796.corr_cross`, `isStronglyCalibrated_cagp_bpls` | GP model (`hGP`, `hζ`, `hindep`, `hσ : σ ≠ 0`), deterministic `M : Matrix ι ι ℝ`, `g : EuclideanSpace ℝ ι`, `D : Matrix ι ι ℝ` with `((gramian k X σ)⁻¹ - D).PosSemidef`, and PLS strong calibration of `vBar ω = M.toEuclideanLin (y ω) + g` for `v` with covariance `G⁻¹ - D` (no extra hypotheses needed). | Proves `Cov(f(X'), vBar) = K(X', X) Mᵀ`, `Cov(y, vBar) = G Mᵀ`, `SatisfiesCrossCovCond`, joint `HasGaussianLaw` of `(f(X'), y, vBar)`, and `IsStronglyCalibrated` for CAGP; `isStronglyCalibrated_cagp_bpls` specializes to Bayesian PLS. | Canonical `crossCovMatrix`, `SatisfiesCrossCovCond`, `HasGaussianLaw`, `IsStronglyCalibrated`, `cagpMean`, `cagpCov`. | Instantiated unconditionally by both Bayesian PLS (`isStronglyCalibrated_cagp_bpls`) and all completely consistent PSIMs / `CAGP-GS` (`exists_cagp_gs_calibrated_fin_three_witness`). | `FAITHFUL` |
| `\label{prop:pim_itergp}` (`main.tex:353-359`, `supplement.tex:344-365`) | `Papers.arxiv_2410_08796.psimDowndate`, `prop_pim_itergp`, `isStronglyCalibrated_psim`, `isStronglyCalibrated_cagp_psim`, `gsDowndate_eq_sum`, `tendsto_gsMean`, `tendsto_gsDowndate` | Finite `[Fintype ι] [DecidableEq ι]`, `hG : G.PosDef`, arbitrary preconditioner `Mtilde : Matrix ι ι ℝ`, right-hand side `b : EuclideanSpace ℝ ι`, and step `m : ℕ` (dropping the complex-diagonalizability assumption from `main.tex:283` and needing `IsUnit Mtilde` only for fixed-point uniqueness `psimStep_fixed_iff`). | Proves symmetry of `psimDowndate G Mtilde m`, exact covariance identity `psimCov (1 - Mtilde * G) G⁻¹ m = G⁻¹ - psimDowndate G Mtilde m`, closed-form finite sum, `(G⁻¹ - psimDowndate G Mtilde m).PosSemidef`, Gaussian iterate pushforward `N(psimMean, G⁻¹ - D_m)`, unconditional strong calibration of PSIMs and CAGP-PSIMs, and Gauss–Seidel downdate sum + global convergence `gsMean → G⁻¹ b`, `gsDowndate → G⁻¹`. | Canonical `Matrix.PosDef`, `Matrix.gaussSeidelMatrix`, `Matrix.diagPart`, `spectralRadius`, `multivariateGaussian`, `IsStronglyCalibrated`. | Witnessed on `Fin 3` in `exists_cagp_gs_calibrated_fin_three_witness`; `hG.isUnit` and `isUnit_gsLower_of_posDef` guard `G⁻¹` and `(gsLower G)⁻¹`. | `GENERALIZES` |
| `\label{prop:gs_properties}` (`main.tex:393-395`, `supplement.tex:367-389`) | `Papers.arxiv_2410_08796.prop_gs_properties`, `prop_gs_properties_of_superdiag_nonzero`, `prop_gs_properties_one`, `span_gsLower_last_le_ker_inv_sub_gsDowndate`, `counterexample_prop_gs_properties_m_one`, `counterexample_prop_gs_properties_m_two` | Dimension `d = n + 1 ≥ 1` (`Fin (n + 1)`), `hG : G.PosDef`, step `1 ≤ m`, plus `(gsStrictUpper G)ᵀ.rank = n` (implied by `∀ i : Fin n, G i.castSucc i.succ ≠ 0`) and top-right coupling `G 0 (Fin.last n) ≠ 0` (only the former needed at `m = 1`; neither needed for universal inclusion `span(Lᵀ e_d) ≤ ker(G⁻¹ - D_m)`). | Proves `ker((M ^ m)ᵀ) = ker(G⁻¹ - gsDowndate G m) = span {Lᵀ e_{d-1}}` and `(G⁻¹ - gsDowndate G m).rank = n = d - 1`, alongside GP-Gramian SPD counterexamples on `𝒟 = ℝ` (`Matrix.IsStrictlyPosDef k`, injective `X`, `0 < σ`) at `m = 1` (`rank = 0 ≠ 1`) and `m = 2` (`rank = 2` at `m = 1` dropping to `1 ≠ 2` at `m = 2`). | Canonical `Matrix.rank`, `LinearMap.ker`, `LinearMap.range`, `Submodule.span`, `Pi.single`, `Fin.last`, `gsLower`, `gsStrictUpper`, `gsDowndate`. | Jointly satisfied by the squared-exponential GP Gramian on `X = ![0, 1, 2]` in `exists_cagp_gs_calibrated_fin_three_witness`; see Note 1 in `## Formalization Notes`. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| `\label{alg:downdate_gs}` (`main.tex:400-416`) | `Papers.arxiv_2410_08796.cagpPlsGs`, `cagpGsZ`, `cagpGsZtilde`, `cagpGsVec`, `gsDiagSqrt`, `cagpPlsGs_eq`, `cagpAlgorithm_cagpPlsGs_eq`, `isStronglyCalibrated_cagp_gs`, `exists_cagp_gs_calibrated_fin_three_witness` | Finite linearly ordered `[Fintype ι] [LinearOrder ι]`, finite `[Fintype κ]`, `hG : G.PosDef`, `m : ℕ`, `b : EuclideanSpace ℝ ι`, and `V : Matrix κ ι ℝ` (plus GP observation hypotheses in `isStronglyCalibrated_cagp_gs`). | Iterative `Z_i`, `Z̃_i = D_G^{1/2} Z_i`, and `v_i` sequences satisfy `cagpPlsGs m G b V = (V v_m, V D_m Vᵀ)` for `gsMean` and `gsDowndate`, plug into `cagpAlgorithm` to produce `(cagpMean, cagpCov)`, and yield end-to-end `IsStronglyCalibrated` for `CAGP-GS`. | Canonical `Matrix.diagonal`, `Real.sqrt`, `gsLower`, `gsStrictUpper`, `gsMean`, `gsDowndate`, `cagpAlgorithm`, `squaredExpKernel`, `IsStronglyCalibrated`. | `hG.diag_pos` guards `√(G i i) ≥ 0` in `gsDiagSqrt_mul_self`; verified end-to-end with `squaredExpKernel 1 1` (`IsStrictlyPosDef k`, `PosDef` CAGP covariance) on `Fin 3` in `exists_cagp_gs_calibrated_fin_three_witness`. | `FAITHFUL` |
| `\label{alg:sbc}` (`supplement.tex:400-412`, `391-417`) | `Papers.arxiv_2410_08796.sbcZScore`, `sbcStat`, `sbcAlgorithm`, `hasLaw_sbcZScore_of_isStronglyCalibrated`, `hasLaw_sbcStat_of_isStronglyCalibrated`, `isUniform_sbcStat_of_isStronglyCalibrated`, `isUniform_sbcStat_cagp_of_isStronglyCalibrated`, `isUniform_sbcStat_cagp_of_isStrictlyPosDef`, `exists_sbcStat_isUniform_basis_not_isStronglyCalibrated_fin_two` | Finite `[Fintype p] [DecidableEq p]`, `hcal : IsStronglyCalibrated P uStar uBar SigmaBar`, `SigmaBar.PosSemidef`, and test direction `w` with positive projected variance `0 < ⟪w, SigmaBar w⟫_ℝ` (automatic for `w ≠ 0` when `SigmaBar.PosDef` or `Matrix.IsStrictlyPosDef k` + `Injective X'`). | Proves `sbcZScore ~ gaussianReal 0 1` and `sbcStat = Φ(sbcZScore)` is `Uniform([0, 1])` (`HasLaw ... (volume.restrict (Icc 0 1))` and `MeasureTheory.pdf.IsUniform`), specialized to CAGP `(m̃, k̃)`, plus a `Fin 2` witness proving coordinatewise `Uniform([0, 1])` SBC is not sufficient for `IsStronglyCalibrated`. | Canonical `ProbabilityTheory.cdf`, `gaussianReal 0 1`, `MeasureTheory.pdf.IsUniform`, `IsStronglyCalibrated`. | Positive variance `0 < ⟪w, SigmaBar w⟫_ℝ` guards division by `√⟪w, SigmaBar w⟫_ℝ`; non-sufficiency witnessed with `SigmaBar = 1` on `Fin 2`. | `FAITHFUL` |
