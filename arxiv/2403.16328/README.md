# Formalization of `arXiv:2403.16328`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source examined: `manuscript_arxiv.tex` (`arXiv:2403.16328`, up to `\end{document}` at line 1503). All counterexamples below are verified in Lean 4 on canonical `MeasureTheory` / `EuclideanSpace` probability spaces under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Uniform-over-Dimension Lévy Continuity Without Compactness

- **Source location**: `manuscript_arxiv.tex`, lines 295–300.
- **Note**: The theorem statement omits Assumption `(A1)` (`\label{assumption1}`, total-variation relative compactness) and uniform tightness on the limiting measure family $\{\mu_p\}$, although its proof (line 293 and Appendix) relies on the uniform-over-$p$ Portmanteau equivalence (`\label{portmanteau}`, `(iii) ⟹ (i)`). Without tightness on $\{\mu_p\}$, uniform-over-$p$ convergence of characteristic functions $\sup_p \lvert \varphi_{n,p}(t) - \varphi_p(t) \rvert \to 0$ (and even uniform convergence of expectations against every bounded uniformly continuous function) does not imply uniform-over-$p$ weak convergence.
- **Lean counterexample**: `Papers.arxiv_2403_16328.exists_counterexample_levy_without_tightness` (`ConvergenceCounterexamples.lean`), taking $\mu_{n,p} = \delta_{p + (n+1)^{-1}}$ and $\nu_p = \delta_p$ on $\mathbb{R}$, tested against $f(x) = \cos(\pi x^2 / 4)$.
- **Formalized statement**: `tendstoUniformlyInDistribution_iff_tendsto_sup_norm_charFun_of_isTight` (assuming `IsTightFamilyMeasures ν`) and `tendstoUniformlyInDistribution_iff_tendsto_sup_norm_charFun` (assuming `IsTVRelativelyCompact ν`) in `Levy.lean`.

### 2. Uniform-over-Dimension Slutsky's Theorem Without Compactness and Discontinuous Quotient Truncation

- **Source location**: `manuscript_arxiv.tex`, lines 323–341 and lines 1126–1230 (Appendix proofs).
- **Discrepancy (a — missing tightness on $\{X_p\}$)**: Neither `\label{lemmaSlutsky}` nor `\label{Slutsky}` assumes tightness or Assumption `(A1)` on $\{X_p\}$, even though the proof of `\label{lemmaSlutsky}` invokes `\label{portmanteau}` `(ii) ⟹ (i)` (line 1126). Without tightness of $\{X_p\}$, deterministic escaping laws $X_{n,p} = X_p = p$ satisfy $X_{n,p} \Longrightarrow X_p$ uniformly over $p$, and $Y_{n,p} \to c_p$ uniformly in probability with $\{c_p\}$ bounded (and bounded away from $0$ for division), yet $(X_{n,p}, Y_{n,p})$, $X_{n,p} + Y_{n,p}$, $X_{n,p} Y_{n,p}$, and $X_{n,p} / Y_{n,p}$ all fail to converge in distribution uniformly over $p$.
- **Discrepancy (b — discontinuity at $y = -l/2$ in the proof of `\label{s3}`)**: At line 1199, the proof defines $g(x, y) = x / y$ for $\lvert y \rvert \ge l / 2$ and $g(x, y) = 2x / l$ for $\lvert y \rvert < l / 2$, which jumps between $-2x/l$ and $+2x/l$ at $y = -l / 2$ whenever $x \neq 0$, so `\label{mappingthm}` does not apply directly to that piecewise definition.
- **Lean counterexample & fix**: `Papers.arxiv_2403_16328.exists_counterexample_slutsky_without_tightness` (`ConvergenceCounterexamples.lean`) disproves both `\label{lemmaSlutsky}` and parts `(a)`, `(b)`, `(c)` of `\label{Slutsky}` without tightness. In `Slutsky.lean`, `\label{lemmaSlutsky}` and `\label{Slutsky}` are proved under `IsTightFamilyMeasures` and `IsTVRelativelyCompact`, using the globally continuous quotient regularization $(x, y) \mapsto x y / \max(y^2, (l/2)^2)$ (which matches $x / y$ for all $\lvert y \rvert \ge l / 2$).

### 3. Sample-Mean Quadratic-Form Limit Lemma

- **Source location**: `manuscript_arxiv.tex`, lines 366–379 and lines 1232–1319 (Appendix proof).
- **Discrepancy (a — missing `- 1` centering on $W_k$)**: The displayed limit in line 376 writes $\sum_{k=1}^p \delta_{p,k} W_k$ for independent $\chi^2_1$ variables $W_k$ (matching the uncentered numerator), whereas line 376 centers the left-hand side by $-\sum_{k=1}^p \delta_{p,k}$ (and the Appendix proof at lines 1247, 1289 uses $W_k - 1$).
- **Discrepancy (b — $\sqrt{2}$ factor difference between statement and proof)**: Line 376 omits the factor $2$ inside the denominator square root `(∑ δ_{p,k}^2)^{1/2}`, whereas lines 1245–1297 include `(2 ∑ δ_{p,k}^2)^{1/2}`. Since the same factor cancels between both sides if both are scaled by $\sqrt{2}$, both the $\sqrt{2}$-normalized version and the unscaled version hold once $W_k$ is replaced by $W_k - 1$.
- **Discrepancy (c — missing uniform higher-moment / uniform-integrability control over $p$)**: Line 1272 states $\mathrm{Var}(\bar{V}_{p,k}^2) \le M / n$ for a universal constant $M$ independent of $p, k$, which does not follow from $\E[\bZ_{p,1}] = 0$ and $\Cov(\bZ_{p,1}) = \bSigma_p$ alone. Without uniform control of fourth moments (such as $\E[\langle \bZ_p, \be_{p,k} \rangle^4] \le M \delta_{p,k}^2$), uniform-over-$p$ convergence fails even for $p$-independent dimension $d = 1$.
- **Discrepancy (d — condition `(b)` does not imply bounded trace ratio or uniform tail decay)**: Condition `(b)` of line 372 states $\lim_{p \to \infty} (\delta_{p,k} / \sqrt{\sum_j \delta_{p,j}^2}) = \rho_k$ uniformly over $k$ with $\sum_{k=1}^\infty \rho_k < \infty$, and line 1281 claims this implies $\sum_{k=1}^p \delta_{p,k} / \sqrt{2 \sum_{k=1}^p \delta_{p,k}^2}$ stays bounded as $p \to \infty$. However, for isotropic spectra $\delta_{p,k} = 1$ ($1 \le k \le p+1$), every $\rho_k = 0$ (so $\sum \rho_k = 0 < \infty$ and $\sup_k \lvert \delta_{p,k}/\sqrt{p+1} - 0 \rvert = (p+1)^{-1/2} \to 0$), yet the trace ratio grows as $\sqrt{(p+1)/2} \to \infty$ and uniform convergence fails even under a uniform fourth-moment bound $\E[Z_{p,k}^4] = 2$.
- **Lean counterexamples & amended statements**:
  - `exists_counterexample_lemma_gaussian_uncentered` (`QuadraticCounterexamples.lean`) exhibits the missing `- 1` shift for standard Gaussian $p = 1$.
  - `exists_counterexample_lemma_gaussian_without_uniform_moment` (`QuadraticCounterexamples.lean`) exhibits failure without uniform fourth-moment bounds for mean-zero variance-$1$ three-point distributions in $d = 1$.
  - `exists_counterexample_lemma_gaussian_condition_b_trace` (`QuadraticCounterexamples.lean`) exhibits unbounded trace ratio and failure of uniform convergence under Condition `(b)` and uniform fourth-moment bounds for Rademacher-scaled mixtures on $\mathbb{R}^{p+1}$.
  - Amended statements in `QuadraticForm.lean`: `tendstoUniformlyInDistributionRV_sampleMeanNormSqStat` and `tendstoUniformlyInDistributionRV_sampleMeanNormSqStatUnscaled` require centered $W_k - 1$, uniform fourth-moment bound `M`, and `IsUniformEigenvalueTail d δ`.

### 4. Multi-Sample Kernel Location-Test Null Distribution

- **Source location**: `manuscript_arxiv.tex`, lines 383–404 and lines 1383–1393 (Appendix proof).
- **Note**: In the Appendix proof, line 1383 passes directly from the $O(n^{-1})$ bound on the second moment of the unnormalized degenerate U-statistic remainder $\E[\|\sqrt{n_k} n^{-1} \sum_l n_l \bG_{p,k,l}\|^2]$ to uniform-over-$p$ convergence to $0$, and applies that negligibility after dividing $S_{n,p}$ by $\sigma_p = \sqrt{2 \sum_{i=1}^{pK} \gamma_{p,i}^2}$. The theorem statement omits any uniform bound on $\E[\|\bar{\bh}_p(X_{p,k}, X_{p,l})\|^2] / \sigma_p$ (as well as the fourth-moment / uniform-eigenvalue-tail conditions inherited from `\label{lemma_gaussian}` and non-degeneracy $\bSigma_p \neq 0$). Without controlling $\E[\|\bar{\bh}_p\|^2] / \sigma_p$ uniformly over $p$, the Hájek projection covariance $\bSigma_p$ can remain constant ($\sigma_p = \sqrt{2}$) while the degenerate remainder diverges as $p \to \infty$, pushing $S_{n,p} / \sigma_p$ to $+\infty$ in probability for each fixed $n$.
- **Lean counterexample & amended statement**: `Papers.arxiv_2403_16328.exists_counterexample_thm1_unbounded_degenerate_remainder` (`TestCounterexamples.lean`), and `tendstoUniformlyInDistributionRV_multiSampleStat_of_null` (`MultiSampleLimit.lean`) with explicit uniform `M_deg`, `M`, `hcov_ne`, and `IsUniformEigenvalueTail` hypotheses (verified automatically for `linearKernel` with `M_deg = 0` and for `spatialSignKernel` whenever $\inf_p \sigma_p > 0$).

### 5. Multi-Sample Consistency Under Alternatives (`\label{thm:2}`(b))

- **Source location**: `manuscript_arxiv.tex`, lines 411–423 (`\label{thm:2}`(b)) and lines 1421–1425 (Appendix proof).
- **Discrepancy (a — universal group quantifier `for every k` in the intermediate signal claim)**: Line 421 asserts that whenever $\text{H}_0$ fails and pairwise shifted kernel expectations are nonzero, $\sum_{l=1}^K \lambda_l \E[\bh_p(\bX_{k1}, \bX_{l1})] \neq \mathbf{0}_p$ holds *for every* $k \in \{1, \ldots, K\}$. With $K = 3$, equal proportions $\lambda = (1/3, 1/3, 1/3)$, linear kernel $h(x, y) = x - y$, and symmetric shifts $a = (-1, 0, 1)$, all pairwise expectations for distinct shifts are nonzero, yet for $k = 2$ (middle group) the weighted sum vanishes identically. (The test power still diverges when $\sum_k \lambda_k \|\sum_l \lambda_l \mu_{p,k,l}\|^2 > 0$, i.e., for *at least one* $k$.)
- **Discrepancy (b — pointwise non-vanishing alternative does not yield uniform-over-$p$ consistency)**: Under pointwise-in-$p$ non-null shifts $a_{p,1} = 0$, $a_{p,2} = (p+1)^{-1}$ (or bounded shifts where the normalized signal $\sum_k \lambda_k \|\sum_l \lambda_l \mu_{p,k,l}\|^2 / \sigma_p$ vanishes along a sequence, or where unbounded cross-terms make individual pairwise means $\mu_{p,k,l}$ grow faster than the critical scale while $\sum_l (n_l/n) \mu_{p,k,l}$ cancels at $p = n$), the rejection probability fails to converge to $1$ uniformly over $p$, even though every fixed-$p$ shift is non-null.
- **Lean counterexamples & amended statement**:
  - `exists_counterexample_thm2_every_k` (`TestCounterexamples.lean`) disproves the universal quantifier over `k`.
  - `exists_counterexample_thm2_nonuniform_power` (`TestCounterexamples.lean`) disproves uniform-over-$p$ power convergence under diminishing alternatives $a_{p,2} = (p+1)^{-1}$.
  - `exists_counterexample_thm2_unbounded_pair_mean` (`TestCounterexamples.lean`) demonstrates cancellation along $p = n_1$ when pairwise kernel means are not uniformly controlled relative to the weighted aggregate drift even with fixed shifts on $\mathbb{R}^2$ and bounded weighted signal.
  - Repaired uniform consistency theorems in `LocationTestPower.lean`: `tendsto_sup_abs_kernelLocationTest_power_sub_one` (requiring uniform normalized aggregate signal `c_alt > 0` and uniform pairwise dominance `C_pw`), together with `tendsto_sup_abs_kernelLocationTest_linearKernel_power_sub_one` and `tendsto_sup_abs_kernelLocationTest_spatialSignKernel_power_sub_one`.

## Source & Attribution

- **Title**: *Uniform-over-dimension convergence with application to location tests for high-dimensional data*
- **Author(s)**: Joydeep Chowdhury, Subhajit Dutta, Marc G. Genton
- **Copyright**: Copyright © 2024 Joydeep Chowdhury, Subhajit Dutta, Marc G. Genton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16328 (`arXiv:2403.16328v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or external oracle assumptions.

The formalization covers all mathematical definitions, lemmas, propositions, theorems, and proofs in Sections 2 and 3 and the Appendix of `manuscript_arxiv.tex` (up to `\end{document}`):
- Uniform-over-dimension convergence in distribution, uniform-over-dimension convergence in probability, Assumption `(A1)` and tightness, uniform Lipschitz sandwiching, the uniform-over-dimension Portmanteau theorem (`\label{portmanteau}`, 6-way equivalence), Lévy's continuity theorem, continuous mapping theorem, completed-square Gaussian integral, joint convergence lemma, and Slutsky's theorem.
- Quadratic-form limit theorem for sample mean norms (`\label{lemma_gaussian}`, both unscaled and unit-variance forms), Hoeffding/Hájek U-statistic orthogonal decomposition, multi-sample kernel location-test null limit, asymptotic level-`α` size convergence (`\label{thm:2}`(a)), and asymptotic power consistency (`\label{thm:2}`(b)), instantiated for both the linear difference kernel and the spatial sign kernel.

Section 4 contains only numerical Monte Carlo simulations and real-data empirical comparisons (with no original mathematical theorems) and is outside formal theorem scope.

Explicit repairs and sharp counterexamples where literal statements in `arXiv:2403.16328` omit required uniformity or compactness hypotheses are documented in `## Formalization Notes` and proved in Lean 4 on canonical `MeasureTheory` / `EuclideanSpace` carriers.

## Module Structure

| Module | Role & Source Correspondence |
|:--- |:--- |
| `Papers.arxiv_2403_16328` | Root barrel importing all formalized modules |
| `Basic` | `\label{definition1}`, uniform Markov criteria |
| `Tightness` | Assumption `(A1)`, `\label{lemma1}` |
| `MultivariateCdf` | Multivariate distribution functions `F_p`, continuity points, rectangle inclusion-exclusion |
| `Portmanteau` | Uniform-over-dimension Portmanteau theorem (`\label{portmanteau}`, parts `\label{p1}`–`\label{p6}`) |
| `GaussianSmoothing` | Gaussian perturbation Fourier inversion on `EuclideanSpace ℝ (Fin d)` |
| `Levy` | Uniform-over-dimension Lévy continuity theorem under tightness / `(A1)` |
| `Slutsky` | `\label{lemmaSlutsky}` and uniform-over-dimension Slutsky's theorem (`\label{Slutsky}`, `\label{s1}`–`\label{s3}`) |
| `ConvergenceCounterexamples` | Counterexamples to `\label{levy}`, and `\label{Slutsky}` without tightness |
| `EigenWeights` | Normalized eigenvalue weights, `IsUniformEigenvalueTail`, `weightedChiSqCenteredLaw`, `weightedChiSqLaw` |
| `GaussianDampingCLT` | Gaussian Fourier damping and finite-projection uniform CLT |
| `QuadraticEigenDecomp` | Eigenbasis projections and Karhunen–Loève truncation error bounds |
| `QuadraticForm` | `\label{lemma_gaussian}` and `K`-group quadratic-form limit theorem (`\label{thm:1}` kernel limit) |
| `QuadraticCounterexamples` | Counterexamples to `\label{lemma_gaussian}` when non-Hilbert-Schmidt/unbounded fourth-moment controls fail |
| `MultiSampleSetup` | Multi-sample kernel rank statistic `S_{n,p}`, `NullLocationHyp`, Hoeffding components |
| `HoeffdingRemainder` | Conditional zero-mean, pairwise orthogonality, and `O(n⁻¹)` `L²` U-statistic remainder bounds |
| `MultiSampleCov` | Covariance block matrix `Σ_p` (`\bC_p(i, j, k)`), `hajekSummandVec`, spectrum |
| `LocationKernels` | Linear difference and spatial sign kernels, remainder bounds, alternative separation |
| `WeightedChiSqCdf` | Uniform anti-concentration and critical-value tail convergence for `weightedChiSqLaw` |
| `MultiSampleApprox` | Uniform `L²`/`L¹` Hájek approximation for `centeredMultiSampleStat` |
| `MultiSampleLimit` | Multi-sample null limit theorem for general, linear, and spatial sign kernels |
| `LocationTestPower` | Asymptotic level-`α` size (`\label{thm:2}`(a)) and uniform consistency (`\label{thm:2}`(b)) |
| `TestCounterexamples` | Counterexamples showing necessity of degenerate-remainder control in `\label{thm:1}` and uniform SNR in `\label{thm:2}`(b) |
