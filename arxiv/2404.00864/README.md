# Convolution-$t$ Distributions (`arXiv:2404.00864v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Convolution-t Distributions*
- **Author(s)**: Peter Reinhard Hansen, Chen Tong
- **Copyright**: Copyright © 2024 Peter Reinhard Hansen, Chen Tong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00864 (`arXiv:2404.00864v1`); arXiv econ.EM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, constructions, lemmas, propositions, remarks,
corollaries, and theorems in Peter Reinhard Hansen and Chen Tong, *Convolution-$t$ Distributions*
(`arXiv:2404.00864v1`, `Convolt.tex`), including the main text
(Sections 1–2, 3.1–3.3, 4, and 5), the Appendix, and the Supplemental Material on general
fractional moments and Bessel derivatives. All declarations live strictly inside
`namespace Papers.arxiv_2404_00864` and are re-exported through `Papers/arxiv_2404_00864.lean`.

Five display-formula discrepancies found in `arXiv:2404.00864v1` (Expected Shortfall at line 546,
Hessian blocks in Theorem `thm:ScoreHess` at lines 987–990, the identified Hessian chain rule
`(eq:HessXi)` at lines 1099 and 1101, $\zeta_{p,q}$ auxiliary formulas at lines 2139 and 2147,
and the general-order Kawata formula at lines 3002–3007) are formally refuted on genuine
convolution-$t$ models, repaired, and propagated through all downstream results; see
[Formalization Notes](#formalization-notes) for full citations and theorem names. Numerical plots,
simulation tables, and empirical illustrations in Figures 1–4, the simulation study in
Section 3.4, the empirical volatility analysis in Section 6, and the simulation subsections of the
Supplemental Material are empirical/numerical illustrations rather than mathematical theorems and
are not formalized.

## Module Map

| Module | Paper Coverage |
| --- | --- |
| `Defs.lean` | Core convolution-$t$ distributions `convTBaseMeasure`, `convTMeasure`, densities `(eq:t-density)`, `(eq:N-density)`, `(eq:Y=BX)`, `(eq:fx1)`, `(eq:MultConv-t-n2n)`, block selectors `eBlock`, `JBlock`, `colBlock`, `subBlock`, and covariance structure. |
| `LikelihoodDefs.lean` | Standardized convolution-$t$ distributions `(eq:Std-t-density)`, log-likelihoods `convTLogLik` and `stdConvTLogLik`, cluster responses, and weight bounds `convTWeight`. |
| `CharFunInversion.lean` | Hurst characteristic function `hurstCF`, Lemma `lem:MVt2Y1`, Theorem `thm:Convo-t`, and Gil–Pelaez density/CDF inversion `(eq:DensityCDF)`. |
| `MarginalMoments.lean` | Theorem `thm:Convo-t-kurtosis` (marginal variance and excess kurtosis) and Remark kurtosis bounds. |
| `MarginalApproxKLIC.lean` | Moment-matching $t$-approximation $f^\star$, Value-at-Risk and Expected Shortfall identities (with counterexamples and repair for `Convolt.tex:546`), and Kullback–Leibler divergence bridged to `InformationTheory.klDiv`. |
| `GeneralMomentsKawata.lean` | Symmetry, vanishing odd moments, sharp moment-existence threshold $r < \nu_{\min}$, small-order Kawata identity ($0 < r < 2$), general-order Kawata repair and counterexamples (`Convolt.tex:3002, 3004, 3007`), and modified Bessel $K_\nu$ / `hurstCF` derivatives (`Convolt.tex:3024`). |
| `ExamplesVoigt.lean` | Proposition `Prop:Y=Z+X_density` (Voigt density via `Complex.erfc`), Mills ratio formula (`Convolt.tex:610`), odd-$\nu$ polynomial characteristic functions, and closed-form densities $f_{t_1+t_3}$ and $f_{t_1+t_5}$. |
| `IdentificationPolar.lean` | Lemma `lem:B=BP`, Theorem `Thm:XiExists` (block-polar decomposition and sharp uniqueness `exists_posSemidef_diag_blocks_of_gram_and_unique` with positive-semidefinite/invertible diagonal blocks), Assumption `assu:AtMostOneGaussian` (`AtMostOneGaussian`), Gaussian cluster merging, and Cauchy non-merging. |
| `Identification.lean` | Theorem `thm:Identify` (distributional identifiability of convolution-$t$ parameters up to cluster relabeling and orthogonal cluster rotations, together with $\Omega_k$ symmetry, $\mathrm{rank}(\Omega_k) = n_k$, and $\Xi\Xi' = \sum_k \Omega_k$). |
| `BlockMatrices.lean` | Archakov–Hansen `IsBlockMatrix` predicate, block-matrix Corollary and Remark, and the trivariate numerical example comparing $\Xi$ and $\check{\Xi}$. |
| `HomogeneousMoments.lean` | Auxiliary $\zeta_{p,q}(\nu, n)$ identities, counterexamples to `Convolt.tex:2139, 2147`, and Lemma `lem:qHomogeneous` `(i)`–`(iii)`. |
| `ScoreHessian.lean` | Theorem `thm:ScoreHess`: exact Fréchet differentiability, all 3 score blocks ($\nabla_\mu$, $\nabla_{\tilde{\Xi}}$, $\nabla_\nu$), and all 7 repaired Hessian blocks. |
| `ScoreCounterexamples.lean` | Counterexamples refuting the unrepaired Hessian displays in `Convolt.tex:987, 988, 989–990`. |
| `JacobianIdentified.lean` | Lemma `lem:JacobianMatrix` (Jacobian matrix $M_\Xi$ of the identified $\Xi$-parameterization), identified Hessian chain rule `(eq:HessXi)`, and Moore–Penrose projection $M_\Xi^+$. |
| `FisherMomentsBase.lean` | Base convolution-$t$ symmetry, odd-moment vanishing, and single-cluster weight/radial moments underlying Theorem `thm:ExpecScoreHess`. |
| `FisherMomentsCluster.lean` | Cluster score/Hessian first and second cross-moment identities underlying Theorem `thm:ExpecScoreHess`. |
| `FisherMoments.lean` | Umbrella re-exporting `FisherMomentsBase` and `FisherMomentsCluster`, together with `OperatorNormBridge` helpers, for Theorem `thm:ExpecScoreHess`. |
| `FisherInformation.lean` | Theorem `thm:ExpecScoreHess`: zero expected score and closed-form Fisher information blocks $I_{\mu\mu}$, $I_{\mu\nu}$, $I_{\tilde{\Xi}\tilde{\Xi}}$, $I_{\tilde{\Xi}\nu}$, and $I_{\nu\nu}$. |
| `FisherBartlett.lean` | Bartlett information equality $I = J$ (under the repaired Hessian), score covariance matrix, and rank deficiency of the unidentified $I_{\tilde{\Xi}}$ (`det_fisherXiMatrix_eq_zero_of_two_le_card`, `rank_fisherXiMatrix_lt_of_two_le_card`). |
| `FisherParam.lean` | Identified parameter space `ConvTParamIdx`, identified Fisher matrix `fisherThetaMatrix`, and strict positive definiteness `posDef_fisherThetaMatrix`. |
| `MLEDominance.lean` | Uniform SLLN envelopes for log-likelihood and Hessian blocks on compact parameter sets, and KL identifiability on identified parameter sets. |
| `MLEAsymptotics.lean` | Assumption `assu:Compact` (`SatisfiesCompactAssumption`), cluster-order identification (`IsClusterOrderIdentified`), and Theorem `thm:MLE-consistent-asN`: strong consistency (`mle_strong_consistency`), weak consistency (`mle_weak_consistency`), asymptotic normality (`mle_asymptotic_normality`), and non-vacuity witness (`exists_mle_asymptotics_witness`). |

## Formalization Notes

This file records verified mathematical discrepancies found in the compiled source preprint
`Convolt.tex` (`arXiv:2404.00864v1`, Peter Reinhard Hansen and
Chen Tong, *Convolution-$t$ Distributions*) during formalization. Each discrepancy is backed by a
`sorry`-free counterexample theorem proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on genuine convolution-$t$ models, together with the repaired
statement used in all downstream proofs.

---

### 1. Expected Shortfall Formula for the Moment-Matching $t$-Approximation (`Convolt.tex:546`)

* **Source location**: `Convolt.tex:546` (`arXiv:2404.00864v1`, Section 2.2.1, moment-matching
  $t$-approximation $f^\star$).
* **Discrepancy**: `Convolt.tex:546` writes the moment-matching Expected Shortfall formula as
  $$\mu_\star - \sigma_\star \frac{\nu_\star + \left(F_\star^{-1}(\alpha)\right)^2}{\alpha(\nu_\star - 1)} f_{Y_1}^\star\!\left(F_\star^{-1}(\alpha)\right),$$
  conflating the location-scale quantile $q = F_\star^{-1}(\alpha) = \mu_\star + \sigma_\star z$ and
  density $f_{Y_1}^\star(q) = \sigma_\star^{-1} f_{\nu_\star}(z)$ with the standardized
  Student-$t$ quantile $z = F_{\nu_\star}^{-1}(\alpha)$ and density $f_{\nu_\star}(z)$. Because
  the factor $\sigma_\star^{-1}$ from $f_{Y_1}^\star$ cancels $\sigma_\star$ (leaving $1$ instead
  of $\sigma_\star$, and placing $q^2$ instead of $z^2 = ((q - \mu_\star)/\sigma_\star)^2$ in
  the numerator), the displayed expression disagrees with the true Expected Shortfall whenever
  $\sigma_\star \neq 1$ or $\mu_\star \neq 0$.
* **Counterexamples**:
  * `Papers.arxiv_2404_00864.sourceESLine546_counterexample_scale_zero_mean`
    (`MarginalApproxKLIC.lean`): two-cluster model with $\mu = 0$, $\nu = (5, 5)$, $\alpha = 1/2$,
    $\nu_\star = 6$, and $\sigma_\star = \sqrt{20}/3 \neq 1$.
  * `Papers.arxiv_2404_00864.sourceESLine546_counterexample_nonzero_mean`
    (`MarginalApproxKLIC.lean`): two-cluster model with $\mu = 1$, $\nu = (5, 5)$, $\alpha = 1/2$,
    $\nu_\star = 6$, and unit scale $\sigma_\star = 1$.
* **Repair**: `Papers.arxiv_2404_00864.expectedShortfall_locationScaleTMeasure_eq`
  (`MarginalApproxKLIC.lean`) establishes the exact location-scale Expected Shortfall identity
  $$\mu - \sigma \frac{\nu + z^2}{\alpha(\nu - 1)} f_\nu(z) = \mu - \sigma^2 \frac{\nu + ((q - \mu)/\sigma)^2}{\alpha(\nu - 1)} f_{\mu,\sigma^2,\nu}(q),$$
  bridged to `ProbabilityTheory.expectedShortfall`.

---

### 2. Auxiliary Moment Function $\zeta_{p,q}(\nu, n)$ in Lemma `lem:qHomogeneous` (`Convolt.tex:2139, 2147`)

* **Source location**: `Convolt.tex:2139` and `Convolt.tex:2147` (`arXiv:2404.00864v1`, Appendix
  proof of Lemma `lem:qHomogeneous`).
* **Discrepancy**:
  1. At `Convolt.tex:2139`, the closed-form product formula for $\zeta_{p,q}(\nu, n)$ with even
     $p, q$ fails when $q \neq 0$: at $\nu = 2$, $n = 1$, $p = 2$, $q = 2$, the true value is
     $\zeta_{2,2}(2, 1) = 1$, whereas the displayed formula evaluates to $2$.
  2. At `Convolt.tex:2147`, the special-case display for $\zeta_{2,1}(\nu, n)$ omits the
     $\Gamma$-function factor: at $\nu = 2$, $n = 1$, the true value is
     $\zeta_{2,1}(2, 1) = \sqrt{\pi}/2$, whereas $\frac{\nu+1}{\nu}\sqrt{\frac{\nu}{2}} = 3/2$.
* **Counterexamples**:
  * `Papers.arxiv_2404_00864.zetaPQ_line2139_counterexample` (`HomogeneousMoments.lean`).
  * `Papers.arxiv_2404_00864.zetaPQ_line2147_counterexample` (`HomogeneousMoments.lean`).
* **Repair**: `Papers.arxiv_2404_00864.zetaPQ_two_mul_two_mul` and
  `Papers.arxiv_2404_00864.zetaPQ_two_one` (`HomogeneousMoments.lean`) prove the sharp closed
  forms, and all parts `(i)`–`(iii)` of Lemma `lem:qHomogeneous` and all downstream Fisher
  information formulas in `FisherMomentsBase.lean`–`FisherParam.lean` are proved from the repaired
  identities.

---

### 3. Hessian Display Formulas in Theorem `thm:ScoreHess` (`Convolt.tex:987, 988, 989–990`)

* **Source location**: `Convolt.tex:987`, `988`, and `989–990` (`arXiv:2404.00864v1`, Section 3.2,
  Theorem `thm:ScoreHess`).
* **Discrepancy**:
  1. `Convolt.tex:987` ($\nabla_{\mu\tilde{\Xi}'}$): the first term is printed with a positive
     sign $+W_k$ instead of $-W_k$, and the matrix product $A X_k' e_k'$ has incompatible
     dimensions for $n > 1$ (it should be $X_k' e_k' A$).
  2. `Convolt.tex:988` ($\nabla_{\mu\nu_k}$): includes a spurious outer sum $\sum_{k=1}^K$ over
     the free cluster index $k$.
  3. `Convolt.tex:989–990` ($\nabla_{\tilde{\Xi}\tilde{\Xi}'}$): reverses two signs—printing
     $-(A \otimes A') K_n$ instead of $+(A \otimes A') K_n$ on the leading term, and
     $+(X X_k' e_k' A \otimes A') K_n$ instead of $-(X X_k' e_k' A \otimes A') K_n$ inside the
     cluster bracket.
* **Counterexamples**:
  * `Papers.arxiv_2404_00864.line987_counterexample_1d` (`ScoreCounterexamples.lean`).
  * `Papers.arxiv_2404_00864.line988_counterexample` (`ScoreCounterexamples.lean`).
  * `Papers.arxiv_2404_00864.line989_990_leading_sign_counterexample` and
    `Papers.arxiv_2404_00864.line989_990_counterexample_at_two` (`ScoreCounterexamples.lean`,
    refuting both the leading sign and the cluster bracket sign).
* **Repair**: `Papers.arxiv_2404_00864.hasFDerivAt_scoreMu_xi`,
  `Papers.arxiv_2404_00864.hasDerivAt_scoreMu_nu`, and
  `Papers.arxiv_2404_00864.hasFDerivAt_scoreXi_xi` (`ScoreHessian.lean`) establish the exact
  Fréchet derivatives of all score blocks. With these repairs, the Bartlett information equality
  $I = J$ (`FisherBartlett.lean`), positive definiteness of the Fisher information matrix
  (`FisherParam.lean`), and MLE asymptotic normality (`MLEAsymptotics.lean`) all hold.

---

### 4. General-Order Kawata Moment Identity (`Convolt.tex:3002, 3004, 3007`)

* **Source location**: `Convolt.tex:3002`, `3004`, and `3007` (`arXiv:2404.00864v1`, Supplemental
  Material, General Moments of Convolution-$t$ Distributions).
* **Discrepancy**:
  1. `Convolt.tex:3002` multiplies the Fourier integral by the constant $C_r$ rather than dividing
     by $C_r$ (missing the reciprocal $C_r^{-1}$).
  2. `Convolt.tex:3004` and `Convolt.tex:3007` state $C_r > 0$ for all $p \ge 0$, whereas the
     displayed alternating integral
     $$C_r = \int_0^\infty x^{-(1+r)}\!\left(\sum_{k=0}^p (-1)^k \frac{x^{2k}}{(2k)!} - \cos x\right) dx$$
     is negative whenever $p$ is odd (its sign is $(-1)^p$).
  3. The integral in `Convolt.tex:3004` diverges at even integers $r = 2p$, so the identity holds
     strictly on the open interval $2p < r < 2(p+1)$.
* **Counterexamples**:
  * `Papers.arxiv_2404_00864.kawataPaper_line3002_counterexample_p0_r1`
    (`GeneralMomentsKawata.lean`): $p = 0, r = 1$ on $t_5(0, 1)$, where $C_1 = \pi/2$.
  * `Papers.arxiv_2404_00864.kawataPaper_line3007_line3002_counterexample_p1_r3`
    (`GeneralMomentsKawata.lean`): $p = 1, r = 3$ on $t_5(0, 1)$, where $C_3 < 0$.
  * `Papers.arxiv_2404_00864.kawataPaper_even_r_not_integrable`
    (`GeneralMomentsKawata.lean`): divergence at $p = 1, r = 2$.
* **Repair**: `Papers.arxiv_2404_00864.kawataGeneral_repaired` and
  `Papers.arxiv_2404_00864.kawataGeneral_convTBaseMeasure` (`GeneralMomentsKawata.lean`) prove
  the exact reciprocal formula for all $2p < r < 2(p+1)$ with $r < \nu_{\min}$.

---

### 5. Identified Hessian Chain-Rule Display `(eq:HessXi)` (`Convolt.tex:1099, 1101`)

* **Source location**: `Convolt.tex:1099` and `Convolt.tex:1101` (`arXiv:2404.00864v1`, Section 3.2.1,
  equation `(eq:HessXi)`, and repeated in the Appendix at `Convolt.tex:2835`).
* **Discrepancy**:
  1. At `Convolt.tex:1099`, differentiating $\nabla_\Xi = M_\Xi^{+\prime} \nabla_{\tilde{\Xi}}$
     (where $M_\Xi^+ \in \mathbb{R}^{n^2 \times n^2}$ and $\nabla_{\tilde{\Xi}} \in \mathbb{R}^{n^2}$)
     is printed as
     $$\nabla_{\Xi\Xi'} = M_\Xi^{+\prime}\nabla_{\tilde{\Xi}\tilde{\Xi}'}M_\Xi^+ + (\nabla_{\tilde{\Xi}}' \otimes I_n)\frac{\partial\mathrm{vec}(M_\Xi^{+\prime})}{\partial\mathrm{vec}(\Xi)'},$$
     using $I_n$ instead of $I_{n^2}$. For any $n \ge 2$, $(\nabla_{\tilde{\Xi}}' \otimes I_n) \in \mathbb{R}^{n \times n^3}$
     has $n \neq n^2$ rows and $n^3 \neq n^4$ columns, making the matrix product with
     $\frac{\partial\mathrm{vec}(M_\Xi^{+\prime})}{\partial\mathrm{vec}(\Xi)'} \in \mathbb{R}^{n^4 \times n^2}$
     and the addition to $M_\Xi^{+\prime}\nabla_{\tilde{\Xi}\tilde{\Xi}'}M_\Xi^+ \in \mathbb{R}^{n^2 \times n^2}$
     dimensionally undefined.
  2. At `Convolt.tex:1101`, $\nabla_{\Xi\mu'} = M_\Xi^{+\prime}\nabla_{\tilde{\Xi}\nu\mu'}$ prints a
     spurious $\nu$ subscript in place of $\nabla_{\tilde{\Xi}\mu'}$.
* **Counterexample**:
  * `Papers.arxiv_2404_00864.eq_HessXi_line1099_dim_counterexample` (`JacobianIdentified.lean`):
    on $n = 2$ ($K = 1, n_1 = 2$), proves the dimensional incompatibility ($n = 2 \neq 4 = n^2$
    and $n^3 = 8 \neq 16 = n^4$) and establishes the exact matrix-vector Kronecker derivative
    identity with $I_{n^2}$ (`(1 : Matrix (Σι × Σι) (Σι × Σι) ℝ)`).
* **Repair**: `Papers.arxiv_2404_00864.hasFDerivAt_mulVec_kronecker`,
  `Papers.arxiv_2404_00864.hasFDerivWithinAt_identifiedScoreXi`,
  `Papers.arxiv_2404_00864.hessXiXi_sum_identified_of_sum_scoreXi_eq_zero`, and
  `Papers.arxiv_2404_00864.hessXiMu_identified_eq` (`JacobianIdentified.lean`) prove the
  exact Kronecker product derivative identity with $I_{n^2}$, the identified subspace Hessian
  formula, and $\nabla_{\Xi\mu'} = M_\Xi^{+\prime}\nabla_{\tilde{\Xi}\mu'}$.
