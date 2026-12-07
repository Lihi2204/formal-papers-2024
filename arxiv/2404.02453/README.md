# ANPP: the Adapted Normalized Power Prior for Borrowing Information from Multiple Historical Datasets in Clinical Trials

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Yueqi Shen, Matthew A. Psioda, Luiz M. Carvalho, Joseph G. Ibrahim
- **arXiv**: `arXiv:2404.02453v2` (https://arxiv.org/abs/2404.02453)
- **Paper Title**: *ANPP: the Adapted Normalized Power Prior for Borrowing Information from Multiple Historical Datasets in Clinical Trials*

## Formalization Notes

The notes below record verified mathematical and typographical details in compiled displayed equations of `arXiv:2404.02453v2` (`paper2_JBS.tex`, *ANPP: the Adapted Normalized Power Prior for Borrowing Information from Multiple Historical Datasets in Clinical Trials* by Yueqi Shen, Matthew A. Psioda, Luiz M. Carvalho, and Joseph G. Ibrahim). The main posterior-equivalence theorems (Theorem 2.1 and Theorem 2.2) hold once the intermediate expressions, proper-hyperprior limit, and admissible discounting domain are accounted for.

---

### 1. Section 2.1, Theorem 2.1 and Appendix A.1: Normalization Scaling $\frac{2n_0}{\sigma_0^2}$ and Exponent Collapse in Appendix A.1

- **Location in `arXiv:2404.02453v2`**: Section 2.1, Theorem 2.1, and Appendix A.1 (*Proof of Theorem 2.1*).
- **Source text**:
  - Theorem 2.1 states the prior-matching condition as
    $$\frac{2n_0}{\sigma_0^2}\left(\frac{2vn_0}{\sigma_0^2}+1\right)^{-2}\pi(f(v))=\pi(v),$$
    where $f(v) = \left(\frac{2vn_0}{\sigma_0^2}+1\right)^{-1}$.
  - Appendix A.1 derives this condition via the steps:
    $$\exp\left\{-\frac{n_0 a_0}{2\sigma_0^2}\bar{y}_0^2\right\}\left\vert\frac{df(v)}{dv}\right\vert\pi(f(v))=\exp\left\{va_0\left(\frac{n_0\bar{y}_0}{\sigma_0^2}\right)^2\right\}\pi(v)$$
    $$\Rightarrow \exp\left\{-\frac{n_0 a_0}{2\sigma_0^2}\bar{y}_0^2\left(1+2v\frac{n_0}{\sigma_0^2}\right)\right\}\left\vert\frac{df(v)}{dv}\right\vert\pi(f(v))=\pi(v)$$
    $$\Rightarrow \exp\left\{-\frac{n_0}{2\sigma_0^2}\bar{y}_0^2\right\}\left\vert\frac{df(v)}{dv}\right\vert\pi(f(v))=\pi(v),$$
    followed by noting $\exp\left\{-\frac{n_0}{2\sigma_0^2}\bar{y}_0^2\right\}\left\vert\frac{df(v)}{dv}\right\vert \propto \left\vert\frac{df(v)}{dv}\right\vert$.
- **Mathematical note**:
  1. Substituting $a_0 = f(v) = \left(1 + \frac{2vn_0}{\sigma_0^2}\right)^{-1}$ makes $a_0\left(1 + 2v\frac{n_0}{\sigma_0^2}\right) = 1$, so the exponent in the intermediate step collapses to the $v$-independent constant $-\frac{n_0}{2\sigma_0^2}\bar{y}_0^2$ in the final step of `paper2_JBS.tex` (whereas keeping $a_0 = f(v)$ in that exponent would fail proportionality whenever $\bar{y}_0 \ne 0$).
  2. Since $\left\vert\frac{df(v)}{dv}\right\vert = \frac{2n_0}{\sigma_0^2}\left(\frac{2vn_0}{\sigma_0^2}+1\right)^{-2}$, normalized probability densities ($\int = 1$) satisfy $\pi(v) = \left\vert\frac{df(v)}{dv}\right\vert\pi(f(v))$ as stated in Theorem 2.1 of `paper2_JBS.tex`, while omitting the constant factor $\frac{2n_0}{\sigma_0^2}$ yields a proportional kernel $\left(\frac{2vn_0}{\sigma_0^2}+1\right)^{-2}\pi(f(v))$ integrating to $\frac{\sigma_0^2}{2n_0}\int_0^1 \pi(a_0)\,da_0$ (for instance $3/400 \ne 1$ on the Appendix B, Figure 7 configuration) that still induces the same normalized marginal posterior for $\theta$.
- **Lean 4 declarations**:
  - `Papers.arxiv_2404_02453.singleBHM_line541_exponent_const` (`Papers/arxiv_2404_02453/SingleDataset.lean`) proves that $a_0(1 + 2vn_0/\sigma_0^2) = 1$ renders the intermediate exponent constant in $v$.
  - `Papers.arxiv_2404_02453.singleBHM_line544_discrepancy` (`Papers/arxiv_2404_02453/SingleDataset.lean`) confirms that keeping $a_0 = f(v)$ in that exponent would fail proportionality for arbitrary $n_0 \ne 0$, $\sigma_0^2 > 0$, $\bar{y}_0 \ne 0$, and $v_1 \ne v_2 > 0$.
  - `Papers.arxiv_2404_02453.singleInducedPriorV_fig5_integral_eq`, `Papers.arxiv_2404_02453.singleInducedPriorV_eq_normalized_of_marginalPosterior_eq`, and `Papers.arxiv_2404_02453.singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_normalized_beta` (`Papers/arxiv_2404_02453/SinglePriors.lean`) prove the $3/400$ integral of the unnormalized kernel on the Appendix B, Figure 7 configuration, the exact probability-density scaling $c = 2n_0/\sigma_0^2$ matching Theorem 2.1 of `paper2_JBS.tex`, and the Theorem 2.1 posterior equivalence for the normalized Beta-induced prior.

---

### 2. Appendix A.1: Sign of $\frac{1}{v^2 U}$ in $A$

- **Location in `arXiv:2404.02453v2`**: Appendix A.1 (*Proof of Theorem 2.1*).
- **Source text**: Appendix A.1 defines $A = \frac{n}{\sigma^2} + \frac{1}{v} + \frac{1}{v^2 U} - \frac{1}{(v^2 U)^2 W}$ after rewriting the $\theta$-dependent exponent as $\exp\left[-\frac{1}{2}(A\theta^2 - 2B\theta)\right]$.
- **Mathematical note**: Because the third $\theta^2$ term in the preceding expression is $+\frac{1}{2}\frac{\theta^2/v^2}{U} = -\frac{1}{2}\left(-\frac{1}{v^2 U}\right)\theta^2$, the exact coefficient of $-\frac{1}{2}\theta^2$ has a minus sign:
  $$A = \frac{n}{\sigma^2} + \frac{1}{v} - \frac{1}{v^2 U} - \frac{1}{(v^2 U)^2 W}.$$
  The subsequent $\nu \to \infty$ limit uses this corrected minus sign.
- **Lean 4 counterexample and amended statement**:
  - `Papers.arxiv_2404_02453.singleBHMA_printed_sign_discrepancy` (`Papers/arxiv_2404_02453/SingleDataset.lean`) proves `singleBHMALiteralPrinted ≠ singleBHMA` for arbitrary $n$, $\sigma^2$, $n_0$, $\sigma_0^2$, $v > 0$, and $\nu^2 > 0$.
  - `Papers.arxiv_2404_02453.singleBHMProper_theta_exponent_eq` and `Papers.arxiv_2404_02453.tendsto_singleBHMA_atTop` (`Papers/arxiv_2404_02453/SingleDataset.lean`) verify the exponent factorization and $\nu^2 \to \infty$ limit with `singleBHMA`.

---

### 3. Appendix A.1: Prefactor $2 v^{-1/2}$ vs. $(2v)^{-1/2}$

- **Location in `arXiv:2404.02453v2`**: Appendix A.1 (*Proof of Theorem 2.1*).
- **Source text**: Appendix A.1 writes the $\nu \to \infty$ limit of $\pi(v)\frac{1}{v} U^{-1/2} W^{-1/2}$ as $\pi(v) 2 v^{-1/2} \left(\frac{n_0}{\sigma_0^2} + \frac{1}{2v}\right)^{-1/2}$.
- **Mathematical note**: Since $U \to \frac{2}{v}$ as $\nu \to \infty$, $\frac{1}{v} U^{-1/2} \to \frac{1}{v} (2/v)^{-1/2} = (2v)^{-1/2}$, not $2 v^{-1/2}$. Using $(2v)^{-1/2}$, the product $(2v)^{-1/2}\left(\frac{n_0}{\sigma_0^2} + \frac{1}{2v}\right)^{-1/2}$ equals $\left(\frac{2vn_0}{\sigma_0^2} + 1\right)^{-1/2} = a_0^{1/2}$ in the next line.
- **Lean 4 theorem**:
  - `Papers.arxiv_2404_02453.singleBHM_line520_prefactor_discrepancy` (`Papers/arxiv_2404_02453/SingleDataset.lean`) proves `(1 / v) * (2 / v) ^ (-(1/2 : ℝ)) * ((n₀ / σ₀sq) + 1 / (2 * v)) ^ (-(1/2 : ℝ)) = √(singleDiscountMap n₀ σ₀sq v)` and `(1 / v) * (2 / v) ^ (-(1/2 : ℝ)) ≠ 2 * v ^ (-(1/2 : ℝ))`.

---

### 4. Appendix A.2: Summation Index Bound Typo $L_0$ vs. $K$

- **Location in `arXiv:2404.02453v2`**: Appendix A.2 (*Proof of Theorem 2.2*).
- **Source text**: The denominator of the exponent in the simplification of $\pi_{\mathrm{ANPP}}(\theta, a_0 \mid y, y_0)$ writes $2 \sum_{k=1}^{L_0} \frac{n_{0k} c_k a_0}{\sigma_{0k}^2}$ instead of $2 \sum_{k=1}^{K} \frac{n_{0k} c_k a_0}{\sigma_{0k}^2}$.
- **Mathematical note**: Both the preceding expression and the following simplified expression with $C = \sum_{k=1}^K \frac{n_{0k} c_k}{\sigma_{0k}^2}$ sum over $k = 1, \dots, K$; $L_0$ is a typographical artifact for $K$.

---

### 5. Appendix A.2: Leading Minus Sign in $\left|\frac{df(v)}{dv}\right|$

- **Location in `arXiv:2404.02453v2`**: Appendix A.2 (*Proof of Theorem 2.2*).
- **Source text**: Appendix A.2 displays
  $$\left|\frac{df(v)}{dv}\right|=-\left[1+\sum_{k=1}^{K}\frac{\frac{n_{0k}}{\sigma^2_{0k}}}{\frac{n_{0k}}{\sigma^2_{0k}}+\frac{1}{v}}\right]^{-2}\left[\sum_{k=1}^{K}\frac{n_{0k}}{\sigma^2_{0k}}\left(\frac{n_{0k}}{\sigma^2_{0k}}+\frac{1}{v}\right)^{-2}v^{-2}\right].$$
- **Mathematical note**: For $v > 0$, $K > 0$, $n_{0k} \ge 1$, and $\sigma_{0k}^2 > 0$, the expression with the leading minus sign is the signed derivative $\frac{df(v)}{dv} < 0$, whereas $\left|\frac{df(v)}{dv}\right| > 0$ is the positive expression without the leading minus sign.
- **Lean 4 counterexample and amended statements**:
  - `Papers.arxiv_2404_02453.multiDiscountDeriv_printed_sign_discrepancy` (`Papers/arxiv_2404_02453/MultiMarginalization.lean`) proves `deriv (multiDiscountMap n₀ σ₀sq) v = -(multiDiscountAbsDeriv n₀ σ₀sq v) < 0` while `0 < |deriv (multiDiscountMap n₀ σ₀sq) v|`.
  - `Papers.arxiv_2404_02453.hasDerivAt_multiDiscountMap` and `Papers.arxiv_2404_02453.abs_deriv_multiDiscountMap` (`Papers/arxiv_2404_02453/MultiMarginalization.lean`) verify the signed derivative and positive absolute Jacobian used in Theorem 2.2.

---

### 6. Section 2.1, Theorem 2.1 vs. Equation (1): Proper Hyperprior $\mu \sim N(\alpha, \nu^2)$ vs. Flat-Hyperprior Condition ($\alpha = 0, \nu^2 \to \infty$ / $\pi(\mu) \propto 1$)

- **Location in `arXiv:2404.02453v2`**: Section 2.1, Equation (1), Theorem 2.1, Section 2.2, and Appendix A.1.
- **Source text**: Theorem 2.1 states that *"The marginal posterior for $\theta$ based on the BHM given in (1) and the marginal posterior for $\theta$ based on the NPP given in (2) are identical if and only if $a_0=f(v)=\frac{1}{\frac{2vn_0}{\sigma_0^2}+1}$ and if $\frac{2n_0}{\sigma_0^2}(\frac{2v n_0}{\sigma_0^2}+1)^{-2}\pi(f(v))=\pi(v)$."*
- **Mathematical note**: Equation (1) includes the proper hyperprior factor $\exp(-\frac{(\mu - \alpha)^2}{2\nu^2})$ with $\mu \sim N(\alpha, \nu^2)$. As noted in Section 2.1 (for fixed $v$), Section 2.2 ($\pi(\mu) \propto 1$), and Appendix A.1 ($\alpha = 0, \nu \to \infty$), exact equivalence with the NPP requires passing to the flat-hyperprior limit $\nu^2 \to \infty$ (with $\alpha = 0$) or using the improper flat hyperprior $\pi(\mu) \propto 1$. For any hyperprior mean $\alpha \in \mathbb{R}$ and any finite hyperprior variance $\nu^2 > 0$, the proper-hyperprior BHM marginal posterior shrinks toward $\alpha$ and differs from the NPP marginal posterior for every choice of non-trivial priors $\pi_{a_0}$ and $\pi_v$ (e.g., on $n = n_0 = 1, y = (\alpha + 1), y_0 = (\alpha + 1), \sigma^2 = \sigma_0^2 = 1$, where $\pi_{\mathrm{NPP}}(\alpha + 2 \mid y, y_0) = \pi_{\mathrm{NPP}}(\alpha \mid y, y_0)$ while $\pi_{\mathrm{BHM}}(\alpha + 2 \mid y, y_0) < \pi_{\mathrm{BHM}}(\alpha \mid y, y_0)$).
- **Lean 4 counterexample and amended statements**:
  - `Papers.arxiv_2404_02453.singleBHMProperMarginalPosterior_ne_singleNPPMarginalPosterior_of_finite_nuSq` (`Papers/arxiv_2404_02453/SingleConverse.lean`) refutes exact equality between `singleBHMProperMarginalPosterior` and `singleNPPMarginalPosterior` for any hyperprior mean $\alpha \in \mathbb{R}$ and any finite $\nu^2 > 0$.
  - `Papers.arxiv_2404_02453.tendsto_singleBHMProperMarginalPosterior_eq_singleNPP_atTop` and `Papers.arxiv_2404_02453.singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_iff` (`Papers/arxiv_2404_02453/SingleConverse.lean`) prove exact posterior equivalence in the $\nu^2 \to \infty$ limit and for the flat hyperprior $\pi(\mu) \propto 1$.

---

### 7. Section 2.2, Theorem 2.2 and Appendix A.2: Admissible Range $(\frac{1}{K+1}, 1)$ of $f(v)$ vs. $(0, 1)$

- **Location in `arXiv:2404.02453v2`**: Section 2.2 (Theorem 2.2), Section 3.1, Section 4, Appendix A.2, and Appendix B (Figure 8).
- **Source text**: Appendix A.2 states *"We can see that after the transformations, we get $0 < a_0 < 1$ and $0 < c_k a_0 < 1$ as desired"*, and Sections 3.1, 4, and Appendix B (Figure 8) specify uniform or $\mathrm{Beta}(2, 2)$ priors for $a_0$ on $(0, 1)$.
- **Mathematical note**: For $K \ge 1$, $v > 0$, $n_{0k} \ge 1$, and $\sigma_{0k}^2 > 0$, each ratio $\frac{n_{0k}/\sigma_{0k}^2}{n_{0k}/\sigma_{0k}^2 + 1/v}$ lies strictly in $(0, 1)$, so $1 + \sum_{k=1}^K \frac{n_{0k}/\sigma_{0k}^2}{n_{0k}/\sigma_{0k}^2 + 1/v} \in (1, K+1)$. Therefore $f((0, \infty)) = (\frac{1}{K+1}, 1)$, strictly omitting $(0, \frac{1}{K+1}]$ for every $K \ge 1$ (including $K = 1$, where $f((0, \infty)) = (\frac{1}{2}, 1)$). On $(0, \frac{1}{K+1}]$, $f^{-1}(a_0)$ has no preimage in $(0, \infty)$; thus the Theorem 2.2 equivalence applies to ANPP integration over `bnppAdmissibleDomain K` $= (\frac{1}{K+1}, 1)$ (or over $(0, 1)$ when $\pi(a_0) = 0$ on $(0, \frac{1}{K+1}]$). Accordingly, the Section 3.1 and Section 4 uniform priors ($K = 2$) have density $3/2$ on $(\frac{1}{3}, 1)$, and the Appendix B, Figure 8 $\mathrm{Beta}(2, 2)$ prior ($K = 3$) integrates in the ANPP over `bnppAdmissibleDomain 3` $= (\frac{1}{4}, 1)$.
- **Lean 4 theorems**:
  - `Papers.arxiv_2404_02453.image_multiDiscountMap_Ioi` (`Papers/arxiv_2404_02453/MultiMarginalization.lean`) and `Papers.arxiv_2404_02453.multiDiscountMap_not_mem_Ioc` (`Papers/arxiv_2404_02453/Theorem22.lean`) prove $f((0, \infty)) = (\frac{1}{K+1}, 1)$ and $(0, \frac{1}{K+1}] \cap f((0, \infty)) = \emptyset$.
  - `Papers.arxiv_2404_02453.bnppMarginalPosteriorKernel_eq_Ioo_of_support` and `Papers.arxiv_2404_02453.bnppMarginalPosterior_eq_multiBHMMarginalPosterior` (`Papers/arxiv_2404_02453/Theorem22.lean`) prove exact ANPP/BHM posterior equivalence on `bnppAdmissibleDomain K` and agreement with $(0, 1)$ under vanishing mass on $(0, \frac{1}{K+1}]$.

---

### 8. Minor Notational and Typographical Slips in `paper2_JBS.tex`

- **Section 3.1**: Writes $y_{0k1}, \dots, y_{0kn_{0k}} \sim N(\theta, \sigma_{0k}^2)$ instead of $N(\theta_{0k}, \sigma_{0k}^2)$ (as specified in Section 2.2).
- **Appendix A.1**: Writes $\pi(\theta, a_0 \mid y_0)$ in the first display for the joint posterior $\pi(\theta, a_0 \mid y, y_0)$; duplicates $\pi(v)$ at both ends of the right-hand side of $\pi(\theta, \theta_0, \mu, v \mid y, y_0)$; and writes $\pi(\theta, \theta_0, v \mid y, y_0)$ on the left-hand side after integrating out $\theta_0$ (similarly, Appendix A.2 writes $\pi(\theta, \theta_0, \mu, v \mid y, y_0)$ on the left-hand side after integrating out $\theta_0$).
- **Appendix A.2**: Writes $\sum_{k=1}^K n_{0k} y_{0k}^2 / \sigma_{0k}^2$ instead of $\sum_{k=1}^K n_{0k} \bar{y}_{0k}^2 / \sigma_{0k}^2$ in the quadratic expansion of $\sum_{k=1}^K \frac{n_{0k}(\bar{y}_{0k} - \theta_{0k})^2}{\sigma_{0k}^2}$.

## Source & Attribution

- **Title**: *ANPP: the Adapted Normalized Power Prior for Borrowing Information from Multiple Historical Datasets in Clinical Trials*
- **Author(s)**: Yueqi Shen, Matthew A. Psioda, Luiz M. Carvalho, Joseph G. Ibrahim
- **Copyright**: Copyright © 2025 Yueqi Shen, Matthew A. Psioda, Luiz M. Carvalho, Joseph G. Ibrahim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.02453 (`arXiv:2404.02453v2`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical definitions, intermediate derivations, theorems, and corollaries in `arXiv:2404.02453v2` (`paper2_JBS.tex`: Section 2, Section 3 analytical prior and borrowing properties, Section 4 log-odds-ratio normal approximation, and Appendix A proofs of Theorem 2.1 and Theorem 2.2) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical shared carriers (`ProbabilityTheory.sampleMean`, `ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.betaPDFReal`, `TauCeti.Probability.inverseGammaPDFReal`, `Real.sigmoid`, Laplace transform determinacy, and 1D/Pi change-of-variables). For Theorem 2.1, both the forward and Laplace-determinacy converse (`iff`) directions are established under the flat hyperprior $\pi(\mu) \propto 1$ and in the $\nu^2 \to \infty$ ($\alpha = 0$) limit of Equation (1), alongside a counterexample showing that finite $\nu^2 > 0$ fails exact equivalence (`## Formalization Notes` §6). For Theorem 2.2, the stated sufficient conditions for ANPP/BHM equivalence are established on the exact admissible range of $f$.

For multiple historical datasets ($K \ge 1$), the variance-to-discounting map $f : (0, \infty) \to \mathbb{R}$ is a strict decreasing bijection onto the admissible global-discounting interval `bnppAdmissibleDomain K` $= (\frac{1}{K+1}, 1)$ (`image_multiDiscountMap_Ioi`, `multiDiscountMap_not_mem_Ioc`), on which `multiDiscountMapInv` ($f^{-1}$) and `multiBNPPDiscountTransform` ($h_k(a_0)$) take positive values in $(0, 1)$; accordingly, `bnppMarginalPosteriorKernel` integrates over `bnppAdmissibleDomain K` (which agrees with integrating over $(0, 1)$ whenever $\pi(a_0)$ vanishes on $(0, \frac{1}{K+1}]$, proved in `bnppMarginalPosteriorKernel_eq_Ioo_of_support`). In particular, Section 3.1 and Section 4 ($K = 2$) use the uniform density `3/2` on `bnppAdmissibleDomain 2` $= (\frac{1}{3}, 1)$, and Appendix B, Figure 8 ($K = 3$) integrates `Beta(2, 2)` over `bnppAdmissibleDomain 3` $= (\frac{1}{4}, 1)$.

Empirical Markov chain Monte Carlo (RStan / `BayesPPD`) histograms, numerical Kullback–Leibler divergence minimization, numerical beta-regression fits, Table 1 posterior summaries, and the Section 4 Bernoulli-likelihood MCMC comparison curve in Sections 3–4 and Appendix B are represented by their analytical induced-prior densities, probability normalizations ($\int = 1$), `inverseGammaMeasure` and `betaMeasure` moments, sample-size borrowing monotonicity theorems, and exact posterior-equivalence instantiations on the Figure 1, Figure 2, Figure 3, Figure 4, Figure 7, Figure 8, Figure 9, Figure 10, and Section 4 parameter configurations. Verified typographical and mathematical details in `paper2_JBS.tex` are logged with formal theorems and counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Label | Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 2.1, Eq. (1) & Eq. (2) | Single-historical-dataset i.i.d. normal BHM and NPP joint/marginal posterior kernels, conditional posterior parameters $(\mu_p, \sigma_p^2)$ and $(\mu_b, \sigma_b^2)$, and variance-to-discounting map $f(v) = (\frac{2 v n_0}{\sigma_0^2} + 1)^{-1}$ | `Papers/arxiv_2404_02453/Defs.lean`: `normalDensity`, `integral_exp_neg_half_quad`, `powerPriorKernel`, `nppNormalizingConst`, `singleHistDiscountedLikelihood`, `singleNPPNormalizingConst`, `singleNPPJointPosteriorKernel`, `singleNPPMarginalPosteriorKernel`, `singleNPPMarginalPosterior`, `singleBHMProperJointKernel`, `singleBHMProperMarginalKernel`, `singleBHMProperMarginalPosterior`, `singleBHMJointKernel`, `singleBHMThetaVKernel`, `singleBHMMarginalPosteriorKernel`, `singleBHMMarginalPosterior`, `singleDiscountMap`, `singleDiscountMapInv`, `singleInducedPriorV` |
| Section 2.1, Theorem 2.1 (forward) & Appendix A.1 | Closed-form NPP normalizing constant $c(a_0)$, sequential $\mu$ and $\theta_0$ Gaussian marginalizations in the proper-hyperprior BHM ($\mu \sim N(\alpha, \nu^2)$), $\nu^2 \to \infty$ parameter limits, Appendix A.1 formula details (`## Formalization Notes`), necessary and sufficient conditional posterior matching, $L^1$ integrability ($\int = 1$), and forward Theorem 2.1 | `Papers/arxiv_2404_02453/SingleDataset.lean`: `singleNPPNormalizingConst_eq`, `singleNPPPowerPriorPart_eq`, `singleNPPJointPosteriorKernel_eq`, `integral_singleBHM_mu`, `integral_singleBHM_theta0`, `singleBHMProper_theta_exponent_eq`, `singleBHMProperThetaVKernel_eq`, `singleBHMA_printed_sign_discrepancy`, `singleBHM_line520_prefactor_discrepancy`, `singleBHM_line541_exponent_const`, `singleBHM_line544_discrepancy`, `tendsto_singleBHMA_atTop`, `tendsto_singleBHMB_zero_atTop`, `singleDiscountMap_bijOn`, `hasDerivAt_singleDiscountMap`, `singleBHMPostVar_eq_singleNPPPostVar_iff`, `singleBHMPostMean_eq_singleNPPPostMean_iff`, `singleBHMCondPosterior_eq_singleNPPCondPosterior_iff`, `singleBHMThetaVKernel_eq`, `integrable_singleNPPMarginalPosteriorKernel`, `integral_singleNPPMarginalPosterior_eq_one`, `integrable_singleBHMMarginalPosteriorKernel`, `integral_singleBHMMarginalPosterior_eq_one`, `singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior` |
| Section 2.1, Theorem 2.1 (limit & converse) | DCT convergence of proper-hyperprior BHM marginal posterior ($\nu^2 \to \infty$) to flat-hyperprior BHM / NPP, necessity counterexample for finite $\nu^2 > 0$, and Laplace-determinacy converse & full `iff` of Theorem 2.1 (a.e. and continuous-prior versions) | `Papers/arxiv_2404_02453/SingleConverse.lean`: `tendsto_singleBHMProperMarginalPosterior_atTop`, `tendsto_singleBHMProperMarginalPosterior_eq_singleNPP_atTop`, `singleBHMProperMarginalPosterior_ne_singleNPPMarginalPosterior_of_finite_nuSq`, `singleInducedPriorV_ae_eq_of_marginalPosterior_eq`, `singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_ae_const`, `singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_iff`, `singleInducedPriorV_eq_of_continuousOn_marginalPosterior_eq`, `singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_iff_of_continuousOn` |
| Section 3.2 (Figures 3, 4) & Appendix B (Figures 7, 10) | Probability density normalizations ($\int = 1$ for `singleInducedPriorVNormalized` and `singleInducedPriorA0` vs. unnormalized $\sigma_0^2/(2n_0)$ scaling), normalized Theorem 2.1 uniqueness, and Beta / Inverse-Gamma instantiations & moments (Figures 3, 4, 7, 10) | `Papers/arxiv_2404_02453/SinglePriors.lean`: `integral_betaPDFReal_Ioo_eq_one`, `integral_inverseGammaPDFReal_Ioi_eq_one`, `singleInducedPriorVNormalized`, `integral_singleInducedPriorVNormalized_eq_one`, `integral_singleInducedPriorV`, `singleInducedPriorV_eq_normalized_of_marginalPosterior_eq`, `singleInducedPriorVFromBeta`, `singleInducedPriorVNormalizedFromBeta`, `singleInducedPriorV_fig5_integral_eq`, `singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_beta`, `singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_normalized_beta`, `singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_fig5`, `singleInducedPriorVFromBeta_figures_pos`, `fig7_beta_mean_half_and_ig_pos`, `singleInducedPriorA0`, `singleInducedPriorA0FromIG`, `integral_singleInducedPriorA0FromIG_eq_one`, `singleNPPMarginalPosterior_eq_singleBHMMarginalPosterior_of_ig`, `singleInducedPriorA0FromIG_fig2_pos` |
| Section 2.2, Eq. (3) & Eq. (4) | Multiple-dataset BHM, iNPP, and ANPP carriers, `bnppAdmissibleDomain K`, $K = 1$ iNPP reduction, Appendix A.2 intermediate quantities, and conditional variance/mean/factor matching | `Papers/arxiv_2404_02453/MultipleDatasets.lean`: `bnppAdmissibleDomain`, `multiHistDiscountedLikelihood`, `multiNPPNormalizingConst`, `iNPPJointPosteriorKernel`, `iNPPMarginalPosteriorKernel`, `iNPPMarginalPosterior`, `iNPPMarginalPosterior_fin_one_eq_single`, `bnppJointPosteriorKernel`, `bnppMarginalPosteriorKernel`, `bnppMarginalPosterior`, `multiBHMJointKernel`, `multiBHMThetaMuVKernel`, `multiBHMThetaVKernel`, `multiBHMMarginalPosteriorKernel`, `multiBHMMarginalPosterior`, `multiBHMPostVar_eq_multiNPPPostVar`, `multiBHMPostMean_eq_multiNPPPostMean`, `multiBHMCondPosterior_eq_multiNPPCondPosterior`, `multiBHMCondPosteriorFactor_eq_multiNPPCondPosteriorFactor` |
| Appendix A.2 | Closed-form $c(a_0)$, ANPP joint factorization, uniform normalized likelihood bound, $\mathbb{R}^K$ and $\mathbb{R}$ Gaussian marginalizations, derivative & sign discrepancy of $f(v)$, and bijection onto `bnppAdmissibleDomain K` | `Papers/arxiv_2404_02453/MultiMarginalization.lean`: `multiNPPNormalizingConst_eq`, `bnppJointPosteriorKernel_at_multiDatasetDiscount_eq`, `bnppJointPosteriorKernel_at_multiEffectiveDiscount_eq`, `multiHistNormalizedLikelihood_eq_normalDensity`, `multiHistNormalizedLikelihood_le`, `multiBHMThetaMuVKernel_eq`, `multiBHMThetaVKernel_eq`, `hasDerivAt_multiDiscountMap`, `abs_deriv_multiDiscountMap`, `multiDiscountDeriv_printed_sign_discrepancy`, `strictAntiOn_multiDiscountMap`, `multiDiscountMap_mem_bnppAdmissibleDomain`, `image_multiDiscountMap_Ioi`, `multiDiscountMap_bijOn`, `integral_image_multiDiscountMap_eq` |
| Section 2.2, Theorem 2.2 | Inverse $f^{-1}$, ANPP discounting transform $h_k(a_0)$, induced BHM prior `multiInducedPriorV`, $L^1$ integrability and $\int_{\mathbb{R}} = 1$ for iNPP / ANPP / BHM, and Theorem 2.2 posterior equivalence | `Papers/arxiv_2404_02453/Theorem22.lean`: `multiDiscountMapInv`, `multiDiscountMapInv_bijOn`, `multiDiscountMap_not_mem_Ioc`, `multiBNPPDiscountTransform`, `multiBNPPDiscountTransform_mem_Ioo`, `multiQ_pos`, `multiR_pos`, `multiInducedPriorV`, `multiInducedPriorV_spec`, `integrable_iNPPMarginalPosteriorKernel`, `integral_iNPPMarginalPosterior_eq_one`, `integrable_bnppMarginalPosteriorKernel`, `integral_bnppMarginalPosterior_eq_one`, `bnppMarginalPosteriorKernel_eq_Ioo_of_support`, `multiBNPPBHMPropConst`, `multiBNPP_BHM_thetaV_kernel_eq`, `bnppMarginalPosteriorKernel_eq_mul_multiBHMMarginalPosteriorKernel`, `bnppMarginalPosterior_eq_multiBHMMarginalPosterior`, `multiBNPP_BHM_marginalPosterior_eq`, `integrable_multiBHMMarginalPosteriorKernel`, `integral_multiBHMMarginalPosterior_eq_one` |
| Sections 3.1, 4 & Appendix B (Figures 1, 2, 8, 9) | $K = 1$ reduction from Theorem 2.2 to Theorem 2.1, Section 3.1 borrowing monotonicity & Figs 1/2/9, Section 4 PLUTO / BLISS-52 / BLISS-76 log-odds-ratio normal approximation, and Figure 8 benchmark | `Papers/arxiv_2404_02453/Applications.lean`: `multiEffectiveDiscount_fin_one_eq_singleDiscountMap`, `multiBHMMarginalPosterior_fin_one_eq_single`, `bnppMarginalPosterior_fin_one_eq_single`, `multiInducedPriorV_fin_one_eq`, `multiBNPPDiscountTransform_strictMono_ratio`, `multiBNPPDiscountTransform_strictAnti_sampleSize`, `strictAntiOn_multiEffectiveDiscount`, `strictMonoOn_multiBNPPDiscountTransform`, `simSection32_borrowing_and_posterior`, `logit`, `sigmoid_logit`, `logit_sigmoid`, `logOddsRatio`, `logOddsRatioAsympVar`, `pediatricLupus_bliss52_bnpp_weight_gt_bliss76`, `pediatricLupusNormalApprox_BNPP_BHM_eq`, `pediatricLupusNormalApprox_uniform_logOdds`, `fig6InducedPriorV_pos`, `fig6_multiBNPP_BHM_marginalPosterior_eq`, `fig6_concrete_benchmark_eq` |
