# Partition Function Approach to Non-Gaussian Likelihoods (`arXiv:2411.13625v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the statistical-mechanics and information-theoretic framework for Bayesian
inference developed by Rebecca Maria Kuntz, Heinrich von Campe, Tobias Röspel, Maximilian Philipp
Herzog, and Björn Malte Schäfer.

## Formalization Notes

The notes below record four algebraic discrepancies and one normalization adjustment identified in
the compiled LaTeX source (`partition_info_new.tex`) of Rebecca Maria Kuntz, Heinrich von Campe,
Tobias Röspel, Maximilian Philipp Herzog, and Björn Malte Schäfer, *Partition function approach to
non-Gaussian likelihoods: information theory and state variables for Bayesian inference*
(`arXiv:2411.13625v2`), together with their corrected identities and formal counterexamples in
[`CosmologyApplication.lean`](Papers/arxiv_2411_13625/CosmologyApplication.lean).

---

### 1. Missing Factor of $1/2$ in the $\lambda$-Derivative of Tempered Entropy (Eq. 15)

- **Source location**: `partition_info_new.tex`, Section 2, Eq. (15) (line 232).
- **Source statement**: With the tempered partition function defined in Eq. (14) as
  $$Z_\lambda[T] = \int \mathrm{d}\mu(\theta)\, \exp\!\left(-\frac{\lambda\, \chi^2(\theta)/2 + \varphi(\theta)}{T}\right),$$
  the source writes the $\lambda$-derivative of the unit-temperature entropy $S_\lambda(1)$ as
  $$\partial_\lambda S_\lambda(1) = -\lambda\,\mathrm{Var}(\chi^2) - \mathrm{Cov}(\chi^2, \varphi).$$
- **Correction**: Because $\lambda$ multiplies $\chi^2(\theta)/2$ rather than $\chi^2(\theta)$ in
  Eq. (14), differentiating with respect to $\lambda$ brings down $-\chi^2(\theta)/2$, yielding
  $$\partial_\lambda S_\lambda(1) = -\frac{\lambda}{4}\,\mathrm{Var}(\chi^2) - \frac{1}{2}\,\mathrm{Cov}(\chi^2, \varphi).$$
- **Formalization & counterexample**: Proved in corrected form as
  `Papers.arxiv_2411_13625.deriv_lambdaPotentialEntropy_eq` in
  [`ParametricTransition.lean`](Papers/arxiv_2411_13625/ParametricTransition.lean); a concrete 1D Gaussian counterexample
  at $\lambda = 1$ is formalized in
  `Papers.arxiv_2411_13625.erratum_eq14_counterexample` in
  [`CosmologyApplication.lean`](Papers/arxiv_2411_13625/CosmologyApplication.lean).

---

### 2. Normalization of the Tempered KL Divergence $D_{\mathrm{KL}}[p_\lambda, \pi]$ (Eq. 17)

- **Source location**: `partition_info_new.tex`, Section 2, Eq. (17) (line 245).
- **Source statement**: For the tempered intermediate posterior
  $p_\lambda(\theta) = \mathcal{L}(y \mid \theta)^\lambda \pi(\theta) / Z_\lambda[1]$, the source
  writes
  $$\mathrm{D}_{\mathrm{KL}}[p(\theta, \lambda \mid y), \pi(\theta)] = p(y)^{-1} \int \mathrm{d}\mu(\theta)\, \mathcal{L}^\lambda \pi \ln \mathcal{L}^\lambda - \ln p(y),$$
  normalizing by the full Bayesian evidence $p(y) = Z_1[1]$ rather than $Z_\lambda[1]$.
- **Adjustment**: When $p(y) \neq 1$, normalizing by $p(y)$ causes the expression to fail to
  vanish at $\lambda = 0$ and not to match the KL divergence of the normalized density $p_\lambda$.
  Replacing $p(y)$ with $Z_\lambda[1] = \int \mathrm{d}\mu(\theta)\, \mathcal{L}(y \mid \theta)^\lambda \pi(\theta)$
  (`lambdaPartition μ L π lam 1`) restores the exact KL divergence $\mathrm{D}_{\mathrm{KL}}[p_\lambda, \pi]$
  for all $\lambda$, vanishing at $\lambda = 0$ and recovering $\mathrm{D}_{\mathrm{KL}}[p(\theta \mid y), \pi(\theta)]$ at $\lambda = 1$.
- **Formalization**: Defined as `Papers.arxiv_2411_13625.temperedKL` and identified with
  Mathlib's `InformationTheory.klDiv` in
  `Papers.arxiv_2411_13625.temperedKL_eq_toReal_klDiv` (together with `temperedKL_zero`,
  `temperedKL_one`, `tendsto_temperedKL_zero`, and `tendsto_temperedKL_one`) in
  [`JarzynskiWork.lean`](Papers/arxiv_2411_13625/JarzynskiWork.lean).

---

### 3. Duplicated $-n\eta$ Term in the Gaussian Gibbs Free Energy Relation (Eq. 34)

- **Source location**: `partition_info_new.tex`, Section 3, Eq. (34) (line 364).
- **Source statement**: For the $n$-dimensional Gaussian partition function $Z_G[T, J, n]$ with
  $G_G(T, J, n) = -\frac{nT}{2}\ln(2\pi T) - \frac{1}{2} J^\top F^{-1} J$, $U_G = \frac{nT}{2}$,
  $S_G = \frac{n}{2}(\ln(2\pi T) + 1)$, and $\eta = \frac{T}{2}\ln(2\pi T)$, the source writes
  $$G_G(T, J, n) = U_G - T S_G - \frac{1}{2} J^\top F^{-1} J - n\eta.$$
- **Correction**: Direct substitution gives $U_G - T S_G = -\frac{nT}{2}\ln(2\pi T) = -n\eta$,
  which already equals the thermal contribution in $G_G$. Subtracting an additional $-n\eta$
  double-counts $-n\eta$; the exact identity is
  $$G_G(T, J, n) = U_G - T S_G - \frac{1}{2} J^\top F^{-1} J = -n\eta - \frac{1}{2} J^\top F^{-1} J.$$
- **Formalization & counterexample**: Proved in corrected form as
  `Papers.arxiv_2411_13625.gaussianGibbsFreeEnergy_eq_internalEnergy_sub_mul_entropy` in
  [`GaussianThermodynamics.lean`](Papers/arxiv_2411_13625/GaussianThermodynamics.lean); a concrete 1D counterexample at
  $n = 1, T = 1, J = 0$ is formalized in
  `Papers.arxiv_2411_13625.erratum_eq30_counterexample` in
  [`CosmologyApplication.lean`](Papers/arxiv_2411_13625/CosmologyApplication.lean).

---

### 4. Sign of the Jackson $q$-Derivative Relation for Rényi Entropy (Eqs. 92 and 94)

- **Source location**: `partition_info_new.tex`, Section 6, Eqs. (92) and (94) (lines 626 and 634).
- **Source statement**: Defining $G(T) = -T \ln Z[T]$ and $T = T_0 / \alpha$ ($q = 1/\alpha$), the
  source expresses the Rényi entropy $S_\alpha(T_0) = \frac{1}{1-\alpha}\ln \int \mathrm{d}\mu(\theta)\, p(\theta \mid y)^\alpha$
  without a leading minus sign:
  $$S_\alpha(T_0) = \frac{G(T) - G(T_0)}{T - T_0} = (D_q G)(T_0).$$
- **Correction**: Because $G(T) = -T\ln Z[T]$ carries a minus sign relative to
  $S(T) = \partial_T (T\ln Z[T]) = -\partial_T G(T)$, evaluating the Rényi difference quotient
  gives
  $$S_\alpha(T_0) = -\frac{G(T) - G(T_0)}{T - T_0} = -(D_{1/\alpha} G)(T_0),$$
  which converges to $S_1(T_0) = -\partial_T G(T_0) = S(T_0)$ as $\alpha \to 1$.
- **Formalization & counterexample**: Proved in corrected form as
  `Papers.arxiv_2411_13625.renyiEntropyDensity_temperedPosterior_eq_neg_gibbs_slope` and
  `Papers.arxiv_2411_13625.renyiEntropyDensity_temperedPosterior_one_eq_neg_qDeriv` in
  [`RelativeEntropies.lean`](Papers/arxiv_2411_13625/RelativeEntropies.lean); a concrete 1D Gaussian counterexample at
  $T_0 = 1, \alpha = 2$ is formalized in
  `Papers.arxiv_2411_13625.erratum_eq73_eq75_counterexample` in
  [`CosmologyApplication.lean`](Papers/arxiv_2411_13625/CosmologyApplication.lean).

---

### 5. Missing Logarithm on the Evidence Term in the Posterior Gibbs Free Energy (Eq. 113)

- **Source location**: `partition_info_new.tex`, Section 8, Eq. (113) (line 765).
- **Source statement**: Starting from the posterior-anchored partition function
  $Z[T] = p(y)^{1/T} \int \mathrm{d}\mu(\theta)\, p(\theta \mid y)^{1/T}$ in Eq. (112) and
  $G[T] = -T \ln Z[T]$, the source writes
  $$G[T] = -p(y) - T \ln \int \mathrm{d}\mu(\theta)\, p(\theta \mid y)^{1/T}.$$
- **Correction**: Applying $-T\ln(\cdot)$ to the factor $p(y)^{1/T}$ yields
  $-T \ln(p(y)^{1/T}) = -\ln p(y)$ rather than $-p(y)$:
  $$G[T] = -\ln p(y) - T \ln \int \mathrm{d}\mu(\theta)\, p(\theta \mid y)^{1/T}.$$
- **Formalization & counterexample**: Proved in corrected form as
  `Papers.arxiv_2411_13625.posteriorGibbsFreeEnergy_eq` in
  [`CosmologyApplication.lean`](Papers/arxiv_2411_13625/CosmologyApplication.lean); a concrete 1D counterexample with
  $p(y) = 2$ at $T = 1$ is formalized in
  `Papers.arxiv_2411_13625.erratum_eq93_counterexample` in
  [`CosmologyApplication.lean`](Papers/arxiv_2411_13625/CosmologyApplication.lean).

## Source & Attribution

- **Title**: *Partition function approach to non-Gaussian likelihoods: information theory and state variables for Bayesian inference*
- **Author(s)**: Rebecca Maria Kuntz, Heinrich von Campe, Tobias Röspel, Maximilian Philipp Herzog, Björn Malte Schäfer
- **Copyright**: Copyright © 2025 Rebecca Maria Kuntz, Heinrich von Campe, Tobias Röspel, Maximilian Philipp Herzog, Björn Malte Schäfer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13625 (`arXiv:2411.13625v2`); DOI: https://doi.org/10.33232/001c.131858; arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Mathematical coverage**: Formalizes all mathematical constructions and analytical derivations
  across Sections 1–8 of `arXiv:2411.13625v2` (`partition_info_new.tex`),
  including Jeffreys volume invariance, exponential-family Fisher information, Bayes partition
  functions, parametric tempering and Jarzynski non-equilibrium work identities, Gaussian
  thermodynamic potentials and fluctuation-dissipation relations, reversible state transformations,
  the grand-canonical multi-sample ensemble, Kullback–Leibler and Rényi entropies via Jackson
  $q$-derivatives, effective model dimension and non-Gaussian perturbative discrepancies, and the
  flat $w$CDM Type Ia supernova cosmological likelihood application together with the Shannon
  entropy maximization bound.
- **Empirical illustrations**: The numerical MCMC and nested-sampling simulations, figures, and
  benchmark table in Section 8 are empirical illustrations outside the scope of the formal proof
  development.
- **Formalization notes**: Four algebraic discrepancies and one normalization repair in the
  compiled preprint (`arXiv:2411.13625v2`) are documented with counterexamples and corrected
  statements in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2411_13625` and are re-exported by
[`Papers/arxiv_2411_13625.lean`](Papers/arxiv_2411_13625/):

| Module | Paper Section | Summary of Contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2411_13625/Defs.lean) | Sec. 1, Sec. 3.1 (Eqs. 1–7, 35–41) | Jeffreys measure reparameterization invariance, exponential-family Fisher matrix, Bayes evidence & posterior, tilted Bayes partition function $Z[T, J]$, thermodynamic potentials $G, H, S$, and source cumulants. |
| [`ParametricTransition.lean`](Papers/arxiv_2411_13625/ParametricTransition.lean) | Sec. 2 (Eqs. 8–15) | Tempered partition function $Z_\lambda[T]$, tempered posterior $p_\lambda(\theta \mid y)$, entropy difference $\Delta S = S_1(1) - S_0(1)$, quadratic scaling, and $\lambda$-derivative of potential entropy. |
| [`JarzynskiWork.lean`](Papers/arxiv_2411_13625/JarzynskiWork.lean) | Sec. 2, Subsec. 2.1 (Eqs. 16–25) | Tempered Kullback–Leibler divergence $D_{\mathrm{KL}}(p_\lambda \,\|\, \pi)$ and its $\lambda$-derivative, Jarzynski exponential work equality $\langle e^{-W/T}\rangle = e^{-\Delta G/T}$, and localization $W = \chi^2/2$. |
| [`GaussianThermodynamics.lean`](Papers/arxiv_2411_13625/GaussianThermodynamics.lean) | Sec. 3, Subsec. 3.1 (Eqs. 26–50) | Linear-model Fisher determinant and degeneracy for $m < n$, exact Gaussian partition function $Z_G[T, J, n]$, Gibbs free energy $G_G$, enthalpy $H_G$, internal energy $U_G$, entropy $S_G$, and Euler differential identities. |
| [`GaussianFluctuations.lean`](Papers/arxiv_2411_13625/GaussianFluctuations.lean) | Subsec. 3.1 (Eqs. 51–54) | Gaussian potential expectation and variance, fluctuation-dissipation theorem $\mathrm{Var}(\Phi_J) = T^2 \partial_T H_G$, heat capacities $C_J$ and $C_V$, and a non-diagonal $2 \times 2$ Fisher witness. |
| [`ReversibleProcesses.lean`](Papers/arxiv_2411_13625/ReversibleProcesses.lean) | Sec. 4, Sec. 5 (Eqs. 55–79) | First law $\mathrm{d}H = \delta Q + \delta W$ for reversible processes (adiabatic, isothermal, isobaric, isochoric) and the grand-canonical partition function $\mathcal{Z}[T, J, z]$, potential $\Phi_G$, and Euler homogeneity. |
| [`RelativeEntropies.lean`](Papers/arxiv_2411_13625/RelativeEntropies.lean) | Sec. 6 (Eqs. 80–94) | Relative-entropy partition function $Z_{\mathrm{rel}}[T]$, recovery of $-D_{\mathrm{KL}}(p(\theta\mid y)\,\|\,\pi(\theta))$ at $T = 1$, Rényi entropy $S_\alpha(T_0)$, and Jackson $q$-derivative identity at $q = 1/\alpha$ with $\alpha \to 1$ limit. |
| [`EffectiveDimension.lean`](Papers/arxiv_2411_13625/EffectiveDimension.lean) | Sec. 7 (Eqs. 95–107) | Inverse-temperature cumulants, heat capacity $C_\beta$, effective dimension $d_{\mathrm{eff}}(\beta) = 2 C_\beta$, Gaussian value $d_{\mathrm{eff}} = n$, Wick pairing expansion, and perturbative non-Gaussian discrepancy $\Delta d_{\mathrm{eff}} = -2 \Delta C_\beta$. |
| [`CosmologyApplication.lean`](Papers/arxiv_2411_13625/CosmologyApplication.lean) | Sec. 8 (Eqs. 108–113) | Flat $w$CDM Hubble function, luminosity distance, distance modulus, Type Ia supernova log-likelihood, posterior-anchored partition function $Z[T]$ with $T \to 0^+$ and $T \to \infty$ asymptotics, Shannon entropy maximization bound, and counterexamples for `## Formalization Notes`. |

## Building

From the repository root:

```bash
lake build
```
