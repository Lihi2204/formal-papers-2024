# Information-Geometric Barycenters for Bayesian Federated Learning

Lean 4 formalization of the mathematical theory in **arXiv:2412.11646v1** (*Information-Geometric Barycenters for Bayesian Federated Learning*, by Nour Jamoussi, Giuseppe Serra, Photios A. Stavrou, and Marios Kountouris).

## Source & Attribution

- **Title**: *Information-Geometric Barycenters for Bayesian Federated Learning*
- **Author(s)**: Nour Jamoussi, Giuseppe Serra, Photios A. Stavrou, Marios Kountouris
- **Copyright**: Copyright © 2025 Nour Jamoussi, Giuseppe Serra, Photios A. Stavrou, Marios Kountouris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.11646 (`arXiv:2412.11646v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, assumptions, algorithmic recurrences, remarks, and theorems in Sections 2–3 of `arXiv:2412.11646v1`—along with the statistical aggregation baselines (`EAA`, `GAA`, `AALV`) introduced in Section 4—are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Experimental neural-network training curves and dataset accuracy/NLL/ECE tables in Section 4 (FashionMNIST, SVHN, CIFAR-10) are empirical benchmarks and are not formalized.

## Module Overview

- [`Papers/arxiv_2412_11646.lean`](Papers/arxiv_2412_11646/): Root umbrella importing all formalization modules.
- [`Defs.lean`](Papers/arxiv_2412_11646/Defs.lean): Mean-field Gaussian parameter space (`MeanFieldGaussianParams`), canonical product and multivariate Gaussian measures, simplex weights (`SimplexWeights`), variational negative ELBO (`negativeELBO`), $D$-barycenter optimality (`IsDivergenceBarycenter`), closed-form reverse-KL (`rklBarycenter`) and squared 2-Wasserstein (`w2Barycenter`) barycenters, baseline aggregation rules (`eaaAggregate`, `gaaAggregate`, `aalvAggregate`), `BA-BFL` and `FedAvg` iterations, and coordinate reparameterizations (`fRKL`, `fRKLInv`, `fW2`, `fW2Inv`).
- [`AlphaDivergence.lean`](Papers/arxiv_2412_11646/AlphaDivergence.lean): $\alpha$-divergence barycenter density formula, pointwise $\alpha \to 0$ limit recovering the weighted geometric mean, non-Gaussianity of $\alpha$-barycenters for $\alpha \ne 0$ (Remark 1), and closure of mean-field Gaussians under weighted products coinciding with `rklBarycenter`.
- [`RKLBarycenter.lean`](Papers/arxiv_2412_11646/RKLBarycenter.lean): Closed-form Kullback–Leibler divergence on mean-field product Gaussians, negative ELBO variational equivalence, Bregman/Pythagorean projection identity, and global optimality and uniqueness of `rklBarycenter`.
- [`WassersteinBarycenter.lean`](Papers/arxiv_2412_11646/WassersteinBarycenter.lean): Closed-form squared 2-Wasserstein distance on diagonal multivariate Gaussians, variance–bias decomposition, and global optimality and uniqueness of `w2Barycenter`.
- [`HybridLimitAndBaselines.lean`](Papers/arxiv_2412_11646/HybridLimitAndBaselines.lean): Hybrid Bayesian Deep Learning (HBDL) zero-variance deterministic layer limit with weak convergence to the Dirac mass of the weighted arithmetic mean, plus exact mean and variance comparisons across `RKLB`, `WB`, `EAA`, `GAA`, and `AALV`.
- [`Convergence.lean`](Papers/arxiv_2412_11646/Convergence.lean): Bijective coordinate linearization and conjugacy between `BA-BFL` (under `RKLB` and `WB`) and weighted `FedAvg` (Theorem 3.1), transferring non-convex stationarity convergence bounds across full and partial client participation.

## Formalization Notes

- **GAA variance subscript typo (Section 4):** In Section 4 of `arXiv:2412.11646v1`, the displayed formula for Gaussian Arithmetic Aggregation (GAA) contains a typographical subscript on the left-hand side, writing $\sigma^2_{\mathrm{EAA}} = \sum_{k=1}^N w_k^2 \sigma_k^2$ in place of $\sigma^2_{\mathrm{GAA}}$. `gaaAggregate` formalizes the intended GAA variance $\sigma^2_{\mathrm{GAA}} = \sum_{k=1}^N w_k^2 \sigma_k^2$.
- **Pointwise unnormalized $\alpha \to 0$ limit (Eqs. (5)–(6)):** Both the unnormalized and normalized $\alpha$-barycenter and reverse-KL barycenter densities are defined (`alphaBarycenterUnnorm`, `alphaBarycenterDensity`, `rklBarycenterDensityUnnorm`, `rklBarycenterDensity`). Matching the derivation in Section 3, the $\alpha \to 0$ limit is proved pointwise for the unnormalized densities (`tendsto_alphaBarycenterUnnorm_zero`, `tendsto_alphaBarycenterUnnorm_apply_zero`), establishing $\left(\sum_{k=1}^N w_k p_k(x)^\alpha\right)^{1/\alpha} \to \prod_{k=1}^N p_k(x)^{w_k}$ for positive densities without passing the limit through the normalizing integral.
- **Constructive 2-point witness for Remark 1:** Remark 1 notes that for $\alpha \neq 0$ the $\alpha$-barycenter of Gaussian distributions is not Gaussian in general, whereas the reverse-KL barycenter ($\alpha \to 0$) remains Gaussian. The formalization proves the power-sum relation (`alphaBarycenterDensity_rpow`), constructively establishes non-Gaussianity for every $\alpha \neq 0$ via the equal-weight barycenter of $\mathcal{N}(-1, 1)$ and $\mathcal{N}(1, 1)$ (`not_isGaussian_alphaBarycenter_two_point`), and proves general Gaussian closure for weighted geometric products coinciding with `rklBarycenter` (`exists_pos_weighted_prod_pdfReal_eq_rklBarycenter`, `rklBarycenterDensity_gaussian_volume_eq`).
- **Explicit conjugacy and smoothness hypotheses in Theorem 3.1:** Theorem 3.1 identifies `BA-BFL` under `RKLB` or `WB` aggregation with weighted `FedAvg` via the coordinate bijections $F_{\mathrm{RKL}}$ and $F_{W_2^2}$ onto the open convex cone $\hat{\Psi} = \mathbb{R}^\iota \times (0, \infty)^\iota$. The formalization states explicitly the conjugacy hypothesis between local updates on $\Psi$ and reparameterized updates on $\hat{\Psi}$ (`babflIterate_conjugate_fedAvgIterate`, `babflPartialIterate_conjugate_fedAvgPartialIterate`), along with global $L$-smoothness and descent-alignment hypotheses on the ambient Euclidean space (`fedAvg_nonconvex_stationarity`, `babfl_rkl_nonconvex_stationarity`, `babfl_w2_nonconvex_stationarity`), accompanied by a concrete non-vacuous witness (`babfl_convergence_nonvacuous_witness`).
