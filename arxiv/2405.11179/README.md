# Accelerating Multilevel Markov Chain Monte Carlo Using Machine Learning Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sohail Reddy and Hillary Fairbanks,
*Accelerating Multilevel Markov Chain Monte Carlo Using Machine Learning Models*
(`arXiv:2405.11179v1`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Section 2.2 (lines 648–651), Algorithm 2 (lines 718–722), and Lemma 1
  (lines 731–736) in `arXiv:2405.11179v1` (`main.tex`)**:
  - *Statement in source*: Line 649 defines the multilevel preconditioned Crank–Nicolson (pCN)
    proposal on level $\ell$ as
    $$\vec{\zeta}_\ell^P := \sqrt{1 - \beta^2}\,\vec{\zeta}_\ell^C + \beta\,\widetilde{\zeta}_\ell,$$
    where $\widetilde{\zeta}_\ell$ is the conditioned fine-level source vector
    $\Pi^T \vec{\zeta}_{\ell-1}^\star + (I - \Pi^T P^T)\,\vec{\zeta}_\ell$ from Equation (7).
    Algorithm 2 (lines 718–722) generates $\vec{\zeta}_\ell^\star$ from $\vec{\zeta}_\ell^C$ via
    the (filtered) coarse-level Metropolis–Hastings transition, forms $\widetilde{\zeta}_L$ from
    Equation (7) using $\vec{\zeta}_\ell^\star$, draws $\vec{\zeta}_L^P \sim q(\vec{\zeta}_L \mid
    \vec{\zeta}_L^C, \widetilde{\zeta}_L)$, and accepts or rejects with multilevel ratio
    $$\alpha_{ML} = \min\!\left\{1,\;
      \frac{\mathcal{L}_L(\vec{y}_{\mathrm{obs}} \mid \vec{\zeta}_L^P)\,
            \mathcal{L}_\ell(\vec{y}_{\mathrm{obs}} \mid \vec{\zeta}_\ell^C)}
           {\mathcal{L}_L(\vec{y}_{\mathrm{obs}} \mid \vec{\zeta}_L^C)\,
            \mathcal{L}_\ell(\vec{y}_{\mathrm{obs}} \mid \vec{\zeta}_\ell^\star)}\right\}.$$
    Lemma 1 (lines 731–736, citing Lykkegaard et al., *SIAM J. Uncertain. Quantif.* 11(1):1–30,
    2023, Lemma 2.5) asserts that Algorithm 2 with coarse sampling of $\pi_\ell$ by Algorithm 1 is
    in detailed balance with $\pi_L$.
  - *Discrepancy*: Applying $\sqrt{1 - \beta^2}\,\vec{\zeta}_L^C + \beta\,\widetilde{\zeta}_L$ to
    the entire conditioned vector $\widetilde{\zeta}_L$ (rather than solely to its orthogonal fine
    complement $(I - \Pi^T P^T)\,\vec{\zeta}_L$) scales the coarse-mode component as well, giving
    $P^T \vec{\zeta}_L^P = \sqrt{1 - \beta^2}\,P^T \vec{\zeta}_L^C + \beta\,\vec{\zeta}_\ell^\star
    \neq \vec{\zeta}_\ell^\star$ whenever $|\beta| < 1$ and $\vec{\zeta}_\ell^\star \neq
    P^T \vec{\zeta}_L^C$. Consequently, the coarse likelihood factor
    $\mathcal{L}_\ell(\vec{y}_{\mathrm{obs}} \mid \vec{\zeta}_\ell^\star)$ in $\alpha_{ML}$ does not
    match $\mathcal{L}_\ell(\vec{y}_{\mathrm{obs}} \mid P^T \vec{\zeta}_L^P)$, and even the Gaussian
    prior marginal on the coarse subspace is distorted from variance $W_\ell$ to variance
    $(\sqrt{1 - \beta^2} + \beta)^2 W_\ell$ when $\vec{\zeta}_\ell^\star = \vec{\zeta}_\ell^C$.
    In `Papers/arxiv_2405_11179/HierarchyConsistency.lean`, `literalMLDAProposalKernel` and
    `literalMLDAKernel` formalize this literal full-vector update, and
    `not_isReversible_literalMLDA_twoLevel_witness` proves on the two-level 1D finite-element
    hierarchy (`coarseMass1D` on `Fin 2`, `fineMass1D` on `Fin 4`, `prolongation1D`) with nontrivial
    Gaussian-observation likelihoods ($y_{\mathrm{obs}} = 1$, $\sigma_\eta = 1$, $\widehat{F}_0 \neq
    F_0$), irreducible filtered coarse pCN kernel ($\beta_c = 1$, reversible for $\pi_\ell$), and
    fine pCN parameter $\beta_f = 1 / 2$ that `literalMLDAKernel` is neither reversible nor
    invariant with respect to $\pi_L$.
  - *Resolution in Lean*: Matching Lemma 2.5 of Lykkegaard et al. (2023) cited in the proof of
    Lemma 1, `mldaProposalKernel` and `mldaKernel` in
    `Papers/arxiv_2405_11179/MultilevelMCMC.lean` apply the centered pCN update exclusively to the
    $W_L^{-1}$-orthogonal fine-level complement while setting the coarse lift directly from
    $\vec{\zeta}_\ell^\star$, so that $P^T \vec{\zeta}_L^P = \vec{\zeta}_\ell^\star$
    (`map_conditionedSourceTerm_pcn_eq_mldaProposalKernel`). Under this standard complement-only
    MLDA proposal, Lemma 1 holds unconditionally for Gaussian observation likelihoods with
    $\sigma_\eta > 0$ (`isReversible_mldaKernel_filteredPCN_gaussianObs` and
    `filteredMLDA_twoLevel_witness`).

## Source & Attribution

- **Title**: *Accelerating Multilevel Markov Chain Monte Carlo Using Machine Learning Models*
- **Author(s)**: Sohail Reddy, Hillary Fairbanks
- **Copyright**: Copyright © 2024 Sohail Reddy, Hillary Fairbanks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11179 (`arXiv:2405.11179v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, variational problem, algorithm, proposition, lemma, remark, and
derivation compiled in `main.tex` (`arXiv:2405.11179v1`) is
formalized inside `namespace Papers.arxiv_2405_11179` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Section 4 reports empirical runtime and accuracy experiments
computed with MFEM, ParELAGMC, hypre, and TensorFlow (wall-clock speedups, training losses, empirical
IACT tables, and density/autocorrelation plots); those experimental benchmarks are empirical rather
than formal mathematical theorems, while the underlying four-level hexahedral element counts,
Gaussian observation likelihood, and two-level/four-level hierarchy witnesses are formalized.

## Module Map

- [Papers/arxiv_2405_11179.lean](Papers/arxiv_2405_11179/): top-level re-export of all six
  paper modules.
- [HierarchicalGRF.lean](Papers/arxiv_2405_11179/HierarchicalGRF.lean): Section 2.1 — Whittle–Matérn SPDE scaling, unit
  marginal variance spectral integral, exponential covariance kernel, generalized $L^2$ white noise,
  weak mixed reaction-diffusion SPDE (`Problem 1`) via Lax–Milgram, discrete saddle-point sampler,
  and hierarchical conditioned white-noise and source-term decompositions.
- [DarcyFlow.lean](Papers/arxiv_2405_11179/DarcyFlow.lean): Section 3 & Section 4.1 — log-normal permeability, strong-form
  Darcy BVP on finite-dimensional domains (with open-unit-square channel-flow witness), boundary
  mass-flux QoI, weak mixed Darcy variational formulation (`Problem 2`) via Brezzi saddle-point
  well-posedness, discrete Schur-complement saddle-point system, multilevel forward map composition,
  Gaussian observation likelihood, structured hexahedral mesh counts, and concrete mixed Darcy
  witness.
- [EffectiveSampleAllocation.lean](Papers/arxiv_2405_11179/EffectiveSampleAllocation.lean): Section 2.2 & Appendix A —
  multilevel posterior expectation telescoping, coupled two-level difference estimators, empirical
  autocorrelation and integrated autocorrelation time (IACT), effective subsampling cost, KKT
  optimal sample allocation and constrained global optimality, and four-level hierarchy witness.
- [FilteredMCMC.lean](Papers/arxiv_2405_11179/FilteredMCMC.lean): Section 2.2 — centered preconditioned Crank–Nicolson
  (pCN) proposal symmetry, two-stage surrogate-filtered Metropolis–Hastings kernel, detailed balance
  and stationarity under general and Gaussian observation likelihoods, normalization-constant
  invariance, surrogate convergence limit, filter idempotence, and Stage-2 vs. Stage-1 acceptance
  dominance.
- [MultilevelMCMC.lean](Papers/arxiv_2405_11179/MultilevelMCMC.lean): Section 2.2 — hierarchical coarse-mode /
  fine-complement Gaussian product factorization, MLDA proposal and transition kernels, reversibility
  of kernel powers, and coupled MLDA detailed balance and stationarity with filtered coarse
  sampling (`Lemma 1`).
- [HierarchyConsistency.lean](Papers/arxiv_2405_11179/HierarchyConsistency.lean): Section 2.2 (`Remark 3`) — shared
  stationarity across filtered and reference PDE-only hierarchies, total-variation ergodicity
  uniqueness, unfiltered surrogate non-invariance counterexample, literal full-vector pCN MLDA
  counterexample (`not_isReversible_literalMLDA_twoLevel_witness`), and joint two-level hierarchy
  witness (`filteredMLDA_twoLevel_witness`).
