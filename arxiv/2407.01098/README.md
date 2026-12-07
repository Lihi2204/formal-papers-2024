# Straggler-Tolerant Stationary Methods for Linear Systems (`arXiv:2407.01098`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor presentation discrepancies identified in the compiled LaTeX source `paper.tex` (`arXiv:2407.01098`, staged alongside `ex_shared.tex`) during formalization, together with constructive counterexamples verified in Lean.

### 1. Extra Scalar Factor $\omega$ in the Classical Richardson Expansion (`Section 3.2`, line 457)

- **Source location**: `paper.tex`, line 457.
- **Note**: Line 457 writes the expanded classical Richardson iterate as
  $$z_m = (I - \omega A)^m z_0 + \omega \left[(I - \omega A)^{m-1} + \cdots + \omega(I - \omega A) + I\right] v,$$
  with an extra factor of $\omega$ before the degree-$1$ term $(I - \omega A)$ inside the bracket. From the recurrence $z_i = (I - \omega A)z_{i-1} + \omega v$, the exact $m = 2$ expansion is $z_2 = (I - \omega A)^2 z_0 + \omega [(I - \omega A) + I] v$, matching the rest of the paper's proof (`\label{thm1}`, lines 492–494 and 505–506) without the inner $\omega$.
- **Counterexample and formalization**: Proved in [`lem2_display_extra_omega_counterexample`](Papers/arxiv_2407_01098/Richardson.lean) on the non-scalar $2 \times 2$ SPD matrix $A = \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$ at its optimal Richardson parameter $\omega = \omega_{\mathrm{CR}} = 1/2$, with $z_0 = 0$ and $v = (1, 0)^{\top}$, where the second component of the exact iterate $z_2$ is $1/4$ while the formula on line 457 yields $1/8$. The corrected identity for all $m \in \mathbb{N}$ is proved in [`classicalRichardsonIter_eq_pow_add_sum`](Papers/arxiv_2407_01098/Richardson.lean).

### 2. Product Index Order in the Proof of Chebyshev Block Unbiasedness (`Section 4`, line 789)

- **Source location**: `paper.tex`, line 789 (proof of `\label{thm2}`).
- **Note**: In `\label{cheb2}`, the $2 \times 2$ straggler-tolerant Chebyshev block recurrence is $\widehat{d}_m = \widehat{C}_m \widehat{d}_{m-1} + b$, so unrolling from $0$ to $m$ applies $\widehat{C}_1, \dots, \widehat{C}_m$ from right to left ($\widehat{C}_m \cdots \widehat{C}_1 \widehat{d}_0$). In the proof of `\label{thm2}`, line 789 expands $\prod_{i=j}^m \widehat{C}_i$ in the opposite (non-commuting) left-to-right order $\widehat{C}_j \cdots \widehat{C}_m$. Because the factors are independent with identical expectation $\mathbb{E}[\widehat{C}_i] = C$, their expectations agree in both orders, so the theorem statement $\mathbb{E}[\widehat{d}_m] = d_m$ remains valid.
- **Counterexample and formalization**: Proved in [`stragglerChebyshevBlockIter_two_ne_leftToRight_fin_two`](Papers/arxiv_2407_01098/Chebyshev.lean) on $A = \mathrm{diag}(1, 2)$ ($\alpha = 1, \beta = 2$, $v = 0$, $d_0 = (e_1, 0)^{\top}$) with subsets $U_0 = \{0\}$ and $U_1 = \{1\}$, where $\widehat{C}_1 \widehat{C}_0 d_0$ and $\widehat{C}_0 \widehat{C}_1 d_0$ differ in their lower-left coordinate (`1 + η - \widehat{\nu}` vs. `1 + η`). The exact right-to-left expansion via `revProd` is proved in [`stragglerChebyshevBlockIter_eq_revProd_add_sum`](Papers/arxiv_2407_01098/Chebyshev.lean).

## Source & Attribution

- **Title**: *Straggler-Tolerant Stationary Methods for Linear Systems* (preprint title in `paper.tex`: *Randomized linear solvers for computational architectures with straggling workers*)
- **Author(s)**: Vassilis Kalantzis, Yuanzhe Xi, Lior Horesh, Yousef Saad
- **Copyright**: Copyright © 2025 Vassilis Kalantzis, Yuanzhe Xi, Lior Horesh, Yousef Saad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.01098 (`arXiv:2407.01098v2`, version); DOI: https://doi.org/10.1137/24m1673346; *SIAM Journal on Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, algebraic identities, expectation theorems, covariance decompositions, and spectral convergence results in `paper.tex` (`arXiv:2407.01098`, Sections 2–4) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms, building on `PaperLib.NumericalAnalysis.LinearAlgebra.Splitting` (`Matrix.richardsonStep`, `Matrix.l2CondNumber`, SPD norm bounds, and spectral-radius convergence), `PaperLib.Probability.LinearQuadraticGaussian.Basic` (`ProbabilityTheory.vecCov`, `ProbabilityTheory.vecCrossCov`), and `TauCeti` matrix/probability infrastructure (`TauCeti.Analysis.Matrix.{L2OpNorm,MeasurableSpace,Spectrum}`, `TauCeti.LinearAlgebra.Eigenspace.Matrix`, and `TauCeti.Probability.Independence.{DisjointBlocks,InfinitePi}`).

- **Partial Matrix-Vector Product Model (`Section 2`, `def:one`, `eq:mvm0`, `cartoon1`, `cartoon2`)**: diagonal row-selection matrices $D_U = \sum_{i \in U} e_i e_i^{\top}$, entrywise partial products $A \times_U f = D_U A f$, concrete $N = 4$ controller-worker illustrations, and the conditional-uniform row-subset sampling predicate `IsCondUniformSubset` together with canonical finite-support PMF (`uniformSubsetPairPMF`) and i.i.d. `Measure.infinitePi` realizations.
- **Richardson Iteration with Straggling Workers (`Section 3`, `eq:ric0`, `eq:ric1`, `eq:ric2`, `alg:richardson`, `lem1`, `pro121`, `lem2`, `thm1`, `myrem`, `cor10`)**: classical Richardson error formula and optimal SPD contraction $1 - 2 / (1 + \kappa_2(A))$, rank deficiency and unit-eigenvalue multiplicity of $I - \widehat{\omega} D_U A$ for $|U| < N$, consecutive identical-subset probability $\binom{N}{t}^{-m}$, Law of Total Expectation computation $\mathbb{E}[E_{\mathcal{T}}] = \frac{N - \mathbb{E}[T]}{N} \widehat{\omega} A$, unbiased iteration-matrix scaling $\widehat{\omega} = \frac{N}{\mathbb{E}[T]} \omega$, unrolled expansions, finite-step unbiasedness $\mathbb{E}[\widehat{z}_m] = z_m$, unscaled asymptotic bias under $\widehat{\omega} = \omega$, and convergence $\lim_{m \to \infty} \mathbb{E}[\widehat{z}_m] = z$ when $A z = v$ and $\rho(I - \omega A) < 1$.
- **Iteration-Count Effects & Covariance Structure (`Section 3.3`, `eq:variance`, `eq:meanconverge`, `eq:convdecomp`, `eq:covv`)**: closed-form finite Neumann-series mean for $\widehat{z}_0 = \omega v$, limits $\mathbb{E}[F_m] \to (\omega A)^{-1} - I$ and $\mathbb{E}[\widehat{z}_m]\mathbb{E}[\widehat{z}_m]^{\top} \to A^{-1} v v^{\top} A^{-\top}$, four-term decomposition of $\mathbb{E}[\widehat{z}_m \widehat{z}_m^{\top}]$, double-sum $E_{jk}$ cross-covariance decomposition, and asymptotic vanishing of the deterministic rank-one term for fixed $j, k$.
- **Straggler-Tolerant Chebyshev Semi-Iterative Method (`Section 4`, `sec:cheby`, `eq:coeffs`, `eq:cheb`, `cheb3`, `cheb1`, `eq:randomcheb`, `cheb2`, `thm2`)**: fixed Chebyshev parameters $(\delta, \rho, \eta, \nu)$ on $[\alpha, \beta] \subset (0, \infty)$, second-order and $2 \times 2$ block companion recurrences, non-symmetry of $C$ and $\widehat{C}_m$, block unbiasedness $\mathbb{E}[\widehat{d}_m] = d_m$, strict spectral contraction $\rho(C) < 1$ for SPD matrices with spectrum in $[\alpha, \beta]$, global convergence $\lim_{m \to \infty} \mathbb{E}[\widehat{d}_m] = (A^{-1} v, A^{-1} v)$, and a concrete non-scalar $2 \times 2$ SPD + i.i.d. `Measure.infinitePi` joint non-vacuity witness (`joint_straggler_stationary_witness_fin_two`).

*(Section 5 reports Matlab numerical experiments and benchmark MSE/variance plots in `Figs. 3–9` rather than formal mathematical theorems; Section 2's informal comparison to asynchronous fixed-point iterations in Eq. `eq:mvm1` and Section 5's 3D Poisson finite-difference benchmark setup in Eq. `eq:Dir` are descriptive/experimental context rather than theorem statements.)*

## Module Map

- [`Papers/arxiv_2407_01098.lean`](Papers/arxiv_2407_01098/) — Top-level umbrella module re-exporting the formalization.
- [`Papers/arxiv_2407_01098/Defs.lean`](Papers/arxiv_2407_01098/Defs.lean) — Deterministic partial matrix-vector operators, combinatorial sum, rank/eigenvalue properties, recurrences, and real spectral-radius bridges.
- [`Papers/arxiv_2407_01098/SamplingModel.lean`](Papers/arxiv_2407_01098/SamplingModel.lean) — Matrix Bochner integration helpers, `IsCondUniformSubset`, consecutive-sample collision probabilities, `lem1`, and `pro121`.
- [`Papers/arxiv_2407_01098/SamplingRealizations.lean`](Papers/arxiv_2407_01098/SamplingRealizations.lean) — Canonical `uniformSubsetPairPMF` and `Measure.infinitePi` probability-space realizations and independent matrix-product expectation factorization.
- [`Papers/arxiv_2407_01098/Richardson.lean`](Papers/arxiv_2407_01098/Richardson.lean) — Classical Richardson convergence, fixed-point mismatch, `lem2` (+ stray-$\omega$ counterexample), `thm1`, `myrem`, and `cor10`.
- [`Papers/arxiv_2407_01098/RichardsonCovariance.lean`](Papers/arxiv_2407_01098/RichardsonCovariance.lean) — Section 3.3 mean/Neumann formulas, `ProbabilityTheory.vecCov`/`vecCrossCov` covariance decomposition, four-term second moment, and $E_{jk}$ cross-covariance analysis.
- [`Papers/arxiv_2407_01098/Chebyshev.lean`](Papers/arxiv_2407_01098/Chebyshev.lean) — Chebyshev parameters, second-order and $2 \times 2$ block recurrences, non-symmetry, `thm2` unbiasedness, and left-to-right product counterexample.
- [`Papers/arxiv_2407_01098/ChebyshevConvergence.lean`](Papers/arxiv_2407_01098/ChebyshevConvergence.lean) — Spectral contraction $\rho(C) < 1$, asymptotic expectation convergence, and the concrete `Fin 2` joint non-vacuity witness.
- `## Formalization Notes` — Statement discrepancies and constructive counterexamples for `arXiv:2407.01098`.
