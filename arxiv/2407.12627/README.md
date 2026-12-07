# Entropy-Stable Model Reduction of One-Dimensional Hyperbolic Systems using Rational Quadratic Manifolds (`arXiv:2407.12627v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two mathematical discrepancies identified in the compiled LaTeX source of Klein, Sanderse, Costa, Pecnik, and Henkes, *Entropy-Stable Model Reduction of One-Dimensional Hyperbolic Systems using Rational Quadratic Manifolds* (`arXiv:2407.12627v1`), together with machine-checked counterexamples in [`Errata.lean`](Papers/arxiv_2407_12627/Errata.lean) and adjusted formulations verified under standard Lean axioms.

### 1. Inverse Entropy-Variable Formula for Compressible Euler (`sections/Experiments.tex`, lines 344–346)

- **Source statement**: For the ideal-gas compressible Euler entropy variables
  $$\bm{\eta}(\bm{u}) = \begin{bmatrix} \frac{\gamma - \sigma(\bm{u})}{\gamma - 1} - \frac{u_2^2}{2 u_1 p(\bm{u})} \\ \frac{u_2}{p(\bm{u})} \\ -\frac{u_1}{p(\bm{u})} \end{bmatrix},$$
  where $\sigma(\bm{u}) = \ln(p(\bm{u}) / u_1^\gamma)$ and $p(\bm{u}) = (u_3 - \frac{1}{2} u_2^2 / u_1)(\gamma - 1)$, lines 344–346 display the inverse formula
  $$\bm{u}_{\text{src}}(\bm{\eta}) = \exp\!\left(\frac{\gamma}{1 - \gamma} - \left[\eta_1 - \frac{1}{2}\frac{\eta_2^2}{\eta_3}\right]\right) \begin{bmatrix} (-\eta_3)^{\frac{1}{1-\gamma}} \\ -\eta_2 (-\eta_3)^{\frac{\gamma}{1-\gamma}} \\ \left(\frac{1}{2}\eta_2^2 - \frac{\eta_3}{\gamma - 1}\right)(-\eta_3)^{\frac{2\gamma - 1}{1-\gamma}} \end{bmatrix}.$$
- **Note**: Two sign discrepancies appear in $\bm{u}_{\text{src}}$:
  1. The exponential exponent uses $-\left[\eta_1 - \frac{1}{2}\frac{\eta_2^2}{\eta_3}\right]$ instead of $+\left[\eta_1 - \frac{1}{2}\frac{\eta_2^2}{\eta_3}\right]$.
  2. The momentum component uses $-\eta_2 (-\eta_3)^{\frac{\gamma}{1-\gamma}}$ instead of $+\eta_2 (-\eta_3)^{\frac{\gamma}{1-\gamma}}$.
- **Counterexample (`Errata.lean`)**: With standard ideal-gas parameters $\gamma = 7/5 > 1$ and admissible state $\bm{u} = [1, 1, 3]^T \in \text{eulerDomain}(7/5)$ (pressure $p(\bm{u}) = 1$, specific entropy $\sigma(\bm{u}) = 0$, and $\bm{\eta}(\bm{u}) = [3, 1, -1]^T$):
  - `eulerInverseSource_witness_eq`, `eulerInverseSource_ne_left_inverse`: $\bm{u}_{\text{src}}(\bm{\eta}(\bm{u})) = [e^{-7}, -e^{-7}, 3e^{-7}]^T \neq [1, 1, 3]^T$ (both the density component $e^{-7} \neq 1$ and the momentum sign $-e^{-7} < 0 < 1$ fail).
  - `eulerEntropyVar_eulerInverseSource_ne_right_inverse`: $\bm{\eta}(\bm{u}_{\text{src}}([3, 1, -1]^T)) = [-4, -1, -1]^T \neq [3, 1, -1]^T$, and in general `eulerEntropyVar_eulerInverseSource_ne` shows right inversion fails whenever $\gamma > 1$, $\eta_3 < 0$, and $\eta_2 \neq 0$.
- **Adjusted formulation (`CompressibleEuler.lean`)**: Defining `eulerInverse` with $+\left[\eta_1 - \frac{1}{2}\frac{\eta_2^2}{\eta_3}\right]$ and $+\eta_2$ restores the exact two-sided bijection between `eulerDomain γ` and $\{\bm{\eta} \in \mathbb{R}^3 \mid \eta_3 < 0\}$ for all $\gamma > 1$ (`eulerInverse_eulerEntropyVar`, `eulerEntropyVar_eulerInverse`, `injOn_eulerEntropyVar`).

### 2. Single-Point Vector Mean-Value Equality (`sections/ROM.tex`, lines 120–124)

- **Source statement**: To bound $\varepsilon_s = \|\bm{u}_r - \tilde{\bm{u}}_r\|_{\Omega_h}$, lines 120–124 write
  $$\bm{u}_r - \bm{u}(\bm{J}\bm{J}^\dagger \bm{\eta}_r) = \frac{\partial \bm{u}}{\partial \bm{\eta}}(\bm{\theta})(\bm{I} - \bm{J}\bm{J}^\dagger)\bm{\eta}_r, \qquad \theta_i \in [(\bm{u}_r)_i, (\tilde{\bm{u}}_r)_i]\ \forall i,$$
  and rewrite $\frac{\partial \bm{u}}{\partial \bm{\eta}}(\bm{\theta}) = \left(\frac{\partial^2 \bm{s}}{\partial \bm{u}^2}\right)^{-1}(\bm{\theta})$ at the same point $\bm{\theta}$.
- **Note**: For vector-valued mappings ($\mathbb{R}^m \to \mathbb{R}^m$ with $m \ge 2$), the Lagrange single-point mean-value equality fails in general: no single intermediate point $\bm{\theta}$ exists for which the Jacobian action reproduces the increment $\bm{u}(\bm{\eta}_r) - \bm{u}(\tilde{\bm{\eta}}_r)$, and additionally the coordinates of $\bm{\theta}$ as an argument of $\partial \bm{u}/\partial \bm{\eta}$ live in $\bm{\eta}$-space rather than $[(\bm{u}_r)_i, (\tilde{\bm{u}}_r)_i]$.
- **Counterexample (`Errata.lean`)**: On the 1D shallow water equations (`g = 3`, `N = 2` cells, `Δx = ![1, 1]`, `r = 1`) with full-column-rank Jacobian `J (k, i) 0 = ![![1, 5], ![2, 0]] k i` (`swWitnessJ`) and entropy variables `η_r (k, i) = ![![1, 1], ![0, 1]] k i` (`swWitnessEta`), so `η̃_r` has cell states `[1/5, 2/5]` and `[1, 0]`, `u_r` has cell states `[1/3, 0]` and `[1/2, 1/2]`, and `ũ_r` has cell states `[7/75, 14/375]` and `[1/3, 0]`:
  - `swWitness_not_exists_invHessian_uBox` / `swWitness_not_exists_invHessian_uSegment`: no `θ` in the coordinatewise `u`-box (nor on `segment ℝ ũ_r u_r`) satisfies $(\partial^2 s/\partial u^2)^{-1}(\theta)(\eta_r - \tilde{\eta}_r) = u_r - \tilde{u}_r$, since cell 0 uniquely requires $\theta_{(1,0)} = 16/375 > 14/375 = \max(0, 14/375)$.
  - `swWitness_not_exists_invJacobian_uBox` / `swWitness_not_exists_invJacobian_etaBox` / `*_uSegment` / `*_etaSegment`: no `θ` in either the `u`-box, the `η`-box, the `u`-segment, or the `η`-segment satisfies $(\partial u/\partial \eta)(\theta)(\eta_r - \tilde{\eta}_r) = u_r - \tilde{u}_r$, since cell 0 requires $\theta_{(0,0)} = 31/50 > 1/3$ and $\theta_{(1,0)} = 1/5 > 14/375$ while cell 1 requires $\theta_{(0,1)} = 9/8 \notin \{1\}$.
- **Adjusted formulation (`TangentEnrichment.lean`, `Errata.lean`)**: Using the vector-valued segment mean-value *inequality* (`norm_image_sub_le_of_norm_deriv_right_le_segment`) along $\bm{\eta}(t) = (1 - t)\bm{\eta}_r + t\tilde{\bm{\eta}}_r$ for $t \in [0, 1]$, `entropyProjError_le_segment_mvt`, `entropyProjError_le_inv_minEig_mul`, and `relEntropyProjError_le_inv_minEig_mul` prove the paper's target weighted-norm bound $\varepsilon_s \le C \|(\bm{I} - \bm{J}\bm{J}^\dagger)\bm{\eta}_r\|_{\Omega_h}$ unconditionally from any uniform supremum bound $C$ on the $\Omega_h$-induced Jacobian norm (and hence $c^{-1}$ when $\min\lambda(\partial^2 s/\partial u^2) \ge c > 0$ along the segment), verified concretely on the counterexample witness in `swWitness_weightedNorm_sub_le`.

## Source & Attribution

- **Title**: *Entropy-Stable Model Reduction of One-Dimensional Hyperbolic Systems using Rational Quadratic Manifolds*
- **Author(s)**: Robin Klein, Benjamin Sanderse, Pedro Costa, Rene Pecnik, Ruud Henkes
- **Copyright**: Copyright © 2024 Robin Klein, Benjamin Sanderse, Pedro Costa, Rene Pecnik, Ruud Henkes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.12627 (`arXiv:2407.12627v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled Source Coverage**: Formalizes all mathematical definitions, constructions, algebraic/analytic identities, stability/conservation theorems, and physical conservation-law instantiations from the compiled text of `main.tex` up to `\end{document}` (`sections/Prelims.tex`, `sections/ROM.tex`, `sections/Rational.tex`, `sections/Experiments.tex`, `sections/Conclusion.tex`; un-`\input`ed appendix files under `appendix/` and purely empirical timing/runtime tables or numerical RK4 simulation figures in `sections/Experiments.tex` are out of scope).
- **Namespace & Carriers**: Every declaration sits inside `namespace Papers.arxiv_2407_12627`, built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux`, `PaperLib.Analysis.Matrix.Cholesky`, `PaperLib.Analysis.Matrix.WeightedNorm`, `PaperLib.Analysis.Matrix.MetricEquivalence`, `PaperLib.NumericalAnalysis.LinearAlgebra.RitzProjection`, `PaperLib.Analysis.SpecialFunctions.LogarithmicMean`, `PaperLib.Analysis.CompressibleEuler.EntropyPair`).
- **Repaired Source Discrepancies**: Two formula/proof discrepancies in the compiled preprint (`Experiments.tex` lines 344–346 and `ROM.tex` lines 120–124) are recorded in `## Formalization Notes` and disproved on concrete genuine-carrier witnesses alongside their sharp amended theorems.

## Module Map

Root umbrella module: [`../arxiv-2407.12627.lean`](Papers/arxiv_2407_12627/) (`Papers.arxiv_2407_12627`).

| Module | Source Scope | Main Contents |
|:--- |:--- |:--- |
| [`FiniteVolume.lean`](Papers/arxiv_2407_12627/FiniteVolume.lean) | `sections/Prelims.tex`; `sections/Experiments.tex` lines 125–129 | Continuous entropy compatibility & gradient injectivity; periodic 1D FVM operators (`deltaBarV`, `deltaBarI`, `omegaH`, `omegaSqrt`, `omegaSqrtInv`); semi-discrete FOM entropy conservation/stability; Chan's linear ROM; `ideal_linear_projection_lower_bound`. |
| [`ManifoldROM.lean`](Papers/arxiv_2407_12627/ManifoldROM.lean) | `sections/ROM.tex` lines 1–112; `sections/Experiments.tex` lines 259–267 | Weighted pseudoinverses `omegaDagger`, `omegaPlus`; Ritz–Galerkin residual minimization (`isLeast_galerkin_residual`, `galerkin_normal_eq_iff`); nonlinear manifold ROM entropy stability & conservation; recovery of Chan's linear ROM (`manifold_rom_recovers_chan`); affine vs nonlinear entropy convexity. |
| [`TangentEnrichment.lean`](Papers/arxiv_2407_12627/TangentEnrichment.lean) | `sections/ROM.tex` lines 113–175; `sections/Experiments.tex` lines 42–45, 121, 396–425 | Entropy projection errors `entropyProjError`, `relEntropyProjError`; cell-block operators and repaired segment-MVT error bounds (`entropyProjError_le_inv_minEig_mul`); TSE parameterization `tseParam`, `tseJacobian`, exact `α = 0` zero projection error, enriched ROM stability/conservation, Burgers TSE formula, and concrete nonlinear Shallow Water joint witness. |
| [`RationalManifold.lean`](Papers/arxiv_2407_12627/RationalManifold.lean) | `sections/Rational.tex` | General rational polynomial decoder `ratPolyMap`; pole-free rational quadratic manifold `ratQuadMap` (`1 ≤ ratQuadDen`, $C^\infty$ smoothness); exact Jacobian `ratQuadJacobian`; non-convexity of `ratQuadFitResidual`; Cholesky equivalence (`sInf_ratQuadFit_eq_sInf_cholesky`, `isLeast_ratQuadFit_of_isLeast_cholesky`, `exists_isLeast_cholesky_of_isLeast_ratQuadFit`). |
| [`BurgersShallowWater.lean`](Papers/arxiv_2407_12627/BurgersShallowWater.lean) | `sections/Experiments.tex` lines 21–57, 166–217 | Inviscid Burgers entropy/LLF stability (`burgers_fom_entropy_stability`) & initial condition; 1D shallow water equations (`shallowWaterDomain`, positive-definite Hessian, strict convexity, `shallowWaterInverse` bijection and Jacobian inverse, Tadmor EC flux `shallowWaterECFlux`, dam-break and smooth perturbation initial states). |
| [`CompressibleEuler.lean`](Papers/arxiv_2407_12627/CompressibleEuler.lean) | `sections/Experiments.tex` lines 307–378 | Compressible Euler ideal-gas EOS, entropy pair, strict convexity (`strictConvexOn_eulerEntropy`), compatibility, and flux potential bridged to `PaperLib.Analysis.CompressibleEuler.EntropyPair`; repaired two-sided inverse bijection `eulerInverse`; Ismail–Roe parameter vector and EC flux `ismailRoeECFlux`; periodic Sod shock-tube IC (`sodInitialState`, `sodInitialState_mem_domain`). |
| [`Errata.lean`](Papers/arxiv_2407_12627/Errata.lean) | `sections/Experiments.tex` lines 344–346; `sections/ROM.tex` lines 120–124 | Machine-checked counterexamples for both formalization notes and positive segment-MVT companion theorem. |
