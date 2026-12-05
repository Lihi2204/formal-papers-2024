# Nonlinear Space-Time Model Reduction in the Frequency Domain

Lean 4 formalization of Peter Frame and Aaron Towne, *"Nonlinear space-time model reduction in the frequency domain"* (`arXiv:2411.13531`, dated `2025-10-30`, compiled from `main.tex`).

## Formalization Notes

The notes below record statement discrepancies observed in the compiled LaTeX source `main.tex` (`arXiv:2411.13531`, dated `2025-10-30`) during formalization into `Papers.arxiv_2411_13531`, together with the repaired Lean definitions and compiling counterexamples.

### Note

1. **Empirical SVD normalization factor (`§2.2`, line 277)**
   - **Source text**: Forms the SVD of $\frac{1}{N_d} \mathbf{W}^{1/2} \hat{\mathbf{Q}}_k$ with $\mathbf{\Lambda}_k^{N_d} = \mathbf{\Sigma}_k^2$.
   - **Note**: Because the empirical covariance is $\frac{1}{N_d} \hat{\mathbf{Q}}_k \hat{\mathbf{Q}}_k^* \mathbf{W}$, matching $\lambda_m = \frac{1}{N_d} \sum_{d=1}^{N_d} |\langle \hat{\mathbf{q}}_k^d, \psi_m \rangle_W|^2$ with $\sigma_m^2$ requires normalizing the data matrix by $N_d^{-1/2}$ rather than $N_d^{-1}$.
   - **Formalization & counterexample**: `SpectralPod.weightedDataMatrix` and `Papers.arxiv_2411_13531.spod_empirical_svd_normalization` use $N_d^{-1/2}$; `Papers.arxiv_2411_13531.spod_svd_one_over_nd_discrepancy` exhibits an explicit `Fin 2` ensemble with $W = \mathrm{diag}(1, 4)$ where $N_d^{-1} = 1/2$ yields $\tilde{\sigma}_0^2 = 4 \neq 8 = \lambda_0$.

2. **Inverse DFT scaling of forcing and nonlinearity (`§2.4` line 349, `§3.1` line 445, `§3.2` line 471, `§3.2.1` lines 485/490/507, App. A line 927)**
   - **Source text**: Under the unnormalized forward DFT `\eqref{eq:SPOD:DFT}` ($\hat{\mathbf{q}}_k = \sum_{j=0}^{N_\omega - 1} \mathbf{q}_j e^{-i\omega_k t_j}$), the cited lines write inverse transforms as $\sum_l \hat{\mathbf{f}}_l e^{i\omega_l t}$ or $\sum_l \mathbf{\Psi}_l \boldsymbol{a}_l e^{i\omega_l t_j}$ without $N_\omega^{-1}$ (note that line 937 in Appendix A and line 1163 in Algorithm 3 restore $N_\omega^{-1}$, and line 927 writes upper summation limit $N_\omega$ rather than $N_\omega - 1$).
   - **Note**: Omitting $N_\omega^{-1}$ scales the forcing response by $N_\omega$ and scales homogeneous nonlinearities of degree $d$ by $N_\omega^d$.
   - **Formalization & counterexamples**: `Papers.arxiv_2411_13531.dft_ltiSolOp`, `Papers.arxiv_2411_13531.spodDecoder`, and `Papers.arxiv_2411_13531.nlFreqFromSpod` include the exact $N_\omega^{-1}$ inverse DFT factor; `Papers.arxiv_2411_13531.dft_ltiSolOp_unscaled_forcing_discrepancy` and `Papers.arxiv_2411_13531.nonlinear_unscaled_idft_discrepancy` provide explicit `Fin 2` counterexamples.

3. **Weight matrix omitted in initial-condition projection (`§2.4` lines 390, 402 `\eqref{eq:Lin:ROMfinal}`)**
   - **Source text**: Writes $\mathbf{\Phi}^* \boldsymbol{q}_0$ (also repeated on lines 464, 505, and 547).
   - **Note**: Projecting $\boldsymbol{q}_0$ onto a $\mathbf{W}$-orthonormal basis $\mathbf{\Phi}$ satisfying $\mathbf{\Phi}^* \mathbf{W} \mathbf{\Phi} = \mathbf{I}$ requires $\mathbf{\Phi}^* \mathbf{W} \boldsymbol{q}_0$.
   - **Formalization & counterexample**: `Papers.arxiv_2411_13531.linearSSOP` uses `Φᴴ *ᵥ (W *ᵥ q₀)`; `Papers.arxiv_2411_13531.linearSSOP_unweighted_q0_discrepancy` shows $\mathbf{\Phi} \mathbf{\Phi}^* \boldsymbol{q}_0 = [0, 1/4] \neq [0, 1] = \boldsymbol{q}_0$ for $W = \mathrm{diag}(1, 4)$ and $\Phi = \mathrm{diag}(1, 1/2)$.

4. **Sign in Appendix A integral term (App. A, line 949)**
   - **Source text**: Displays $+ \frac{1}{N_\omega} \sum_{l=0}^{N_\omega - 1} (\cdots)$ inside the transient contribution from the Duhamel integral.
   - **Note**: Subtracting the particular harmonic integral at $t = 0$ yields $-\frac{1}{N_\omega} \sum_{l=0}^{N_\omega - 1} (i\omega_l \mathbf{I} - \mathbf{A})^{-1} \mathbf{B} \hat{\mathbf{f}}_l$.
   - **Formalization & counterexample**: `Papers.arxiv_2411_13531.dft_ltiSolOp` proves the exact `-` sign; `Papers.arxiv_2411_13531.appendix_a_integral_sign_discrepancy` verifies strict inequality against `+` on `Fin 2`.

5. **Spatially reduced nonlinear SSOP equation (`§3.1` line 464 `\eqref{eq:nonlinear:spatial_red_lin_apprxs}`)**
   - **Source text**: Writes $\tilde{\boldsymbol{a}}_k = \mathbf{E}_k \hat{\boldsymbol{f}}_k + \mathbf{\Phi}_k^* \mathbf{W} \mathbf{R}_k \hat{\boldsymbol{n}}_k(\tilde{\boldsymbol{a}}_{\mathcal{K}}) + \mathbf{H}_k (\mathbf{\Phi}^* \boldsymbol{q}_0 - \sum_l \mathbf{J}_l \hat{\boldsymbol{f}}_l + \mathbf{\Phi}^* \mathbf{W} \mathbf{R}_k \hat{\boldsymbol{n}}_k(\tilde{\boldsymbol{a}}_{\mathcal{K}}))$.
   - **Discrepancies**: In addition to omitting $\mathbf{W}$ on $\boldsymbol{q}_0$ and $N_\omega^{-1}$ on forcing, the transient nonlinear term uses $+$ instead of $-$ and evaluates $\mathbf{\Phi}^* \mathbf{W} \mathbf{R}_k \hat{\boldsymbol{n}}_k$ at frequency $k$ alone rather than summing $-N_\omega^{-1} \sum_l \mathbf{\Phi}^* \mathbf{W} \mathbf{R}_l \hat{\boldsymbol{n}}_l(\tilde{\boldsymbol{a}}_{\mathcal{K}})$.
   - **Formalization & counterexample**: `Papers.arxiv_2411_13531.nonlinearSpatialSSOP` implements the consistent formula matching `\eqref{eq:nonlinear:first_spatial_red}`; `Papers.arxiv_2411_13531.nonlinearSpatialSSOP_line464_discrepancy` exhibits strict disagreement at $k = 1$ on `Fin 2`.

6. **DEIM selection matrix transpose (`§3.2.1`, line 480)**
   - **Source text**: Writes $\mathbf{P}^n = [\boldsymbol{e}_{s_1}, \dots, \boldsymbol{e}_{s_{p_2}}]^T \in \mathbb{R}^{p_2 \times N_x}$ while subsequently writing $\mathbf{P}^{nT} \in \mathbb{R}^{p_2 \times N_x}$.
   - **Note**: Defining $\mathbf{P}^n \in \mathbb{C}^{N_x \times p_2}$ as the column matrix $[\boldsymbol{e}_{s_1}, \dots, \boldsymbol{e}_{s_{p_2}}]$ makes $\mathbf{P}^{n*} \in \mathbb{C}^{p_2 \times N_x}$ the sampling operator and $\mathbf{\Phi}^n (\mathbf{P}^{n*} \mathbf{\Phi}^n)^{-1} \mathbf{P}^{n*}$ dimensionally consistent.
   - **Formalization & counterexample**: `Matrix.complexDeimSelection` and `Matrix.complexDeimProj` take $\mathbf{P}^n \in \mathbb{C}^{N_x \times p_2}$; `Papers.arxiv_2411_13531.deim_selection_transpose_line480_discrepancy` verifies the resulting interpolation identity and dimensional mismatch of the transposed convention.

7. **DEIM nonlinear SSOP equation (`§3.2.1` line 505 `\eqref{eq:nonlinear:deim:system}`)**
   - **Source text**: Writes $\tilde{\boldsymbol{a}}_k = \mathbf{E}_k \hat{\boldsymbol{f}}_k + \mathbf{N}_k \hat{\boldsymbol{n}}_k^s(\tilde{\boldsymbol{a}}_{\mathcal{K}}) + \mathbf{H}_k (\mathbf{\Phi}^* \boldsymbol{q}_0 - \sum_{l=0}^{N_\omega - 1} \mathbf{J}_l \hat{\boldsymbol{f}}_l + \mathbf{M}_l \hat{\boldsymbol{n}}_l^s(\tilde{\boldsymbol{a}}_{\mathcal{K}}))$.
   - **Discrepancies**: Omits $\mathbf{W}$ in $\mathbf{\Phi}^* \mathbf{W} \boldsymbol{q}_0$, omits $N_\omega^{-1}$ scaling on both forcing and nonlinear transient sums, leaves the transient nonlinear term $\mathbf{M}_l \hat{\boldsymbol{n}}_l^s(\tilde{\boldsymbol{a}}_{\mathcal{K}})$ outside $\sum_l$ with unbound index $l$, and writes $+$ instead of $-$.
   - **Formalization & counterexample**: `Papers.arxiv_2411_13531.deimNonlinearSSOP` proves exact full-subspace recovery (`deimNonlinearSSOP_eq_exact_of_subspace_trunc`), and `Papers.arxiv_2411_13531.deimNonlinearSSOP_line505_discrepancy` exhibits strict failure at $k = 1$ on `Fin 2`.

8. **Bilinear DFT convolution scaling (`§3.2.2` line 523 `\eqref{eq:nonlinear:bilinear_intermediate3}`)**
   - **Source text**: Writes $\hat{\boldsymbol{n}}_k(\tilde{\boldsymbol{a}}_{\mathcal{K}}) = \sum_{\omega_l + \omega_i = \omega_k} \sum_{m=1}^{r_l} \sum_{n=1}^{r_i} a_{lm} a_{in} \boldsymbol{b}(\boldsymbol{\psi}_{lm}, \boldsymbol{\psi}_{in})$ with prefactor $1$.
   - **Note**: Evaluating the unscaled inverse-DFT product in `\eqref{eq:nonlinearity:bilinear_intermediate2}` (line 519) under the unnormalized forward DFT `\eqref{eq:SPOD:DFT}` yields prefactor $N_\omega$ via $\sum_j e^{i(\omega_l + \omega_i - \omega_k) t_j} = N_\omega \delta_{l+i, k}$ (which line 523 drops to write prefactor $1$), whereas under normalized inverse DFTs ($N_\omega^{-1}$ per factor) the exact prefactor is $N_\omega^{-2} \cdot N_\omega = N_\omega^{-1}$.
   - **Formalization & counterexample**: `Papers.arxiv_2411_13531.nlFreqFromSpod_bilinear_exact` proves the exact $N_\omega^{-1}$ factor; `Papers.arxiv_2411_13531.triadic_bilinear_scaling_line523_discrepancy` exhibits strict disagreement between line 523's prefactor $1$ and the exact $N_\omega^{-1}$ formula on `Fin 2`.

9. **Sparse triadic SSOP equation and Algorithm 4 (`§3.2.2` line 547 `\eqref{eq:nonlinear:bilinear:system}`, App. D lines 1188–1189)**
   - **Source text**: Line 547 omits $\mathbf{W}$ on $\boldsymbol{q}_0$, omits $N_\omega^{-1}$ on the forcing and direct triadic sums, omits the outer $\sum_l$ and $N_\omega^{-2}$ on the transient triadic sum, uses $+$ instead of $-$, and writes $a_{lm} a_{in}$ in the transient sum $\sum_{(p,m,n) \in \mathcal{N}_l} \boldsymbol{m}_{lpmn} a_{lm} a_{in}$ instead of $a_{pm} a_{l-p,n}$; Algorithm 4 (lines 1188–1189) carries the correct sign and inner sum indices but omits the prefactors $N_\omega^{-1}$ on $\boldsymbol{w}_k^{\text{tri}}$ and $N_\omega^{-2}$ on $\boldsymbol{w}^{\mathbf{\Phi}}$.
   - **Formalization & counterexample**: `Papers.arxiv_2411_13531.triadicNonlinearSSOP` and `Papers.arxiv_2411_13531.alg4TriadicTerm` restore the exact factors and indices (`triadicNonlinearSSOP_eq_exact_of_subspace_trunc`), and `Papers.arxiv_2411_13531.triadicNonlinearSSOP_line547_discrepancy` verifies strict disagreement for both unsummed and summed line-547 variants as well as unscaled Algorithm 4 on `Fin 2`.

10. **Bilinear perturbation recurrence step (App. B, line 1039)**
    - **Source text**: After substituting $\boldsymbol{x}^i = \overline{\boldsymbol{x}} + \epsilon \boldsymbol{y}^i$ into $\boldsymbol{x}^{i+1} = \boldsymbol{b}(\boldsymbol{x}^i, \boldsymbol{x}^i)$ where $\overline{\boldsymbol{x}} = \boldsymbol{b}(\overline{\boldsymbol{x}}, \overline{\boldsymbol{x}})$, displays $\boldsymbol{y}^{i+1} = \epsilon (\boldsymbol{b}(\overline{\boldsymbol{x}}, \boldsymbol{y}^i) + \boldsymbol{b}(\boldsymbol{y}^i, \overline{\boldsymbol{x}})) + \epsilon^2 \boldsymbol{b}(\boldsymbol{y}^i, \boldsymbol{y}^i)$.
    - **Note**: Expanding gives $\epsilon \boldsymbol{y}^{i+1} = \epsilon (\boldsymbol{b}(\overline{\boldsymbol{x}}, \boldsymbol{y}^i) + \boldsymbol{b}(\boldsymbol{y}^i, \overline{\boldsymbol{x}})) + \epsilon^2 \boldsymbol{b}(\boldsymbol{y}^i, \boldsymbol{y}^i)$, so dividing both sides by $\epsilon \neq 0$ removes one factor of $\epsilon$ from the right-hand side, giving $\boldsymbol{y}^{i+1} = (\boldsymbol{b}(\overline{\boldsymbol{x}}, \boldsymbol{y}^i) + \boldsymbol{b}(\boldsymbol{y}^i, \overline{\boldsymbol{x}})) + \epsilon \boldsymbol{b}(\boldsymbol{y}^i, \boldsymbol{y}^i)$ (as required for the $\epsilon \to 0$ linearization $\boldsymbol{y}^{i+1} = \mathbf{L}\boldsymbol{y}^i$ on line 1043).
    - **Formalization & counterexample**: `Papers.arxiv_2411_13531.bilinear_perturbation_step` proves the divided recurrence, and `Papers.arxiv_2411_13531.bilinear_perturbation_line1039_discrepancy` exhibits strict disagreement on `coupledBilinearFin2` at $\epsilon = 1/2$.

11. **Gaussian forcing center outside stated support (`§4.1`, lines 741–745 and 819)**
    - **Source text**: States that stochastic forcing is spread over $x \in [-12, -8]$, set to zero outside $[-12, -8]$, and is strongest at $\overline{x} = 10$ (likely a sign typo for $\overline{x} = -10$).
    - **Formalization & counterexample**: `Papers.arxiv_2411_13531.glForcingKernel_ten_not_in_support` proves $10 \notin [-12, -8]$ and `glForcingKernel 10 (10, t) (10, t) = 0`.

12. **Triadic inclusion inequality (`§4.2` line 866 vs `§3.2.2` line 538 and App. D line 1106)**
    - **Source text**: Line 866 writes the retention inequality as $\|\boldsymbol{n}_{klmn}\|_x^2 \lambda_{lm} \lambda_{in} \ge \epsilon$, whereas line 538 and Algorithm 1 line 1106 write strict inequality $> \epsilon$.
    - **Formalization & witness**: `Papers.arxiv_2411_13531.triadicInclusionSet` (`>`) and `Papers.arxiv_2411_13531.triadicInclusionSetGE` (`≥`) separate both conventions; `Papers.arxiv_2411_13531.triadicInclusion_ge_vs_gt_witness` witnesses their boundary difference when $\|\boldsymbol{n}_{klmn}\|_x^2 \lambda_{lm} \lambda_{in} = \epsilon$.

### Formalization Notes on Implicit Assumptions

- **Affine parameter normalization and conjugation (`§3.3`, lines 568–630)**: In $G_{kj} = (\delta_{1j} i\omega_k \mathbf{I} - \mathbf{A}_j)\hat{\mathbf{Q}}_k$, summing $\sum_j \zeta_j(\mu) G_{kj}$ recovers $(i\omega_k \mathbf{I} - \mathbf{A}(\mu))\hat{\mathbf{Q}}_k$ under the implicit normalization $\zeta_1(\mu) = 1$ (`affineResidualG_ne_of_zeta0_ne_one`). Moreover, for non-real parameter functions $\zeta_j(\mu) \in \mathbb{C}$, the adjoint $\mathbf{G}_k^*$ introduces complex conjugates $\overline{\zeta_j(\mu)}$ (`affine_rom_reconstruct_complex`), reducing verbatim to `\eqref{eq:affine:ROMComps}` when $\zeta_j(\mu) \in \mathbb{R}$ (`affine_rom_reconstruct_real`).
- **Growth region rounding (`§4.1`, line 738)**: For $\mu_0 = 0.229$, $c_\mu = 0.2$, $\mu_2 = -0.01$, $\mu_0 - c_\mu^2 + \frac{\mu_2}{2} x^2 > 0$ holds iff $|x| < \sqrt{37.8} \approx 6.14817$, which line 738 reports rounded to three significant digits as $x \in [-6.15, 6.15]$ (`glGrowthCoeff_standard_pos_iff`, `glGrowthCoeff_standard_at_6_15_neg`).

## Source & Attribution

- **Title**: *Nonlinear space-time model reduction in the frequency domain*
- **Author(s)**: Peter Frame, Aaron Towne
- **Copyright**: Copyright © 2025 Peter Frame, Aaron Towne (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.13531 (`arXiv:2411.13531`, `2025-10-30`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2411_13531` and its supporting `PaperLib.NumericalAnalysis.SpectralPod` library modules are proved unconditionally in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Formalized mathematical content (`§2`–`§4`, Appendices A–D)**: weighted spatial POD and SPOD trajectory encoding/decoding with Eckart–Young, Ky Fan, and cross-frequency mode-allocation optimality; exact continuous-time Duhamel solution operators and `ZMod Nω` DFT identities; resolvent subspace projection and exact full-subspace consistency for linear, spatially reduced nonlinear, DEIM hyper-reduced, and sparse-triadic SSOP equations; Orszag $2/3$-rule dealiasing and `IndepFun` statistical energy proxy equivalence; affine parametric offline–online reconstructions for all parameter-dependent operators; fixed-point and pseudo-time-stepping solvers, regular perturbation series convergence to $O(\varepsilon^{i+1})$, and $k$-linear / bilinear instability at nonzero fixed points; `Asymptotics.IsBigO` computational complexity bounds; continuous standard cubic and quadratic Burgers–Ginzburg–Landau test models, positive-semidefiniteness of the Gaussian forcing covariance kernel, projection error lower bounds, and triadic impact maps; plus nontrivial `Fin 2` joint consistency witnesses and compiling counterexamples for compiled-text discrepancies (see `## Formalization Notes`).
- **Scope boundary for numerical experiments (`§4`)**: the source archive does not include the `Figures_pdf/*.pdf` graphics, and the empirical MATLAB `ode45` benchmark integrations ($N_x = 220$, $N_\omega = 256$), wall-clock CPU timings, and Monte Carlo training trajectories reported in Section 4 lie outside Lean's deductive scope. Their mathematical claims are substantiated instead by the analytical projection error lower bounds (`glTestTimeError_pod_lower_bound`, `glTestMeanError_spod_lower_bound`), forcing-kernel positive-semidefiniteness (`glForcingKernel_matrix_posSemidef`), and explicit finite-dimensional witnesses.

## Module Structure

### Paper Formalization (`namespace Papers.arxiv_2411_13531`)

| Module | Sections / Appendices | Summary |
|:--- |:--- |:--- |
| [Papers/arxiv_2411_13531.lean](Papers/arxiv_2411_13531/) | Top-level umbrella | Re-exports all nine submodules with scope summary. |
| [`TrajectoryEncoding`](Papers/arxiv_2411_13531/TrajectoryEncoding.lean) | `§2.1`–`§2.3` | Spatial POD encoders/decoders, linear-pair Eckart–Young optimality, SPOD frequencies and Fourier character bridges, space-time Parseval identity, mode allocation, and SVD normalization. |
| [`LinearSSOP`](Papers/arxiv_2411_13531/LinearSSOP.lean) | `§2.4`, App. A, App. C | Continuous-time LTI Duhamel solution operator, resolvent subspace approximation, reduced linear SSOP operators (`E`, `J`, `H`, `Ã`), exact full-subspace recovery, and simulation-based transient evaluation. |
| [`NonlinearFormulation`](Papers/arxiv_2411_13531/NonlinearFormulation.lean) | `§2.2`–`§2.3`, `§3.1`, App. A | Sequential SPOD Rayleigh optimality, relative trajectory error, nonlinear Duhamel formulation, Schur spectral-shift stabilization, and spatially reduced nonlinear SSOP. |
| [`HyperReduction`](Papers/arxiv_2411_13531/HyperReduction.lean) | `§3.2.1`, App. D (Alg. 1–3) | Componentwise/stencil locality, DEIM lifting and commutation, `N_k` / `M_k` operators, repaired DEIM nonlinear SSOP, exact subspace recovery, and fixed-point Algorithms 2–3. |
| [`SparseTriadic`](Papers/arxiv_2411_13531/SparseTriadic.lean) | `§3.2.2`, App. D (Alg. 1, 4) | Symmetric bilinear polarization, Orszag $2/3$-rule dealiasing, triadic vectors `n_{klmn}` / `m_{klmn}`, `IndepFun` proxy expectation identity, and sparse triadic SSOP / Algorithm 4. |
| [`AffineParametric`](Papers/arxiv_2411_13531/AffineParametric.lean) | `§3.3` | Affine operator splitting and $N_x$-independent online reconstruction of all eight parameter-dependent ROM operators (complex and real cases). |
| [`PerturbationAnalysis`](Papers/arxiv_2411_13531/PerturbationAnalysis.lean) | `§3.4`, App. B | Fixed-point iteration, pseudo-time-stepping, index compositions, and analytic regular perturbation series convergence to $O(\varepsilon^{i+1})$. |
| [`BilinearInstability`](Papers/arxiv_2411_13531/BilinearInstability.lean) | App. B | $k$-linear and bilinear instability about nonzero fixed points, exact bilinear perturbation recurrence, and `Fin 2` witnesses. |
| [`GinzburgLandau`](Papers/arxiv_2411_13531/GinzburgLandau.lean) | `§3.5`, `§4.1`–`§4.2` | `Asymptotics.IsBigO` cost scaling laws, standard cubic and quadratic Burgers–Ginzburg–Landau models, PSD Gaussian forcing kernel, projection lower bounds, and triadic impact maps. |

### Shared Library Foundations

| Module | Summary |
|:--- |:--- |
| [`PaperLib.NumericalAnalysis.SpectralPod.WeightedGeometry`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/ModelReduction/SpectralPod/WeightedGeometry.lean) | Weighted Hermitian inner products, $W$-orthonormal frames, $W$-orthogonal projectors, weighted Moore–Penrose pseudoinverses, and complex/`RCLike` DEIM selection projectors. |
| [`PaperLib.NumericalAnalysis.SpectralPod.Ensemble`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/ModelReduction/SpectralPod/Ensemble.lean) | Space-time `ZMod Nω` norms, $W$-weighted DFT Parseval identities, empirical SPOD covariance and SVD optimality, and global energy-threshold mode allocation. |
| [`PaperLib.NumericalAnalysis.SpectralPod.FrequencyDuhamel`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/ModelReduction/SpectralPod/FrequencyDuhamel.lean) | Matrix exponential geometric sums, continuous-time LTI Duhamel trajectories, exact frequency-domain DFTs, and spectral-shift invariance. |

## Verification

Build the paper umbrella and verify axiom purity under standard Lean axioms via:

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2411_13531'
```
