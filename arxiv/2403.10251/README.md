# Exact Time-Evolving Scattering States in Open Quantum-Dot Systems (`arXiv:2403.10251v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Akinori Nishino and Naomichi Hatano, *"Exact time-evolving scattering states in open quantum-dot systems with an interaction: Discovery of time-evolving resonant states"*, `arXiv:2403.10251v3`.

All formalized definitions, propositions, Schrödinger solution theorems, conservation laws, asymptotic limits, resonance-pole residue theorems, closed-form probability formulas, and counterexamples are proved in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproven hypotheses.

## Formalization Notes

All notes below refer to the compiled preprint `t-dep-DQD_20250310_arXiv.tex` (`arXiv:2403.10251v3`, Akinori Nishino and Naomichi Hatano).

### 1. Non-scalar condition for eigenvector coalescence at $\eta = 0$

- **Source location**: Appendix A.1 (Stationary one-body resonant states) of `t-dep-DQD_20250310_arXiv.tex` (`arXiv:2403.10251v3`).
- **Source statement**: After writing the eigenvector component ratio for the $2 \times 2$ effective Hamiltonian $H_{\mathrm{eff}}$ and merging eigenvalues $E_R^{(1)s} \to E_R^{(1)0} = \overline{\epsilon}_{\mathrm{d}} - \mathrm{i}\overline{\Gamma}$ at $\eta = 0$, the text states that at parameter points satisfying $\eta = 0$, the two eigenvectors $(e_{\alpha, R}^+, e_{\overline{\alpha}, R}^+)$ and $(e_{\alpha, R}^-, e_{\overline{\alpha}, R}^-)$ become parallel to each other.
- **Note**: $\eta = 0$ forces the two eigenvalues to merge, so $\det(H_{\mathrm{eff}} - E_R^{(1)0} I) = 0$, but eigenvector coalescence holds precisely when $H_{\mathrm{eff}}$ is non-diagonalizable (an exceptional point rather than a diabolic point), i.e., $H_{\mathrm{eff}} \neq E_R^{(1)0} I$ (equivalently $v'_\alpha - \mathrm{i}\Gamma_{\alpha\overline{\alpha}} \neq 0$ for at least one $\alpha$ when $\eta = 0$). At a diabolic point where $\Delta\epsilon_{\mathrm{d}} = \Delta\Gamma = 0$ and $v' - \mathrm{i}\Gamma_{01} = v'^* - \mathrm{i}\Gamma_{10} = 0$, one has $\eta = 0$ while $H_{\mathrm{eff}} = E_R^{(1)0} I$, which has a two-dimensional eigenspace even when $\overline{\Gamma} > 0$ and all lead-dot couplings $v_{m\alpha} \neq 0$.
- **Compiling counterexample (`Papers/arxiv_2403_10251/StationaryResonantStates.lean`)**: `exists_diabolic_eta_eq_zero_independent_eigenvectors` constructs an explicit `DoubleQuantumDot` with $v_{00} = v_{01} = v_{10} = 1$, $v_{11} = -1$, $v' = 0$, $\epsilon_{\mathrm{d}0} = \epsilon_{\mathrm{d}1} = 0$, and $U' = 1$, proving $\eta = 0$, $\overline{\Gamma} = 1 > 0$, $\forall m\,\alpha,\, v_{m\alpha} \neq 0$, and that the basis vectors $![1, 0]$ and $![0, 1]$ are linearly independent eigenvectors of $H_{\mathrm{eff}}$ with eigenvalue $E_R^{(1)0}$.
- **Formalization**: `DoubleQuantumDot.effectiveHamiltonian_eigenvectors_collinear_of_eta_eq_zero` proves that whenever $\eta = 0$ and $H_{\mathrm{eff}} \neq E_R^{(1)0} I$, any two $E_R^{(1)0}$-eigenvectors are linearly dependent over $\mathbb{C}$, and `DoubleQuantumDot.parallelDQD_exceptional_eigenvectors_collinear` verifies that the parallel-coupled benchmark at $\Gamma = |\epsilon| > 0$ satisfies $H_{\mathrm{eff}} \neq E_R^{(1)0} I$ and therefore exhibits eigenvector coalescence.

### 2. Permutation-invariant summand in $X_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}(-t)$ (Proposition 3.2)

- **Source location**: Section 3.2, Proposition 3.2, Eq. (3.42) (the definition of $X_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}(-t)$ in `t-dep-DQD_20250310_arXiv.tex`, `arXiv:2403.10251v3`).
- **Source statement**: In the expression for $X_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}(-t)$, the first term inside $\sum_{P \in S_2} \mathrm{sgn}(P)$ is printed as
  $$\frac{1}{2} Z_{\alpha, k_1 k_2}^{(\ell_1\ell_2)} \bigl(\mathrm{e}^{-\mathrm{i}(k_1+k_2)t} - \mathrm{e}^{-\mathrm{i}(2\overline{\epsilon}_{\mathrm{d}} + U' - 2\mathrm{i}\overline{\Gamma})t}\bigr).$$
- **Note**: Because this summand does not depend on $P \in S_2$ and $\sum_{P \in S_2} \mathrm{sgn}(P) = 0$, it cancels identically inside the alternating sum over $P$. Consequently, the literal formula in Eq. (3.42) omits the $Z_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}(\mathrm{e}^{-\mathrm{i}(k_1+k_2)t} - \mathrm{e}^{-\mathrm{i}E_R^{(2)}t})$ term produced by integrating the inhomogeneous double-occupancy ODE in Step 3 of the proof of Proposition 3.2 and needed for the stationary $t \to +\infty$ limit in Section 3.2.
- **Compiling counterexample (`Papers/arxiv_2403_10251/TwoElectronScatteringDefs.lean`, `Papers/arxiv_2403_10251/TwoElectronScatteringSol.lean`)**: `DoubleQuantumDot.twoElectronScatteringCorrSource` preserves the literal printed expression in Eq. (3.42); `DoubleQuantumDot.twoElectronScatteringCorr_sub_source` computes the exact discrepancy $\tilde{\theta}(-\tau) Z_{\alpha,k_1 k_2}^{(\ell_1\ell_2)} (\mathrm{e}^{\mathrm{i}(k_1+k_2)\tau} - \mathrm{e}^{\mathrm{i}E_R^{(2)}\tau})$; and `exists_parallelDQD_sourceCorr_not_isSol` proves that for the parallel-coupled DQD `parallelDQD 1 (1 / 2) 1` (with $\eta \neq 0$, $\overline{\Gamma} > 0$, $|\mathrm{Re}(\eta)| / 2 < \overline{\Gamma}$, and $U' = 1 \neq 0$) at $(\ell_1, \ell_2, k_1, k_2) = (0, 0, 0, 1)$, the wavefunction `DoubleQuantumDot.twoElectronScatteringWavefunctionSource` constructed from the unedited formula fails `IsTwoElectronSchrodingerSol`.
- **Formalization**: Replacing the $P$-invariant first summand inside $\sum_P \mathrm{sgn}(P)$ with $\frac{U'}{k_{P_1}+k_{P_2}-E_R^{(2)}} e_{\alpha, k_{P_1}}^{(\ell_{P_1})} e_{\overline{\alpha}, k_{P_2}}^{(\ell_{P_2})} (\mathrm{e}^{-\mathrm{i}(k_{P_1}+k_{P_2})t} - \mathrm{e}^{-\mathrm{i}E_R^{(2)}t})$ (whose alternating sum equals $Z_{\alpha, k_1 k_2}^{(\ell_1\ell_2)} (\mathrm{e}^{-\mathrm{i}(k_1+k_2)t} - \mathrm{e}^{-\mathrm{i}E_R^{(2)}t})$, matching Step 3) defines `DoubleQuantumDot.twoElectronScatteringCorr`, yielding the exact Proposition 3.2 solution theorems `DoubleQuantumDot.twoElectronScatteringWavefunction_isSol` and `DoubleQuantumDot.twoElectronScatteringWavefunction_isSol_of_lt_gammaBar`.

### 3. Minor notation and cross-reference notes

These do not alter the mathematical content and require no change to any theorem statement:

1. In Eq. (3.42) (the definition of $X_{\alpha, k_1 k_2}^{(\ell_1\ell_2)}(-t)$ in Proposition 3.2), the third summand indexes the sum over $(\beta, s)$ via $(-1)^{\alpha+\beta} \tilde{y}_{\ell_{P_1}\beta, s} \cdots e_{\overline{\beta}, k_{P_2}}^{(\ell_{P_2})} \bigl(\mathrm{e}^{-\mathrm{i}E_R^{(2)}t} - \mathrm{e}^{-\mathrm{i}(k_{P_1}+E_R^{(1)\overline{s}})t}\bigr)$, whereas Step 3 of the proof of Proposition 3.2 uses $(\overline{\beta}, \overline{s})$; the two sums are algebraically equal by index involution, as verified inside `DoubleQuantumDot.twoElectronScatteringCorr_sub_source`.
2. In the proof of Proposition 4.1 (Section 4.1), the cross-reference to the $\eta \to 0$ limit of the $(g_m, e_\alpha)$ pair in Proposition 4.1(i) repeats the equation reference for $g_m(x, t)$ twice instead of referencing both the $g_m(x, t)$ and $e_\alpha(t)$ equations; both components are proved in `ExceptionalPointLimits.lean`.

## Source & Attribution

- **Title**: *Exact time-evolving scattering states in open quantum-dot systems with an interaction: Discovery of time-evolving resonant states*
- **Author(s)**: Akinori Nishino, Naomichi Hatano
- **Copyright**: Copyright © 2025 Akinori Nishino, Naomichi Hatano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.10251 (`arXiv:2403.10251v3`); DOI: https://doi.org/10.1088/1751-8121/ad4d31; J. Phys. A: Math. Theor. 57 (2024) 245302
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

The formalization covers the mathematical content of `t-dep-DQD_20250310_arXiv.tex` (`arXiv:2403.10251v3`) up to `\end{document}`:

- **Section 2** (`DoubleQuantumDot.lean`, `Wavefunctions.lean`, `SchrodingerEq.lean`): open double quantum-dot (DQD) model with two chiral leads and interdot Coulomb interaction $U'$; parallel, serial, and T-shaped specializations; lead self-energies $\Gamma_{\alpha\beta}$; branch parameters $\eta, \lambda_{\alpha,s}$; one- and two-electron Fock-sector wavefunctions and fermionic antisymmetry; and the one- and two-electron time-dependent Schrödinger equations with boundary-matching and midpoint rules.
- **Section 3.1** (`InitialValueConstruction.lean`, `OneElectronScattering.lean`, `ExceptionalPointLimits.lean`): systematic ODE reductions, variation-of-parameters general solutions, Flow-Chart 1 construction, Proposition 3.1(i)/(ii) exact one-electron scattering states ($\eta \neq 0$ and $\eta = 0$), $\eta \to 0$ limit, and $t \to +\infty$ convergence to stationary scattering eigenstates.
- **Section 3.2** (`InitialValueConstruction.lean`, `TwoElectronScatteringDefs.lean`, `TwoElectronScatteringSlater.lean`, `TwoElectronScatteringKernel.lean`, `TwoElectronScatteringSol.lean`, `TwoElectronScatteringLimits.lean`): characteristic lead-dot PDE/ODE reductions, Flow-Chart 2 construction, Proposition 3.2 exact interacting two-electron scattering states ($\eta \neq 0$), $U' = 0$ Slater-determinant reduction, Step 3 double-occupancy formula, $t \to +\infty$ convergence to stationary two-electron eigenstates, and a compiling counterexample + adjusted formulation for the $P$-invariant first summand in Eq. (3.42).
- **Sections 4.1–4.2** (`OneBodyResonantStates.lean`, `TwoBodyResonantStates.lean`, `TwoBodyResonantConservation.lean`, `TwoBodyResonantEP.lean`, `ExceptionalPointLimits.lean`): Proposition 4.1(i)/(ii) time-evolving one-body resonant states ($\eta \neq 0$ and $\eta = 0$), Proposition 4.2 time-evolving two-body resonant states ($\eta \neq 0$ and $\eta = 0$), causal stationary resonant decompositions, retarded lead-dot identities, $U' = 0$ reduction, causal compact support on $[0, t)$ / $[0, t)^2$, $L^2$-normalizability at all real times, and exact probability conservation for $t \ge 0$.
- **Section 4.3** (`ExistenceSurvivalProbabilities.lean`, `ParallelDQDProbabilities.lean`, `ExceptionalPointLimits.lean`): general lead existence probabilities $P_m^{(1)}(x, t)$ and $P_{m\mathrm{d}}^{(2)}(x, t)$, $U'$-independence of $P_{m\mathrm{d}}^{(2)}(x, t)$, quantum-dot survival probabilities $Q^{(1)}(t)$ and $Q^{(2)}(t) = \mathrm{e}^{-4\overline{\Gamma}t}$, closed-form parallel-DQD formulas across $\Gamma > |\epsilon|$, $\Gamma = |\epsilon|$, and $\Gamma < |\epsilon|$, $\eta \to 0$ / $\Gamma \to |\epsilon|$ limits, and relaxation-rate comparisons ($4\overline{\Gamma} > 2\overline{\Gamma} - |\mathrm{Re}(\eta)|$).
- **Appendices A.1–A.2** (`StationaryResonantStates.lean`, `OneElectronScattering.lean`, `TwoElectronScatteringLimits.lean`): $2 \times 2$ non-Hermitian effective Hamiltonian $H_{\mathrm{eff}}$, Siegert outgoing-wave boundary conditions, spatial $L^2$-divergence of stationary resonant states, exceptional-point eigenvector coalescence (with compiling diabolic-point counterexample + non-scalar repair), and residue extraction at $k = E_R^{(1)s}$ and $E = E_R^{(2)}$.

### Figures and Formalization Notes

- Figures 1–3 summarize the physical DQD geometry and causal construction schemes whose equations and solutions are formalized in `DoubleQuantumDot.lean`, `InitialValueConstruction.lean`, `OneElectronScattering.lean`, and `TwoElectronScatteringSol.lean`.
- Figures 4 and 5 plot numerical evaluations of the exact parallel-DQD existence and survival probability formulas in Section 4.3; all underlying closed-form piecewise formulas, regime limits, and decay-rate inequalities are formalized analytically, while plotted graphics are not rendered in Lean.
- Two statement discrepancies identified in `arXiv:2403.10251v3` are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2403_10251.lean`](Papers/arxiv_2403_10251/) | Root export importing all 18 modules below |
| [`Papers/arxiv_2403_10251/DoubleQuantumDot.lean`](Papers/arxiv_2403_10251/DoubleQuantumDot.lean) | Step functions, `Fin 2` / `S₂` helpers, `DoubleQuantumDot`, parameters, resonance energies, decay-rate bound $|\mathrm{Re}(\eta)|/2 \le \overline{\Gamma}$ |
| [`Papers/arxiv_2403_10251/Wavefunctions.lean`](Papers/arxiv_2403_10251/Wavefunctions.lean) | One- and two-electron wavefunction types, vector-space structure, antisymmetry, probabilities, normalizability, chiral & interval-integral helpers |
| [`Papers/arxiv_2403_10251/SchrodingerEq.lean`](Papers/arxiv_2403_10251/SchrodingerEq.lean) | `IsOneElectronSchrodingerSol`, `IsTwoElectronSchrodingerSol`, linearity, reduced & rotating-frame ODEs/PDEs, benchmark solutions |
| [`Papers/arxiv_2403_10251/InitialValueConstruction.lean`](Papers/arxiv_2403_10251/InitialValueConstruction.lean) | Sec. 3.1/3.2 ODE reductions, variation-of-parameters general solutions, Flow-Chart 1 construction, double-occupancy integral |
| [`Papers/arxiv_2403_10251/StationaryResonantStates.lean`](Papers/arxiv_2403_10251/StationaryResonantStates.lean) | App. A.1–A.2 effective Hamiltonian, stationary resonant states, Siegert conditions, eigenvector coalescence + diabolic counterexample, non-integrability |
| [`Papers/arxiv_2403_10251/OneElectronScattering.lean`](Papers/arxiv_2403_10251/OneElectronScattering.lean) | Prop. 3.1(i)/(ii) one-electron scattering states, $t \to +\infty$ limits, App. A.1 pole residues |
| [`Papers/arxiv_2403_10251/OneBodyResonantStates.lean`](Papers/arxiv_2403_10251/OneBodyResonantStates.lean) | Prop. 4.1(i)/(ii) time-evolving one-body resonant states, stationary & retarded forms, causal support, probability conservation |
| [`Papers/arxiv_2403_10251/TwoBodyResonantStates.lean`](Papers/arxiv_2403_10251/TwoBodyResonantStates.lean) | Prop. 4.2 time-evolving two-body resonant states ($\eta \neq 0$), stationary decomposition, $U' = 0$ reduction, causal support |
| [`Papers/arxiv_2403_10251/TwoBodyResonantConservation.lean`](Papers/arxiv_2403_10251/TwoBodyResonantConservation.lean) | $L^2$-normalizability and exact norm conservation of time-evolving two-body resonant states |
| [`Papers/arxiv_2403_10251/TwoBodyResonantEP.lean`](Papers/arxiv_2403_10251/TwoBodyResonantEP.lean) | Exceptional-point ($\eta = 0$) two-body resonant state Schrödinger solution, normalizability, and $\eta \to 0$ limits |
| [`Papers/arxiv_2403_10251/TwoElectronScatteringDefs.lean`](Papers/arxiv_2403_10251/TwoElectronScatteringDefs.lean) | Two-electron scattering definitions, `twoElectronScatteringCorr`, `twoElectronScatteringCorrSource`, initial conditions, $U' = 0$ reduction |
| [`Papers/arxiv_2403_10251/TwoElectronScatteringSlater.lean`](Papers/arxiv_2403_10251/TwoElectronScatteringSlater.lean) | `interactionKernelWavefunction`, Slater decomposition, noninteracting ($U' = 0$) two-electron Schrödinger solution |
| [`Papers/arxiv_2403_10251/TwoElectronScatteringKernel.lean`](Papers/arxiv_2403_10251/TwoElectronScatteringKernel.lean) | Seven-step Schrödinger verification criterion reducing `IsTwoElectronSchrodingerSol` to the double-occupancy ODE |
| [`Papers/arxiv_2403_10251/TwoElectronScatteringSol.lean`](Papers/arxiv_2403_10251/TwoElectronScatteringSol.lean) | Prop. 3.2 exact interacting two-electron scattering solutions, Step 3 formula, and counterexample to unedited Eq. (3.42) |
| [`Papers/arxiv_2403_10251/TwoElectronScatteringLimits.lean`](Papers/arxiv_2403_10251/TwoElectronScatteringLimits.lean) | Sec. 3.2 $t \to +\infty$ stationary two-electron scattering limits and App. A.2 $E = E_R^{(2)}$ pole residues |
| [`Papers/arxiv_2403_10251/ExistenceSurvivalProbabilities.lean`](Papers/arxiv_2403_10251/ExistenceSurvivalProbabilities.lean) | General $P_m^{(1)}(x, t)$, $P_{m\mathrm{d}}^{(2)}(x, t)$, $U'$-independence, $Q^{(1)}(t)$, $Q^{(2)}(t) = \mathrm{e}^{-4\overline{\Gamma}t}$ |
| [`Papers/arxiv_2403_10251/ParallelDQDProbabilities.lean`](Papers/arxiv_2403_10251/ParallelDQDProbabilities.lean) | Parallel-DQD closed-form $P_m^{(1)}$, $P_{m\mathrm{d}}^{(2)}$, and $Q^{(1)}$ across $\Gamma > |\epsilon|$, $\Gamma = |\epsilon|$, and $\Gamma < |\epsilon|$ |
| [`Papers/arxiv_2403_10251/ExceptionalPointLimits.lean`](Papers/arxiv_2403_10251/ExceptionalPointLimits.lean) | Sec. 3.1/4.1/4.3 $\eta \to 0$ and $\Gamma \to |\epsilon|$ limits and one- vs. two-body decay-rate comparisons |

## Verification

```bash
lake build
```
