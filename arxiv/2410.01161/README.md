# Robust Quantum Gate Preparation in Open Environments (`arXiv:2410.01161`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Luke S. Baker, Syed A. Shah, Anatoly Zlotnik, and Andrei Piryatinski,
*Robust Quantum Gate Preparation in Open Environments* (`arXiv:2410.01161`), developed under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The following two matrix-formula discrepancies appear in Subsection II-B ("Vectorizing the Density
Matrix") of `ACC2024.tex` (`arXiv:2410.01161v2`):

1. **Off-diagonal $2 \times 2$ real-imaginary block sign in $\mathcal{A}$ and $\mathcal{B}_n^x$
   (`ACC2024.tex`, Subsection II-B "Vectorizing the Density Matrix", lines 144–151)**:
   - *Source statement*: With $\vec{\mathcal{X}} = [\mathrm{Re}(\vec{R}'), \mathrm{Im}(\vec{R}')]'$,
     the source writes
     $$\mathcal{A} = \begin{bmatrix} \tilde{\mathcal{A}}^L & -\tilde{\mathcal{A}}^z \\
     \tilde{\mathcal{A}}^z & \tilde{\mathcal{A}}^L \end{bmatrix}, \qquad
     \mathcal{B}_n^x = \begin{bmatrix} 0 & -\tilde{\mathcal{B}}_n^x \\
     \tilde{\mathcal{B}}_n^x & 0 \end{bmatrix},$$
     where $\tilde{\mathcal{A}}^z = \frac{J}{4}(I_d \otimes \sigma_1^z \sigma_2^z -
     (\sigma_1^z \sigma_2^z)' \otimes I_d)$ and
     $\tilde{\mathcal{B}}_n^x = \frac{1}{2}(I_d \otimes \sigma_n^x - (\sigma_n^x)' \otimes I_d)$
     are real matrices.
   - *Discrepancy*: Multiplication by $-i$ on $v = \mathrm{Re}(v) + i\,\mathrm{Im}(v)$ maps
     $-i(\mathrm{Re}(v) + i\,\mathrm{Im}(v)) = \mathrm{Im}(v) - i\,\mathrm{Re}(v)$, which
     corresponds to the block matrix $\begin{bmatrix} 0 & M \\ -M & 0 \end{bmatrix}$ rather than
     $\begin{bmatrix} 0 & -M \\ M & 0 \end{bmatrix}$ (the latter corresponds to $+i[H, \rho]$ instead
     of $-i[H, \rho]$ in Eq. (1)).
   - *Formalization & Counterexample*: `Papers.arxiv_2410_01161.trueDriftMat` and
     `Papers.arxiv_2410_01161.trueCtrlXMat1` / `trueCtrlXMat2` use the exact real-imaginary block
     operator `complexToRealBlock`, and `paperCtrlXMat1_ne_trueCtrlXMat1` in
     `Papers/arxiv_2410_01161/LindbladVectorization.lean` proves that `paperCtrlXMat1` disagrees
     with the vectorized GKLS generator `-i[H, ρ]` on $\rho = |00\rangle\langle 10|$.

2. **Transpose vs. conjugate transpose in the vectorized Lindblad dissipator
   $\tilde{\mathcal{A}}^L$ (`ACC2024.tex`, Subsection II-B "Vectorizing the Density Matrix",
   line 138)**:
   - *Source statement*: For general Lindblad matrices $\Gamma_m$, the source writes
     $$\tilde{\mathcal{A}}^L = \sum_m \Gamma_m \otimes \Gamma_m -
     \frac{1}{2}(I_d \otimes \Gamma_m' \Gamma_m + \Gamma_m' \Gamma_m \otimes I_d).$$
   - *Discrepancy*: By Roth's Kronecker identity $\mathrm{vec}(A \rho B) = (B^\top \otimes A)
     \mathrm{vec}(\rho)$, the dissipator $\Gamma_m \rho \Gamma_m^\dagger -
     \frac{1}{2}\{\Gamma_m^\dagger \Gamma_m, \rho\}$ vectorizes to
     $$(\Gamma_m^\dagger)^\top \otimes \Gamma_m -
     \frac{1}{2}(I_d \otimes \Gamma_m^\dagger \Gamma_m + (\Gamma_m^\dagger \Gamma_m)^\top \otimes I_d)
     = \overline{\Gamma_m} \otimes \Gamma_m -
     \frac{1}{2}(I_d \otimes \Gamma_m^\dagger \Gamma_m + \Gamma_m^\top \overline{\Gamma_m} \otimes I_d),$$
     using the conjugate transpose $\Gamma_m^\dagger$ rather than the transpose $\Gamma_m'$. Note
     that for the paper's specific jump operators $\Gamma_z$ and $\Gamma_\pm$ with $\gamma \ge 0$,
     $i\sigma^y$ is real-valued, so $\Gamma_\pm$ are real and $\Gamma_m^\dagger = \Gamma_m^\top$;
     however, the general complex dissipator formula omits conjugation.
   - *Formalization & Counterexample*: `Papers.arxiv_2410_01161.driftSuperopMat` and
     `Papers.arxiv_2410_01161.trueDriftMat` implement the exact GKLS superoperator using
     $\Gamma_m^\dagger$, and `paperDriftMat_ne_trueDriftMat` in
     `Papers/arxiv_2410_01161/LindbladVectorization.lean` exhibits explicit two-qubit matrices
     $\Gamma = i|00\rangle\langle 00| + |01\rangle\langle 01|$ and $\rho = |01\rangle\langle 00|$
     for which the transpose formula disagrees with $\mathrm{vec}(\Gamma \rho \Gamma^\dagger -
     \frac{1}{2}\{\Gamma^\dagger \Gamma, \rho\})$.

## Source & Attribution

- **Title**: *Robust Quantum Gate Preparation in Open Environments*
- **Author(s)**: Luke S. Baker, Syed A. Shah, Anatoly Zlotnik, Andrei Piryatinski
- **Copyright**: Copyright © 2024 Luke S. Baker, Syed A. Shah, Anatoly Zlotnik, Andrei Piryatinski
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.01161v2 (`arXiv:2410.01161v2`); arXiv math.OC (2024, revised 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the mathematical models, derivations, optimal control formulations,
analytical convergence/reduction results, and benchmark quantum gate constructions in Sections II–IV
of `ACC2024.tex` (`arXiv:2410.01161`), verified under standard Lean
axioms:

- **Section II-A & II-B (`LindbladVectorization.lean`)**: Two-qubit Pauli operators
  $\sigma_1^m = \sigma^m \otimes I_2$, $\sigma_2^m = I_2 \otimes \sigma^m$, the interacting
  two-qubit Ising control Hamiltonian $H$, collective Lindblad jump operators
  $\Gamma_z, \Gamma_{\pm}$, the Markovian Gorini–Kossakowski–Sudarshan–Lindblad (GKLS) master
  equation generator $\mathcal{L}_{H,\Gamma}$ with trace- and Hermiticity-preservation, column-major
  matrix vectorization $\mathrm{vec}(\rho)$ with Roth's Kronecker identity
  $\mathrm{vec}(A\rho B) = (B^\top \otimes A)\mathrm{vec}(\rho)$, real-imaginary decomposition
  $\vec{\mathcal{X}} = [\mathrm{Re}(\mathrm{vec}(\rho)), \mathrm{Im}(\mathrm{vec}(\rho))]^\top \in
  \mathbb{R}^{32}$, and the exact equivalence between the parameterized GKLS generator and the
  bilinear state-space generator $\alpha \mathcal{A} + \beta \sum_{n,m} u_n^m \mathcal{B}_n^m$
  (including sharp resolution of two matrix-formula discrepancies documented in `## Formalization Notes`).
- **Section II-C (`LegendreGalerkin.lean`)**: Affine interval parameter transformations
  $\alpha(a) = \underline{\alpha}a + \overline{\alpha}$ and
  $\beta(b) = \underline{\beta}b + \overline{\beta}$ on $[-1, 1]$, $L^2([-1, 1])$-orthonormal
  Legendre basis polynomials $L_p$, Bonnet's three-term recurrence, symmetric tridiagonal
  Jacobi–Legendre matrices $C_\alpha, C_\beta$, Kronecker-product Galerkin system matrices
  $A = (C_\alpha \otimes I_{N_\beta + 1}) \otimes \mathcal{A}$ and
  $B_n^m = (I_{N_\alpha + 1} \otimes C_\beta) \otimes \mathcal{B}_n^m$, the bivariate
  $L^2([-1, 1]^2)$ Galerkin projection theorem, and the nominal singleton reduction at
  $N_\alpha = N_\beta = 0$.
- **Section III (`RobustOptimalControl.lean`)**: Orthonormal Legendre mode recovery,
  skew-symmetry of closed-system ($\gamma = 0$) two-qubit and tensor-Galerkin generators,
  orthogonality and Euclidean-norm preservation of step propagators $U_k = \exp(\Delta t\, G_k)$,
  piecewise-constant time discretization, exact propagator chain-rule sensitivity, commuting
  exponential derivative, approximate GRAPE Jacobian $Q$, equivalence of inner-product and
  squared-error objectives on equal-norm trajectories, closed-form global optimality and uniqueness
  of the unconstrained gradient ascent and Levenberg updates for all $\lambda > 0$, vanishing
  perturbation norm as $\lambda \to \infty$, and **Proposition 1**
  (`proposition_1_reduction_to_grape_and_levenberg`).
- **Section IV (`QuantumGateExamples.lean`)**: Computational basis states $|0\rangle, |1\rangle$ and
  $|00\rangle, |01\rangle, |10\rangle, |11\rangle$, two-qubit CNOT and SWAP quantum gate matrices
  (basis actions, Hermiticity, involution, unitarity in $\mathrm{U}(4)$, and trace), and the
  Section IV benchmark parameter configuration ($\alpha \in [0, 2]$, $\beta \in [0.8, 1.2]$,
  $J = 0.1$, $T = 1$, $K = 100$, $N_\alpha = 1$, $N_\beta = 2$, $u_{\min} = -10$, $u_{\max} = 10$)
  with exact verification of the $192 \times 400$ Jacobian dimensions.

Numerical Matlab `quadprog` solver trajectories and contour plots (`Fig. 1` and `Fig. 2`) in
Section IV are outside the scope of this formalization.

## Module Map

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2410.01161.lean` | Umbrella | Re-exports all four formalization modules |
| `Papers/arxiv-2410.01161/LindbladVectorization.lean` | Section II-A, II-B | `twoQubitHamiltonian`, `twoQubitJumpOp`, `twoQubitLindbladGen`, `realImagVec`, `realImagVec_twoQubitLindbladGen`, `paperCtrlXMat1_ne_trueCtrlXMat1`, `paperDriftMat_ne_trueDriftMat` |
| `Papers/arxiv-2410.01161/LegendreGalerkin.lean` | Section II-C | `affineParamMap`, `stdLegendreBasis`, `mul_stdLegendreBasis`, `integral_stdLegendreBasis_mul`, `legendreTridiagMat_isSymm`, `galerkin_projection_bilinear_rhs`, `galerkinDriftMat_zero_zero`, `galerkinCtrlMat_zero_zero` |
| `Papers/arxiv-2410.01161/RobustOptimalControl.lean` | Section III (Prop. 1) | `integral_truncatedLegendreState_mul`, `discreteTerminalState_dotProduct_self`, `hasDerivAt_discreteTerminalState_update`, `hasDerivAt_exp_add_smul_of_commute`, `innerProdObjective_le_iff_errorNormSqObjective_le`, `isGlobalMax_grapeGradientUpdate`, `isGlobalMin_levenbergUpdate`, `tendsto_normSq_updates_atTop`, `proposition_1_reduction_to_grape_and_levenberg` |
| `Papers/arxiv-2410.01161/QuantumGateExamples.lean` | Section IV | `cnotGateMat`, `cnotGateMat_mem_unitary`, `swapGateMat`, `swapGateMat_mem_unitary`, `paperGalerkinDriftMat`, `paperGalerkinCtrlMat`, `paperGrapeJacobian`, `paperGrapeJacobian_row_dim`, `paperGrapeJacobian_col_dim` |
