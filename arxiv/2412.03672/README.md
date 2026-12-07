# Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Harish S. Bhat, Hardeep Bassi, and Christine M. Isborn, *"Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory"* (`arXiv:2412.03672v1`, 2024), carried out under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `sorry` or custom axioms.

## Source & Attribution

- **Title**: *Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory*
- **Author(s)**: Harish S. Bhat, Hardeep Bassi, Christine M. Isborn
- **Copyright**: Copyright © 2024 Harish S. Bhat, Hardeep Bassi, Christine M. Isborn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.03672 (`arXiv:2412.03672v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical models, equations, well-posedness and conservation laws, adjoint recursions, parameter sensitivity formulas, and gradient identities in Sections 1–4 and the Appendix (Equations 1–35) of `arXiv:2412.03672v1`, together with concrete STO-3G molecular system benchmarks (`H₂`, `HeH⁺`, and `LiH`).

- **Continuous-Time Formulation & Global Well-Posedness (Sections 1 & 2.1, Eq. 1–8)**: Continuous-time Time-Dependent Hartree-Fock (TDHF) and Liouville-von Neumann (LvN) equations on complex `N × N` density matrices, global existence and uniqueness on `[0, T]` for continuous-time nonlinear TDHF and linear LvN matrix ODEs, unconditional conservation of trace, Hermitian symmetry, idempotency, and Frobenius norm, sharp quantum state fidelity bounds `[0, N_e / 2]`, continuous optimal control objective lower bounds, an exact analytic Pauli-`X` LvN state-transfer witness, and zero-hypothesis non-constant trajectory witnesses for the STO-3G `H₂` / `HeH⁺` and `LiH` benchmarks.
- **Discrete-Time MMUT Propagation (Section 2.2, Eq. 9–10)**: Modified Midpoint Unitary Transform (MMUT) propagators and leapfrog trajectories with exact discrete-time conservation of Hermiticity, idempotency, trace, and fidelity bounds.
- **Real Parameterization & Dipole Control (Section 3.1, Eq. 11–12)**: Explicit basis of `S(N)` (`N × N` complex Hermitian matrices), row-major vectorization `vec`, isomorphism `unvec : S(N) ≃ₗ[ℝ] ℝ^{N²}`, dipole feedback potential `V^{ext}(P; θ)`, and its four-index Jacobian `∂V^{ext}/∂P`.
- **Discrete Lagrangian, Adjoint Recursion, & Parameter Gradients (Sections 3.2–3.4 & 4.2, Eq. 13–27)**: Discrete optimal control objective `J(θ)`, mean-rescaled variant `J_rescaled(θ)`, real-valued Lagrangian `L(P, Λ, θ)`, equivalence between `∇_Λ L = 0` and MMUT feasibility, matrix exponential Fréchet sensitivity tensors `ζ^{k,-}` and `ζ^{k,+}`, terminal fidelity gradient, backward discrete-time adjoint recursion, state stationarity `∇_P L = 0`, Lagrangian parameter gradient `∇_θ L`, and equality `∇_θ J(θ) = ∇_θ L(P, Λ, θ)` along feasible MMUT trajectories and adjoint trajectories.
- **Density-Dependent Field-Free Hamiltonian Note**: Section 3.3 of the source omits `∂H₀/∂P` when differentiating `U^k` with respect to `P^k`; the formalization provides both the constant-`H₀` specialization (`paperAdjointSeq`) and the full density-dependent formulation (`repairedAdjointSeq`), along with an explicit `2 × 2` counterexample separating them (see `## Formalization Notes` below).
- **Neural Network & STO-3G Molecular Benchmarks (Section 4)**: Smooth `Real.softplus` and `10 tanh` activations, dense feedforward `NeuralNetwork.ANN` architectures (`45`-parameter 2-hidden-layer and `203`-parameter 3-hidden-layer networks), STO-3G configurations (`H₂`, `HeH⁺`, `LiH`), and joint non-vacuity and gradient witnesses. Experimental optimizer runs (L-SR1 trust-region iterations, Gaussian electronic structure orbital data generation, and numerical plots) are computational experiments outside the deductive theorem scope.

## Formalization Notes

1. **Omission of `∂H₀ / ∂P` in the Section 3.3 Adjoint Recursion** (`BhatBassiIsborn2025.tex:224-292`, `arXiv:2412.03672v1`, Eqs. (18), (20), (24), and (25), labels `eqn:deltaUk`, `eqn:deltaUkdagger`, `eqn:firstlambdastep`, `eqn:nextlambdastep` following `eqn:deltaUkDEF` (17) and `eqn:deltaUkdaggerDEF` (19)):
   - **Clarification**: In Section 1 (`eqn:hfham`, lines 64–68; line 93), the total Hartree-Fock Hamiltonian `H(P, t) = H₀(P) + V^{ext}(P; θ)` depends on the $1$-electron reduced density matrix $P$ through the field-free Fock operator $H_0(P)$. When computing the first variation $\delta U^k = \frac{d}{d\epsilon}\big|_{\epsilon=0} \exp(-2i \Delta t H(P^k + \epsilon \delta P^k, k\Delta t; \theta))$ (`eqn:deltaUkDEF`, Eq. (17), line 227), lines 235–238 replace $\frac{d}{d\epsilon}\big|_{\epsilon=0} H(P^k + \epsilon \delta P^k, k\Delta t; \theta)$ by $\frac{\partial V^{\text{ext}}}{\partial P}(P^k, k\Delta t; \theta) : \delta P^k$, omitting the contribution $\frac{\partial H_0}{\partial P}(P^k) : \delta P^k$ from the density-dependent field-free Hamiltonian. Thus Eqs. (18), (20), (24), and (25) yield exact state stationarity $\nabla_P L = 0$ when $H_0$ is independent of $P$, while for density-dependent $H_0(P)$ restoring $\partial H_0 / \partial P$ is necessary for $\nabla_P L = 0$ and for $\nabla_\theta \mathcal{J}(\theta) = \nabla_\theta L(P, \Lambda, \theta)$.
   - **Formalized counterexample**: In `Papers/arxiv_2412_03672/AdjointCounterexample.lean`, we construct a concrete $2 \times 2$ density-dependent Hartree-Fock system on canonical matrix carriers satisfying all standing assumptions (`Papers.arxiv_2412_03672.errataHartreeFockH0`, Hermitian idempotent trace-$1$ initial state `errataHartreeFockP0`, target `twoLevelPT`, `dt = 1`, `K = 2`, `θ = 0`, and feasible MMUT trajectory `errataHartreeFockTraj`):
     - `Papers.arxiv_2412_03672.errata_paperAdjointSeq_zero_entry`: the recursion omitting $\partial H_0 / \partial P$ (`paperAdjointSeq`) has $(0, 0)$ entry `0` at $k = 0$ ($\lambda^1$).
     - `Papers.arxiv_2412_03672.errata_repairedAdjointSeq_zero_entry`: the full recursion including $\partial H_0 / \partial P$ (`repairedAdjointSeq`) has $(0, 0)$ entry `-1` at $k = 0$ ($\lambda^1$).
     - `Papers.arxiv_2412_03672.errata_paperAdjointSeq_ne_repairedAdjointSeq`: `paperAdjointSeq ≠ repairedAdjointSeq`.
     - `Papers.arxiv_2412_03672.errata_paperAdjointSeq_not_hermitian_stationary`: `paperAdjointSeq` fails state stationarity of the Lagrangian even over Hermitian variations $\delta P$.
     - `Papers.arxiv_2412_03672.errata_repairedAdjointSeq_stationary`: `repairedAdjointSeq` satisfies exact state stationarity over all complex matrix variations $\delta P$.
   - **Repaired formulation**: Using `totalHamiltonianJac H0Jac model Q θ := H0Jac Q + externalPotentialJac model Q θ` (with `zetaMinus`, `zetaPlus` in `PropagatorSensitivity.lean` and `adjointStep`, `repairedAdjointSeq` in `AdjointRecursion.lean`), full state stationarity `∇_P L = 0` holds if and only if `Λ = repairedAdjointSeq ...` (`Papers.arxiv_2412_03672.state_stationarity_iff_repairedAdjointSeq`), the constant-$H_0$ specialization (`Papers.arxiv_2412_03672.state_stationarity_iff_paperAdjointSeq_of_const_H0`) recovers Section 3.3 verbatim, and `Papers.arxiv_2412_03672.hasGradientAt_discreteObjective_eq_lagrangianParamGrad` proves `∇_θ J(θ) = ∇_θ L(P, Λ, θ)` along feasible MMUT trajectories.

2. **Grouping Parentheses in Equations (21) and (23)** (`BhatBassiIsborn2025.tex:262,277`, `arXiv:2412.03672v1`, labels `eqn:fidelityderiv` and `eqn:fincond`):
   - **Clarification**: In Eq. (21) and Eq. (23), $\partial/\partial P^K \bigl(\frac{\rho}{2} \mathcal{F}(P^K, P_T)^2\bigr)$ is written as $\rho \mathcal{F}(P^K, P_T) \sum_{j=1}^N v_j v_j^\dagger P^K P_T + P_T P^K v_j v_j^\dagger$ without outer parentheses grouping $(v_j v_j^\dagger P^K P_T + P_T P^K v_j v_j^\dagger)$ under the sum over $j = 1, \dots, N$.
   - **Repaired formulation**: Grouping both terms inside the sum (`Papers.arxiv_2412_03672.fidelityGradEigen` in `AdjointRecursion.lean`), eigenvector completeness yields `Papers.arxiv_2412_03672.fidelityGradEigen_eq_fidelityGrad`, and `Papers.arxiv_2412_03672.hasDerivAt_fidelity_sq` proves this equals the exact directional derivative of $\frac{\rho}{2}\mathcal{F}(P^K, P_T)^2$.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
| --- | --- | --- |
| Overview & re-exports | Top-level entry module (`arXiv:2412.03672v1`) | `Papers/arxiv_2412_03672.lean` |
| Appendix (Eq. 28–35) | Frobenius inner product, four-index tensor contractions, eigenvector completeness | `Papers/arxiv_2412_03672/FrobeniusAndTensors.lean` |
| Sections 1 & 2.1 (Eq. 1–8) | Continuous TDHF/LvN dynamics, conservation laws, fidelity bounds, objective | `Papers/arxiv_2412_03672/ContinuousTDHF.lean` |
| Sections 1, 2.1 & 4 (Eq. 1–8) | Global existence & uniqueness for continuous TDHF/LvN ODEs, unconditional conservation/control corollaries, analytic & molecular witnesses | `Papers/arxiv_2412_03672/ContinuousTDHFExistence.lean` |
| Section 2.2 (Eq. 9–10) | MMUT unitary propagators, trajectory recursion, discrete invariants | `Papers/arxiv_2412_03672/DiscreteMMUT.lean` |
| Section 3.1 (Eq. 11–12) | Hermitian basis, `vec`, `repMatrix`, `unvec` real isomorphism | `Papers/arxiv_2412_03672/RealRepresentation.lean` |
| Section 3.1 | Dipole feedback potential `V^{ext}(P; θ)` and Jacobian `∂V^{ext}/∂P` | `Papers/arxiv_2412_03672/DipoleControl.lean` |
| Sections 3.2–3.3 (Eq. 13–15) | Discrete objectives, Lagrangian, MMUT residual, adjoint stationarity `↔` feasibility | `Papers/arxiv_2412_03672/DiscreteLagrangian.lean` |
| Section 3.3 (Eq. 17–20) | Matrix exponential Jacobian tensor and `ζ^{k,-}`, `ζ^{k,+}` sensitivities | `Papers/arxiv_2412_03672/PropagatorSensitivity.lean` |
| Section 3.3 (Eq. 21, 23–25) | Fidelity gradient, spectral form, backward adjoint recursion & Hermiticity | `Papers/arxiv_2412_03672/AdjointRecursion.lean` |
| Section 3.3 (Eq. 16, 22–25) | Lagrangian state variation, stationarity `↔` adjoint recursion, constant-`H₀` case | `Papers/arxiv_2412_03672/AdjointState.lean` |
| Section 3.3 (counterexample) | `2 × 2` density-dependent Hartree-Fock counterexample separating recursions | `Papers/arxiv_2412_03672/AdjointCounterexample.lean` |
| Sections 3.4 & 4.2 (Eq. 26–27) | Parameter sensitivities `∂V^{ext}/∂θ_m`, `∂U^k/∂θ_m`, and `∇_θ L` | `Papers/arxiv_2412_03672/ParameterSensitivities.lean` |
| Sections 3.4 & 4.2 | Joint Fréchet differentiability of `L`, `HasGradientAt L`, weighted state stationarity | `Papers/arxiv_2412_03672/LagrangianGradient.lean` |
| Sections 3.4 & 4.2 | Equality `∇_θ J(θ) = ∇_θ L(P, Λ, θ)` and benchmark gradient witnesses | `Papers/arxiv_2412_03672/ParameterGradient.lean` |
| Section 4 | `Real.softplus`, `10 tanh`, and 45-/203-parameter `NeuralNetwork.ANN` controls | `Papers/arxiv_2412_03672/NeuralNetworkModels.lean` |
| Section 4 | STO-3G `H₂`, `HeH⁺`, `LiH` problem parameters and joint non-vacuity witnesses | `Papers/arxiv_2412_03672/MolecularBenchmarks.lean` |
