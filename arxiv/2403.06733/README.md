# On the Construction of a Quantum Channel Corresponding to Non-Commutative Graph for a Qubit Interacting with Quantum Oscillator

Lean 4 formalization of G. G. Amosov, A. S. Mokeev, and A. N. Pechen,
*"On the construction of a quantum channel corresponding to non-commutative graph for a qubit
interacting with quantum oscillator"* (`arXiv:2403.06733v1`). All definitions, intermediate
constructions, lemmas, and theorems of the paper are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms or unproved
conjecture hypotheses.

## Formalization Notes

The notes below record two minor sign/convention discrepancies in the compiled source
`main.tex` of G. G. Amosov, A. S. Mokeev, and A. N. Pechen,
*"On the construction of a quantum channel corresponding to non-commutative graph for a qubit
interacting with quantum oscillator"* (`arXiv:2403.06733v1`, *Lobachevskii J. Math.*, **42**:10
(2021), 2280–2284), together with the formal counterexamples and amended statements in
`Papers/arxiv_2403_06733/JaynesCummingsHamiltonian.lean` and
`Papers/arxiv_2403_06733/JaynesCummingsSpectrum.lean`. Neither discrepancy affects Theorems 1 or 2,
the monotonicity threshold `K₀`, the Gazeau–Klauder coherent-state construction, or the main
Knill–Laflamme quantum anticlique result (`P₃`).

---

### 1. Ground-State Eigenenergy `E_{0, g}` (`main.tex` line 176, `arXiv:2403.06733v1`)

- **Source location**: Section 3, `main.tex` line 176 (`arXiv:2403.06733v1`), following the
  Hamiltonian display `\label{HAM}` (`main.tex` line 160) and detuning definition
  `Δ = ω_f - ω_s` (`main.tex` line 162).
- **Statement in source**: For the uncoupled ground state `|0, g⟩`, line 176 writes
  `E_{0, g} = (ω_f + Δ) / 2`.
- **Note**: Under the Hamiltonian
  `H = ω_f a⁺ a⁻ + (ω_s / 2) σ_z + (κ / 2)(σ⁻ a⁺ + σ⁺ a⁻)` with
  `a⁻ |0⟩ = 0`, `σ⁻ |g⟩ = 0`, and `σ_z |g⟩ = -|g⟩` (consistent with the excited/ground diagonal
  ordering `E_{n, ±} = ω_f(n - 1/2) ± (1/2)√(Δ² + κ² n)` on line 177, where at `κ = 0` the two
  levels in `{|n - 1, e⟩, |n, g⟩}` have energies `(n - 1)ω_f + ω_s/2 = ω_f(n - 1/2) - Δ/2` and
  `n ω_f - ω_s/2 = ω_f(n - 1/2) + Δ/2`), the action of `H` on `|0, g⟩` is
  `H |0, g⟩ = -(ω_s / 2) |0, g⟩ = ((Δ - ω_f) / 2) |0, g⟩`. Since `(ω_f + Δ) / 2 - (Δ - ω_f) / 2 = ω_f`
  and `ω_f > 0` by standing assumption (`main.tex` line 162), `(ω_f + Δ) / 2` never equals the
  eigenvalue of `H` on `|0, g⟩`.
- **Formal counterexample**: `Papers.arxiv_2403_06733.JCParams.paperGroundEnergy_ne_groundEnergy`
  and `Papers.arxiv_2403_06733.JCParams.exists_counterexample_groundEnergy` in
  `Papers/arxiv_2403_06733/JaynesCummingsHamiltonian.lean` (concretely instantiated at
  `ω_f = 1, ω_s = 1, κ = 0`).
- **Formalized statement**: `groundEnergy = -ω_s / 2 = (Δ - ω_f) / 2`
  (`JCParams.groundEnergy_eq`), verified to satisfy
  `H |0, g⟩ = E_{0, g} |0, g⟩` in `JCParams.jcHamiltonian_stateGround_zero`.

---

### 2. Non-Resonant Mixing Angle Sign Convention (`main.tex` lines 163–168, `arXiv:2403.06733v1`)

- **Source location**: Section 3, `main.tex` lines 163–168 (`arXiv:2403.06733v1`).
- **Statement in source**: For `Δ = ω_f - ω_s ≠ 0` and `n ∈ ℕ` (`n ≥ 1`), the dressed states are
  written as
  `|n, +⟩ = cos(θ_n / 2)|n - 1, e⟩ + sin(θ_n / 2)|n, g⟩` and
  `|n, -⟩ = sin(θ_n / 2)|n - 1, e⟩ - cos(θ_n / 2)|n, g⟩`
  with `θ_n = arctan(κ √n / Δ)` and eigenenergies
  `E_{n, ±} = ω_f(n - 1/2) ± (1/2)√(Δ² + κ² n)`.
- **Note**: On the invariant two-dimensional sector
  `span {|n - 1, e⟩, |n, g⟩}`, `H` has matrix
  `[[ (n - 1)ω_f + ω_s/2, κ√n / 2 ], [ κ√n / 2, n ω_f - ω_s/2 ]] = ω_f(n - 1/2) I + (1/2) [[-Δ, κ√n], [κ√n, Δ]]`.
  Because the `(1, 1)` entry carries `-Δ/2` rather than `+Δ/2`, diagonalizing with upper eigenvalue
  `ω_f(n - 1/2) + (1/2)√(Δ² + κ² n)` requires the mixing angle `α_n ∈ (0, π)` satisfying
  `cos α_n = -Δ / √(Δ² + κ² n)` and `sin α_n = κ√n / √(Δ² + κ² n)`, i.e.,
  `α_n = -θ_n` when `Δ < 0` and `α_n = π - θ_n` when `Δ > 0`. Using `θ_n = arctan(κ√n / Δ) ∈ (-π/2, π/2)`
  directly makes `cos θ_n > 0` whenever `κ > 0, Δ ≠ 0` and `sin θ_n < 0` for `Δ < 0`, so
  `paperDressedPlus n` is not an eigenvector of `H` for any scalar `λ` when `κ > 0` and `Δ ≠ 0`
  (and at `κ = 0, Δ > 0`, `θ_n = 0` assigns `|n - 1, e⟩` with energy `E_{n, -}` to `|n, +⟩`).
- **Formal counterexamples**:
  `Papers.arxiv_2403_06733.JCParams.exists_counterexample_paperDressedPlus_detuning_gt_zero`
  (`ω_f = 4, ω_s = 1, κ = 4`, `Δ = 3 > 0`, `n = 1`) and
  `Papers.arxiv_2403_06733.JCParams.exists_counterexample_paperDressedPlus_detuning_lt_zero`
  (`ω_f = 1, ω_s = 4, κ = 4`, `Δ = -3 < 0`, `n = 1`) in
  `Papers/arxiv_2403_06733/JaynesCummingsHamiltonian.lean`.
- **Formalized statement**: `JCParams.mixingAngle n = Real.arccos (-Δ / √(Δ² + κ² n))` (related to
  `θ_n` by `JCParams.mixingAngle_eq_neg_paperMixingAngle_of_detuning_lt_zero` and
  `JCParams.mixingAngle_eq_pi_sub_paperMixingAngle_of_detuning_gt_zero`), for which
  `JCParams.jcHamiltonian_dressedPlus`, `JCParams.jcHamiltonian_dressedMinus`, and
  `JCParams.jcHamiltonian_dressedVec` prove exact eigenvector equations across all regimes
  (`Δ < 0`, `Δ = 0`, and `Δ > 0`, for all `κ ≥ 0`).

## Source & Attribution

- **Title**: *On the construction of a quantum channel corresponding to non-commutative graph for a qubit interacting with quantum oscillator*
- **Author(s)**: G. G. Amosov, A. S. Mokeev, A. N. Pechen
- **Copyright**: Copyright © 2024 G. G. Amosov, A. S. Mokeev, A. N. Pechen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.06733 (`arXiv:2403.06733v1`); DOI: https://doi.org/10.1134/S1995080221100036; Lobachevskii J. Math., 42:10 (2021), 2280-2284
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary & Scope

1. **Generalized Quantum Channels Generated by POVMs (Section 2)**:
   Given a complex Hilbert space `H`, a `σ`-finite measure space `(Ω, ν)`, and a positive
   operator-valued measure `M(dω) = P(ω) ν(dω)` represented by an operator-valued density
   (`OperatorDensityPOVM H ν`), we construct the generalized Heisenberg channel
   `Φ* : B(H ⊗ L²(Ω)) → B(H)` via the Stinespring isometry `(V ψ)(ω) = P(ω)^{1/2} ψ`, together
   with the finite-partition simple-function step approximants `Φ_N*` and the predual
   state normalization identity.
   - **Theorem 1**: `Φ*` is unital, normal (ultraweakly continuous), completely
     positive, and satisfies the exact trace-class duality formula
     `Tr(ρ Φ*(x ⊗ f)) = ∫_Ω f(ω) Tr(P(ω)^{1/2} ρ P(ω)^{1/2} x) dν(ω)` and norm bound
     `‖Tr(ρ Φ*(x ⊗ f))‖ ≤ ‖f‖_{L^∞} ‖ρ‖_1 ‖x‖`.
   - **Theorem 2**: For the graph channel `Ψ̂*(f) = Φ*(I ⊗ f) = ∫_Ω f(ω) P(ω) dν`, evaluating on measurable indicators recovers `Ψ̂*(χ_B) = M(B)`, the
     elementary tensor algebra `B(H) ⊗ L^∞(Ω)` commutes with the abelian environment algebra
     `I ⊗ L^∞(Ω)`, the norm and ultraweak closures of the range of `Ψ̂*` coincide with the POVM
     non-commutative operator graph `𝒱`, and Knill–Laflamme quantum anticliques are preserved.

2. **Jaynes–Cummings Model, Gazeau–Klauder Dynamical POVM & Quantum Anticlique (Section 3)**:
   On the composite Hilbert space `H = ℓ²(ℕ, ℂ) ⊗ ℂ²`, we construct the bosonic ladder operators
   `a⁺, a⁻`, qubit Pauli operators `σ_z, σ⁺, σ⁻`, and rotating-wave Jaynes–Cummings Hamiltonian
   `H = ω_f a⁺ a⁻ + (ω_s / 2) σ_z + (κ / 2)(σ⁻ a⁺ + σ⁺ a⁻)`, verify the complete
   orthonormal dressed eigenbasis and Schrödinger generator equation
   `d/dt U_t ψ = -i U_t (H ψ)` on the dense Fock–qubit core, and prove strict monotonicity of the
   upper branch `J_k = E_{k + 1, +}` and the lower branch `S_{k + K₀} = E_{k + K₀, -}` above the
   explicit threshold `K₀ ≥ max(3, M₀)`.
   - Using the Stieltjes moment theory for shifted square-root spectral increments, we construct
     the `σ`-finite Gazeau–Klauder radial moment measures `τ₁(x) dx` and `τ₂(x) dx`, unit-norm
     Gazeau–Klauder coherent states `|J, x, y⟩ ∈ H₁` and `|S, x, y⟩ ∈ H₂` satisfying temporal
     stability `U_t |J, x, y⟩ = |J, x, y + t⟩`, `U_t |S, x, y⟩ = |S, x, y + t⟩` and the spectral
     action identities, and both the classical Cesàro ergodic phase mean and an exact band-limited
     Fejér Borel probability measure `μ(dy)` on `ℝ` (supported within the uniform spectral gap) so
     that `(Ω, ν)` is genuinely `σ`-finite as required by Section 2.
   - Assembling `M = M₁ ⊕ M₂ ⊕ M₃` on `Ω = ℝ² ⊕ ℝ² ⊕ {pt}`, we verify the full
     `OperatorDensityPOVM` resolution `M₁(ℝ²) + M₂(ℝ²) + M₃({pt}) = P₁ + P₂ + P₃ = I`, unitary
     orbit covariance, instantiation of Theorems 1 and 2, and the main error-correction theorem:
     `H₃` (`dim H₃ = K₀ ≥ 3`) is an explicit Knill–Laflamme quantum anticlique for the generated
     non-commutative operator graph (while the full space `⊤` is not an anticlique).

## Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Contents |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2403_06733/GeneralizedChannel.lean` | `generalizedDualChannel`, `simpleStepDualTensor`, `generalizedChannel_trace_duality`, `graphChannelDual`, `complementaryChannel_determines_operatorGraph`, `complementaryChannel_quantumAnticlique_iff` |
| Section 3 (Hilbert space, splitting `H₁ ⊕ H₂ ⊕ H₃`) | `Papers/arxiv_2403_06733/JaynesCummingsSpectrum.lean` | `JCHilbertSpace`, `JCParams`, `dressedBasis`, `unitaryEvolution`, `thresholdM0`, `thresholdK0`, `subspace1`, `subspace2`, `subspace3`, `finrank_subspace3` |
| Section 3 (`\label{HAM}`, Schrödinger generator, formalization notes counterexamples) | `Papers/arxiv_2403_06733/JaynesCummingsHamiltonian.lean` | `fockCreateEnd`, `fockAnnihilateEnd`, `pauliZCLM`, `jcHamiltonian`, `jcHamiltonian_dressedVec`, `hasDerivAt_unitaryEvolution_of_mem_jcDomain` |
| Section 3 (spectral weights `c_k^{(1,2)}` & Stieltjes radial measures `τ₁, τ₂`) | `Papers/arxiv_2403_06733/GazeauKlauderMeasures.lean` | `gkWeight1`, `gkWeight2`, `gkNormSq1`, `gkNormSq2`, `gkRadialMeasure1`, `gkRadialMeasure2`, `integrable_and_integral_gkRadialMeasure1`, `integrable_and_integral_gkRadialMeasure2` |
| Section 3 (Gazeau–Klauder coherent states `\|J, x, y⟩`, `\|S, x, y⟩` & phase measures) | `Papers/arxiv_2403_06733/GazeauKlauderStates.lean` | `gkState1`, `gkState2`, `unitaryEvolution_gkState1`, `unitaryEvolution_gkState2`, `gkState1_action_identity`, `gkState2_action_identity`, `jcPhaseMeasure`, `tendsto_cesaro_exp_mul` |
| Section 3 (`M = M₁ ⊕ M₂ ⊕ M₃`, Theorems 1–2 instantiation, quantum anticlique `P₃`) | `Papers/arxiv_2403_06733/GazeauKlauderPOVM.lean` | `jcPOVM`, `jcPOVM_measure_decomp`, `unitaryEvolution_conj_jcPOVMDensity`, `jcGeneralizedDualChannel_properties`, `jcComplementaryChannel_determines_operatorGraph`, `isQuantumAnticlique_jcPOVM_ultraweakOperatorGraph`, `isQuantumAnticlique_jcGraphChannelDual`, `exampleJCParams_joint_nonvacuity` |
| Top-level export | `Papers/arxiv_2403_06733.lean` | Re-exports all six paper modules |
