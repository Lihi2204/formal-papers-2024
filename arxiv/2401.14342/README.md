# Probing Quantum Entanglement from Quantum Correction to Newtonian Potential Energy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations in **arXiv:2401.14342v1**.

## Formalization Notes

The notes below record three mathematical discrepancies identified in the compiled LaTeX source of **arXiv:2401.14342v1** (`main.tex`), together with the corresponding Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2401_14342`.

---

### 1. Opposite-Displacement Diagonal Entries of $\widehat{V}_g$

- **Source Location**: `arXiv:2401.14342v1`, Section 3, Eq. (3.11) ($4 \times 4$ matrix display for $\widehat{V}_g$ preceding Eq. (3.12), lines 431–440 of `main.tex`), compared against Eqs. (3.13)–(3.14) (lines 453–458).
- **Note**: In the positional basis $\{|r_1^+ r_2^+\rangle, |r_1^+ r_2^-\rangle, |r_1^- r_2^+\rangle, |r_1^- r_2^-\rangle\}$, the matrix $\widehat{V}_g$ is printed as
  $$\mathrm{diag}(V_g - \delta V_g,\ \delta V_g,\ \delta V_g,\ V_g - \delta V_g).$$
  Under the Schrödinger evolution Eq. (3.6), $i\hbar\,\partial_\tau |\psi_{12}(\tau)\rangle = \widehat{V}_g |\psi_{12}(\tau)\rangle$, this matrix yields opposite-displacement phases $\phi^{+-} = \phi^{-+} = \delta V_g \tau / \hbar$ rather than the value $V_g \tau / \hbar$ stated in Eq. (3.14) (which reflects the full quantum-corrected potential $V_g = V_0 + \delta V_g$ for opposite-direction displacements, vs. $V_0 = V_g - \delta V_g$ for same-direction displacements), and produces a relative phase $(2\delta V_g - V_g)\tau/\hbar$ instead of $\delta V_g \tau / \hbar$.
- **Lean Counterexample**: `Papers.arxiv_2401_14342.printedGravPotentialMatrix_phase_ne` in [`Evolution.lean`](Papers/arxiv_2401_14342/Evolution.lean) proves on `Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ` that for $V_g = -1$, $\delta V_g = -1/4$, $\hbar = 1$, $\tau = 1$, the $(0,1)$-entry of $\exp(-i(\tau/\hbar)\,\widehat{V}_g^{\mathrm{printed}})$ is unequal to $\exp(-i V_g \tau / \hbar)$.
- **Formalized statement**: Defining `gravPotentialMatrix V_g δV_g` with diagonal entries $(V_g - \delta V_g, V_g, V_g, V_g - \delta V_g)$, theorems `gravTimeEvolutionMatrix_eq_diagonal`, `schrodinger_eq_evolvedBipartiteState`, `evolvedBipartiteState_eq_phases`, and `evolvedBipartiteState_eq_factored` prove that Schrödinger evolution holds for all $\tau \in \mathbb{R}$ and reproduces Eqs. (3.12)–(3.16).

---

### 2. Sign of $\delta\phi$ in Eq. (3.18) and Separability Condition Eq. (3.17)

- **Source Location**: `arXiv:2401.14342v1`, Section 3, Eq. (3.17) (lines 485–487) and Eq. (3.18) (lines 490–494), and Section 4 (lines 604–605 and 618–621).
- **Note**:
  1. Combining $\delta V_g = -\frac{\hbar G m_1 m_2}{d^3}\left(\frac{1}{m_1\omega_1} + \frac{1}{m_2\omega_2} + \frac{2}{\sqrt{m_1 m_2 \omega_1 \omega_2}}\right) < 0$ from Eq. (2.8) with $\delta\phi = \delta V_g \tau / \hbar$ from Eq. (3.15), Eq. (3.18) omits the minus sign and writes $\delta\phi = +\frac{G m_1 m_2 \tau}{d^3}\left(\frac{1}{m_1\omega_1} + \frac{1}{m_2\omega_2} + \frac{2}{\sqrt{m_1 m_2 \omega_1 \omega_2}}\right) > 0$.
  2. Condition Eq. (3.17) states that requiring $\delta\phi \ne 2\pi n$ for positive integers $n \in \mathbb{N}_{>0}$ ensures that $|\psi_{12}(\tau)\rangle$ cannot be factorized (is non-separable) and that $\varepsilon > 0$ and $S(\rho_1) > 0$. In fact, $|\psi_{12}(\tau)\rangle$ factors as a product state (and $\varepsilon = 0$, $S(\rho_1) = 0$) whenever $\delta\phi = k\pi$ for any integer $k \in \mathbb{Z}$, including odd multiples such as $\delta\phi = \pi$ and non-positive multiples such as $\delta\phi = -\pi$ or $\delta\phi = -2\pi$ (which are attained for physical positive $\tau > 0$ since $\delta\phi < 0$).
- **Lean Counterexamples**:
  - `Papers.arxiv_2401_14342.printedPhaseShift_ne_physicalPhaseShift` in [`Evolution.lean`](Papers/arxiv_2401_14342/Evolution.lean) proves that for all strictly positive $G, m_1, m_2, d, \omega_1, \omega_2, \tau > 0$, the printed expression in Eq. (3.18) disagrees with `physicalPhaseShift = δV_g * τ / ℏ < 0`.
  - `Papers.arxiv_2401_14342.exists_separable_of_ne_two_pi_nat` in [`Evolution.lean`](Papers/arxiv_2401_14342/Evolution.lean) and `Papers.arxiv_2401_14342.exists_physical_separable_of_ne_two_pi_nat` in [`EntanglementMeasures.lean`](Papers/arxiv_2401_14342/EntanglementMeasures.lean) construct explicit strictly positive physical parameters in the short-radius regime $r_1, r_2 < d / 100$ where $\delta\phi = -\pi \ne 2\pi n$ for every positive integer $n \in \mathbb{N}_{>0}$, yet `evolvedBipartiteState` is separable and both `linearEntanglementEntropy` and `vonNeumannEntropy` vanish.
- **Formalized statement**:
  - `inducedPhaseShift_quantumCorrection_eq` and `physicalPhaseShift_neg` establish $\delta\phi = -\frac{G m_1 m_2 \tau}{d^3}\left(\frac{1}{m_1\omega_1} + \frac{1}{m_2\omega_2} + \frac{2}{\sqrt{m_1 m_2 \omega_1 \omega_2}}\right) < 0$.
  - `isSeparable_evolvedBipartiteState_iff`, `not_isSeparable_evolvedBipartiteState_iff`, `linearEntanglementEntropy_reducedDensityLeft_pos_iff`, and `vonNeumannEntropy_reducedDensityLeft_pos_iff` prove that non-separability, $\varepsilon > 0$, and $S(\rho_1(\tau)) > 0$ hold if and only if $\delta\phi \notin \pi\mathbb{Z}$ (and in particular hold for all small positive interaction times $0 < \tau < \pi\hbar / |\delta V_g|$, `gravitational_entanglement_of_small_positive_time`).

---

### 3. Mass Index and Differentiation Variable in the Entanglement Force $F_{\mathrm{entg}}$

- **Source Location**: `arXiv:2401.14342v1`, Section 3, Eq. (3.19) and Eq. (3.20) for $F_{\mathrm{entg}}$ (lines 510–519 of `main.tex`).
- **Note**: Starting from $E_{\mathrm{entg}} \equiv \delta V_g < 0$ in Eq. (2.8), the printed expression in Eq. (3.20)
  $$F_{\mathrm{entg}}^{\mathrm{printed}} = \frac{\hbar G m_1 m_2}{d^3} \left[ \frac{1}{m_1 \omega_1^2} + \frac{1}{m_1 \omega_2^2} + \frac{1}{\sqrt{m_1 m_2}} \left( \frac{1}{\sqrt{\omega_1^3 \omega_2}} + \frac{1}{\sqrt{\omega_1 \omega_2^3}} \right) \right]$$
  writes $\frac{1}{m_1 \omega_2^2}$ in the second term instead of $\frac{1}{m_2 \omega_2^2}$ (breaking particle-exchange symmetry $(m_1, \omega_1) \leftrightarrow (m_2, \omega_2)$ in $+\left(\frac{\partial}{\partial\omega_1} + \frac{\partial}{\partial\omega_2}\right)\delta V_g > 0$, while carrying the opposite overall sign relative to $-\left(\frac{\partial}{\partial\omega_1} + \frac{\partial}{\partial\omega_2}\right)\delta V_g < 0$), and differentiates with respect to $(\omega_1, \omega_2)$ (scaling as $\hbar d^{-3}$, units of action) rather than with respect to the spatial separation $d$ (which gives $-\partial_d \delta V_g \propto \hbar d^{-4}$, units of force).
- **Lean Counterexample**: `Papers.arxiv_2401_14342.printedEntanglementForce_ne_repaired` and `Papers.arxiv_2401_14342.exists_printedEntanglementForce_counterexample` in [`Potential.lean`](Papers/arxiv_2401_14342/Potential.lean) prove that for all strictly positive parameters with $m_1 \ne m_2$ (witnessed concretely at $G = \hbar = m_1 = \omega_1 = \omega_2 = 1$, $m_2 = 2$, $d = 10$), `printedEntanglementForce` differs from `repairedFreqEntanglementForce` ($+\left(\frac{\partial}{\partial\omega_1} + \frac{\partial}{\partial\omega_2}\right)\delta V_g$), while `deriv_neg_entanglementEnergy_omega_sum` proves $-\left(\frac{\partial}{\partial\omega_1} + \frac{\partial}{\partial\omega_2}\right)\delta V_g = -\mathrm{repairedFreqEntanglementForce} < 0$.
- **Formalized statement**: `hasDerivAt_neg_entanglementEnergy_dist` proves the exact spatial force $-\frac{\partial(\delta V_g)}{\partial d} = -\frac{3\hbar G m_1 m_2}{d^4}\left(\frac{1}{m_1\omega_1} + \frac{1}{m_2\omega_2} + \frac{2}{\sqrt{m_1 m_2 \omega_1 \omega_2}}\right)$, `deriv_entanglementEnergy_omega_sum` proves $+\left(\frac{\partial}{\partial\omega_1} + \frac{\partial}{\partial\omega_2}\right)\delta V_g = \mathrm{repairedFreqEntanglementForce} = \frac{\hbar G m_1 m_2}{d^3}\left[\frac{1}{m_1\omega_1^2} + \frac{1}{m_2\omega_2^2} + \frac{1}{\sqrt{m_1 m_2}}\left(\frac{1}{\sqrt{\omega_1^3\omega_2}} + \frac{1}{\sqrt{\omega_1\omega_2^3}}\right)\right]$, and `deriv_neg_entanglementEnergy_omega_sum` proves $-\left(\frac{\partial}{\partial\omega_1} + \frac{\partial}{\partial\omega_2}\right)\delta V_g = -\mathrm{repairedFreqEntanglementForce}$.

## Source & Attribution

- **Title**: *Probing Quantum Entanglement from Quantum Correction to Newtonian Potential Energy*
- **Author(s)**: A. Belhaj, S. E. Ennadifi, L. Jebli
- **Copyright**: Copyright © 2024 A. Belhaj, S. E. Ennadifi, L. Jebli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14342 (`arXiv:2401.14342v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable mathematical results in Sections 2–4 of `arXiv:2401.14342v1` (with three statement and formula refinements recorded in `## Formalization Notes`) are formalized inside `namespace Papers.arxiv_2401_14342` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without external axiom pillars or unproven conjectures. Qualitative physical motivation and cosmological/collider commentary in Sections 1 and 5 are prose exposition and are not formalized.

## Module Overview & Source Correspondence

- **[`Papers.arxiv_2401_14342.Potential`](Papers/arxiv_2401_14342/Potential.lean)** — *Section 2 & Section 3 (Entanglement Energy and Force)*:
  - Classical Newtonian gravitational potential $V_0 = -G m_1 m_2 / d$ (`newtonianPotential`) and radial force derivative (`hasDerivAt_newtonianPotential`).
  - Size-dependent gravitational potential $V_r = -G m_1 m_2 / (d + \delta r_1 + \delta r_2)$ (`sizeDependentPotential`), exact second-order remainder identity (`sizeDependentPotential_sub_secondOrder`), quantitative bound for $|\delta r_1 + \delta r_2| \le d / 2$ (`abs_sizeDependentPotential_sub_secondOrder_le`), and $\mathcal{O}((\delta r_1 + \delta r_2)^3)$ asymptotic expansion as $\delta r_1 + \delta r_2 \to 0$ (`isBigO_sizeDependentPotential_sub_secondOrder`, `isBigO_sizeDependentPotential_sub_linear_reduced`).
  - Harmonic-oscillator position uncertainty scales $\delta r_i = \sqrt{\hbar / (m_i \omega_i)}$ (`oscillatorDisplacement`), exact algebraic derivation of the quantum-corrected gravitational potential $V_g(\omega_1, \omega_2)$ (`reducedSizePotential_oscillator_eq`, `quantumCorrectedPotential_eq_newtonian_add_correction`), and strict negativity $\delta V_g(\omega_1, \omega_2) < 0$ (`quantumCorrectionPotential_neg`).
  - Entanglement energy $E_{\mathrm{entg}} = \delta V_g$ (`entanglementEnergy`), spatial entanglement force $-\partial_d \delta V_g$ (`spatialEntanglementForce`, `hasDerivAt_neg_entanglementEnergy_dist`), repaired frequency-derivative expression $+(\partial_{\omega_1} + \partial_{\omega_2})\delta V_g$ (`repairedFreqEntanglementForce`, `deriv_entanglementEnergy_omega_sum`, together with $-(\partial_{\omega_1} + \partial_{\omega_2})\delta V_g = -\mathrm{repairedFreqEntanglementForce}$ via `deriv_neg_entanglementEnergy_omega_sum`), and counterexample `exists_printedEntanglementForce_counterexample`.

- **[`Papers.arxiv_2401_14342.Evolution`](Papers/arxiv_2401_14342/Evolution.lean)** — *Section 3 (Positional Qubits, Schrödinger Evolution, and Separability)*:
  - Single-particle positional qubit Hilbert spaces `SingleParticleSpace` (`EuclideanSpace ℂ (Fin 2)`), computational basis kets $|+\rangle, |-\rangle$ (`posKetPlus`, `posKetMinus`), and normalized initial superposition states `initialSingleState`.
  - Bipartite Hilbert space `BipartiteSpace` (`EuclideanSpace ℂ (Fin 2 × Fin 2)`), canonical linear equivalence `bipartiteTensorEquiv` from `SingleParticleSpace ⊗[ℂ] SingleParticleSpace`, and normalized initial product state `initialBipartiteState` (`initialBipartiteState_eq_tensor`, `initialBipartiteState_eq_basis_sum`).
  - Diagonal gravitational potential Hamiltonian `gravPotentialMatrix`, matrix-exponential unitary evolution `gravTimeEvolutionMatrix` (`gravTimeEvolutionMatrix_mem_unitaryGroup`), exact satisfaction of the Schrödinger differential equation $i\hbar\,\partial_\tau |\psi_{12}(\tau)\rangle = \widehat{V}_g |\psi_{12}(\tau)\rangle$ (`hasDerivAt_evolvedBipartiteState`, `schrodinger_eq_evolvedBipartiteState`), and basis/factored decompositions (`evolvedBipartiteState_eq_phases`, `evolvedBipartiteState_eq_factored`).
  - Exact $2 \times 2$ determinant criterion (`isSeparableBipartiteState_iff_det_eq_zero`) and phase characterization (`isSeparable_evolvedBipartiteState_iff`: separable iff $\delta\phi \in \pi\mathbb{Z}$), strict negativity of `physicalPhaseShift` (`physicalPhaseShift_neg`), and counterexamples (`printedGravPotentialMatrix_phase_ne`, `printedPhaseShift_ne_physicalPhaseShift`, `exists_separable_of_ne_two_pi_nat`).

- **[`Papers.arxiv_2401_14342.EntanglementMeasures`](Papers/arxiv_2401_14342/EntanglementMeasures.lean)** — *Section 4 (Density Matrices, Purity, Linear Entropy, von Neumann Entropy, and Physical Bridge)*:
  - General pure-state density matrices `pureDensityMatrix` (`isDensityMatrix_pureDensityMatrix`), purity `statePurity` ($1$ for pure states vs. $1/d$ for $d$-dimensional maximally mixed states: `statePurity_pureDensityMatrix`, `statePurity_maximallyMixed`), and linear entanglement entropy `linearEntanglementEntropy`.
  - Bipartite pure density matrix $\rho(\tau) = |\psi_{12}(\tau)\rangle\langle\psi_{12}(\tau)|$ (`bipartiteDensityMatrix`, `bipartiteDensityMatrix_entry_eq`) and exact partial-trace reduced density matrices $\rho_1(\tau) = \mathrm{Tr}_2 \rho(\tau)$ (`reducedDensityLeft`) and $\rho_2(\tau) = \mathrm{Tr}_1 \rho(\tau)$ (`reducedDensityRight`), proving $\rho_1(\tau) = \rho_2(\tau) = \frac{1}{2}\begin{pmatrix} 1 & \cos(\delta\phi) \\ \cos(\delta\phi) & 1 \end{pmatrix}$ (`reducedDensityLeft_eq`, `reducedDensityRight_eq`).
  - Reduced-state purity $\mathrm{Tr}(\rho_1(\tau)^2) = (1 + \cos^2(\delta\phi))/2$ (`statePurity_reducedDensityLeft`) and linear entanglement entropy $\varepsilon = (1 - \cos^2(\delta\phi))/2 = \sin^2(\delta\phi)/2$ (`linearEntanglementEntropy_reducedDensityLeft`, `linearEntanglementEntropy_reducedDensityLeft_pos_iff`).
  - Hadamard unitary diagonalization (`realCoherenceQubitDensity_eq_hadamard_conj`) and exact von Neumann entanglement entropy `Matrix.vonNeumannEntropy` (`vonNeumannEntropy_reducedDensityLeft`), nonnegativity (`vonNeumannEntropy_reducedDensityLeft_nonneg`), strict positivity iff non-separable (`vonNeumannEntropy_reducedDensityLeft_pos_iff`), universal qubit bound $S(\rho_1(\tau)) \le \log 2$ (`vonNeumannEntropy_reducedDensityLeft_le_log_two`), and exact maximal-entanglement characterization $S(\rho_1(\tau)) = \log 2 \iff \exists n \in \mathbb{Z},\ \delta\phi = (2n + 1)\pi/2$ (`vonNeumannEntropy_reducedDensityLeft_eq_log_two_iff`).
  - End-to-end physical system theorems (`gravitational_entanglement_of_small_positive_time`, `gravitational_maximal_entanglement_time`), physical counterexample (`exists_physical_separable_of_ne_two_pi_nat`), and non-degenerate intended-domain witness (`exists_intended_domain_gravitational_entanglement_witness`).

- **[`Papers.arxiv_2401_14342`](Papers/arxiv_2401_14342/)** — Umbrella module re-exporting all submodules above.
