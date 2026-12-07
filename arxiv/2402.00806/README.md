# Linearly Coupled Quantum Harmonic Oscillators and Their Quantum Entanglement (`arXiv:2402.00806v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This folder formalizes D. N. Makarov and K. A. Makarova, *Linearly coupled quantum harmonic oscillators and their quantum entanglement* (`arXiv:2402.00806v1`), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with every declaration placed strictly inside `namespace Papers.arxiv_2402_00806`.

## Formalization Notes

The notes below record statement discrepancies and clarifying conditions identified when formalizing D. N. Makarov and K. A. Makarova, *Linearly coupled quantum harmonic oscillators and their quantum entanglement* (`arXiv:2402.00806v1`, `Article.tex`). All counterexample, discrepancy-witness, and repair theorems listed below are verified in `namespace Papers.arxiv_2402_00806` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Self-adjointness condition for coordinate-momentum coupling (Eqs. (1) and (3))

- **Source location**: `Article.tex:47–52` (Eq. (1)), `Article.tex:78–85` (Eq. (3)).
- **Note**: Eq. (1) writes $\hat{H}_{\mathrm{int}} = i k_1 x_1 \hat{p}_2 + i k_2 x_2 \hat{p}_1 + k_3 x_1 x_2 - k_4 \hat{p}_1 \hat{p}_2$ with $\hat{p}_j = -i\hbar \partial/\partial x_j$, yielding dimensionless cross-terms $A_{12} x_1 \partial_{x_2} + A_{21} x_2 \partial_{x_1}$ in Eq. (3) with $A_{12} = \hbar k_1 \sqrt{m_2\omega_2/(m_1\omega_1)}$ and $A_{21} = \hbar k_2 \sqrt{m_1\omega_1/(m_2\omega_2)}$. Because $[x_1, \hat{p}_2] = 0$ and $\partial_{x_j}^\dagger = -\partial_{x_j}$, a nonzero real coupling coefficient $k_1 \in \mathbb{R}$ (yielding real $A_{12}$) produces an anti-Hermitian operator $A_{12} x_1 \partial_{x_2}$ rather than a Hermitian Hamiltonian. For example, $k_1 = 1$, $k_2 = k_3 = k_4 = 0$ yields a non-Hermitian Fock matrix.
- **Counterexample theorem**: `Papers.arxiv_2402_00806.real_momentum_coupling_nonHermitian` (`Hamiltonian.lean`) proves `¬ (rwaFockMatrix 1 1 1 A₁₂ A₂₁ B C 1).IsHermitian` for $k_1 = 1, k_2 = k_3 = k_4 = 0$.
- **Formalization**: `isHermitian_rwaFockMatrix_iff` proves that for $S > 0$ the RWA Fock block is Hermitian if and only if `A₁₂.re = A₂₁.re ∧ B.im = C.im`. For both the full Hamiltonian (`isHermitian_fullFockMatrix_of_imag_real`) and every RWA sector (`isHermitian_rwaFockMatrix_of_imag_real`), self-adjointness holds whenever $A_{12}, A_{21} \in i\mathbb{R}$ (equivalently $k_1, k_2 \in i\mathbb{R}$) and $B, C \in \mathbb{R}$ ($k_3, k_4 \in \mathbb{R}$).

### 2. Zero-point energy offset between Eq. (2) and Eq. (3)

- **Source location**: `Article.tex:54–59` (Eq. (2)), `Article.tex:78–85` (Eq. (3)).
- **Note**: Eq. (2) writes the free part as $\sum_{i=1}^2 \hbar\omega_i \hat{a}_i^\dagger \hat{a}_i$, whereas Eq. (3) includes the zero-point energy $\frac{1}{2}\hbar(\omega_1 + \omega_2)$ via $\frac{1}{2}\hbar\omega_i (-\partial_{x_i}^2 + x_i^2) = \hbar\omega_i (\hat{a}_i^\dagger \hat{a}_i + \frac{1}{2})$.
- **Resolution**: `ladderHamiltonianOp` and `dimlessHamiltonianOp_eq_ladder` (`Hamiltonian.lean`) retain the exact $\frac{1}{2}\hbar(\omega_1 + \omega_2)$ zero-point shift from Eq. (3) (which contributes only a global phase to time evolution).

### 3. Figure 1 summary legend duplication (`fig_1.pdf`)

- **Source location**: `Article.tex:62–64` (`fig_1.pdf`).
- **Note**: The bottom summary line in the legend box of `fig_1.pdf` prints $\hat{H}_{\mathrm{int}} = \hat{H}_{\mathrm{int},1} + \hat{H}_{\mathrm{int},1} + \hat{H}_{\mathrm{int},3} + \hat{H}_{\mathrm{int},4}$, repeating $\hat{H}_{\mathrm{int},1}$ instead of $\hat{H}_{\mathrm{int},2}$ (even though the second entry directly above it defines $\hat{H}_{\mathrm{int},2} = i k_2 x_2 \hat{p}_1$, matching Eq. (1)).
- **Resolution**: `physHamiltonianOp` (`Hamiltonian.lean`) uses the four distinct couplings from Eq. (1).

### 4. Exact Eq. (3) vs. RWA / weak-coupling regime and Eqs. (5)–(6) phase / $\hbar$ conventions

- **Source location**: `Article.tex:95–116` (Eqs. (5)–(6)), `Article.tex:260`, `Article.tex:405` (Eq. (Ap.19)).
- **Discrepancies**:
  1. Without the rotating-wave approximation (omitting the counter-rotating terms $\alpha \hat{a}_1 \hat{a}_2 + \delta \hat{a}_1^\dagger \hat{a}_2^\dagger$) or the weak-coupling limit $\{A_{12}, A_{21}, B, C\} \ll \hbar\omega_i$, the exact Hamiltonian Eq. (3) does not conserve total excitation number $n + m = s_1 + s_2$.
  2. Eq. (5) expresses the RWA Fock expansion `c_{n,m}` using `transitionCoeff`, which depends only on `R` and `φ` and omits the coupling-phase gauge `(-star (rwaBeta A₁₂ A₂₁ B C) / ‖rwaBeta A₁₂ A₂₁ B C‖)^n`. Thus `rwaFockCoeff` and `transitionCoeff` agree up to an `n`-independent global phase `z₀` together with that explicit single-mode basis gauge (leaving all probabilities `|c_{n,m}|^2 = schmidtMode s₁ s₂ n R` unchanged).
  3. Eq. (6) (`Article.tex:111`) writes $\Omega = \frac{1}{\hbar}\sqrt{|B - C|^2 + |A_{12} - A_{21}|^2}$, whereas Eq. (Ap.19) (`Article.tex:405`) omits $1/\hbar$ following the Appendix convention $\hbar = 1$ (`Article.tex:260`).
- **Counterexample theorems**:
  - `Papers.arxiv_2402_00806.unapproximated_hamiltonian_not_number_conserving` (`Hamiltonian.lean`) proves that for $k_3 = 1$, $k_1 = k_2 = k_4 = 0$, the exact Fock matrix element between $|0, 0\rangle$ and $|1, 1\rangle$ is $1/2 \neq 0$.
  - `Papers.arxiv_2402_00806.no_global_phase_rwaFockCoeff_eq_transitionCoeff` (`SchrodingerSolution.lean`) proves that no `n`-independent global phase `z` equates `rwaFockCoeff` to `transitionCoeff` in general, both for real `B = 1` under the canonical `(cos φ, sin φ)` branch and for complex `A₁₂ = I, B = 1` across every `φ` with `cos φ = 0`.
- **Repairs**:
  1. `rwaHamiltonianOp_eq_dimless_of_counterRotating_zero` and `schrodinger_rwaWaveFun` (`SchrodingerSolution.lean`) prove that Eq. (5) gives an exact solution to the time-dependent Schrödinger equation for `rwaHamiltonianOp` (and for `dimlessHamiltonianOp` whenever $\alpha = \delta = 0$).
  2. `rwaFockCoeff_eq_phase_mul_transitionCoeff` (`SchrodingerSolution.lean`) establishes the exact decomposition `rwaFockCoeff ... n t = z₀ * (-star β_rwa / ‖β_rwa‖)^n * transitionCoeff ...` with `z₀` independent of `n`, and `normSq_rwaFockCoeff_eq_schmidtMode` verifies equality of all state probabilities.
  3. `tendsto_exp_fullFockMatrix_sub_rwa_zero` (`AppendixWeakCoupling.lean`) proves on every finite Fock truncation `(Fin (M + 1) × Fin (M + 1))` that at Rabi timescales $t = \tau/\lambda$ as $\lambda \to 0^+$, every transition amplitude of the full Hermitian coupled Hamiltonian converges to the corresponding RWA transition amplitude.
  4. `rabiFreq` (`JacobiSU2.lean`) retains the $1/\hbar$ factor explicitly across both Eq. (6) and the Schrödinger evolution theorems.

### 5. Numerical peak values for $(s_1, s_2) = (2, 2)$ in Eq. (9)

- **Source location**: `Article.tex:140–147` (Eq. (9)).
- **Discrepancy / precision note**: For $(s_1, s_2) = (2, 2)$, `Article.tex:147` reports $[S_N(|2\rangle,|2\rangle)]_{\max} = 1.5381$ at $R = \frac{1}{2}(1 \pm 0.3675)$ and $[K(|2\rangle,|2\rangle)]_{\max} = 4.4312$ at $R = \frac{1}{2}(1 \pm 0.3898)$. These values are 4-decimal numerical approximations rather than exact rational/algebraic maxima.
- **Verified bounds and peaks**: `vonNeumannEntropyOsc_two_two_le` (`≤ 1.539`), `schmidtParam_two_two_le` (`≤ 4.432`), `exists_vonNeumannEntropyOsc_two_two_peak_left`, `exists_vonNeumannEntropyOsc_two_two_peak_right` (interval `(1.5380, 1.5382)`), and `exists_schmidtParam_two_two_peak_left`, `exists_schmidtParam_two_two_peak_right` (interval `(4.431, 4.432)`) in `EntanglementCases.lean`.

### 6. Eq. (12) Holland–Burnett parity hypothesis and large-$s$ asymptotic scaling

- **Source location**: `Article.tex:161–166` (Eq. (12)).
- **Note**:
  1. Line 161 introduces Eq. (12) under the restriction "for even values $s$"; in fact the identity holds for every $s \in \mathbb{N}$ (`schmidtParam_self_half_eq_generalized`).
  2. Line 166 states the large-$s$ asymptotic approximation $K = s^{0.897}$. However, the true asymptotic growth order of Eq. (12) is $\Theta(s / \ln s)$, so $s^{0.897} / K(|s\rangle, |s\rangle)(1/2) \to 0$ as $s \to \infty$; $s^{0.897}$ is a finite-range empirical fit rather than the true asymptotic behavior.
- **Disproof theorem & repair**: `Papers.arxiv_2402_00806.hollandBurnett_powerLaw_asymptotic_false` (`HypergeometricLimits.lean`) proves both `s^{0.897} / schmidtParam s s (1 / 2) → 0` and `¬ (fun s ↦ schmidtParam s s (1 / 2)) ~[atTop] fun s ↦ s ^ (0.897 : ℝ)`, paired with the explicit bounds `schmidtParam_self_half_bounds` (`s / (2 + ln s) ≤ K ≤ 8 s / ln s` for $s \ge 2$) and `tendsto_schmidtParam_self_half_atTop`.

### 7. Appendix Eq. (Ap.2) degeneracy singularities and Eq. (Ap.16) parameter overloading

- **Source location**: `Article.tex:292–296` (Eq. (Ap.2)), `Article.tex:381` (Eq. (Ap.16)).
- **Note**:
  1. Eq. (Ap.2) defines $\tan 2\theta_1 = |B - C| / \Delta\omega$, $\delta = (C/\omega_1)\cot 2\theta_1$, $\epsilon_1 = \Delta\omega / (\cos 2\theta_1 |A_{12} - A_{21}|)$, and $\alpha, \gamma$ in terms of $\epsilon_1 / |\epsilon_1|$. Whenever $\Delta\omega = 0$ (exact resonance, where $\tan 2\theta_1$ blows up, $\cos 2\theta_1 \to 0$, and $\epsilon_1$ has a nonzero jump discontinuity $\pm |B - C| / |A_{12} - A_{21}|$ as $\Delta\omega \to 0^\pm$), $B = C$ ($\tan 2\theta_1 = 0$ in $\cot 2\theta_1$), or $A_{12} = A_{21}$ ($\cos 2\theta_1 |A_{12} - A_{21}| = 0$), the Eq. (Ap.2) expressions become singular, even though the RWA system and Schmidt modes remain completely regular.
  2. Line 381 (Eq. (Ap.16)) writes $\tan 2\theta_1 = 1/\epsilon_1$, overloading $\epsilon_1$ as $\Delta\omega / |B - C|$ rather than Eq. (Ap.2)'s $\Delta\omega / (\cos 2\theta_1 |A_{12} - A_{21}|)$.
- **Discrepancy witness & repair**: `Papers.arxiv_2402_00806.appendix_eq2B_singularity` (`AppendixWeakCoupling.lean`) proves the unsolvability of $(ω - ω) t = ‖B - C‖$ and $\cos 2\theta_1 \to 0$ plus the one-sided jump limits of `appendixEps1` at resonance (`𝓝[>] 0` and `𝓝[<] 0`), the vanishing `tan 2θ₁ = 0` at `B = C` (`ω₁ ≠ ω₂`), the vanishing `ε₁` denominator at `A₁₂ = A₂₁` (`ω₁ ≠ ω₂`), and the regularity of `schmidtMode`. `appendixEps1`, `appendix_eq5B_identity` (`AppendixWeakCoupling.lean`), `appendix_eps_composition` (`Hamiltonian.lean`), and `appendix_eq_6C_tan` (`JacobiSU2.lean`) establish the exact Eq. (Ap.5) and Eq. (Ap.16) algebraic laws under the sharp parameter definitions.

### 8. Appendix Eqs. (Ap.3)–(Ap.4) conjugated operator, constant shift, and omitted first-order terms

- **Source location**: `Article.tex:299–305` (Eq. (Ap.3)), `Article.tex:308–313` (Eq. (Ap.4)).
- **Note**: Conjugating `eq1BHamiltonianOp` by `phaseMul α` (`phaseMul_eq1BHamiltonianOp_conj`) produces first-order terms $(A'_{1,1} - i\alpha C')x\partial_x + (A'_{2,2} - i\alpha C')y\partial_y$ (involving the transformed coefficient $C'$ rather than $C$) together with the constant shift $-i\alpha C'$ (and quadratic shifts). Eq. (Ap.3) writes $C$ instead of $C'$ in those coefficients and omits the constant $-i\alpha C'$ term, while Eq. (Ap.4) drops the first-order $x\partial_x, y\partial_y$ terms outright even though nonzero $c x \partial_x$ or $c y \partial_y$ operators do not preserve the Hermite eigenfunctions `hermiteTensor 0 0`.
- **Witness theorems**: `Papers.arxiv_2402_00806.phaseMul_eq1BHamiltonianOp_conj` gives the exact conjugated operator; `Papers.arxiv_2402_00806.eq4B_first_order_not_hermite_eigen` and `Papers.arxiv_2402_00806.appendix_eq3B_eq4B_discrepancy` (`AppendixWeakCoupling.lean`) prove that no nonzero $c x\partial_x$ or $c y\partial_y$ preserves `hermiteTensor 0 0`, exhibit parameters where `Ap11 - I α Cp ≠ 0`, and prove that the omitted constant shift `-I α Cp` has nonzero imaginary part for real $\alpha, C \neq 0$.

### 9. Appendix Eq. (Ap.9) omitted `1/2` factor in second Gaussian exponent

- **Source location**: `Article.tex:342–345` (Eq. (Ap.9)), `Article.tex:349` (Eq. (Ap.10)).
- **Note**: In Eq. (Ap.9), the second Gaussian factor under the Fourier integral is printed as $\exp\bigl(-\frac{1}{1+\alpha\gamma}(y + \frac{\gamma p}{\sqrt{1+\alpha\gamma}})^2\bigr)$, omitting the factor $1/2$ in the exponent (whereas Eq. (Ap.10) at `Article.tex:349` restores $\xi/2$ with $\xi = 1/(1+\alpha^2)$).
- **Witness theorem**: `Papers.arxiv_2402_00806.eq1CLiteralZeroZero` and `Papers.arxiv_2402_00806.appendix_eq1C_exponent_discrepancy` (`AppendixWeakCoupling.lean`) evaluate the literal Eq. (Ap.9) `(0, 0)` Fourier integral at $(\alpha, \gamma, x, y) = (0, 0, 0, 1)$, proving it yields $e^{-1}/\sqrt{\pi} \neq e^{-1/2}/\sqrt{\pi} = \mathrm{hermiteTensor}\,0\,0\,(0, 1)$.

## Source & Attribution

- **Title**: *Linearly coupled quantum harmonic oscillators and their quantum entanglement*
- **Author(s)**: D. N. Makarov, K. A. Makarova
- **Copyright**: Copyright © 2024 D. N. Makarov, K. A. Makarova (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.00806 (`arXiv:2402.00806v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Scope**: Formalizes the mathematical constructions, identities, time-evolution solution, entanglement measures, closed-form special cases, hypergeometric formulas, asymptotic laws, and weak-coupling/Appendix derivations across Sections 1–4 and the Appendix of `Article.tex` (`arXiv:2402.00806v1`) under standard Lean axioms.
- **Canonical carriers reused**: Hermite eigenfunctions (`TauCeti.hermiteFunction`), Jacobi polynomials (`Polynomial.jacobiPoly`), generalized hypergeometric series (`ordinaryHypergeometric` and `Hypergeometric.generalized`), bipartite density matrices, partial traces, purity, and von Neumann entropy (`Matrix.vonNeumannEntropy`, `Matrix.purity`, `Matrix.partialTraceRight`, `Matrix.partialTraceLeft`, `Real.negMulLog`), matrix exponentials and `ℓ²` operator norms (`NormedSpace.exp`, `Matrix.l2OpNormedAlgebraReal`), and Stirling's formula (`Stirling.factorial_isEquivalent_stirling`).
- **Statement discrepancies & repairs**: Discrepancies and precision clarifications identified during formalization (momentum-coupling Hermiticity, zero-point energy offset, Figure 1 legend, RWA vs. exact number conservation, Eq. (5) mode-dependent coupling gauge, weak-coupling convergence, 4-decimal numerical maxima in Eq. (9), Eq. (12) all-`s` validity and `Θ(s / ln s)` vs. `s^{0.897}` asymptotic, and Appendix Eqs. (Ap.2), (Ap.3)–(Ap.4), (Ap.9)) are documented with verified counterexample and repair theorems in `## Formalization Notes`.
- **Figures**: `fig_1.pdf` (`Article.tex:62–64`) illustrates the four linear couplings of Eq. (1) and contains a legend typo noted in `## Formalization Notes`. `fig_2.pdf` (`Article.tex:170–172`) is a numerical plot of $S_N(R)$ and $K(R)$ for representative $(s_1, s_2)$ pairs; its underlying exact equations (7)–(12), symmetry $R = 1/2 \pm \Delta R$, bounds, and extrema are proved analytically.

## Module Map

- [Papers/arxiv_2402_00806.lean](Papers/arxiv_2402_00806/): root export module for all six submodules.
- [Hamiltonian.lean](Papers/arxiv_2402_00806/Hamiltonian.lean): physical and dimensionless Hamiltonians (Eqs. (1)–(4)), ladder-operator decomposition, Hermite-Fock matrix elements, rotated/sheared coordinates (Eq. (Ap.1)), phase conjugation, parameter identities, and Hermiticity/conservation counterexamples.
- [JacobiSU2.lean](Papers/arxiv_2402_00806/JacobiSU2.lean): Jacobi overlap coefficients (Eq. (5)), $SU(2)$ spin-representation algebra and unitarity, reflection/phase parameters (Eq. (6)), Schmidt modes $\lambda_n(R)$, `vonNeumannEntropyOsc`, and `schmidtParam`.
- [SchrodingerSolution.lean](Papers/arxiv_2402_00806/SchrodingerSolution.lean): exact RWA Schrödinger time-evolution wave function (`rwaWaveFun`, `schrodinger_rwaWaveFun`), Fock matrix exponentials, conservation of $n + m = s_1 + s_2$, explicit global-phase + mode-gauge comparison (`rwaFockCoeff_eq_phase_mul_transitionCoeff`, `no_global_phase_rwaFockCoeff_eq_transitionCoeff`), and single-parameter Schmidt probabilities (`normSq_rwaFockCoeff_eq_schmidtMode`).
- [EntanglementCases.lean](Papers/arxiv_2402_00806/EntanglementCases.lean): bipartite pure density matrix (`bipartiteOscState`), reduced density matrices and entropy/purity/mutual-information bridges, $R \mapsto 1 - R$ symmetry, and closed forms and maxima for $(1,1)$, $(0,2)$, $(2,0)$, and $(2,2)$ (Eqs. (7)–(9)).
- [HypergeometricLimits.lean](Papers/arxiv_2402_00806/HypergeometricLimits.lean): `₂F₁` and `₄F₃` closed forms for $(s,0)$, $(0,s)$, and $(s,s)$ at $R = 1/2$ (Eqs. (10)–(12)), $\sqrt{\pi s}$ and $\Theta(s / \ln s)$ asymptotics, and disproof of the $s^{0.897}$ asymptotic equivalence.
- [AppendixWeakCoupling.lean](Papers/arxiv_2402_00806/AppendixWeakCoupling.lean): finite-Fock-truncation weak-coupling RWA convergence theorem (`tendsto_exp_fullFockMatrix_sub_rwa_zero`), second-order BCH phase conjugation on `∂₁₁`/`∂₂₂`/`∂₁₂` and `eq1BHamiltonianOp`, Appendix $\varepsilon_1/\Omega$ identity (Eq. (Ap.5)), and Appendix discrepancy witnesses.

## Paper-to-Lean Correspondence

| Source Reference (`Article.tex`) | Content | Lean Declarations (`Papers.arxiv_2402_00806.*`) |
|:--- |:--- |:--- |
| Eq. (1), lines 47–52 | Physical coupled Hamiltonian and interaction | `physHamiltonianOp`, `isHermitian_rwaFockMatrix_iff`, `real_momentum_coupling_nonHermitian` |
| Eq. (2), lines 54–59 | Ladder-operator Hamiltonian | `ladderHamiltonianOp`, `annihilOp₁`, `createOp₁`, `annihilOp₂`, `createOp₂` |
| Fig. 1, lines 62–64 (`fig_1.pdf`) | Four linear coupling terms | `physHamiltonianOp` (legend typo logged in `## Formalization Notes`) |
| Eq. (3), lines 78–85 | Dimensionless rescaled Hamiltonian | `dimlessRescale`, `dimlessHamiltonianOp`, `physHamiltonianOp_pullback_eq_dimless`, `dimlessA12..dimlessC` |
| Eq. (4), lines 87–92 | Ladder coefficients $\alpha, \beta, \gamma, \delta$ | `rwaAlpha`, `rwaBeta`, `rwaGamma`, `rwaDelta`, `dimlessHamiltonianOp_eq_ladder` |
| Sec. 2, lines 93–116 | RWA vs. exact number conservation; weak coupling | `rwaHamiltonianOp`, `rwaHamiltonianOp_eq_dimless_of_counterRotating_zero`, `unapproximated_hamiltonian_not_number_conserving`, `tendsto_exp_fullFockMatrix_sub_rwa_zero` |
| Eq. (5), lines 97–106 | Exact RWA wave function and Jacobi amplitudes | `rwaWaveFun`, `schrodinger_rwaWaveFun`, `rwaFockCoeff_eq_phase_mul_transitionCoeff`, `exists_rwaPhase_and_transitionCoeff`, `no_global_phase_rwaFockCoeff_eq_transitionCoeff`, `jacobiOverlap_eq_su2MatrixEntry`, `transitionCoeff_eq_su2MatrixEntry` |
| Eq. (6), lines 108–116 | Parameters $R, \phi, \Omega, \epsilon$ and $\Omega(\beta,\gamma)$ | `rabiFreq`, `detuningParam`, `reflectionCoeff`, `phaseCos`, `rabiFreq_eq_zero_of_compensated`, `rabiFreq_eq_rwaBetaGamma`, `normSq_rwaFockCoeff_eq_schmidtMode` |
| Sec. 3, lines 119–120 | Reduced density matrices, $S_N$, and $K$ | `bipartiteOscState`, `partialTraceRight_pureVecDensity_bipartiteOscState`, `partialTraceLeft_pureVecDensity_bipartiteOscState`, `vonNeumannEntropyOsc_eq_matrix_vonNeumannEntropy`, `schmidtParam_eq_inv_matrix_purity`, `quantumMutualInfo_pureVecDensity_bipartiteOscState` |
| Eq. (7), lines 123–129 | Case $(s_1, s_2) = (1, 1)$ formulas and maxima | `schmidtMode_one_one`, `vonNeumannEntropyOsc_one_one`, `schmidtParam_one_one`, `vonNeumannEntropyOsc_one_one_le`, `schmidtParam_one_one_le`, `one_one_max_points` |
| Eq. (8), lines 131–137 | Case $(0, 2)$ and $(2, 0)$ formulas and maxima | `schmidtMode_zero_two`, `schmidtMode_two_zero`, `vonNeumannEntropyOsc_zero_two`, `schmidtParam_zero_two`, `strictConcaveOn_vonNeumannEntropyOsc_zero_two`, `vonNeumannEntropyOsc_zero_two_le`, `schmidtParam_zero_two_le` |
| Eq. (9), lines 139–147 | Case $(2, 2)$ formulas and maxima | `schmidtMode_two_two`, `vonNeumannEntropyOsc_two_two`, `schmidtParam_two_two`, `vonNeumannEntropyOsc_two_two_le`, `schmidtParam_two_two_le`, `exists_vonNeumannEntropyOsc_two_two_peak_left`, `exists_schmidtParam_two_two_peak_left` |
| Eq. (10), lines 150–153 | `₂F₁` formula for $(s, 0)$ and $(0, s)$ | `schmidtMode_s_zero`, `schmidtParam_s_zero_eq_hypergeometric`, `schmidtParam_zero_s_eq_hypergeometric` |
| Eq. (11), lines 154–159 | Maximum at $R = 1/2$ and $\sqrt{\pi s}$ asymptotic | `schmidtParam_s_zero_le_half`, `schmidtParam_s_zero_half_eq`, `schmidtParam_s_zero_half_isEquivalent_sqrt_pi`, `tendsto_schmidtParam_s_zero_half_atTop` |
| Eq. (12), lines 161–166 | Holland–Burnett `₄F₃` formula and asymptotics | `schmidtMode_self_half`, `schmidtParam_self_half_eq_generalized`, `schmidtParam_self_half_bounds`, `tendsto_schmidtParam_self_half_atTop`, `hollandBurnett_powerLaw_asymptotic_false` |
| Fig. 2 & Sec. 3, lines 168–174 (`fig_2.pdf`) | $R \mapsto 1 - R$ symmetry and general bounds | `vonNeumannEntropyOsc_half_add_sub`, `schmidtParam_half_add_sub`, `vonNeumannEntropyOsc_swap`, `schmidtParam_swap`, `vonNeumannEntropyOsc_le_log`, `schmidtParam_le` |
| Eq. (Ap.1), lines 261–283 | Coordinate change Hamiltonian | `coordTransform`, `eq1BHamiltonianOp`, `coordTransform_pullback_eq_1B`, `ω₁xSq..coeffB` |
| BCH & Eqs. (Ap.2)–(Ap.5), lines 286–318 | Phase conjugation and splitting identities | `partial₁_phaseMul_conj`, `partial₂_phaseMul_conj`, `partial₁₁_phaseMul_conj`, `partial₂₂_phaseMul_conj`, `partial₁₂_phaseMul_conj`, `phaseMul_eq1BHamiltonianOp_conj`, `appendixEps1`, `appendix_eq5B_identity`, `appendix_eq2B_singularity`, `eq4B_first_order_not_hermite_eigen`, `appendix_eq3B_eq4B_discrepancy` |
| Eqs. (Ap.6)–(Ap.19), lines 321–407 | Overlap composition, angle law, final amplitude | `eq1CLiteralZeroZero`, `appendix_eq1C_exponent_discrepancy`, `appendixOverlapCoeff_eq_su2MatrixEntry`, `appendix_eps_composition`, `appendix_eq_6C_tan`, `appendixTimeSum_eq_phase_mul`, `appendixTimeSum_normSq_eq` |
