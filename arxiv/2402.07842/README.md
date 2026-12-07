# Formalization of `arXiv:2402.07842v1`: Uncertainty Lower Bound for the Position–Momentum Coupled Harmonic Oscillator

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yamen Hamdouni, *"Exact lower bound of the uncertainty principle product for the harmonic oscillator with position-momentum coupling"* (`arXiv:2402.07842v1`, `main.tex`).

## Source & Attribution

- **Title**: *Exact lower bound of the uncertainty principle product for the harmonic oscillator with position-momentum coupling*
- **Author(s)**: Yamen Hamdouni
- **Copyright**: Copyright © 2024 Yamen Hamdouni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.07842 (`arXiv:2402.07842v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every definition, theorem, repaired claim, and counterexample in `Papers.arxiv_2402_07842` is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero external megatheorems.
- **Canonical carriers**: Wavefunctions are formalized on Schwartz space $\mathcal{S}(\mathbb{R}, \mathbb{C})$ embedded into $L^2(\mathbb{R}, \mathbb{C})$ via `SchwartzMap.toLpCLM ℂ ℂ 2 volume` (`SchwartzL2`), inheriting `InnerProductSpace ℂ SchwartzL2`; quantum uncertainty inequalities and observables connect directly to `QuantumInformation` (`IsNormalizedState`, `expectationValue`, `variance`, `stdDev`, `covariance`, `heisenberg_stdDev_uncertainty_of_commutatorOp_eq_smul`, `robertson_schrodinger_uncertainty_of_commutatorOp_eq_smul`); and Fock states build on `TauCeti.hermiteFunction` / `TauCeti.hermiteSchwartzMap` and `Polynomial.physicistsHermite`.
- **Mathematical scope & source discrepancies**: All compiled equations and arguments of `arXiv:2402.07842v1` (Sections 1–4, Eqs. (1)–(42), and the classical equations of motion in the concluding remarks) are formalized. Eight mathematical discrepancies in the preprint—including the necessity of $|\mu| < \omega$ rather than $\mu < \omega$, the conditional Robertson–Schrödinger scope of the $\frac{\hbar\omega}{2\sqrt{\omega^2-\mu^2}}$ lower bound (which holds for all Fock and coherent states and whenever $|\mathrm{Cov}(\hat{x},\hat{p})| \ge \frac{\hbar|\mu|}{2\Omega}$, though not unconditionally over all normalized states), and algebraic/coefficient slips in Eqs. (5), (9), (11), (12), (13), (19), (25), and (41)—are resolved via sharp repaired theorems and verified with compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv_2402_07842.Defs`](Papers/arxiv_2402_07842/Defs.lean) | Effective frequency `effFreq`, `SchwartzL2` $L^2$-subspace bridge, canonical operators (`xOp`, `pOp`, `xSqOp`, `pSqOp`, `hamiltonianOp`, `annihilationOp`, `creationOp`), symmetry, CCRs, Hamiltonian factorization, Heisenberg & Robertson–Schrödinger inequalities (`heisenberg_xOp_pOp`, `robertson_schrodinger_xOp_pOp`). |
| [`Papers.arxiv_2402_07842.Wavefunctions`](Papers/arxiv_2402_07842/Wavefunctions.lean) | Section 1 characteristic quadratic (`charParam`, `charParam_quadratic_iff`), unitary `phaseChirpCLM`, repaired envelope ODEs (Eqs. (5), (9), (11)), scaled physicists' Hermite ODE (`physicistsHermite_scaled_ode`), orthonormal Fock eigenstates `fockState` ($\psi_n$), ladder actions, and quantized energies `energyLevel`. |
| [`Papers.arxiv_2402_07842.LadderAndVariances`](Papers/arxiv_2402_07842/LadderAndVariances.lean) | Section 2 ladder parameterization `(thetaParam, gammaParam)`, uniqueness (`gammaParam_thetaParam_unique`), inverse `(pOp_eq_ladder, xOp_eq_ladder)`; Section 3 Fock moments/variances/covariance/uncertainty product, `coherentState`, coherent moments/variances/saturation, and conditional lower bound `stdDev_mul_ge_of_abs_covariance`. |
| [`Papers.arxiv_2402_07842.CoherentDynamics`](Papers/arxiv_2402_07842/CoherentDynamics.lean) | Time-evolved coherent states `timeEvolvedCoherentState`, time-dependent Schrödinger PDE (`schrodinger_pde_timeEvolvedCoherentState`), time-dependent expectations `x(t)` and `p(t)` (Eqs. (40)–(42)), time-invariant variances/saturation, and classical Hamilton equations (`hasDerivAt_expectationValue_{xOp,pOp}_timeEvolvedCoherentState`, `secondDeriv_expectationValue_xOp_timeEvolvedCoherentState`). |
| [`Papers.arxiv_2402_07842.ErrataBounds`](Papers/arxiv_2402_07842/ErrataBounds.lean) | Compiling counterexamples and sharp repairs for Errata 1–3 (forbidden interval / universal bound, $|\mu| < \omega$ domain, and Eq. (5) envelope identity). |
| [`Papers.arxiv_2402_07842.ErrataWavefunctions`](Papers/arxiv_2402_07842/ErrataWavefunctions.lean) | Compiling counterexamples and sharp repairs for Errata 4–5 (factor of $2$ in Eqs. (9) & (11), and $\sqrt{m/\hbar}$ Hermite scaling in Eqs. (12)–(13)). |
| [`Papers.arxiv_2402_07842.ErrataOperators`](Papers/arxiv_2402_07842/ErrataOperators.lean) | Compiling counterexamples and sharp repairs for Errata 6–8 (spurious $\hbar$ in Eq. (19), misplaced $m$ in Eq. (25), and spurious sine term in Eq. (41)). |
| [`Papers.arxiv_2402_07842`](Papers/arxiv_2402_07842/) | Umbrella module re-exporting all seven modules. |

## Equation Correspondence (`main.tex`)

- **Eq. (1) (L25)**: `heisenberg_xOp_pOp` (`Defs.lean`)
- **Eqs. (2)–(3) (`\label{ham}`, L29–33)**: `hamiltonianOp`, `hamiltonianOp_apply_apply` (`Defs.lean`)
- **Eqs. (4)–(5) (`\label{tran}`, L37–44)**: `repairedEnvelopeODE_general` (`Wavefunctions.lean`), `erratum3_repair_identity` (`ErrataBounds.lean`)
- **Eqs. (6)–(8) (L48–56)**: `charParam`, `charParam_quadratic`, `charParam_quadratic_iff`, `charParam_eq_of_quadratic_of_re_pos`, `re_eq_zero_of_quadratic_of_omega_sq_le` (`Wavefunctions.lean`), `erratum2_repair_abs_lt` (`ErrataBounds.lean`)
- **Eqs. (9)–(11) (`\label{ener}`, L60–68)**: `repairedEnvelopeODE`, `repairedEnvelopeODE_energyLevel` (`Wavefunctions.lean`), `erratum4_repair_hermite_ode` (`ErrataWavefunctions.lean`)
- **Eqs. (12)–(15) (L72–89)**: `physicistsHermite_scaled_ode`, `fockState`, `fockState_apply`, `fockState_zero_apply`, `inner_fockState`, `energyLevel`, `hamiltonianOp_fockState` (`Wavefunctions.lean`), `erratum5_repair_eigenstate` (`ErrataWavefunctions.lean`)
- **Eqs. (16)–(23) (`\label{norm}`, L93–119)**: `linearLadderOp`, `linearLadderAdjOp`, `linearLadderOp_commutator`, `thetaParam_gammaParam_norm`, `groundState_annihilation_iff`, `gammaParam_thetaParam_satisfies`, `gammaParam_thetaParam_unique`, `annihilationOp_eq_linearLadderOp`, `creationOp_eq_linearLadderOp_adj` (`LadderAndVariances.lean`), `erratum6_repair` (`ErrataOperators.lean`)
- **Eqs. (24)–(25) (`\label{pp1}`, L123–124)**: `pOp_eq_ladder`, `xOp_eq_ladder` (`LadderAndVariances.lean`), `erratum7_repair_xOp` (`ErrataOperators.lean`)
- **Eqs. (26)–(29) (L127–143)**: `numberOp_fockState` (`Wavefunctions.lean`), `expectationValue_{xOp,pOp,xSqOp,pSqOp}_fockState`, `variance_{xOp,pOp}_fockState`, `stdDev_mul_fockState`, `covariance_xOp_pOp_fockState` (`LadderAndVariances.lean`)
- **Eqs. (30)–(31) & prose (L145–153)**: `stdDev_mul_fockState_ge_zero`, `uncertaintyLowerBound_eq`, `stdDev_mul_ge_of_abs_covariance` (`LadderAndVariances.lean`), `erratum1_repair_heisenberg_and_conditional_bound` (`ErrataBounds.lean`)
- **Eqs. (32)–(39) (L157–185)**: `coherentState`, `annihilationOp_coherentState`, `expectationValue_{pOp,pSqOp,xOp,xSqOp}_coherentState`, `variance_{pOp,xOp}_coherentState`, `stdDev_mul_coherentState`, `stdDev_mul_coherentState_eq_div_sqrt`, `covariance_xOp_pOp_coherentState`, `robertson_schrodinger_coherentState` (`LadderAndVariances.lean`)
- **Eqs. (40)–(42) & Concluding remarks (L191–202)**: `timeEvolvedCoherentState`, `schrodinger_pde_timeEvolvedCoherentState`, `expectationValue_xOp_timeEvolvedCoherentState_eq_unsimplified`, `expectationValue_xOp_timeEvolvedCoherentState`, `expectationValue_pOp_timeEvolvedCoherentState`, `stdDev_mul_timeEvolvedCoherentState`, `robertson_schrodinger_timeEvolvedCoherentState`, `hasDerivAt_expectationValue_{xOp,pOp}_timeEvolvedCoherentState`, `secondDeriv_expectationValue_xOp_timeEvolvedCoherentState` (`CoherentDynamics.lean`), `erratum8_repair` (`ErrataOperators.lean`)

## Formalization Notes

This document records mathematical discrepancies identified while formalizing Yamen Hamdouni, *"Exact lower bound of the uncertainty principle product for the harmonic oscillator with position-momentum coupling"* (`arXiv:2402.07842v1`, compiled source `main.tex`). Each item below is accompanied by a compiling Lean 4 counterexample on canonical carriers (`SchwartzL2`, $\mathcal{S}(\mathbb{R}, \mathbb{C})$, `Polynomial.physicistsHermite`, and $\mathbb{C}$/$\mathbb{R}$) together with a sharp repaired theorem, all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Universal Uncertainty Lower Bound and "Forbidden Interval"

- **Compiled location**: `arXiv:2402.07842v1`, Abstract (`main.tex` L16) and Section 3 (`main.tex` L145–153, Eqs. (30)–(31)).
- **Preprint statement**: Claims that in general the position-momentum uncertainty product satisfies
  $$\Delta x\,\Delta p \ge \frac{\hbar\omega}{2\sqrt{\omega^2 - \mu^2}} = \Bigl(\frac{\hbar}{2}\Bigr)\frac{1}{\sqrt{1 - \frac{\mu^2}{\omega^2}}},$$
  and that all values in the open interval $\bigl(\frac{\hbar}{2}, \frac{\hbar}{2\sqrt{1-\mu^2/\omega^2}}\bigr)$ are quantum-mechanically forbidden.
- **Mathematical discrepancy**: Because $[\hat{x}, \hat{p}] = i\hbar\,\mathrm{id}$, the Heisenberg uncertainty principle guarantees only $\Delta x\,\Delta p \ge \hbar/2$ unconditionally over all normalized states. By the Robertson–Schrödinger inequality,
  $$\mathrm{Var}(\hat{x})\,\mathrm{Var}(\hat{p}) \ge \mathrm{Cov}(\hat{x},\hat{p})^2 + \frac{\hbar^2}{4},$$
  the enhanced lower bound $\frac{\hbar\omega}{2\Omega}$ ($\Omega = \sqrt{\omega^2 - \mu^2}$) holds whenever $\lvert \mathrm{Cov}_\psi(\hat{x},\hat{p})\rvert \ge \frac{\hbar |\mu|}{2\Omega}$ (which is satisfied by every Fock state $|n\rangle$, with $\mathrm{Cov}_n(\hat{x},\hat{p}) = -\frac{\hbar\mu}{2\Omega}(2n+1)$, and every coherent state $|\alpha\rangle$, with $\mathrm{Cov}_\alpha(\hat{x},\hat{p}) = -\frac{\hbar\mu}{2\Omega}$), whereas states with smaller covariance can violate it.
- **Counterexamples (`Papers/arxiv_2402_07842/ErrataBounds.lean`)**:
  - `erratum1_counterexample_realStdGaussian`: the normalized Gaussian `realStdGaussian` ($g(x) = \pi^{-1/4} e^{-x^2/2}$) has $\mathrm{Cov}(\hat{x}, \hat{p}) = 0$ and $\Delta x\,\Delta p = \hbar/2 < \frac{\hbar\omega}{2\Omega}$ for every $\hbar > 0$, $|\mu| < \omega$, $\mu \ne 0$ (witnessed explicitly at $\omega=2, \mu=1, \hbar=1$).
  - `erratum1_counterexample_chirped_forbidden_interval`: the normalized chirped Gaussians `chirpedStdGaussian c` ($g_c(x) = \pi^{-1/4} \exp(-(1/2 - ic)x^2)$) attain $\Delta x\,\Delta p = \frac{\hbar}{2}\sqrt{1 + 4c^2}$, hitting `1/2 < Δx Δp < 1/√3` at $(c = 1/8, \omega = 2, \mu = 1, \hbar = 1)$ and realizing every value $r \in (\frac{\hbar}{2}, \frac{\hbar\omega}{2\Omega})$.
- **Sharp repair**: `erratum1_repair_heisenberg_and_conditional_bound` (`ErrataBounds.lean`), `stdDev_mul_ge_of_abs_covariance` (`LadderAndVariances.lean`), and `stdDev_mul_fockState_ge_zero` (`LadderAndVariances.lean`).

### 2. One-Sided Coupling Condition $\mu < \omega$ vs. $|\mu| < \omega$

- **Compiled location**: `arXiv:2402.07842v1`, Abstract (`main.tex` L16) and Section 1 (`main.tex` L56, L58).
- **Preprint statement**: States $\mu < \omega$ as the necessary and sufficient requirement on the coupling parameter for $\mathrm{Re}(\rho) > 0$ and finite motion at $x \to \pm\infty$ in Eq. (8).
- **Mathematical discrepancy**: Whenever $\mu \le -\omega$ (which still satisfies $\mu < \omega$ when $\omega > 0$), we have $\omega^2 - \mu^2 \le 0$, so both roots $\rho = \frac{m}{2\hbar}(i\mu \pm \sqrt{\omega^2 - \mu^2})$ of Eq. (6) are purely imaginary ($\mathrm{Re}(\rho) = 0$) and $e^{-\rho x^2}$ fails square-integrability on $\mathbb{R}$. The exact condition is $|\mu| < \omega$.
- **Counterexamples (`Papers/arxiv_2402_07842/ErrataBounds.lean`)**:
  - `erratum2_counterexamples`: explicit counterexamples at $(m=1,\omega=2,\mu=-2,\hbar=1)$ ($\mu = -\omega$) and $(m=1,\omega=2,\mu=-3,\hbar=1)$ ($\mu < -\omega$), proving every root $\rho$ of `charPolyEq6` has $\mathrm{Re}(\rho) = 0$ and fails $L^2(\mathbb{R})$ integrability of $e^{-\rho x^2}$; also `re_eq_zero_of_quadratic_of_omega_sq_le` (`Wavefunctions.lean`).
- **Sharp repair**: `erratum2_repair_abs_lt` (`ErrataBounds.lean`) and `charParam_eq_of_quadratic_of_re_pos` (`Wavefunctions.lean`), establishing $(\exists \rho,\; 4\hbar^2\rho^2 - 4i\hbar\mu m\rho - m^2\omega^2 = 0 \land \mathrm{Re}\,\rho > 0) \leftrightarrow |\mu| < \omega$.

### 3. Missing Factors `2` and `μ` in the Envelope Identity (Eq. (5))

- **Compiled location**: `arXiv:2402.07842v1`, Section 1, Eq. (5) (`\label{shro2}`, `main.tex` L43–44).
- **Preprint statement**: Writes
  $$-\hbar^2\xi''(x) + (2\hbar^2\rho - i\hbar m\mu)x\xi'(x) + \bigl(2\hbar^2\rho(1-2\rho x^2) + i\hbar m(4\rho x^2 - 1) + m^2\omega^2 x^2\bigr)\xi(x) = 2mE\xi(x).$$
- **Mathematical discrepancy**: Substituting $\psi(x) = e^{-\rho x^2}\xi(x)$ into $2m\hat{H}\psi$ produces a factor of $2$ in $2(2\hbar^2\rho - i\hbar m\mu)x\xi'(x)$ and retains $\mu$ in $i\hbar m\mu(4\rho x^2 - 1)\xi(x)$.
- **Counterexample (`Papers/arxiv_2402_07842/ErrataBounds.lean`)**:
  - `erratum3_counterexample`: at $(m=1,\omega=3,\mu=2,\hbar=1)$, $\rho = \mathrm{charParam}\,1\,3\,2\,1$, $f(y) = y\,e^{-\rho y^2} \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, and $x = 1$, `paperEq5LHS` disagrees with `trueEq5LHS` and with $2m(\hat{H}f)(1)$.
- **Sharp repair**: `repairedEnvelopeODE_general` (`Wavefunctions.lean`) and `erratum3_repair_identity` (`ErrataBounds.lean`).

### 4. Missing Factor `2` in the Reduced Envelope ODEs (Eqs. (9) and (11))

- **Compiled location**: `arXiv:2402.07842v1`, Section 1, Eq. (9) (`main.tex` L60) and Eq. (11) (`main.tex` L68).
- **Preprint statement**: Writes the prefactor $\frac{m\sqrt{\omega^2-\mu^2}}{\hbar}$ instead of $\frac{2m\sqrt{\omega^2-\mu^2}}{\hbar}$ in the simplified differential equations for $\xi(x)$.
- **Mathematical discrepancy**: Because $2(2\hbar^2\rho - i\hbar m\mu) = 2\hbar m\Omega$ when $\rho = \frac{m}{2\hbar}(i\mu + \Omega)$, dividing by $-\hbar^2 e^{-\rho x^2}$ gives prefactor $\frac{2m\Omega}{\hbar}$, matching the Hermite ODE $H_n''(y) - 2y H_n'(y) + 2n H_n(y) = 0$.
- **Counterexample (`Papers/arxiv_2402_07842/ErrataWavefunctions.lean`)**:
  - `erratum4_counterexample`: at $(m=1,\omega=2,\mu=1,\hbar=1,n=2)$, $\xi_2(x) = H_2(\sqrt{\Omega}\,x) = 4\Omega x^2 - 2$ satisfies the repaired Eqs. (9) and (11) everywhere, whereas `paperEq11LHS` and `paperEq9LHS` evaluate to $4\Omega \ne 0$ at $x = 0$.
- **Sharp repair**: `repairedEnvelopeODE`, `repairedEnvelopeODE_energyLevel`, `physicistsHermite_scaled_ode` (`Wavefunctions.lean`), and `erratum4_repair_hermite_ode` (`ErrataWavefunctions.lean`).

### 5. Inverted Scale Factor $\sqrt{\hbar/m}$ in Hermite Polynomial Argument (Eqs. (12)–(13))

- **Compiled location**: `arXiv:2402.07842v1`, Section 1, Eq. (12) (`main.tex` L72) and Eq. (13) (`main.tex` L76).
- **Preprint statement**: Writes $H_n\bigl(\sqrt{\frac{\hbar}{m}}(\omega^2-\mu^2)^{1/4} x\bigr)$ for $\xi_n(x)$ and $\psi_n(x)$.
- **Mathematical discrepancy**: Solving the repaired ODE $\xi''(x) + \frac{2m\Omega}{\hbar}(n\xi(x) - x\xi'(x)) = 0$ requires scaling $x$ by $\sqrt{\frac{m\Omega}{\hbar}} = \sqrt{\frac{m}{\hbar}}(\omega^2-\mu^2)^{1/4}$ rather than $\sqrt{\frac{\hbar}{m}}(\omega^2-\mu^2)^{1/4}$. When $m \ne \hbar$ and $n \ge 2$, the inverted argument fails both $L^2$-normalization and the eigenvalue equation $\hat{H}\psi_n = E_n\psi_n$.
- **Counterexample (`Papers/arxiv_2402_07842/ErrataWavefunctions.lean`)**:
  - `erratum5_counterexample`: at $(m=4,\omega=2,\mu=1,\hbar=1,n=2)$, `paperEq13Wavefunction 4 2 1 1 ... 2` has squared $L^2$-norm $\frac{227}{512} \ne 1$ and fails $\hat{H}\psi_2^{\mathrm{wrong}} = E\psi_2^{\mathrm{wrong}}$ for every $E \in \mathbb{C}$.
- **Sharp repair**: `fockState`, `fockState_apply`, `inner_fockState`, `hamiltonianOp_fockState` (`Wavefunctions.lean`), and `fockState_apply_eq_repaired`, `erratum5_repair_eigenstate` (`ErrataWavefunctions.lean`).

### 6. Extraneous Factor `ħ` in Ground-State Annihilation Equation (Eq. (19))

- **Compiled location**: `arXiv:2402.07842v1`, Section 2, Eq. (19) (`main.tex` L106).
- **Preprint statement**: Writes $\gamma + i\hbar m\theta(i\mu + \sqrt{\omega^2-\mu^2}) = 0$.
- **Mathematical discrepancy**: Because $\rho = \frac{m}{2\hbar}(i\mu + \Omega)$, differentiating $e^{-\rho x^2}$ cancels the factor $\hbar$ in $-i\hbar\theta\frac{d}{dx} e^{-\rho x^2}$, leaving $\gamma + im\theta(i\mu + \Omega) = 0$ (as used in Eqs. (20)–(23)).
- **Counterexample (`Papers/arxiv_2402_07842/ErrataOperators.lean`)**:
  - `erratum6_counterexample`: at $(m=1,\omega=2,\mu=1,\hbar=2)$, `(gammaParam, thetaParam)` violates the paper's Eq. (19) while solving the repaired equation, and no $\gamma$ solving Eq. (19) with $\theta = \mathrm{thetaParam}\,1\,2\,1\,2$ annihilates $\psi_0$.
- **Sharp repair**: `groundState_annihilation_iff`, `gammaParam_thetaParam_satisfies` (`LadderAndVariances.lean`), and `erratum6_repair` (`ErrataOperators.lean`).

### 7. Misplaced Mass `m` in Inverse Position Formula (Eq. (25))

- **Compiled location**: `arXiv:2402.07842v1`, Section 2, Eq. (25) (`\label{pp2}`, `main.tex` L124).
- **Preprint statement**: Writes $\hat{x} = \sqrt{\frac{m\hbar}{2\sqrt{\omega^2-\mu^2}}}(\hat{a} + \hat{a}^\dagger)$.
- **Mathematical discrepancy**: Inverting Eqs. (22)–(23) places $m$ in the denominator, giving $\hat{x} = \sqrt{\frac{\hbar}{2m\sqrt{\omega^2-\mu^2}}}(\hat{a} + \hat{a}^\dagger)$ (which Eqs. (27) and (36)–(38) use implicitly; the formula printed in Eq. (25) equals $m\hat{x}$).
- **Counterexample (`Papers/arxiv_2402_07842/ErrataOperators.lean`)**:
  - `paperEq25XOp_eq_smul_xOp` and `erratum7_counterexample`: at $(m=4,\omega=2,\mu=1,\hbar=1)$ on $g(x) = e^{-x^2/2}$, `paperEq25XOp 4 2 1 1 g 1 = 4 * xOp g 1 ≠ xOp g 1`, hence `paperEq25XOp 4 2 1 1 ≠ xOp`.
- **Sharp repair**: `xOp_eq_ladder` (`LadderAndVariances.lean`) and `erratum7_repair_xOp` (`ErrataOperators.lean`).

### 8. Spurious Sine Term in Time-Evolved Position Expectation (Eq. (41))

- **Compiled location**: `arXiv:2402.07842v1`, Section 3, Eq. (41) (`main.tex` L195).
- **Preprint statement**: Writes
  $$x(t) = 2\sqrt{\frac{\hbar}{2m\sqrt{\omega^2-\mu^2}}}|\alpha|\Biggl[\cos(t\sqrt{\omega^2-\mu^2}-\phi) + \frac{\mu}{\sqrt{\omega^2-\mu^2}}\sin(t\sqrt{\omega^2-\mu^2}-\phi)\Biggr].$$
- **Mathematical discrepancy**: In Eq. (40) (`main.tex` L191), the two $\frac{\mu}{\Omega}\cos\phi\sin(t\Omega)$ terms cancel identically, leaving $\cos\phi\cos(t\Omega) + \sin\phi\sin(t\Omega) = \cos(t\Omega - \phi)$ without any $+\frac{\mu}{\Omega}\sin(t\Omega-\phi)$ term. Retaining the extra sine term also conflicts with Eq. (36) at $t = 0$ and fails Hamilton's equation $\dot{x} = p/m + \mu x$.
- **Counterexamples (`Papers/arxiv_2402_07842/ErrataOperators.lean` and `CoherentDynamics.lean`)**:
  - `erratum8_counterexample` (`ErrataOperators.lean`): at $(m=1,\omega=2,\mu=1,\hbar=1,\alpha=i,\phi=\pi/2,t=0)$, the coherent-state expectation `timeEvolvedCoherentState`, `repairedEq41XMean`, Eq. (40), and Eq. (36) all equal $0$, whereas `paperEq41XMean < 0`.
  - `eq41_paper_counterexample` (`CoherentDynamics.lean`): at $(m=2,\omega=5,\mu=3,\hbar=1,\alpha=1,\phi=0,t=\pi/8)$, `expectationValue` of `xOp` in `timeEvolvedCoherentState` differs from the paper's Eq. (41) formula.
- **Sharp repair**: `expectationValue_xOp_timeEvolvedCoherentState` (`CoherentDynamics.lean`) and `erratum8_repair` (`ErrataOperators.lean`).

---

*Note on a minor typographical omission in Eq. (34)*: `main.tex` L165 omits an opening parenthesis before $2|\alpha|^2\sin^2\phi+\frac{1}{2})$, leaving an unmatched closing parenthesis; Eq. (35) and `expectationValue_pSqOp_coherentState` (`LadderAndVariances.lean`) use the intended grouped factor $(\omega^2-\mu^2)(2|\alpha|^2\sin^2\phi + \frac{1}{2})$.
