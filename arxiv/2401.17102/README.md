# Linear Stability Analysis of the Couette Flow for the 2D Euler–Poisson System

Lean 4 formalization of Xueke Pu, Wenli Zhou, and Dongfen Bian, *"Linear stability analysis of the Couette flow for the 2D Euler-Poisson system"*, `arXiv:2401.17102` (v1, submitted 2024-01-30, `CC0 1.0`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero axiomatized external theorems.

**Scope and refutations:** All sound definitions, Couette steady states, linearized PDE-to-Duhamel reductions, symmetrized $2 \times 2$ ODE energy estimates (Lemma 3.1, Lemma 4.1), inviscid damping and $\langle t \rangle^{1/2}$ growth estimates (Theorem 1.1 and Theorem 1.3), and the negative-order Sobolev $H^{-r}$ extensions of Remark 1.2 are proved in full under standard Lean axioms. By contrast, Theorem 1.2 and Theorem 1.4 as stated are **formally refuted** under standard Lean axioms via explicit smooth mode-$\pm 1$ vanishing wavepackets (`Papers.arxiv_2401_17102.ion_lower_bound_not_timeIndependent`, `Papers.arxiv_2401_17102.ion_lower_bound_not_initialNormFunction`, `Papers.arxiv_2401_17102.electron_lower_bound_not_timeIndependent`, `Papers.arxiv_2401_17102.electron_lower_bound_not_initialNormFunction`), and sharp time-dependent Duhamel residual lower bounds (`ion_que_repaired`, `electron_que_repaired`) plus exact $t = 0$ bounds (`ion_que_at_zero`, `electron_que_at_zero`) are proved in their place. See [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Linear stability analysis of the Couette flow for the 2D Euler-Poisson system*
- **Author(s)**: Xueke Pu, Wenli Zhou, Dongfen Bian
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.17102 (`arXiv:2401.17102` v1); arXiv math.AP (2024-01-30)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

The following two compiled main theorems are false as stated across all $t \ge 0$ and are formally disproved inside `namespace Papers.arxiv_2401_17102` under standard Lean axioms with all standing and local hypotheses retained:

- **Theorem 1.2** (Section 1.1, `arXiv:2401.17102` v1): asserts a lower bound $\ge \mathcal{C}^{in}_\delta(\eta^{in}_+, \psi^{in}_+, \omega^{in}_+) \langle t \rangle^{1/2}$ with a positive time-independent prefactor determined by initial Sobolev norms ($\|\eta^{in}_+\|_{L^2_x H^{-1/2}_y}$, $\|\psi^{in}_+\|_{H^{-3/2}_x H^{-2}_y}$, $\|\omega^{in}_+\|_{L^2_x H^{-1/2}_y}$). Refuted by `Papers.arxiv_2401_17102.ion_lower_bound_not_timeIndependent` and `Papers.arxiv_2401_17102.ion_lower_bound_not_initialNormFunction` (joint standing-hypothesis non-vacuity proved in `Papers.arxiv_2401_17102.ionStability_hypotheses_nonvacuous`); repaired residual bound in `Papers.arxiv_2401_17102.ion_que_repaired` and $t = 0$ bound in `Papers.arxiv_2401_17102.ion_que_at_zero`. See [Formalization Notes](#formalization-notes).
- **Theorem 1.4** (Section 1.2, `arXiv:2401.17102` v1): asserts the analogous lower bound $\ge \mathcal{C}^{in}_\sigma(\eta^{in}_-, \psi^{in}_-, \omega^{in}_-) \langle t \rangle^{1/2}$ for the electron system. Refuted by `Papers.arxiv_2401_17102.electron_lower_bound_not_timeIndependent` and `Papers.arxiv_2401_17102.electron_lower_bound_not_initialNormFunction` (joint standing-hypothesis non-vacuity proved in `Papers.arxiv_2401_17102.electronStability_hypotheses_nonvacuous`); repaired residual bound in `Papers.arxiv_2401_17102.electron_que_repaired` and $t = 0$ bound in `Papers.arxiv_2401_17102.electron_que_at_zero`. See [Formalization Notes](#formalization-notes).

**Downstream results not formalized (depend on refuted Theorem 1.2, Theorem 1.4):** None. No subsequent theorem in the paper relies on Theorem 1.2 or Theorem 1.4.

## Formalized Coverage of Sections & Claims

| Source Reference | Mathematical Content | Lean Module / Declarations |
| :--- | :--- | :--- |
| Eq. (1.1), Eqs. (1.2)–(1.7) | Nonlinear 2-fluid, electron, and ion Euler–Poisson systems & Couette steady state `(1, (y, 0), 0)` | `PDE/Calculus.lean` (`couette_satisfies_twoFluid`, `couette_satisfies_electron_nonlinear`, `couette_satisfies_ion_nonlinear`) |
| Section 1, Eqs. (1.18)–(1.36) | Linearized PDEs, $x$-mean conservation, $k=0$ wave/Klein–Gordon ODEs, and zero-$x$-mean persistence (Remark 1.1 dispersion equations Eq. (1.19), Eq. (1.35)) | `PDE/{Ion,Electron}.lean`, `SobolevBridge.lean` (`zero_x_mean_of_div_curl`, `fourierLagEta_zero_secondDeriv`) |
| Section 2, Eqs. (2.1)–(2.4) | Anisotropic/isotropic Sobolev spaces `H^r_x H^s_y`, `H^s`, Lagrangian shear `X = x - yt`, symbol `α(t, k, ξ)` | `PaperLib/Analysis/Fourier/PeriodicStrip/{Basic,Plancherel,Operators}.lean`, `SobolevBridge/Algebra.lean`, `SymmODE/Core.lean`, `PDE/Lagrangian.lean` |
| Section 3, Lemma 3.1 | Ion symmetrized $2 \times 2$ ODE energy bounds, $L^1$ polynomial-sign variation, propagator & Duhamel forcing bounds | `PaperLib/Analysis/BoundedVariation/PolynomialSign.lean`, `PaperLib/Analysis/ODE/Wronskian.lean`, `SymmODE/Core.lean`, `SymmODE.lean`, `ParametricDyson.lean` |
| Section 1.1, Theorem 1.1 (Eqs. (1.21)–(1.23)) | Ion inviscid damping (`P[u_+]^x`, `φ`, `P[u_+]^y`) and `⟨t⟩^{1/2}` growth (`Q[u_+]`, `η_+`) | `IonStability/{Helpers,DampingX,DampingY,Growth}.lean` (`ion_uqp_pux`, `ion_uqp_puy`, `ion_uqp_qut`, `ion_uqp`) |
| Section 4, Lemma 4.1 | Electron symmetrized $2 \times 2$ ODE energy bounds, propagator bounds, Duhamel forcing bounds | `SymmODE.lean`, `ParametricDyson.lean`, `PDE/Electron.lean` |
| Section 1.2, Theorem 1.3 (Eqs. (1.37)–(1.39)) | Electron inviscid damping (`P[u_-]^x`, `φ`, `P[u_-]^y`) and `⟨t⟩^{1/2}` growth (`Q[u_-]`, `η_-`) | `ElectronStability/{Helpers,DampingX,DampingY,Growth}.lean` (`electron_uqp_pux`, `electron_uqp_puy`, `electron_uqp_qut`, `electron_uqp`) |
| Section 1.2, Remark 1.2 | `H^{-r}` extension of Eq. (1.23) and Eq. (1.39) (`0 ≤ r`, including `1/2 < r`) | `IonStability/Growth.lean`, `ElectronStability/Growth.lean` (`*_uqp_qut_negSobolev{_of_nonneg,}`) |
| Section 1, Theorems 1.2 & 1.4 | Repaired residual lower bounds, `t = 0` bounds, non-vacuity witnesses, and formal refutations via `ionVanishingWavepacket` / `electronVanishingWavepacket` | `Wavepackets/{Synth,Builder}.lean`, `Wavepackets.lean`, `{Ion,Electron}Stability/Lower.lean` |

*Note on Remark 1.1 and Section 1.1:* Remark 1.1 is an explanatory observation contrasting the $x$-mean ion wave dispersion Eq. (1.19) with the electron Klein–Gordon dispersion Eq. (1.35), both explicitly derived in `SobolevBridge.lean` (`IonLinearizedSolution.fourierLagEta_zero_secondDeriv` and `ElectronLinearizedSolution.fourierLagEta_zero_secondDeriv`). In the prose remark following Theorem 1.2 in Section 1.1, the authors observe that the lower-bound right-hand side may vanish at some $t > 0$ (which `ionVanishingWavepacket` and `electronVanishingWavepacket` realize with strictly positive initial Sobolev norms) and cite Antonelli–Dolce–Marcati (2021) without proof for an empty-interior generic non-vanishing property in Sobolev spaces (not formalized here since the literal statements of Theorem 1.2 and Theorem 1.4 are already formally refuted).

## Repository Layout

### Reusable Mathematics (`PaperLib/`)

- `PaperLib/Analysis/BoundedVariation/PolynomialSign.lean` — $L^1$ derivative and Jordan total variation bounds via polynomial-root sign partitions.
- `PaperLib/Analysis/Fourier/PeriodicStrip/Basic.lean` — measures and pointwise Fourier transforms on `PeriodicStrip = (ℝ / 2πℤ) × ℝ`.
- `PaperLib/Analysis/Fourier/PeriodicStrip/Plancherel.lean` — unitary $L^2$ Plancherel isomorphism `stripPlancherelEquiv` and Parseval identities.
- `PaperLib/Analysis/Fourier/PeriodicStrip/Operators.lean` — differential operators, Couette shear pullback, `StripAnisoSobolev`/`StripSobolev`, Helmholtz decomposition, and screened inverse Laplacian.
- `PaperLib/Analysis/ODE/Wronskian.lean` — non-autonomous linear propagator `TauCeti.linearPropagator`, Wronskian, and composition identities.

### Paper Modules (`Papers/arxiv_2401_17102`)

- `Papers/arxiv_2401_17102.lean` — top-level umbrella re-exporting all paper modules.
- `Papers/arxiv_2401_17102/SymmODE/Core.lean` & `SymmODE.lean` — parameter structures `IonParams`, `ElectronParams`, general $2 \times 2$ symmetrized ODE bounds, `ionEnergy_bounds`, `electronEnergy_bounds`, Duhamel forcing integral bounds, and small-time non-vanishing forcing witnesses.
- `Papers/arxiv_2401_17102/ParametricDyson.lean` — global joint $C^2$ regularity in $(t, \xi)$ for parametric interval integrals, Dyson propagators, and Duhamel trajectories.
- `Papers/arxiv_2401_17102/PDE/{Calculus,Lagrangian,SharedCore,Ion,Electron}.lean` & `PDE.lean` — differential operators, Couette steady states, Lagrangian Fourier calculus, `IonLinearizedSolution`, `ElectronLinearizedSolution`, and Duhamel/Helmholtz formulas.
- `Papers/arxiv_2401_17102/SobolevBridge/Algebra.lean` & `SobolevBridge.lean` — Sobolev monotonicity/embeddings, `x`-mean conservation, $k=0$ wave/Klein–Gordon ODEs, and sheared symbol bounds.
- `Papers/arxiv_2401_17102/Wavepackets/{Synth,Builder}.lean` & `Wavepackets.lean` — smooth compact-frequency mode-$\pm 1$ wavepacket synthesis and `ionVanishingWavepacket`, `electronVanishingWavepacket`.
- `Papers/arxiv_2401_17102/IonStability/{Helpers,DampingX,DampingY,Growth,Lower}.lean` & `IonStability.lean` — ion stability bounds, Remark 1.2, residual lower bound, and formal refutations of Theorem 1.2.
- `Papers/arxiv_2401_17102/ElectronStability/{Helpers,DampingX,DampingY,Growth,Lower}.lean` & `ElectronStability.lean` — electron stability bounds, Remark 1.2, residual lower bound, and formal refutations of Theorem 1.4.

## Formalization Notes

Source paper: Xueke Pu, Wenli Zhou, Dongfen Bian, *"Linear stability analysis of the Couette flow for the 2D Euler-Poisson system"*, `arXiv:2401.17102` (v1, submitted 2024-01-30, `CC0 1.0`).

All counterexample and refutation theorems below are proved inside `namespace Papers.arxiv_2401_17102` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using the full smooth PDE solution structures `IonLinearizedSolution` and `ElectronLinearizedSolution` and retaining all standing zero-$x$-mean and Sobolev hypotheses.

### 1. Theorem 1.2 (Section 1.1, `main.tex:241-249`; proof in Section 3, `main.tex:595-619`)

**Statement discrepancy.** Theorem 1.2 asserts that for any smooth zero-$x$-mean solution $(\eta_+, u_+, \phi)$ to the linearized ion Euler–Poisson system Eqs. (1.8)–(1.10) with $\eta^{in}_+, \omega^{in}_+ \in L^2_x H^{-1/2}_y$ and $\psi^{in}_+ \in H^{-3/2}_x H^{-2}_y$,

$$\|\mathbb{Q}[u_+](t)\|_{L^2} + \sqrt{\frac{T_+}{m_+}}\|\eta_+(t)\|_{L^2} \gtrsim \mathcal{C}^{in}_\delta(\eta^{in}_+, \psi^{in}_+, \omega^{in}_+) \langle t \rangle^{1/2},$$

where $\mathcal{C}^{in}_\delta$ is described as a constant depending only on the initial Sobolev norms $\|\eta^{in}_+\|_{L^2_x H^{-1/2}_y}$, $\|\psi^{in}_+\|_{H^{-3/2}_x H^{-2}_y}$, and $\|\omega^{in}_+\|_{L^2_x H^{-1/2}_y}$.

**Mathematical explanation.** In the proof (Section 3), the authors introduce the time-dependent backward-propagated Duhamel residual

$$\mathcal{R}_+(t, A^{in}, F^{in}_+) = A^{in} + \int_0^t S_L(0, s) M_+(s) \widehat{F^{in}_+}\,ds$$

satisfying $A_+(t) = S_L(t, 0)\mathcal{R}_+(t)$, and correctly derive the lower bound in terms of $\langle t \rangle^{1/2} \|\mathcal{R}_+(t)\|_{L^2_x H^{-1/2}_y}$. Because the Duhamel forcing integral evolves with $t$, $\mathcal{R}_+(t)$ can vanish identically at a positive time $t_0 > 0$ even when the initial data and all initial Sobolev norms are strictly positive (so $Q[u_+](t_0) = 0$ and $\eta_+(t_0) = 0$ while $P[u_+](t_0) \neq 0$). Consequently, no positive constant independent of $t$ or determined solely by initial Sobolev norms can bound the left-hand side from below uniformly for all $t \ge 0$. (The prose remark following Theorem 1.2 itself notes that the right-hand side may vanish at some positive time $t > 0$, which is incompatible with the positive time-independent prefactor stated in Theorem 1.2.)

**Formalized refutations and repair.**
- **Time-independent counterexample (`ion_lower_bound_not_timeIndependent`)** and **initial-norm function refutation (`ion_lower_bound_not_initialNormFunction`)** in `Papers/arxiv_2401_17102/IonStability/Lower.lean`: using `ionVanishingWavepacket p` (`Wavepackets.lean`), constructs a smooth zero-$x$-mean solution $s$ to `IonLinearizedSolution p` with strictly positive anisotropic and isotropic Sobolev norms in every $(r, r')$ and $s.\mathrm{helmholtzP}(t_0) \ne 0$ at some $t_0 > 0$, yet $Q[u_+](t_0) = 0$ and $\eta_+(t_0) = 0$.
- **Standing-hypothesis non-vacuity (`ionStability_hypotheses_nonvacuous`)**: exhibits an explicit inhabited smooth solution satisfying all standing zero-$x$-mean and Sobolev hypotheses jointly.
- **Repaired residual and $t = 0$ bounds (`ion_que_repaired`, `ion_que_at_zero`)**: proves the sharp time-dependent lower bound $\mathrm{ionQueLowerC}(p) \langle t \rangle^{1/2} \|\mathcal{R}_+(t)\|_{L^2_x H^{-1/2}_y} \le \|Q[u_+](t)\|_{L^2} + \sqrt{T_+/m_+}\|\eta_+(t)\|_{L^2}$ for all $t \in \mathbb{R}$, as well as the exact initial-data inequality at $t = 0$ under the paper's stated spaces $\eta^{in}_+ \in L^2_x H^{-1/2}_y$ and $\psi^{in}_+ \in H^{-3/2}_x H^{-2}_y$.

### 2. Theorem 1.4 (Section 1.2, `main.tex:319-325`; proof referenced in Section 4, `main.tex:824`)

**Statement discrepancy.** Theorem 1.4 states the parallel lower bound for the linearized electron Euler–Poisson system Eqs. (1.24)–(1.26),

$$\|\mathbb{Q}[u_-](t)\|_{L^2} + \sqrt{\frac{1}{m_-}}\|\eta_-(t)\|_{L^2} \gtrsim \mathcal{C}^{in}_\sigma(\eta^{in}_-, \psi^{in}_-, \omega^{in}_-) \langle t \rangle^{1/2},$$

with a positive constant $\mathcal{C}^{in}_\sigma$ depending on initial Sobolev norms. For the identical Duhamel-cancellation reason, no positive time-independent or initial-norm-only prefactor holds uniformly for $t \ge 0$.

**Formalized refutations and repair.**
- **Time-independent counterexample (`electron_lower_bound_not_timeIndependent`)** and **initial-norm function refutation (`electron_lower_bound_not_initialNormFunction`)** in `Papers/arxiv_2401_17102/ElectronStability/Lower.lean` via `electronVanishingWavepacket p`.
- **Standing-hypothesis non-vacuity (`electronStability_hypotheses_nonvacuous`)**.
- **Repaired residual and $t = 0$ bounds (`electron_que_repaired`, `electron_que_at_zero`)**.

### 3. Initial Divergence Regularity for Residual Finiteness (Theorems 1.2 and 1.4; `main.tex:242`, `main.tex:246`, `main.tex:320`)

**Statement discrepancy.** Theorems 1.2 and 1.4 assume $\psi^{in}_\pm \in H^{-3/2}_x H^{-2}_y$ together with $\eta^{in}_\pm, \omega^{in}_\pm \in L^2_x H^{-1/2}_y$. At $t = 0$, the extra $\langle k \rangle^{-3/2}$ regularity matches $(k^2 + \xi^2)^{-3/4}$ cleanly (`ion_que_at_zero`, `electron_que_at_zero`). However, for general $t > 0$, the homogeneous propagator $S_L(0, t)$ mixes the two components of $A_\pm(t)$ and the Duhamel forcing term produces $\mathcal{O}(|\widehat{F^{in}_\pm}|)$ in both components without extra $\langle k \rangle^{-3/2}$ decay, so the $L^2_x H^{-1/2}_y$ norm squared of the residual $\mathcal{R}_\pm(t)$ carries weight $\langle \xi \rangle^{-1} \langle k \rangle^0 |\mathcal{R}_\pm(t)|^2$, which is uniformly dominated using $\psi^{in}_\pm \in L^2_x H^{-2}_y$ (`MemStripAnisoSobolev 0 (-2)` in `ionResidual_integrable_summable` and `electronResidual_integrable_summable`). Note that on our counterexample wavepacket (`k = ±1`), all Sobolev norms of every order are finite and strictly positive, so the refutations hold under both $H^{-3/2}_x H^{-2}_y$ and $L^2_x H^{-2}_y$.
