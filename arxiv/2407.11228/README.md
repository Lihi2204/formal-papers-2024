# Existence of Weak Solutions for a Volume-Filling Model of Cell Invasion into Extracellular Matrix (`arXiv:2407.11228`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rebecca M. Crossley, Jan-Frederik Pietschmann, and Markus Schmidtchen, *"Existence of weak solutions for a volume-filling model of cell invasion into extracellular matrix"*, `arXiv:2407.11228` (*Journal of Differential Equations*, 2025, DOI: [10.1016/j.jde.2025.02.023](https://doi.org/10.1016/j.jde.2025.02.023)).

## Source & Attribution

- **Title**: *Existence of weak solutions for a volume-filling model of cell invasion into extracellular matrix*
- **Author(s)**: Rebecca M. Crossley, Jan-Frederik Pietschmann, Markus Schmidtchen
- **Copyright**: Copyright © 2025 Rebecca M. Crossley, Jan-Frederik Pietschmann, Markus Schmidtchen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.11228v3 (`arXiv:2407.11228v3`); DOI: https://doi.org/10.1016/j.jde.2025.02.023; Journal of Differential Equations
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Formalized Scope

The paper studies global-in-time existence of weak solutions on a bounded Lipschitz domain $\Omega \subset \mathbb{R}^d$ for the cross-diffusion PDE–ODE system describing cell density $u$ invading extracellular matrix (ECM) density $m$ under volume-filling constraints and cell-driven ECM degradation at rate $\lambda > 0$:
$$\partial_t u = \nabla \cdot \bigl[(1 - u - m)\nabla u + u \nabla(u + m)\bigr] + u(1 - u - m), \qquad \partial_t m = -\lambda m u,$$
equipped with homogeneous Neumann boundary conditions and admissible initial data $(u_0, m_0) \in L^2(\Omega) \times H^1(\Omega)$ satisfying $0 \le u_0, m_0$ and $u_0 + m_0 \le 1$ a.e. in $\Omega$.

All analytical definitions, intermediate lemmas, propositions, corollaries, and theorems from Sections 1 and 2 of `arxiv-update.tex` (`arXiv:2407.11228`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical Sobolev (`TauCeti.W1p`), parabolic Bochner (`TauCeti.EvolutionSpace`), Lipschitz-domain (`Set.IsLipschitzDomain`), and fixed-point (`PaperLib.Topology.FixedPoint.FanGlicksberg`) carriers:

- **Continuous problem and main result**: Definition 1.1 (`IsWeakSolution`) and Theorem 1.2 (`exists_weakSolution_apriori`, `exists_weakSolution`, and concrete instantiation `exists_weakSolution_unitInterval` on $\Omega = (0, 1)$).
- **Time-discrete scheme and strict bounds (Section 2.1)**: Linearized elliptic operator $S_1$ (`operatorS1`, `operatorS1H1`, Lemma 2.1), nonlinear ECM recovery operator $S_2$ (`operatorS2`, Lemma 2.2), Schauder fixed-point existence and $H^1(\Omega)$ regularity (`exists_schauder_fixedPoint_euler`, `exists_eulerFixedPoint_H1`, Theorem 2.3), regularized initial data (`regularizeInitialM`, `regularizeInitialU`), strict interior box bounds (`eulerStep_strict_bounds`, Theorem 2.4), and discrete implicit Euler formulation (`eulerStep_isImplicitEulerSeq`, Section 2.1 Corollary).
- **Entropy and uniform a priori bounds (Section 2.2)**: Discrete entropy dissipation and cell-gradient control (`discrete_entropy_dissipation`, `grad_u_sq_le_of_isDiscreteEulerStep`, Proposition 2.6), $\tau^{1/2}$-scaled $H^1$ bound on $w_\tau$ (`tau_mul_norm_piecewiseConst_w_sq_le`, Corollary 2.7), conditional ECM macro-block estimate (`conditional_grad_m_sq_le`, Lemma 2.8), uniform $L^2(0, T; L^2(\Omega))$ bounds for $\nabla u_\tau$ and $\nabla m_\tau$ (`norm_piecewiseConst_grad_u_sq_le`, Lemma 2.9; `norm_piecewiseConst_grad_m_sq_le`, Corollary 2.10), and discrete time-regularity bounds (`norm_piecewiseConst_timeDeriv_u_sq_le`, `norm_piecewiseConst_timeDeriv_m_sq_le`, Lemma 2.11).
- **Compactness and limit passage (Section 2.3)**: Weak sequential compactness, Rothe–Aubin–Lions–Simon strong $L^2(0, T; L^2(\Omega))$ convergence, `EvolutionSpace` / initial-trace identification, weak-strong cross-diffusion flux convergence, and ODE/PDE limit passage.
- **Section 3 boundary**: Section 3 (*"A numerical exploration of large ECM degradation rates"*) presents numerical finite-difference / RK45 simulations of travelling waves and plots (Figures 1–4) with no mathematical theorems or proofs; those empirical plots lie outside the mathematical formalization.
- **Repaired statements**: Three compiled statement discrepancies in `arXiv:2407.11228` are documented with unit-interval counterexamples in [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2407_11228/Errata.lean), paired with their repaired theorems in [`NonlinearStep.lean`](Papers/arxiv_2407_11228/NonlinearStep.lean), [`FixedPoint.lean`](Papers/arxiv_2407_11228/FixedPoint.lean), and [`EntropyEstimates.lean`](Papers/arxiv_2407_11228/EntropyEstimates.lean).

## Module Map

- [`../arxiv-2407.11228.lean`](Papers/arxiv_2407_11228/): Root umbrella re-exporting all modules of the formalization.
- [`Defs.lean`](Papers/arxiv_2407_11228/Defs.lean): Admissible density box `InAdmissibleBox` / `admissibleSet`, strict box `InStrictAdmissibleBox`, entropy density and functional `entropyFunctional`, logistic sigmoid `sigmoid`, and entropy variable `entropyVar`.
- [`WeakSolution.lean`](Papers/arxiv_2407_11228/WeakSolution.lean): Weak-solution predicate `IsWeakSolution` (Definition 1.1), discrete step `IsDiscreteEulerStep`, implicit Euler sequence `IsImplicitEulerSeq`, and Sobolev chain-rule / product identities.
- [`NonlinearStep.lean`](Papers/arxiv_2407_11228/NonlinearStep.lean): Pointwise ECM quadratic solver `solveECMPointwise`, operator $S_2$ (`operatorS2`), Lipschitz continuity (Lemma 2.2 in $L^2(\Omega) \times L^2(\Omega)$), and strict entropy-recovery bounds.
- [`TimePartition.lean`](Papers/arxiv_2407_11228/TimePartition.lean): Half-open time cells `timeCell` and piecewise-constant Bochner interpolation `piecewiseConstLp`.
- [`TimeInterp.lean`](Papers/arxiv_2407_11228/TimeInterp.lean): Discrete backward differences `discreteBackwardDiff`, continuous piecewise-linear Rothe interpolation `piecewiseLinearLp`, and weak line derivative `HasWeakLineDerivOn`.
- [`LinearizedStep.lean`](Papers/arxiv_2407_11228/LinearizedStep.lean): Linearized elliptic operator $S_1$ (`operatorS1H1`, `operatorS1`, Lemma 2.1), coordinate-free Rellich–Kondrachov compactness, and Stampacchia $L^\infty$ bound on $w_k$.
- [`FixedPoint.lean`](Papers/arxiv_2407_11228/FixedPoint.lean): Schauder fixed-point step (Theorem 2.3), $H^1(\Omega)$ lifting, regularized initial data `(regularizeInitialU, regularizeInitialM)`, strict interior bounds (Theorem 2.4), and recursive `IsImplicitEulerSeq`.
- [`EntropyEstimates.lean`](Papers/arxiv_2407_11228/EntropyEstimates.lean): Discrete entropy dissipation (Proposition 2.6), $w_\tau$ $H^1$ bound (Corollary 2.7), and repaired single-$\tau$ conditional ECM gradient estimate (Lemma 2.8).
- [`APrioriEstimates.lean`](Papers/arxiv_2407_11228/APrioriEstimates.lean): Macro-block discrete Grönwall argument for $\nabla u_\tau$ (Lemma 2.9), $\nabla m_\tau$ (Corollary 2.10), and discrete time derivatives (Lemma 2.11).
- [`Compactness.lean`](Papers/arxiv_2407_11228/Compactness.lean): Weak sequential compactness, Hilbert-pivot Rothe–Aubin–Lions–Simon strong compactness, `EvolutionSpace` trace identification, and weak-strong flux convergence.
- [`NonlinearLimits.lean`](Papers/arxiv_2407_11228/NonlinearLimits.lean): Clamped `[0, 1]` Bochner Nemytskii operators `boxProdLpT` / `boxReacLpT`, weak-limit uniqueness, and space-time inner-product integrability helpers.
- [`RotheLimit.lean`](Papers/arxiv_2407_11228/RotheLimit.lean): Subsequence limit passage in the ECM ODE (`rothe_limit_m_ode`) and cross-diffusion PDE (`rothe_limit_u_pde`).
- [`SubsingletonEuler.lean`](Papers/arxiv_2407_11228/SubsingletonEuler.lean): Implicit Euler existence (`subsingleton_exists_implicitEulerSeq`) and compact Sobolev embedding (`subsingleton_isCompactOperator_w1p_valueL`) in the degenerate `[Subsingleton E]` case.
- [`Existence.lean`](Papers/arxiv_2407_11228/Existence.lean): Main existence theorems `exists_weakSolution_apriori` and `exists_weakSolution` (Theorem 1.2) and unit-interval non-vacuity witness `exists_weakSolution_unitInterval`.
- [`Errata.lean`](Papers/arxiv_2407_11228/Errata.lean): Unit-interval ($\Omega = (0, 1)$) counterexamples for Lemma 2.2 $(L^\infty)^2$ discontinuity, unclamped initial $u_0 + m_0$ box violation, and Lemma 2.8 $\tau^2$ exponent.

## Formalization Notes

- **Paper**: Rebecca M. Crossley, Jan-Frederik Pietschmann, Markus Schmidtchen, *Existence of weak solutions for a volume-filling model of cell invasion into extracellular matrix*, `arXiv:2407.11228` (staged TeX source `arxiv-update.tex`; *Journal of Differential Equations*, 2025, DOI: https://doi.org/10.1016/j.jde.2025.02.023).

All items below concern compiled mathematical statements in `arxiv-update.tex` (`arXiv:2407.11228`), accompanied by both a compiling counterexample on the open bounded Lipschitz domain $\Omega = (0, 1) \subset \mathbb{R}$ (`Papers.arxiv_2407_11228.unitIntervalOpens`) in `Papers/arxiv-2407.11228/Errata.lean` and the sharp repaired statement proved under standard Lean axioms.

---

### 1. Ambient Topology on the Admissible Set $\mathcal{A}$ in Lemma 2.2

- **Compiled location**: Section 2.1 (definition of $\mathcal{A}$ and Lemma 2.2).
- **Statement discrepancy**: Section 2.1 defines
  $$\mathcal{A} := \left\{ (u, m) \in (L^\infty(\Omega))^2 : 0 \le u, m \le 1,\; 0 \le \rho = u + m \le 1 \right\}$$
  with the $(L^\infty(\Omega))^2$ norm topology (used explicitly in lines 257–262 of Lemma 2.1), and Lemma 2.2 asserts that the nonlinear recovery map $S_2 : L^2(\Omega) \to \mathcal{A}$, $w \mapsto (u, m)$ with $u = a_w (1 - m)$ and $a_w = e^w / (1 + e^w)$, is continuous. On any nonempty open domain $\Omega$, the Nemytskii superposition map $w \mapsto \mathrm{sigmoid}(w)$ is not continuous from $L^2(\Omega)$ into $L^\infty(\Omega)$: for $m_{k-1} = 0$ on $\Omega = (0, 1)$ and $w_n = \mathbf{1}_{(0, 1/(n+2))}$, one has $\|w_n\|_{L^2((0,1))} = (n + 2)^{-1/2} \to 0$ as $n \to \infty$, whereas
  $$\| (S_2(w_n))_1 - (S_2(0))_1 \|_{L^\infty((0,1))} = \frac{e}{1 + e} - \frac{1}{2} > 0 \qquad \forall n \in \mathbb{N}.$$
- **Counterexample in Lean**: `Papers.arxiv_2407_11228.not_tendsto_eLpNorm_top_operatorS2_errataS2Seq` and `Papers.arxiv_2407_11228.not_continuousAt_operatorS2Top_zero` (`Papers/arxiv-2407.11228/Errata.lean`).
- **Sharp repair**: Equipping the admissible box `Papers.arxiv_2407_11228.admissibleSet` (`Papers/arxiv-2407.11228/Defs.lean`) with the subspace topology of $L^2(\Omega) \times L^2(\Omega)$ makes $\mathcal{A}$ nonempty, convex, and closed (`nonempty_admissibleSet`, `convex_admissibleSet`, `isClosed_admissibleSet`), makes $S_2 : L^2(\Omega) \to L^2(\Omega) \times L^2(\Omega)$ globally Lipschitz continuous (`continuous_operatorS2` in `Papers/arxiv-2407.11228/NonlinearStep.lean`), and preserves continuity and compactness of $S_1 : \mathcal{A} \to L^2(\Omega)$ via dominated convergence (`continuousOn_operatorS1`, `isCompact_closure_image_operatorS1` in `Papers/arxiv-2407.11228/LinearizedStep.lean`), so Schauder's fixed-point argument in Theorem 2.3 (`exists_schauder_fixedPoint_euler` in `Papers/arxiv-2407.11228/FixedPoint.lean`) holds without alteration.

---

### 2. Joint Box Constraint under Initial ECM Clamping (Section 2.1)

- **Compiled location**: Section 2.1 (regularized initial data for the implicit Euler scheme, prior to Theorem 2.3).
- **Statement discrepancy**: Section 2.1 defines the regularized initial pair by
  $$m_0 := \max(\tau, \min(m_{\mathrm{in}}, 1 - \tau)), \qquad u_0 := u_{\mathrm{in}},$$
  and applies Theorem 2.3 (`(u_{k-1}, m_{k-1}) \in \mathcal{A}`) and Proposition 2.6 ($\mathcal{E}(u_0, m_0)$) starting at $k = 1$. Whenever $u_{\mathrm{in}} + m_{\mathrm{in}}$ lies within $\tau$ of $1$ on a set of positive measure where $m_{\mathrm{in}} < \tau$ — for example, the constant admissible initial pair $(u_{\mathrm{in}}, m_{\mathrm{in}}) = (1, 0)$ on $\Omega = (0, 1)$ — clamping $m_{\mathrm{in}}$ upward to $\tau$ while keeping $u_0 = u_{\mathrm{in}}$ yields $u_0 + m_0 = 1 + \tau > 1$ almost everywhere on $\Omega$, so $(u_0, m_0) \notin \mathcal{A}$ for every $\tau \in (0, 1/2]$.
- **Counterexample in Lean**: `Papers.arxiv_2407_11228.inAdmissibleBox_errataInit` and `Papers.arxiv_2407_11228.not_inAdmissibleBox_unclamped_u_regularizeInitialM` (`Papers/arxiv-2407.11228/Errata.lean`).
- **Sharp repair**: Clamping the initial cell density compatibility margin via $u_0 := \max(0, \min(u_{\mathrm{in}}, 1 - m_0))$ (`Papers.arxiv_2407_11228.regularizeInitialU` in `Papers/arxiv-2407.11228/FixedPoint.lean`) guarantees $(u_0, m_0) \in \mathcal{A}$ (`inAdmissibleBox_regularizeInitial`) while satisfying $\|u_0 - u_{\mathrm{in}}\|_{L^2(\Omega)} \le \tau \sqrt{|\Omega|}$ (`norm_regularizeInitialU_sub_le`), so $u_0 \to u_{\mathrm{in}}$ strongly in $L^2(\Omega)$ as $\tau \to 0$ and the continuous initial condition $u(\cdot, 0) = u_{\mathrm{in}}$ in Theorem 1.2 holds unchanged.

---

### 3. Time-Step Exponent $\tau$ vs. $\tau^2$ in the Conditional $\nabla m$ Estimate (Lemma 2.8)

- **Compiled location**: Section 2.2, Lemma 2.8 (the unnumbered display for $\|\nabla m_{n\ell}\|_{L^2(\Omega)}^2$, the definition of $\phi_k$, and the macro-step supremum bound in the proof of Lemma 2.8).
- **Statement discrepancy**: Lemma 2.8 defines $\phi_k := \sum_{i = k\ell + 1}^{(k + 1)\ell} \tau \|\nabla u_i\|_{L^2(\Omega)}^2$, which already incorporates one factor of $\tau$, and states
  $$\|\nabla m_{n\ell}\|_{L^2(\Omega)}^2 \le 2^n \|\nabla m_0\|_{L^2(\Omega)}^2 + \tau^2 \lambda^2 \ell \sum_{k=0}^{n-1} 2^{n-k} \phi_k.$$
  Passing from the squared gradient bound $2 \lambda^2 \tau^2 \ell \sum_{i=1}^\ell \|\nabla u_{j+i}\|_{L^2(\Omega)}^2$ in the proof of Lemma 2.8 to $\phi_n$ absorbs one power of $\tau$, leaving a single factor $\tau \lambda^2 \ell$ rather than $\tau^2 \lambda^2 \ell$ (consistent with the single-$\tau$ expression written in Section 1 and inside the proof of Lemma 2.9). On $\Omega = (0, 1)$ with $\lambda = 1$, $\tau = 1/16$, $n = 1$, $\ell = 1$, $m_0 \equiv 1/2$, and $u_0(x) = x / 2$, every implicit Euler solution sequence satisfies $\nabla u_1 \ne 0$, $\nabla m_0 = 0$, and
  $$\|\nabla m_1\|_{L^2(\Omega)}^2 \ge \frac{\tau^2}{4 (1 + \tau)^4} \|\nabla u_1\|_{L^2(\Omega)}^2 > 2 \tau^3 \|\nabla u_1\|_{L^2(\Omega)}^2 = 2^1 \|\nabla m_0\|_{L^2(\Omega)}^2 + \tau^2 \lambda^2 \cdot 1 \cdot 2^1 \phi_0.$$
- **Counterexample in Lean**: `Papers.arxiv_2407_11228.not_conditional_grad_m_tau_sq_of_errataGradInit` and `Papers.arxiv_2407_11228.exists_counterexample_conditional_grad_m_tau_sq` (`Papers/arxiv-2407.11228/Errata.lean`).
- **Sharp repair**: Replacing $\tau^2 \lambda^2 \ell$ by $\tau \lambda^2 \ell$ yields the sharp conditional bounds `Papers.arxiv_2407_11228.norm_grad_m_block_sq_le` and `Papers.arxiv_2407_11228.conditional_grad_m_sq_le` (`Papers/arxiv-2407.11228/EntropyEstimates.lean`), which close the macro-block discrete Grönwall argument of Lemma 2.9 (`norm_piecewiseConst_grad_u_sq_le` in `Papers/arxiv-2407.11228/APrioriEstimates.lean`) for fixed macro-step $\Delta t = \ell \tau \in (1/(4\lambda), 1/(2\lambda)]$.
