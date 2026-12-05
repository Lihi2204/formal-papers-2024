# Formalization of *A Framework for Time-Varying Optimization via Derivative Estimation*

Lean 4 formalization of Matteo Marchi, Jonathan Bunton, João Pedro Silvestre, and Paulo Tabuada, *"A Framework for Time-Varying Optimization via Derivative Estimation"* ([`arXiv:2403.19088v1`](https://arxiv.org/abs/2403.19088v1), dated `2024-03-27`; compiled source `main.tex`).

## Formalization Notes

The notes below record verified mathematical statement discrepancies identified while formalizing Matteo Marchi, Jonathan Bunton, João Pedro Silvestre, and Paulo Tabuada, *"A Framework for Time-Varying Optimization via Derivative Estimation"* ([`arXiv:2403.19088v1`](https://arxiv.org/abs/2403.19088v1), preprint dated `2024-03-27`; compiled source `main.tex`). Each entry cites the compiled source location, states a compiling Lean 4 counterexample satisfying all standing assumptions of the preprint, and identifies the sharp amended statement proved in this formalization.

---

### 1. Section 3, Eq. (5) and Lemma 1: Class $\mathcal{K}$ vs. $\mathcal{K}_\infty$ for $\alpha_3$

- **Source location**: `main.tex` (`arXiv:2403.19088v1`, dated `2024-03-27`), Section 3, Eq. (5) (lines 210–216), Footnote 1 (line 208), and Lemma 1 (lines 221–234).
- **Note**: Eq. (5) requires a radially unbounded Lyapunov family $V$ (which implies $\alpha_1 \in \mathcal{K}_\infty$), yet specifies only $\alpha_1, \alpha_2, \alpha_3, \alpha_4 \in \mathcal{K}$, and Lemma 1 inherits Eq. (5) without requiring $\alpha_3 \in \mathcal{K}_\infty$. When $\alpha_3 \in \mathcal{K}$ is bounded above, the inequality $\dot V \le -\alpha_3(V) + \alpha_d(\Vert d \Vert)$ does not prevent unbounded trajectory growth once $\alpha_d(\Vert d \Vert) > \sup \alpha_3$, even when $V$ is smooth, radially unbounded, has uniformly bounded $\nabla_\theta V$, the nominal fixed-parameter system is globally ISS, the cost function is strongly convex, and Eq. (6) holds everywhere.
- **Compiling Lean counterexample**: `Papers.arxiv_2403_19088.exists_counterexample_lyapunov_redesign_classK_not_kInf` in [`LyapunovRedesign.lean`](Papers/arxiv_2403_19088/LyapunovRedesign.lean). On $E = P = \mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`):
  - $f(x, \theta) = \frac{1}{2}\Vert x\Vert^2$ ($1$-strongly convex, minimizer $x^*(\theta) = 0$) and nominal dynamics $g(x, \theta) = -x$ (globally ISS in $u$),
  - $V(x, \theta) = \log(1 + \Vert x\Vert^2) + \frac{1}{2}\sin(\theta_0)\frac{\Vert x\Vert^2}{1 + \Vert x\Vert^2}$ with $\alpha_1(r) = \frac{1}{2}\log(1+r^2) \in \mathcal{K}_\infty$, $\alpha_2(r) = \frac{3}{2}\log(1+r^2) \in \mathcal{K}_\infty$, bounded $\alpha_3(y) = \frac{1}{2}(1 - e^{-2y/3}) \in \mathcal{K}$, $\alpha_4(r) = 2r \in \mathcal{K}_\infty$, and $\Vert \nabla_\theta V(x,\theta)\Vert \le \frac{1}{2}$,
  - $\theta(t) \equiv 0$, $d(t) \equiv -10$, $u(t) = \frac{5}{2}e^{3t/2}$, and $x(t) = e^{3t/2}$, which solve $\dot x = g(x, \theta) + u$ and satisfy Eq. (6) identically for all $t \ge 0$ while $\Vert x(t)\Vert = e^{3t/2} \to \infty$, ruling out any `Papers.arxiv_2403_19088.HasISSBound`.
- **Formalized statement**: Require $\alpha_1, \alpha_3 \in \mathcal{K}_\infty$ (`ODE.IsClassKInf`) in `Papers.arxiv_2403_19088.IsISSLyapunovFamily` alongside a uniform parameter-gradient bound $\Vert D_\theta V(x, \theta)\Vert \le M$, proved in `Papers.arxiv_2403_19088.lyapunov_redesign`, `Papers.arxiv_2403_19088.lyapunov_redesign_zero`, and `Papers.arxiv_2403_19088.lyapunov_redesign_ae` in [`LyapunovRedesign.lean`](Papers/arxiv_2403_19088/LyapunovRedesign.lean).

---

### 2. Section 4, Theorem 1, Eq. (11): Limit vs. Limit Superior and Global Essential Supremum

- **Source location**: `main.tex` (`arXiv:2403.19088v1`, dated `2024-03-27`), Section 4, Theorem 1, Eq. (11) (lines 369–371).
- **Note**: Eq. (11) states
  $$\lim_{t\to\infty} \Vert \widehat w_i(t) - w^{(i)}(t)\Vert \le \frac{\alpha_i}{\sigma^{k+1-i}} \Vert w^{(k+1)}(t)\Vert_\infty.$$
  For smooth signals with bounded $(k+1)$-th derivative such as $w(t) = \sin t$, the tracking error norm oscillates asymptotically and $\lim_{t\to\infty} \Vert \widehat w_i(t) - w^{(i)}(t)\Vert$ need not exist (as reflected in the proof of Theorem 2 on line 487, which writes $\overline{\lim}_{t\to\infty}$). In addition, the right-hand side leaves $t$ unbound inside $\Vert w^{(k+1)}(t)\Vert_\infty$ after letting $t \to \infty$ on the left, where the global essential supremum $\Vert w^{(k+1)}\Vert_{L^\infty([0,\infty))}$ is intended.
- **Compiling Lean counterexample**: `Papers.arxiv_2403_19088.not_exists_tendsto_dirtyDeriv_sin` and `Papers.arxiv_2403_19088.not_exists_tendsto_dirtyDeriv_sin_of_sol` in [`DirtyDerivative.lean`](Papers/arxiv_2403_19088/DirtyDerivative.lean). For $k = 1$, $\sigma = 1$, $w(t) = \sin t$, and $\zeta(0) = 0$, the exact filter trajectory is $\zeta(t) = \frac{1}{2}(\cos t - \sin t - e^{-t})$, giving error norm $\frac{1}{2}\lvert \sin t - \cos t - e^{-t}\rvert$, which converges to $0$ along $t_n = \frac{\pi}{4} + 2\pi n$ and to $\frac{\sqrt{2}}{2}$ along $s_n = \frac{3\pi}{4} + 2\pi n$.
- **Formalized statement**: Replace $\lim_{t\to\infty}$ by $\limsup_{t\to\infty}$ (`Filter.limsup · Filter.atTop`, together with explicit `IsBoundedUnder` and `IsCoboundedUnder` witnesses) and $\Vert w^{(k+1)}(t)\Vert_\infty$ by `Papers.arxiv_2403_19088.essSupNormIci (iteratedDeriv (k + 1) w) 0` (requiring finiteness `≠ ⊤`), proved in `Papers.arxiv_2403_19088.dirtyDeriv_limsup_le` in [`DirtyDerivative.lean`](Papers/arxiv_2403_19088/DirtyDerivative.lean).

## Source & Attribution

- **Title**: *A Framework for Time-Varying Optimization via Derivative Estimation*
- **Authors / Creators**: Matteo Marchi, Jonathan Bunton, João Pedro Silvestre, and Paulo Tabuada
- **Source Preprint**: [`arXiv:2403.19088v1`](https://arxiv.org/abs/2403.19088v1) (`2024-03-27`, `arXiv math.OC`; `main.tex`; no separate DOI supplied)
- **Copyright**: Copyright © 2024 Matteo Marchi, Jonathan Bunton, João Pedro Silvestre, and Paulo Tabuada (retained by the authors under the source license)
- **Source License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**), canonical URL <https://creativecommons.org/licenses/by/4.0/>, legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: Per Section 5 of the CC BY 4.0 license (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original preprint and this adapted formalization are provided "as-is" without warranties of any kind.
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2403_19088/*.lean`, `Papers/arxiv_2403_19088.lean`, and `README.md`) is an AI-generated Lean 4 formalization adapted from the CC BY 4.0 LaTeX preprint, translating the mathematical definitions, theorem statements, and proofs into Lean 4 and documenting verified statement discrepancies and repaired statements in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement of this formalization or its modifications by the original authors or arXiv is implied.

## Scope

- **Scope**: Formalizes Sections 2–5 and Appendix Lemma 2, covering Assumption 1, Lemma 1, Remarks 1–5, Theorem 1, and Theorem 2. For Section 6 (`Experiments`), the deterministic underlying dynamical systems—namely $w(t) = \sin(5t - 2)$ derivative tracking at $\sigma \in \{5, 20\}$, bounded-noise sensitivity for $k = 1$, and the $\mathbb{R}^3$ quadratic online Newton optimization problem—are formalized rigorously with global coupled trajectory existence and closed-loop IOS tracking bounds; stochastic Gaussian Monte Carlo plotting (Figs. 2–5) is outside the deterministic theorem scope.
- **Amended Statement Discrepancies**: Two theorem-statement discrepancies in the preprint (class $\mathcal{K}$ vs. $\mathcal{K}_\infty$ for $\alpha_3$ in Eq. (5) / Lemma 1, and $\lim_{t \to \infty}$ vs. $\limsup_{t \to \infty}$ in Eq. (11) of Theorem 1) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Architecture & Source Mapping

| Source Location | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Section 3, Eq. (4)–(5) & Cascade Lemma | Essential supremum norms, ISS/ISpS bounds, $\mathcal{K}_\infty$ Lyapunov comparison, ISS + exponential IOS cascade (Theorem 2 composition) | [`NonlinearISS.lean`](Papers/arxiv_2403_19088/NonlinearISS.lean): `Papers.arxiv_2403_19088.essSupNormOn`, `Papers.arxiv_2403_19088.essSupNormIci`, `Papers.arxiv_2403_19088.HasISSBound`, `Papers.arxiv_2403_19088.HasISpSBound`, `Papers.arxiv_2403_19088.lyapunovDecayBeta`, `Papers.arxiv_2403_19088.lyapunov_kInf_comparison`, `Papers.arxiv_2403_19088.hasISSBound_of_lyapunov`, `Papers.arxiv_2403_19088.hasISpSBound_of_lyapunov`, `Papers.arxiv_2403_19088.cascadeGain`, `Papers.arxiv_2403_19088.cascadeBeta`, `Papers.arxiv_2403_19088.cascade_iss_exp_ios` |
| Appendix Lemma 2, line 410 footnote | Companion-form LTI triple $(A_{n,\sigma}, B_n, C_n)$, Hurwitz stability, transfer functions, Lyapunov matrix $P_n$, coordinate scaling $z_j = \sigma^{n-1-j} x_j$, convolution & IOS bounds | [`CompanionLTI.lean`](Papers/arxiv_2403_19088/CompanionLTI.lean): `Papers.arxiv_2403_19088.ddCompanionMatrix`, `Papers.arxiv_2403_19088.ddInputVec`, `Papers.arxiv_2403_19088.ddOutputVec`, `Papers.arxiv_2403_19088.isHurwitzStable_ddCompanionMatrix`, `Papers.arxiv_2403_19088.ddTransferFun`, `Papers.arxiv_2403_19088.sisoTransferFun_ddCompanionMatrix`, `Papers.arxiv_2403_19088.ddFilterInputVec`, `Papers.arxiv_2403_19088.sisoTransferFun_ddCompanionMatrix_filter`, `Papers.arxiv_2403_19088.ddLyapunovMatrix`, `Papers.arxiv_2403_19088.posDef_ddLyapunovMatrix`, `Papers.arxiv_2403_19088.ddCompanionMatrix_lyapunov_eq`, `Papers.arxiv_2403_19088.ddScaleVec`, `Papers.arxiv_2403_19088.abs_output_le_exp_add_integral_ddCompanion`, `Papers.arxiv_2403_19088.exists_ios_bound_ddCompanion` |
| Section 4: Eq. (8)–(14), Theorem 1, Remarks 3–5 | Recursive dirty-derivative ODE & frequency realization, jet error state, Theorem 1 IOS bounds, sharp $\limsup_{t\to\infty}$ repair, $\sin t$ counterexample, vector/high-gain/polynomial remarks | [`DirtyDerivative.lean`](Papers/arxiv_2403_19088/DirtyDerivative.lean): `Papers.arxiv_2403_19088.DirtyDerivState`, `Papers.arxiv_2403_19088.ddEstimate`, `Papers.arxiv_2403_19088.IsDirtyDerivSol`, `Papers.arxiv_2403_19088.existsUnique_isDirtyDerivSol`, `Papers.arxiv_2403_19088.ddTransferOutput`, `Papers.arxiv_2403_19088.sisoTransferFun_dirtyDeriv_eq`, `Papers.arxiv_2403_19088.sisoTransferFun_ddCascadeMatrix_eq`, `Papers.arxiv_2403_19088.ddErrorState`, `Papers.arxiv_2403_19088.hasDerivAt_ddErrorState`, `Papers.arxiv_2403_19088.dirtyDeriv_error_bound_linear`, `Papers.arxiv_2403_19088.dirtyDeriv_error_bound`, `Papers.arxiv_2403_19088.dirtyDeriv_limsup_le`, `Papers.arxiv_2403_19088.not_exists_tendsto_dirtyDeriv_sin`, `Papers.arxiv_2403_19088.VecDirtyDerivState`, `Papers.arxiv_2403_19088.vecDirtyDeriv_error_bound_linear`, `Papers.arxiv_2403_19088.tendsto_dirtyDeriv_asymptotic_bound_zero`, `Papers.arxiv_2403_19088.dirtyDeriv_polynomial_exp_decay` |
| Sections 2–3: Eq. (1)–(7), Assumption 1, Lemma 1, Remarks 1–2 | Strong convexity & unique minimizing trajectories, optimization ODE, ISS Lyapunov family, Lemma 1 (continuous & a.e. from arbitrary $t_0 \ge 0$), class-$\mathcal{K}$ counterexample, Newton Hessian/Lyapunov identities, ISpS | [`LyapunovRedesign.lean`](Papers/arxiv_2403_19088/LyapunovRedesign.lean): `Papers.arxiv_2403_19088.existsUnique_minimizer_of_strongConvexOn`, `Papers.arxiv_2403_19088.timeVaryingMinimizer`, `Papers.arxiv_2403_19088.IsOptODESolFrom`, `Papers.arxiv_2403_19088.IsISSLyapunovFamily`, `Papers.arxiv_2403_19088.hasISSBound_of_isISSLyapunovFamily_fixed`, `Papers.arxiv_2403_19088.lyapunov_redesign`, `Papers.arxiv_2403_19088.lyapunov_redesign_zero`, `Papers.arxiv_2403_19088.lyapunov_redesign_ae`, `Papers.arxiv_2403_19088.exists_counterexample_lyapunov_redesign_classK_not_kInf`, `Papers.arxiv_2403_19088.exists_input_of_fderiv_ne_zero`, `Papers.arxiv_2403_19088.isInvertible_fderiv_gradX`, `Papers.arxiv_2403_19088.fderiv_newtonLyapunov_newtonCorrection`, `Papers.arxiv_2403_19088.lyapunov_redesign_isps` |
| Sections 5–6: Theorem 2 (Eq. (15)–(16), with proof Eq. (17)), Experiments | Closed-loop optimization + dirty-derivative IOS (vector, `ContDiff`, scalar) with $\sigma$-independent gain $\kappa'$; Section 6.1 $\sin(5t-2)$ & bounded-noise bounds; Section 6.2 $\mathbb{R}^3$ quadratic cost & coupled witness | [`Interconnection.lean`](Papers/arxiv_2403_19088/Interconnection.lean): `Papers.arxiv_2403_19088.timeVaryingOpt_dirtyDeriv_ios`, `Papers.arxiv_2403_19088.timeVaryingOpt_dirtyDeriv_ios_of_contDiff`, `Papers.arxiv_2403_19088.timeVaryingOpt_dirtyDeriv_ios_scalar`, `Papers.arxiv_2403_19088.expSinSignal`, `Papers.arxiv_2403_19088.dirtyDeriv_expSinSignal_orderOne_gain_5_and_20`, `Papers.arxiv_2403_19088.dirtyDeriv_orderOne_noisy_bound`, `Papers.arxiv_2403_19088.expQuadCost`, `Papers.arxiv_2403_19088.expTheta`, `Papers.arxiv_2403_19088.expNormalizedLyap`, `Papers.arxiv_2403_19088.existsUnique_expClosedLoopSol`, `Papers.arxiv_2403_19088.expClosedLoop_dirtyDeriv_ios` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2403_19088
lake exe module-system Papers.arxiv_2403_19088
```
