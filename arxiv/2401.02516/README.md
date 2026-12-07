# Formalization of `arXiv:2401.02516v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record mathematical discrepancies observed in `IEEE-mov-hor-obs.tex` (`arXiv:2401.02516v2`) together with compiling counterexamples on canonical carriers satisfying all standing and local hypotheses (`Papers/arxiv_2401_02516/Errata.lean`) and the amended formulations proved in `Papers.arxiv_2401_02516`.

### 1. Hyperbolic kernel bound in Theorem 1, Eq. (23)

- **Compiled claim**: Theorem 1 (Eq. (23) in Section II) states that for all $(x, y) \in \mathcal{T} = \{(x, y) \in \mathbb{R}^2 : 0 \le y \le x \le 1\}$,
  $$|k(x, y)| \le M_f (1 - x) e^{M_f (x - y)(1 - x)}.$$
- **Discrepancy and counterexample**: Integrating along the characteristics $x - y = \text{const}$ yields the Picard factor $(1 - y)$ rather than $(1 - x)$ inside the exponent. Taking $f \equiv 1$, $g \equiv 0$ (so $M_f = 1$), $x = 9/10$, and $y = 0$, the exact kernel satisfies $k(9/10, 0) \le -29/200$, so $|k(9/10, 0)| \ge 29/200 = 0.145 > 0.1\,e^{0.09} = M_f(1 - 9/10)e^{M_f(9/10)(1 - 9/10)}$. Verified in `Papers.arxiv_2401_02516.erratum_hyperbolicKernelBound_false` (`Errata.lean`).
- **Formalization**: Replace $(1 - x)$ with $(1 - y)$ in the exponent:
  $$|k(x, y)| \le M_f (1 - x) e^{M_f (x - y)(1 - y)} \le M_f e^{M_f},$$
  proved in `Papers.arxiv_2401_02516.hyperbolicKernel_abs_le` and `Papers.arxiv_2401_02516.hyperbolicKernel_abs_le_exp` (`HyperbolicKernel.lean`).

### 2. Theorem 2 Lyapunov derivative and sandwich inequality (Eqs. (32)–(35))

- **Compiled claim**: The proof of Theorem 2 defines $V(t) = \frac{1}{2} \int_0^1 e^{cx} \tilde{w}(x, t)^2\,dx$ ($c > 0$, Eq. (32)), writes $\dot{V} = -\tilde{w}(0, t)^2 - 2 c V$ (Eqs. (33)–(34)), and writes $(1 + \bar{k})^{-2}\|\tilde{u}\|^2 \le V \le e^c (1 + \bar{l})^2 \|\tilde{u}\|^2$ (Eq. (35)).
- **Discrepancy and counterexample**: Differentiating $V(t)$ with weight $e^{cx}$ gives $\dot{V}(t) = -\frac{1}{2}\tilde{w}(0, t)^2 - c V(t)$ (both terms in Eqs. (33)–(34) differ by a factor of $2$), and Eq. (35) omits the leading factor $\frac{1}{2}$ from the lower bound. For $f \equiv 0$, $g \equiv 0$, $U \equiv 0$, $u_0(x) = (1 - x)^2$, $\hat{u}_0 \equiv 0$, and $c = 1/2$, all standing and compatibility assumptions hold with classical $C^1$ solutions $u(x, t) = (\max(1 - x - t, 0))^2$ and $\hat{u} \equiv 0$, yet at $t = 0$ both $V(0) < (1 + \bar{k})^{-2}\|\tilde{u}[0]\|^2$ and $\dot{V}(0) \ne -\tilde{w}(0, 0)^2 - 2c V(0)$. Verified in `Papers.arxiv_2401_02516.erratum_hyperbolicLyapunov_false` (`Errata.lean`).
- **Formalization**: Using $V(t) = \frac{1}{2}\int_0^1 e^{2cx}\tilde{w}(x, t)^2\,dx$ gives $\dot{V}(t) = -\frac{1}{2}\tilde{w}(0, t)^2 - 2c V(t) \le -2c V(t)$ and the lower/upper bounds $\frac{1}{2}(1 + \bar{k})^{-2}\|\tilde{u}[t]\|^2 \le V(t) \le \frac{1}{2}e^{2c}(1 + \bar{l})^2 \|\tilde{u}[t]\|^2$, establishing the overshoot constant $M = e^c (1 + \bar{l})(1 + \bar{k})$ stated in Theorem 2 (`Papers.arxiv_2401_02516.hyperbolic_err_exp_decay` in `HyperbolicMHE.lean`).

### 3. Parabolic target PDE boundary forcing and series endpoint convergence (Eq. (76) and Eq. (74))

- **Compiled claim**: Equation (76) (in the proof of Theorem 6) writes the observer target PDE on $[t - T, t]$ as
  $$\hat{w}_t = \hat{w}_{xx} + l(1, x)\big[u_x(1, t) - k(1, 1) U(t)\big],$$
  Eq. (74) integrates the corresponding forcing against $\phi_n(x) = \sqrt{2}\sin(n\pi x)$, and Theorem 6 states Eqs. (73)–(75) for all $x \in [0, 1]$. (In addition, Eqs. (61) and (67) write $k(x, y)$ and $l(x, y)$ instead of $k(y, x)$ and $l(y, x)$ used in Eqs. (73), (75), and (79).)
- **Discrepancy and counterexample**: Integrating by parts twice under $\hat{w}(x, t) = \hat{u}(x, t) + \int_x^1 l(y, x)\hat{u}(y, t)\,dy$ with $\hat{u}(1, t) = U(t)$ produces the boundary forcing $l(1, x) u_x(1, t) - l_X(1, x) U(t)$ (differentiating the first argument of $l$). By the resolvent identity, $l_X(1, 1) = k_X(1, 1) + k(1, 1)^2$, which differs from $k(1, 1) l(1, 1) = k(1, 1)^2$ whenever $k_X(1, 1) \ne 0$. For $\lambda \equiv 1$, $U \equiv 1$, $u_0(x) = x$, and $\hat{u}_0(x) = 2x - x^2$, `parabolicKernel_const_one_fst_at_one` proves $k_X(1, 1) = -1/8$ and $l_X(1, 1) = 1/8 \ne 1/4 = k(1, 1) l(1, 1)$; consequently the paper's forcing differs from the true forcing in $L^2((0, 1))$, the transformed observer state $\hat{w}(t) = (I + V_l^*)\hat{u}(t)$ does not satisfy Eq. (76), and because every $\phi_n(1) = 0$ while $\hat{w}(1, t) = U(t) = 1 \ne 0$, the sine series fails to converge pointwise at $x = 1$. Verified in `Papers.arxiv_2401_02516.erratum_parabolicTargetAndMHE_false` (`Errata.lean`).
- **Formalization**: Use the exact boundary-control forcing $u_x(1, t) l(1, x) - l_X(1, x) U(t)$ (`parabolicObsTargetForcing` and `isStrongDirichletHeatSol_backsteppingForwardH2_of_obs` in `ParabolicBacksteppingPDE.lean`), yielding unconditional $L^2((0, 1))$ convergence of the repaired modal expansion (`parabolicMHECoeff`, `parabolic_explicit_mhe_l2`) and pointwise convergence on $[0, 1)$ (`parabolic_explicit_mhe_pointwise` in `ParabolicMHE.lean`, alongside `parabolic_mhe_not_tendsto_at_one` at $x = 1$).

## Source & Attribution

- **Title**: *Moving-Horizon Estimators for Hyperbolic and Parabolic PDEs in 1-D*
- **Author(s)**: Luke Bhan, Yuanyuan Shi, Iasson Karafyllis, Miroslav Krstic, James B. Rawlings
- **Copyright**: Copyright © 2024 Luke Bhan, Yuanyuan Shi, Iasson Karafyllis, Miroslav Krstic, James B. Rawlings (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02516 (`arXiv:2401.02516v2`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, lemma, well-posedness result, parameter witness, and counterexample in `Papers.arxiv_2401_02516` is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external theorem postulates.
- **Formalized mathematical content (`arXiv:2401.02516v2`, Sections I–IV)**:
  - **Section II (1D Hyperbolic PIDE)**: triangular kernel domain $\mathcal{T}$, sup-norm constants $M_g, M_f$, $C^1$ compatibility conditions, classical $C^1$ plant and observer PDE predicates (`Defs.lean`), existence/uniqueness and sharp Picard bound for the Goursat kernel $k(x, y)$ and its inverse Volterra kernel $l(x, y)$ (Theorem 1, `HyperbolicKernel.lean`), global $C^1$ well-posedness for the plant and observer PIDEs (`HyperbolicTransport.lean`, `HyperbolicMHE.lean`), Lyapunov exponential $L^2$ error convergence and finite-time exact convergence for $t \ge 1$ (Theorem 2, `HyperbolicMHE.lean`), and the explicit finite-horizon moving-horizon estimator formula for $t \ge 1$ (Theorem 3, `HyperbolicMHE.lean`).
  - **Section III (1D Parabolic PDE)**: Assumption 2 ($\lambda \in C^1([0, 1])$), $\bar{\lambda}$, compatibility conditions, and strong-$H^2((0, 1))$ plant and nonlocal observer PDE predicates (`Defs.lean`), existence, uniqueness, $C^2(\mathcal{T})$ regularity, a priori bounds, and dual Goursat PDE for $k(x, y)$ and $l(x, y)$ (Theorem 4, `ParabolicGoursatHelpers.lean`, `ParabolicGoursatUnique.lean`, `ParabolicGoursat.lean`, `ParabolicKernel.lean`), bounded linear backstepping operators $(I + V_l^*)$ and $(I - V_k^*)$ on $L^2((0, 1))$ and $H^2((0, 1))$ (`ParabolicBackstepping.lean`), strong-$H^2$ PDE equivalences with the exact boundary-control forcing term $-l_x(1, x) U(t)$ (`ParabolicBacksteppingPDE.lean`), global strong-$H^2$ plant/observer well-posedness, $L^2$ exponential convergence and moving-horizon contraction for $T > \ln(M)/\pi^2$ (Theorem 5, `ParabolicMHE.lean`), and the repaired explicit Dirichlet sine-series moving-horizon estimator converging in $L^2((0, 1))$ and pointwise on $[0, 1)$ (Theorem 6, `ParabolicMHE.lean`).
  - **Section IV (Numerical Simulation Parameters) & Formalization notes**: joint non-vacuity witness `exists_parabolicSection4_witness` for the Chebyshev reaction potential $\lambda(x) = 21\cos(5 \arccos x)$ and input $U(t) = 10\cos(2\pi t) + 7\sin(16 t)$ (`ParabolicMHE.lean`), together with compiling counterexamples in `Errata.lean` for the three source discrepancies documented in [Formalization Notes](#formalization-notes).
- **Non-theorem boundaries**: Section IV's forward Euler finite-difference plots (Figure 1) and Gaussian noise numerical runs illustrate the theoretical convergence numerically rather than asserting mathematical theorems; Theorems 1 and 6 incorporate the statement repairs documented in [Formalization Notes](#formalization-notes).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2401_02516.lean` | Umbrella export for `Papers.arxiv_2401_02516` |
| `Papers/arxiv_2401_02516/Defs.lean` | $\mathcal{T}$, $M_g, M_f, \bar{\lambda}$, compatibility conditions, hyperbolic/parabolic plant & observer predicates |
| `Papers/arxiv_2401_02516/HyperbolicKernel.lean` | Hyperbolic Goursat kernel $k \in C^1(\mathcal{T})$ (amended Theorem 1), inverse kernel $l$, gain $p_1$, filter $\theta$, Volterra $C^1$ bounds |
| `Papers/arxiv_2401_02516/HyperbolicTransport.lean` | Classical $C^1$ driven transport solver and hyperbolic backstepping PDE equivalences |
| `Papers/arxiv_2401_02516/HyperbolicMHE.lean` | Hyperbolic plant/observer $C^1$ well-posedness, Theorem 2 ($L^2$ decay & $t \ge 1$ exactness), Theorem 3 (explicit MHE) |
| `Papers/arxiv_2401_02516/ParabolicGoursatHelpers.lean` | $C^1$ extension on $[0, 1]$, open planar $C^1/C^2$ criteria, moving-limit integral continuity |
| `Papers/arxiv_2401_02516/ParabolicGoursatUnique.lean` | Gronwall-weighted uniqueness of $C^2(\mathcal{T})$ solutions to `IsParabolicKernelPDE` |
| `Papers/arxiv_2401_02516/ParabolicGoursat.lean` | Characteristic-square Picard construction, $C^2$ regularity, and sharp bound for Theorem 4 |
| `Papers/arxiv_2401_02516/ParabolicKernel.lean` | Theorem 4 (`existsUnique_parabolicKernel`), inverse kernel $l \in C^2(\mathcal{T})$, dual Goursat PDE, $l_x(1, 1)$ identity |
| `Papers/arxiv_2401_02516/ParabolicBackstepping.lean` | Bounded linear backstepping operators on $L^2((0, 1))$ and $H^2((0, 1))$, $L^2$ norm bounds, mutual inversion |
| `Papers/arxiv_2401_02516/ParabolicBacksteppingPDE.lean` | Integration-by-parts $H^2$ commutation identities, exact target forcing $-l_x(1, \cdot) U(t)$, strong PDE equivalences |
| `Papers/arxiv_2401_02516/ParabolicMHE.lean` | Parabolic plant/observer $H^2$ well-posedness, Theorem 5 (decay & contraction), amended Theorem 6 (MHE series), Section IV witness |
| `Papers/arxiv_2401_02516/Errata.lean` | Compiling counterexamples for Eq. (23), the Theorem 2 Lyapunov proof (Eqs. (33)–(35)), and Eqs. (74) and (76) |
| [Formalization Notes](#formalization-notes) | Mathematical notes on source statement discrepancies and verified repairs |
