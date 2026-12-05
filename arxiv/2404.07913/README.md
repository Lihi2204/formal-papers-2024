# Optimal Control for Linear Systems with $L^1$-norm Cost (`arXiv:2404.07913`)

Complete Lean 4 formalization of finite- and infinite-horizon $L^1$-optimal stabilization for finite-dimensional linear control systems $\dot{x}(t) = A x(t) + B u(t)$ with $\|u(t)\| \le 1$, following Andrei Agrachev and Bettina Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913` (`2024-04-11`).

## Formalization Notes

Formalization notes identified while formalizing Andrei Agrachev and Bettina Kazandjian, *Optimal Control for Linear Systems with $L^1$-norm Cost*, `arXiv:2404.07913` (`2024-04-11`, L1.tex). Each item below cites the exact line in `L1.tex` of `arXiv:2404.07913`, a compiling Lean 4 counterexample witness under the paper's standing assumptions, and the sharp corrected statement proved in the formalization.

### 1. Proposition 3 (`L1.tex:195`): omitted control matrix $B$ in non-unit adjoint hypothesis

- **Source statement (`L1.tex:195`)**: Proposition 3 writes *"Assume that for any $p^0 \in {\mathbb R^n}^*$ there exists $t_0 \in \mathbb{R}$ such that $|p^0 e^{t_0 A}| \ne 1$"*, omitting the matrix $B$, whereas the proof (`L1.tex:216`) and Lemmas 1–2 (`L1.tex:226, 236, 247`) use $|p^0 e^{t_0 A} B| \ne 1$ (equivalently $\|B^{\mathsf{T}} e^{-t_0 A^{\mathsf{T}}} p_0\| \ne 1$ with $p^0 \ne 0$).
- **Counterexample witness**: `Papers.arxiv_2404_07913.erratum_prop3_harmonic_oscillator_unit_exp` in [ErrataCounterexamples.lean](Papers/arxiv_2404_07913/ErrataCounterexamples.lean) shows that for the controllable harmonic oscillator $(A, B) = (\mathrm{oscillatorA}, \mathrm{oscillatorB})$, `HasNonUnitAdjoint oscillatorA oscillatorB` holds (so optimal controls are unique), yet the nonzero vector $p_0 = (1, 0)$ satisfies $\|e^{t A} p_0\| = \|e^{-t A^{\mathsf{T}}} p_0\| = 1$ for all $t \in \mathbb{R}$ (and $p_0 = 0$ also fails $|0 \cdot e^{t_0 A} B| \ne 1$ trivially if $p^0 \ne 0$ is omitted).
- **Formalization**: `HasNonUnitAdjoint` and `ae_eq_of_isOptimalFinite_of_hasNonUnitAdjoint` in [Uniqueness.lean](Papers/arxiv_2404_07913/Uniqueness.lean) use $\forall p_0 \ne 0,\, \exists t_0 \in \mathbb{R},\, \|B^{\mathsf{T}} e^{-t_0 A^{\mathsf{T}}} p_0\| \ne 1$.

### 2. Lemma 1 counterexample (`L1.tex:235`): non-unit covector $p^0 = (1, 1)$

- **Source statement (`L1.tex:235`)**: For $n = m = 2$, $A = i$ (`spiralMat2 0 (-1)`), and $B = 1$, the proof takes $p^0 = (1, 1) \in {\mathbb R^2}^*$ and writes $|p^0 e^{tA} B| = |e^{ti}| = 1$.
- **Counterexample witness**: `Papers.arxiv_2404_07913.erratum_lemma1_one_one_norm` in [ErrataCounterexamples.lean](Papers/arxiv_2404_07913/ErrataCounterexamples.lean) verifies that for $p_0 = (1, 1)$ and every $t \in \mathbb{R}$, $\|B^{\mathsf{T}} e^{-t A^{\mathsf{T}}} p_0\| = \sqrt{2} \ne 1$.
- **Formalization**: The $n = m = 2$ counterexample itself holds using any unit covector such as $p_0 = (1, 0)$, as proved in `exists_not_hasNonUnitAdjoint_det_ne_zero_fin_two` in [Uniqueness.lean](Papers/arxiv_2404_07913/Uniqueness.lean).

### 3. Theorem 5 (`L1.tex:493`): horizontal-axis exclusion in finite-time attainment locus

- **Source statement (`L1.tex:493`)**: For the free particle $\dot{x}^1 = x^2,\, \dot{x}^2 = u$, Theorem 5 states that $\mu_T(x_0) = |x_0^2|$ is attained in finite time $0 < T < \infty$ whenever $x_0^1 \le -\frac{1}{2}(x_0^2)^2$ with $x_0^2 \ge 0$, or $x_0^1 \ge \frac{1}{2}(x_0^2)^2$ with $x_0^2 \le 0$. This includes the punctured horizontal axis $\{(x^1, 0) : x^1 \ne 0\}$, even though the proof later observes (`L1.tex:553`) that $(x^1, 0)$ with $x^1 \ne 0$ cannot reach the origin under $u \equiv 0$.
- **Counterexample witnesses**: `erratum_thm5_neg_axis_no_finite_attaining` ($x_0 = (-1, 0)$) and `erratum_thm5_pos_axis_no_finite_attaining` ($x_0 = (1, 0)$) in [ErrataCounterexamples.lean](Papers/arxiv_2404_07913/ErrataCounterexamples.lean) prove that both points satisfy the stated weak inequalities and lie in $\mathcal{A}_{T_0}$ for some $T_0 > 0$, yet $|x_0^2| = 0 < \mu_T(x_0)$ for every $T > 0$ with $x_0 \in \mathcal{A}_T$.
- **Formalization**: `freeParticle_finite_attaining_iff` in [FreeParticle2D.lean](Papers/arxiv_2404_07913/FreeParticle2D.lean) gives the exact characterization
  $$x_0 = 0 \;\lor\; \bigl(x_0^1 \le -\tfrac{1}{2}(x_0^2)^2 \land x_0^2 > 0\bigr) \;\lor\; \bigl(x_0^1 \ge \tfrac{1}{2}(x_0^2)^2 \land x_0^2 < 0\bigr).$$

### 4. Theorem 6 (`L1.tex:643`): reversed switching-circle centers $(0, n)$ and omitted wedge condition

- **Source statement (`L1.tex:643`)**: Theorem 6 states that for every $k \in \mathbb{N}$ with $|k| \ge |x_0|$, the optimal trajectory returning to $0$ in time $T(k) \in [(k - 1)\pi, k\pi]$ has its switches on circles centered at $(0, n)$ for $n \in \mathbb{Z}$, $n \le k$. Two separate discrepancies occur here:
  1. Appendix A (`L1.tex:975`) derives circles centered at $(m, 0)$ of radius $|m|$ for $m \in \mathbb{Z}$ with $|m| \le k$ (the centers lie on the $x^1$-axis, not the $x^2$-axis).
  2. Outside the wedge $\|x_0\|^2 \le 2 k |x_0^1|$ (where the initial phase leaves $[0, \pi - \delta(k)]$), switching points do not generally lie on either family of circles $(x^1 - m)^2 + (x^2)^2 = m^2$ or $(x^1)^2 + (x^2 - n)^2 = n^2$ ($m, n \in \mathbb{Z}$), and $T(k)$ equals $k\pi$ rather than $t_0 + (k - 1)\pi + \delta$.
- **Counterexample witnesses**:
  - `erratum_thm6_switch_not_on_vertical_circles` in [ErrataCounterexamples.lean](Papers/arxiv_2404_07913/ErrataCounterexamples.lean) takes $x_0 = (1, 0)$ and $k = 2$ (inside the wedge) and proves the first switch fails $(y^1)^2 + (y^2 - n)^2 = n^2$ for every $n \in \mathbb{Z}$.
  - `erratum_thm6_off_wedge_switch_not_on_horizontal_circles` in [ErrataCounterexamples.lean](Papers/arxiv_2404_07913/ErrataCounterexamples.lean) takes $x_0 = (0, 1)$ and $k = 1$ (with $\|x_0\| \le k$ outside the wedge), where the optimal horizon is $T_1 = \pi$ and the switch at $t = \pi/6$ produces $y = \bigl(\tfrac{\sqrt{3} - 1}{2}, \tfrac{\sqrt{3} - 1}{2}\bigr)$, lying on neither any horizontal circle $(x^1 - m)^2 + (x^2)^2 = m^2$ nor any vertical circle $(x^1)^2 + (x^2 - n)^2 = n^2$.
- **Formalization**: `oscillator_quantized_optimal` in [HarmonicOscillatorQuantized.lean](Papers/arxiv_2404_07913/HarmonicOscillatorQuantized.lean) proves the steering, optimality, and cost identity $c(k) = k \arccos\bigl(1 - \|x_0\|^2 / (2 k^2)\bigr)$ for all $\|x_0\| \le k$ ($k \ge 1$), and establishes the horizontal switching circles $(x^1 - m)^2 + (x^2)^2 = m^2$ ($|m| \le k$) under the sharp wedge hypothesis $\|x_0\|^2 \le 2 k |x_0^1|$. (Note also the section heading typo `Proof of Theorem 5` at `L1.tex:946` referring to Theorem 6.)

### 5. Appendix A (`L1.tex:980`): omitted wedge condition for initial zero-control arc

- **Source statement (`L1.tex:980`)**: Appendix A states that whenever $x_0^1 > 0$ and $k \in \mathbb{N}$ satisfies $k > |x_0|$, the $k$-pulse trajectory begins with a zero-control arc $u \equiv 0$ until its first switch on the circle centered at $(k, 0)$ with radius $k$.
- **Counterexample witness**: `erratum_appA_phase_failure` in [ErrataCounterexamples.lean](Papers/arxiv_2404_07913/ErrataCounterexamples.lean) constructs $x_0 = (\tfrac{1}{4}, -\tfrac{3}{4})$ and $x_0' = (\tfrac{1}{4}, \tfrac{3}{4})$ with $k = 1$; both satisfy $x_0^1 > 0$ and $\|x_0\| < 1$, yet fail $\|x_0\|^2 \le 2 k |x_0^1|$, violate $0 \le t_0(k) \le \pi - \delta(k)$, and have initial control $u_1(0) \ne 0$.
- **Formalization**: `oscillator_quantized_params` and `oscillator_quantized_optimal` in [HarmonicOscillatorQuantized.lean](Papers/arxiv_2404_07913/HarmonicOscillatorQuantized.lean) isolate $\|x_0\|^2 \le 2 k |x_0^1|$ as the exact equivalence condition for $0 \le t_0(k) \le \pi - \delta(k)$ and an initial zero-control segment.

### 6. First hyperbolic case (`L1.tex:683`): omitted eigenvalue condition $\lambda_1 \ne \lambda_2$

- **Source statement (`L1.tex:683`)**: For $A = \mathrm{diag}(\lambda_1, \lambda_2)$ and $B = (b_1, b_2)^{\mathsf{T}}$, `L1.tex:683` writes *"The Kalman condition is respected if and only if $b_1, b_2 \ne 0$"*, omitting $\lambda_1 \ne \lambda_2$.
- **Counterexample witness**: `not_isControllable_diagMat2_eq` in [HyperbolicDiag2D.lean](Papers/arxiv_2404_07913/HyperbolicDiag2D.lean) proves $\neg\,\mathrm{IsControllable}(\mathrm{diag}(\lambda, \lambda), (b_1, b_2)^{\mathsf{T}})$ for all $\lambda, b_1, b_2 \in \mathbb{R}$.
- **Formalization**: `isControllable_diagMat2_iff` in [HyperbolicDiag2D.lean](Papers/arxiv_2404_07913/HyperbolicDiag2D.lean) establishes controllability iff $b_1 \ne 0 \land b_2 \ne 0 \land \lambda_1 \ne \lambda_2$.

### 7. Theorem 7 (`L1.tex:749`): mislabeled switching curve $\mathcal{C}_{-1,0}$ (`-1 -> +1`)

- **Source statement (`L1.tex:749`)**: Theorem 7 describes $\mathcal{C}_{-1,0}$ as the switching curve *"for the switch $-1 \to +1$"*, whereas normal extremals cannot jump directly from $-1$ to $+1$ without crossing $[-1, 1]$ (`L1.tex:708, 749`) and $\mathcal{C}_{-1,0}$ is the $-1 \to 0$ curve flowing under $u \equiv 0$ to $(-1/\lambda_1, -1/\lambda_2)$.
- **Counterexample witness**: `diagSwitchMinus10_ne_diagSwitch0Plus1` in [HyperbolicDiag2D.lean](Papers/arxiv_2404_07913/HyperbolicDiag2D.lean) proves `diagSwitchMinus10 1 2 (-1/2) ≠ diagSwitch0Plus1 1 2 (-1/2)`.
- **Formalization**: `stateTrajectory_diag_switchMinus10_zero` in [HyperbolicDiag2D.lean](Papers/arxiv_2404_07913/HyperbolicDiag2D.lean) proves invariance of $\mathcal{C}_{-1,0}$ under $u \equiv 0$ toward $(-1/\lambda_1, -1/\lambda_2)$.

### 8. Proposition 8 proof (`L1.tex:844`): switching function coefficients

- **Source statement (`L1.tex:844`)**: For $A = \begin{pmatrix} \lambda & 1 \\ 0 & \lambda \end{pmatrix}$ and $B = (b, 1)^{\mathsf{T}}$, `L1.tex:844` writes $f(t) = (p_1^0 + p_2^0 - p_2^0 t) e^{-\lambda t}$, dropping $b$ and replacing $-p_1^0 t$ by $-p_2^0 t$.
- **Counterexample witness**: `exists_switchingFun_shearMat2_ne_paper` in [HyperbolicShear2D.lean](Papers/arxiv_2404_07913/HyperbolicShear2D.lean) proves that at $\lambda = 1, b = 1, p_0 = (1, 0), t = 1$, the actual switching value is $0$ whereas the printed formula gives $e^{-1} \ne 0$.
- **Formalization**: `switchingFun_shearMat2` in [HyperbolicShear2D.lean](Papers/arxiv_2404_07913/HyperbolicShear2D.lean) establishes $f(t) = (b p_1^0 + p_2^0 - p_1^0 t) e^{-\lambda t}$.

### 9. Theorem 8 (`L1.tex:858`): mislabeled switching curve $\mathcal{C}_{-1,0}$ (`-1 -> +1`)

- **Source statement (`L1.tex:858`)**: Theorem 8 likewise describes $\mathcal{C}_{-1,0}$ as the curve *"for the switch $-1 \to +1$"* instead of $-1 \to 0$.
- **Counterexample witness**: `shearSwitchMinus10_ne_shearSwitch0Plus1` in [ErrataCounterexamples.lean](Papers/arxiv_2404_07913/ErrataCounterexamples.lean) verifies `shearSwitchMinus10 1 1 (-1/2) ≠ shearSwitch0Plus1 1 1 (-1/2)`.
- **Formalization**: `stateTrajectory_shear_switchMinus10_zero` in [HyperbolicShear2D.lean](Papers/arxiv_2404_07913/HyperbolicShear2D.lean) proves invariance of $\mathcal{C}_{-1,0}$ under $u \equiv 0$ toward $\bigl(-\tfrac{b - 1/\lambda}{\lambda}, -\tfrac{1}{\lambda}\bigr)$.

### 10. Theorem 8 (`L1.tex:860`): hardcoded $b = 1$ and swapped signs inside $\ln$ on $\mathcal{C}_{\pm 1, 0}$

- **Source statement (`L1.tex:860`)**: Theorem 8 writes
  $$\mathcal{C}_{+1,0}: x^1 = x^2\Bigl(1 - \frac{1}{\lambda} + \frac{1}{\lambda}\ln(-\lambda x^2)\Bigr), \qquad \mathcal{C}_{-1,0}: x^1 = x^2\Bigl(1 - \frac{1}{\lambda} + \frac{1}{\lambda}\ln(\lambda x^2)\Bigr),$$
  hardcoding $b = 1$ in place of $b$ and negating the argument of $\ln$ on the positive segment $x^2 \in (0, 1/\lambda]$ (respectively negative segment $x^2 \in [-1/\lambda, 0)$).
- **Counterexample witness**: `exists_shearSwitch_paper_ne_true` in [HyperbolicShear2D.lean](Papers/arxiv_2404_07913/HyperbolicShear2D.lean) verifies the discrepancy at $\lambda = 1, b = 2, x^2 = 1$.
- **Formalization**: `shearSwitchPlus10`, `shearSwitchMinus10`, `stateTrajectory_shear_switchPlus10_zero`, and `stateTrajectory_shear_switchMinus10_zero` in [HyperbolicShear2D.lean](Papers/arxiv_2404_07913/HyperbolicShear2D.lean) use $x^1 = x^2\bigl(b - \tfrac{1}{\lambda} + \tfrac{1}{\lambda}\ln(\pm \lambda x^2)\bigr)$.

### 11. Third hyperbolic case (`L1.tex:893–896`): reversed signs of $\bar{z}$ and missing $|\beta|$ for $\beta < 0$

- **Source statement (`L1.tex:893–896`)**: For $z(t) = x^1(t) + i x^2(t)$ and $\bar{z} = \frac{\beta - i\alpha}{\alpha^2 + \beta^2}$ with $\alpha > 0, \beta \ne 0$, `L1.tex:895` writes $z(t) = (z(0) \pm \bar{z}) e^{(\alpha - i\beta) t} \mp \bar{z}$ for $u \equiv \pm 1$, and `L1.tex:896` writes $z(t) = \pm z_{\mathrm{lim}} e^{(\alpha - i\beta) t} \pm \bar{z}$ for $-\tfrac{\pi}{\beta} \le t \le 0$ with $z_{\mathrm{lim}} = \bar{z}\bigl(1 + \frac{2}{e^{(\alpha/\beta)\pi} - 1}\bigr)$. Three discrepancies arise:
  1. For constant controls $u \equiv \varepsilon = \pm 1$, the equilibrium offset signs are negated: the true formula is $(z(0) - \varepsilon\bar{z}) e^{(\alpha - i\beta)t} + \varepsilon\bar{z}$.
  2. On the boundary curves, `L1.tex:896` omits $+\bar{z}$ inside the prefactor $(z_{\mathrm{lim}} + \bar{z})$ and flips the outer $-\bar{z}$ sign.
  3. Although `L1.tex:893` permits $\beta < 0$, the interval $[-\pi/\beta, 0]$ is empty ($\emptyset$) whenever $\beta < 0$, and $1 + 2/(e^{(\alpha/\beta)\pi} - 1) = -(1 + e^{-\alpha\pi/|\beta|})/(1 - e^{-\alpha\pi/|\beta|})$ flips the sign of $z_{\mathrm{lim}}$ to the opposite point $-z_{\mathrm{lim}}$.
- **Counterexample witnesses**: `exists_spiralTrajectory_paper_ne_true` and `exists_spiralBoundary_paper_ne_true` in [HyperbolicSpiral2D.lean](Papers/arxiv_2404_07913/HyperbolicSpiral2D.lean) witness items (1)–(2) at $\alpha = 1, \beta = 1$; `erratum_spiral_neg_beta_boundary` in [ErrataCounterexamples.lean](Papers/arxiv_2404_07913/ErrataCounterexamples.lean) witnesses item (3) at $\alpha = 1, \beta = -1$ (showing $[-\pi/\beta, 0] = \emptyset$ and $\mathrm{paperZLim} = -\mathrm{spiralZLim}\,1\,(-1) \ne \mathrm{spiralZLim}\,1\,(-1)$).
- **Formalization**: `toComplex2_stateTrajectory_spiral_const_pm` proves $z(t) = (z(0) - \varepsilon \bar{z}) e^{(\alpha - i\beta) t} + \varepsilon \bar{z}$ ($\varepsilon = \pm 1$), and `spiralZLim` / `spiralBoundaryPlus` / `spiralBoundaryMinus` / `mem_frontier_attainableSetInf_spiral` in [HyperbolicSpiral2D.lean](Papers/arxiv_2404_07913/HyperbolicSpiral2D.lean) use $|\beta|$, $t \in [0, \pi/|\beta|]$, and $\pm(z_{\mathrm{lim}} + \bar{z}) e^{-t(\alpha - i\beta)} \mp \bar{z}$.

### 12. Proposition 9 proof (`L1.tex:904`): non-uniqueness of $s_f$ at tangent peaks

- **Source statement (`L1.tex:904`)**: For $f(t) = r_0 e^{-\alpha t} \sin(\theta_0 - \beta t)$, the proof asserts that *"there is a unique $s_f \in \mathbb{R}$ such that $|f(s_f)| = 1$ and $|f(t)| \le 1,\ \forall t \ge s_f$"*. When $|f|$ is tangent to $1$ at a local extremum $s_2$, the preceding level crossing $s_1 < s_2$ also satisfies $|f(s_1)| = 1$ and $|f(t)| \le 1$ for all $t \ge s_1$.
- **Counterexample witness**: `exists_two_crossing_spiralSwitching` in [HyperbolicSpiral2D.lean](Papers/arxiv_2404_07913/HyperbolicSpiral2D.lean) exhibits $\alpha = 1, \beta = 1, \theta_0 = 0, r_0 = \sqrt{2} e^{5\pi/4}$, where $s_2 = 5\pi/4$ and an earlier crossing $s_1 \in (3\pi/4, \pi)$ both satisfy $|f(s_i)| = 1$ and $|f(t)| \le 1$ for all $t \ge s_i$.
- **Formalization**: `exists_lastCrossing_spiralSwitching` in [HyperbolicSpiral2D.lean](Papers/arxiv_2404_07913/HyperbolicSpiral2D.lean) and `spiralSwitching_earliestThreshold_strict` in [Hyperbolic2DInfinite.lean](Papers/arxiv_2404_07913/Hyperbolic2DInfinite.lean) characterize the unique *maximal* crossing $s_f$ satisfying $|f(s_f)| = 1$ and strict inequality $|f(t)| < 1$ for all $t > s_f$ (which recovers the unique optimal backward horizon).

### 13. Proposition 5 (`L1.tex:575, 598`): omitted abnormal boundary controls ($\delta = \pi$)

- **Source statement (`L1.tex:575, 598`)**: Proposition 5 states that for any $T > 0$, the finite-horizon optimal control has period pulse duration $\delta \in [0, \pi)$ (strictly less than $\pi$), and the proof (`L1.tex:598–602`) invokes only the normal PMP. However, initial states on the boundary $\partial \mathcal{A}_T$ admit abnormal optimal controls with $\delta = \pi$ and no normal costate.
- **Counterexample witness**: `erratum_prop5_abnormal_delta_pi` in [ErrataCounterexamples.lean](Papers/arxiv_2404_07913/ErrataCounterexamples.lean) proves that at $T = \pi$, $x_0 = (2, 0) \in \partial \mathcal{A}_\pi$, and $u \equiv 1$, `IsOptimalFinite` and `IsAbnormalExtremal` hold, no normal costate exists (`¬ IsNormalExtremal`), and $u$ cannot match either periodic template with $\delta < \pi$.
- **Formalization**: `oscillator_optimalControl_periodic_structure` in [HarmonicOscillator2D.lean](Papers/arxiv_2404_07913/HarmonicOscillator2D.lean) proves a.e. uniqueness and the periodic structure for all `IsOptimalFinite` controls with $\alpha_0 \in [0, \pi)$ and $\delta \in [0, \pi]$, establishing $\delta < \pi$ whenever $x_0 \in \mathrm{int}\,\mathcal{A}_T$ (and unconditionally in `oscillator_normalExtremal_periodic_structure` for normal extremals).

### 14. Proposition 5 (`L1.tex:590`): index range $k \ge 0$ in the second periodic template

- **Source statement (`L1.tex:590`)**: For $\alpha_0 \le \delta$, Proposition 5 writes $u(t) = \pm \varepsilon$ for $t \in [0, \alpha_0) \cup \bigcup_{k \ge 0} [\alpha_0 + 2 k \pi - \delta, \alpha_0 + 2 k \pi)$. Taking $k = 0$ produces $[\alpha_0 - \delta, \alpha_0)$, which enters $(-\infty, 0)$ whenever $\alpha_0 < \delta$ and overlaps $[0, \alpha_0)$ whenever $\alpha_0 > 0$.
- **Counterexample witness**: `erratum_prop5_template_k_zero` in [ErrataCounterexamples.lean](Papers/arxiv_2404_07913/ErrataCounterexamples.lean) exhibits $\alpha_0 = 0, \delta = \pi/2$ (giving $[-\pi/2, 0) \subseteq (-\infty, 0)$) and $\alpha_0' = \pi/4, \delta' = \pi/2$ (giving $\pi/8 \in [0, \alpha_0') \cap [\alpha_0' - \delta', \alpha_0')$).
- **Formalization**: `oscillator_optimalControl_periodic_structure` and `oscillator_normalExtremal_periodic_structure` in [HarmonicOscillator2D.lean](Papers/arxiv_2404_07913/HarmonicOscillator2D.lean) index the even pulses in the second template by $2(k + 1)\pi$ for $k \in \mathbb{N}$ ($k \ge 1$), keeping every union interval inside $[0, \infty)$ and disjoint from $[0, \alpha_0)$.

## Source & Attribution

- **Title**: *Optimal Control for Linear Systems with L1-norm cost*
- **Author(s)**: Andrei Agrachev, Bettina Kazandjian
- **Copyright**: Copyright © 2024 Andrei Agrachev, Bettina Kazandjian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07913 (`arXiv:2404.07913`, `2024-04-11`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, corollary, and Appendix A proof in `L1.tex` is formalized in `Papers/arxiv-2404.07913/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and documented formalization notes repairs recorded in `## Formalization Notes`. All declarations in `Papers/arxiv-2404.07913/` live inside `namespace Papers.arxiv_2404_07913` and operate on canonical Euclidean, matrix-exponential, controllability, weak-$*$ compactness, and spectral-hyperbolicity carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

**Note on numerical figures**: The simulation plots at `L1.tex:915–925` (`Hyperbolic_3_alpha=0.1_beta=1.pdf`, `Hyperbolic_3_alpha=1_beta=2.pdf`) illustrate the spiral optimal synthesis; the mathematical backward-time spiral construction underlying them (`L1.tex:903–913`) is formalized via `spiralSwitching_shift_invariant`, `spiralSwitching_backward_isOptimalInf`, and `spiralSwitching_earliestThreshold_strict`. All geometric proofs in Appendix A (`L1.tex:942–995`) are formalized analytically in full.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv-2404.07913.lean](Papers/arxiv_2404_07913/) | Root export importing all 18 submodules |
| [Defs.lean](Papers/arxiv_2404_07913/Defs.lean) | Admissible controls, trajectories, costs, attainable sets, Hamiltonians, extremals, semigroup formula |
| [FiniteHorizon.lean](Papers/arxiv_2404_07913/FiniteHorizon.lean) | Compactness of $\mathcal{A}_T$, Proposition 1, Corollary 1, Proposition 2 |
| [MaximumPrinciple.lean](Papers/arxiv_2404_07913/MaximumPrinciple.lean) | Pontryagin Maximum Principle (sufficiency & necessity), Theorem 1 (abnormal extremals) |
| [Uniqueness.lean](Papers/arxiv_2404_07913/Uniqueness.lean) | Proposition 3, Lemma 1 ($m = 1$ determinant criterion & $2 \times 2$ counterexample), Lemma 2 (hyperbolic uniqueness) |
| [AttainableOpenness.lean](Papers/arxiv_2404_07913/AttainableOpenness.lean) | Weak-$*$ continuity/lower semicontinuity and Theorem 2 (part 1: openness of interior-attainable domain) |
| [Continuity.lean](Papers/arxiv_2404_07913/Continuity.lean) | Theorem 2 (part 2: joint continuity of $\mu_T(x_0; A, B)$) |
| [InfiniteHorizonDefs.lean](Papers/arxiv_2404_07913/InfiniteHorizonDefs.lean) | Infinite-horizon problem, openness/convexity of $\mathcal{A}_\infty$, Proposition 4, hyperbolic block reduction |
| [InfiniteHorizon.lean](Papers/arxiv_2404_07913/InfiniteHorizon.lean) | Theorem 3 (hyperbolic existence, support, uniqueness), Corollary 2 ($\mu_\infty$ continuity), Lemma 3, Theorem 4 |
| [FreeParticle2D.lean](Papers/arxiv_2404_07913/FreeParticle2D.lean) | Free-particle optimality & non-uniqueness (`L1.tex:107–119`) and Theorem 5 (`μ_∞` and finite-time attainment region) |
| [HarmonicOscillator2D.lean](Papers/arxiv_2404_07913/HarmonicOscillator2D.lean) | Lower bound $\mu_T \ge \|x_0\|$, Proposition 5 (uniqueness & periodic bang-off-bang structure), Proposition 6 (circular arcs & clockwise rotation) |
| [HarmonicOscillatorQuantized.lean](Papers/arxiv_2404_07913/HarmonicOscillatorQuantized.lean) | Explicit $k$-pulse optimal synthesis, cost $c(k)$, and horizontal switching circles (Theorem 6 / Appendix A) |
| [HarmonicOscillatorLimit.lean](Papers/arxiv_2404_07913/HarmonicOscillatorLimit.lean) | Convergence $c(k) \to \|x_0\|$, $\mu_\infty(x_0) = \|x_0\|$, and $x_k(t) \to R(-t) x_0$ (Theorem 6 / Appendix A) |
| [HyperbolicNormalForms2D.lean](Papers/arxiv_2404_07913/HyperbolicNormalForms2D.lean) | Real $2 \times 2$ similarity classification, basis-change transport, 2D Kalman test, two-branch switching template |
| [HyperbolicDiag2D.lean](Papers/arxiv_2404_07913/HyperbolicDiag2D.lean) | First hyperbolic case $\mathrm{diag}(\lambda_1, \lambda_2)$: Proposition 7 & Theorem 7 |
| [HyperbolicShear2D.lean](Papers/arxiv_2404_07913/HyperbolicShear2D.lean) | Second hyperbolic case Jordan shear $\begin{pmatrix} \lambda & 1 \\ 0 & \lambda \end{pmatrix}$: Proposition 8 & Theorem 8 |
| [HyperbolicSpiral2D.lean](Papers/arxiv_2404_07913/HyperbolicSpiral2D.lean) | Third hyperbolic case spiral $\begin{pmatrix} \alpha & \beta \\ -\beta & \alpha \end{pmatrix}$: Proposition 9 & attainable boundary |
| [Hyperbolic2DInfinite.lean](Papers/arxiv_2404_07913/Hyperbolic2DInfinite.lean) | Infinite-horizon synthesis for all three 2D anti-Hurwitz normal forms, general $(b_1, b_2)$ reductions, backward spiral optimality |
| [ErrataCounterexamples.lean](Papers/arxiv_2404_07913/ErrataCounterexamples.lean) | Formal counterexamples witnessing formalization notes in `L1.tex` |

## Correspondence Table

| Source Result | Source Location (`L1.tex`) | Primary Lean Declaration(s) |
|:--- |:--- |:--- |
| System, cost, $\mathcal{A}_T$, semigroup identity | `43–85, 98` | `stateTrajectory`, `costFinite`, `attainableSet`, `attainableSet_add_time` |
| **Proposition 1** ($0 \in \mathrm{int}\,\mathcal{A}_T$) | `86–94` | `zero_mem_interior_attainableSet` |
| **Corollary 1** ($\mathcal{A}_T \subseteq \mathrm{int}\,\mathcal{A}_{T+\varepsilon}$) | `96–98` | `attainableSet_subset_interior_add` |
| **Proposition 2** (existence of finite-horizon optimal control) | `100–105` | `IsOptimalFinite`, `exists_optimalControl_finite` |
| Free particle optimality & non-uniqueness | `107–119` | `freeParticle_optCostFinite_ge`, `freeParticle_costFinite_eq_abs_iff`, `freeParticle_isOptimalFinite_of_nonChangingSign`, `freeParticle_nonunique_optimalControl` |
| Hamiltonians & **PMP** (sufficiency & necessity) | `125–143` | `normalHamiltonian`, `abnormalHamiltonian`, `optimalFinite_iff_normal_or_abnormal` |
| **Theorem 1** (abnormal extremals) | `147–178` | `isAbnormalExtremal_iff_not_mem_attainableSet_lt`, `ae_eq_of_isAbnormalExtremal`, `IsAbnormalExtremal.norm_ae_eq_one`, `IsAbnormalExtremal.piecewise_analytic_sign_jump` |
| **Proposition 3** (uniqueness via non-unit adjoint) | `195–218` | `HasNonUnitAdjoint`, `ae_eq_of_isOptimalFinite_of_hasNonUnitAdjoint` |
| **Lemma 1** ($m = 1$ det criterion & $2 \times 2$ counterexample) | `222–236` | `hasNonUnitAdjoint_iff_det_ne_zero_fin_one`, `exists_not_hasNonUnitAdjoint_det_ne_zero_fin_two` |
| **Lemma 2** (hyperbolic uniqueness) | `243–250` | `hasNonUnitAdjoint_of_isSpectrallyHyperbolic`, `ae_eq_of_isOptimalFinite_of_isSpectrallyHyperbolic` |
| **Theorem 2** (openness & joint continuity of $\mu_T$) | `260–362` | `interiorAttainableDomain`, `isOpen_interiorAttainableDomain`, `continuousOn_optCostFinite` |
| Infinite horizon ($\mathcal{U}_\infty$, $\mathcal{A}_\infty$, $\mu_\infty$) | `366–374` | `IsAdmissibleControlInf`, `attainableSetInf`, `optCostInf`, `isOpen_attainableSetInf` |
| **Proposition 4** ($\mu_\infty = \inf_{T>0} \mu_T$) | `376–386` | `optCostInf_eq_iInf_optCostFinite` |
| **Theorem 3** (hyperbolic existence, support, uniqueness) | `403–438` | `exists_optimalControlInf_of_isSpectrallyHyperbolic`, `ae_eq_of_isOptimalInf_of_isSpectrallyHyperbolic` |
| **Corollary 2** (continuity of $\mu_\infty$) | `442–445` | `continuousOn_optCostInf` |
| **Theorem 4** (free-time PMP for $E^+ = \mathbb{R}^n$) | `447–463` | `optimalInf_iff_normalPMP_of_antiHurwitz`, `optimalInf_iff_isNormalExtremal_of_antiHurwitz_of_eq_zero_gt` |
| **Lemma 3** (boundedness of costate ball) | `456–459` | `isBounded_adjoint_ball` |
| **Theorem 5** (free particle $\mu_\infty$ & attainment locus) | `491–553` | `freeParticle_optCostInf_eq`, `freeParticle_finite_attaining_iff`, `freeParticle_optCostFinite_gt_of_not_attaining` |
| **Proposition 5** (oscillator uniqueness & periodic structure) | `574–602` | `oscillator_normalExtremal_periodic_structure`, `oscillator_optimalControl_periodic_structure` |
| **Proposition 6** (oscillator circular arcs) | `604–640` | `oscillator_arc_circle` |
| **Theorem 6** & **Appendix A** (quantized synthesis & limit) | `642–649, 946–995` | `oscillator_quantized_optimal`, `oscillator_quantized_cost_tendsto`, `oscillator_optCostInf_eq`, `oscillator_quantized_trajectory_tendsto` |
| 2D hyperbolic normal forms & reductions | `658–677` | `exists_similarity_fin_two_of_neg_isHurwitzStable`, `existsUnique_optimalInf_of_neg_isHurwitzStable_fin_two` |
| **Proposition 7** (1st hyperbolic switching structure) | `703–737` | `exists_twoBranchSwitch_ae_of_isOptimalFinite_diag`, `existsUnique_twoBranchSwitch_isOptimalInf_diag_general` |
| **Theorem 7** (1st hyperbolic attainable region & curves) | `739–786` | `mem_attainableSetInf_diag_iff`, `mem_attainableSetInf_diag_general_iff`, `isOpen_attainableSetInf_diag_general`, `stateTrajectory_diag_switch0Plus1_eq_zero`, `stateTrajectory_diag_switchPlus10_zero` |
| **Proposition 8** (2nd hyperbolic switching structure) | `818–845` | `exists_twoBranchSwitch_ae_of_isOptimalFinite_shear`, `existsUnique_twoBranchSwitch_isOptimalInf_shear_general` |
| **Theorem 8** (2nd hyperbolic attainable region & curves) | `847–869` | `mem_attainableSetInf_shear_iff`, `mem_attainableSetInf_shear_general_iff`, `isOpen_attainableSetInf_shear_general`, `stateTrajectory_shear_switch0Plus1_eq_zero`, `stateTrajectory_shear_switchPlus10_zero` |
| 3rd hyperbolic attainable boundary | `895–896` | `toComplex2_stateTrajectory_spiral_const_pm`, `mem_attainableSetInf_spiral_iff`, `mem_frontier_attainableSetInf_spiral` |
| **Proposition 9** (3rd hyperbolic synthesis & backward spiral) | `898–913` | `existsUnique_spiralSwitching_isOptimalInf`, `existsUnique_spiralSwitching_isOptimalInf_general`, `spiralSwitching_backward_isOptimalInf`, `spiralSwitching_earliestThreshold_strict` |
