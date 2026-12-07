# Resonance and Periodic Solutions for Harmonic Oscillators with General Forcing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Resonance and Periodic Solutions for Harmonic Oscillators with General Forcing* (`arXiv:2407.17144v1`) by Isaac Benson and Justin T. Webster.

## Formalization Notes

All line numbers and labels below refer to the compiled LaTeX source of `arXiv:2407.17144v1` (`BensonWebsterArXivVersion1.tex`). Each item below is accompanied by a compiling Lean 4 counterexample satisfying every standing assumption of the paper and a sharp amended theorem proved under standard Lean axioms inside `namespace Papers.arxiv_2407_17144`.

---

### 1. Theorem 3.1, Item (1) (lines 396 & 748–752): Non-Periodicity for Irrational Period Ratios

- **Source statement (`arXiv:2407.17144v1`, Section 3.2, line 396; Section 5.2, lines 748–752)**:
  For $\alpha = T_2 / T_1 \notin \mathbb{Q}_+$, Item (1) states that the unique zero-initial-data solution $x$ of $\ddot{x} + \omega_0^2 x = f(t)$ is bounded ($x \in L^\infty(\mathbb{R}_+)$) and is not periodic for any period $T \in \mathbb{R}_+$.
- **Note**:
  While the uniform bound $|x(t)| \le \frac{2 T_2}{\omega_0} \|f\|_\infty (\frac{2}{|\sin(\pi\alpha)|} + 1)$ holds unconditionally, the proof of non-periodicity in Section 5.2 (lines 748–752) applies the substitution $u = \tau - n T_2$ to $\int_{n T_2}^t f(\tau) \sin(\omega_0(t + n T_2 - \tau))\,d\tau$ to obtain $\int_0^{t - n T_2} f(u) \sin(\omega_0(t - u))\,du$, and identifies that integral with $\omega_0 x(t - n T_2) = \int_0^{t - n T_2} f(u) \sin(\omega_0(t - n T_2 - u))\,du$. Because $\omega_0 n T_2 \notin 2\pi\mathbb{Z}$, the two integrands differ. In fact, $x(t + T_2) - x(t)$ vanishes identically on $[0, \infty)$ whenever both projections $\int_0^{T_2} f(\tau)\cos(\omega_0\tau)\,d\tau$ and $\int_0^{T_2} f(\tau)\sin(\omega_0\tau)\,d\tau$ are zero.
- **Counterexample (`MainTheorem.lean`)**:
  `case1CounterexampleForcing` and `counterexample_mainTheorem_case1` take $\omega_0 = 1$ ($T_1 = 2\pi$), $T_2 = 2$ ($\alpha = 1/\pi \notin \mathbb{Q}_+$), and the smooth bounded forcing
  $$f(t) = (1 - \pi^2)\cos(\pi t) + (4\pi^2 - 1)\cos(2\pi t),$$
  which has minimal period $T_2 = 2$. Its unique zero-initial-data solution is $x(t) = \cos(\pi t) - \cos(2\pi t)$, which is periodic on $[0, \infty)$ with minimal period $2$.
- **Amended statement (`MainTheorem.lean`)**:
  `mainTheorem_case1_bound` and `mainTheorem_case1_bdd` establish the unconditional uniform bound, while `mainTheorem_case1_isPosPeriodicOnIci_iff`, `mainTheorem_case1_not_isPosPeriodicOnIci`, and `mainTheorem_case1_hasMinimalPeriodOnIci_of_orth` prove the exact dichotomy: for irrational $\alpha$, $x$ is positively periodic on $[0, \infty)$ if and only if $\int_0^{T_2} f(\tau)\cos(\omega_0\tau)\,d\tau = \int_0^{T_2} f(\tau)\sin(\omega_0\tau)\,d\tau = 0$ (in which case $T_2$ is its minimal period; otherwise $x$ has no positive period).

---

### 2. Section 5.3 (lines 894–931): Minimality of $T_3$ in Theorem 3.1, Item (2)

- **Source statement (`arXiv:2407.17144v1`, Section 5.3, lines 894–931)**:
  For $\alpha = m / n \in \mathbb{Q}_+ \setminus \mathbb{N}$ in lowest terms ($n \ge 2$) and $T_3 = n T_2 = m T_1$, Section 5.3 proves boundedness and $T_3$-periodicity of $x$, and then asserts (lines 894 and 931) that $T_3$ is necessarily the *minimal* period of $x$.
- **Note**:
  Boundedness and $T_3$-periodicity hold unconditionally (`mainTheorem_case2`), but the minimality argument (line 900) reuses the same shift step from lines 748–752. Whenever both $\int_0^{T_2} f(\tau)\cos(\omega_0\tau)\,d\tau = 0$ and $\int_0^{T_2} f(\tau)\sin(\omega_0\tau)\,d\tau = 0$, the solution is already $T_2$-periodic, so its minimal period is $T_2 < T_3$.
- **Counterexample (`MainTheorem.lean`)**:
  `case2CounterexampleForcing` and `counterexample_mainTheorem_case2_minimality` take $\omega_0 = 1$ ($T_1 = 2\pi$), $T_2 = \pi$ ($\alpha = 1/2$, $m = 1$, $n = 2$, $T_3 = 2\pi$), and the smooth bounded forcing
  $$f(t) = -3\cos(2t) + 15\cos(4t),$$
  which has minimal period $T_2 = \pi$. Its unique zero-initial-data solution is $x(t) = \cos(2t) - \cos(4t)$, which has minimal period $\pi = T_2 < 2\pi = T_3$.
- **Amended statement (`MainTheorem.lean`)**:
  `mainTheorem_case2` proves unconditional boundedness and $T_3$-periodicity; `mainTheorem_case2_hasMinimalPeriodOnIci_T3` proves that $T_3$ is the minimal period when $\int_0^{T_2} f(\tau)\cos(\omega_0\tau)\,d\tau \neq 0$ or $\int_0^{T_2} f(\tau)\sin(\omega_0\tau)\,d\tau \neq 0$; and `mainTheorem_case2_hasMinimalPeriodOnIci_T2` proves that $T_2$ is the minimal period when both integrals vanish.

---

### 3. Section 2.3, Eqs. (2.12) & (2.14) (lines 306–308): Damped Steady-State Formula and Initial-Data Compatibility

- **Source statements (`arXiv:2407.17144v1`, Section 2.3, lines 306–308)**:
  For the damped oscillator $\ddot{x} + d\dot{x} + \omega_0^2 x = A_0 \cos(\omega t)$ ($d, \omega_0, \omega > 0$):
  1. Eq. (2.12) (line 306) writes
     $$x_p(t) = \frac{A_0(\omega_0^2 - \omega^2)^2}{\omega_0^2 - \omega^2 + (\omega d)^2}\cos(\omega t) - \frac{A_0(\omega_0^2 - \omega^2)}{\omega_0^2 - \omega^2 + (\omega d)^2}\sin(\omega t).$$
  2. Eq. (2.14) (line 308) states that to obtain a periodic solution $x = x_h + x_p$ (with $c_1 = c_2 = 0$), one chooses $x_h(0) = -x_p(0)$ and $\dot{x}_h(0) = -\dot{x}_p(0)$.
- **Note**:
  1. In Eq. (2.12), the denominator is missing the square on $(\omega_0^2 - \omega^2)$, the cosine numerator has an extra factor $(\omega_0^2 - \omega^2)$, and the sine coefficient has $-(\omega_0^2 - \omega^2)$ instead of $+\omega d$. The printed formula does not satisfy the damped ODE (and vanishes identically at $\omega = \omega_0$).
  2. In Eq. (2.14), setting $x_h(0) = -x_p(0)$ and $\dot{x}_h(0) = -\dot{x}_p(0)$ makes the total Cauchy data $x(0) = \dot{x}(0) = 0$ and leaves a nonzero decaying transient $x_h \not\equiv 0$ whenever $A_0 \neq 0$, yielding a non-periodic solution. Zeroing the transient requires $x_h(0) = \dot{x}_h(0) = 0$, i.e., Cauchy data $x(0) = x_p(0)$ and $\dot{x}(0) = \dot{x}_p(0)$.
- **Counterexamples (`Damped.lean`)**:
  - `not_damped_ode_dampedSteadyStatePaperFormula_nonresonant` ($\omega_0 = 2, d = 1, \omega = 1, A_0 = 1$) and `not_damped_ode_dampedSteadyStatePaperFormula_resonant` ($\omega_0 = 1, d = 1, \omega = 1, A_0 = 1$) prove that `dampedSteadyStatePaperFormula` fails the damped ODE.
  - `not_isPosPeriodic_damped_solution_of_neg_steadyState_transient` and `exists_not_isPosPeriodic_damped_solution_of_neg_steadyState_transient` prove that for $\omega_0 = d = \omega = A_0 = 1$, the solution with $x(0) = \dot{x}(0) = 0$ (equivalently $x_h(0) = -x_p(0), \dot{x}_h(0) = -\dot{x}_p(0)$) is not positively periodic.
- **Amended statements (`Damped.lean`)**:
  `dampedSteadyState` defines the exact steady-state solution
  $$x_p(t) = \frac{A_0(\omega_0^2 - \omega^2)}{(\omega_0^2 - \omega^2)^2 + (\omega d)^2}\cos(\omega t) + \frac{A_0 \omega d}{(\omega_0^2 - \omega^2)^2 + (\omega d)^2}\sin(\omega t),$$
  verified by `dampedSteadyState_ode`, `periodic_dampedSteadyState`, `tendsto_damped_solution_steadyState`, `isPosPeriodic_damped_solution_iff`, and `periodic_on_nonneg_damped_solution_iff`.

---

### 4. Section 2.2 (line 274): Uniqueness Criterion for Forcing-Period Solutions of the Sinusoidal Oscillator

- **Source statement (`arXiv:2407.17144v1`, Section 2.2, line 274)**:
  In discussing uniqueness of $(2\pi/\omega)$-periodic solutions to $\ddot{x} + \omega_0^2 x = A_0 \cos(\omega t)$ ($\omega \neq \omega_0$), the text writes: *"For instance, if $\omega$ is an integer multiple of $\omega_0$, the resulting solution will have infinitely many solutions with frequency $\omega$."*
- **Note**:
  The roles of $\omega$ and $\omega_0$ are inverted. In the non-resonant regime $\omega \neq \omega_0$, the homogeneous component $c_1\cos(\omega_0 t) + c_2\sin(\omega_0 t)$ is $(2\pi/\omega)$-periodic for all $(c_1, c_2)$ if and only if $\omega_0 = k\omega$ for an integer $k \ge 2$ (so that $2\pi/\omega$ is an integer multiple of $2\pi/\omega_0$; at $k = 1$, $\omega = \omega_0$ is the resonant regime where no periodic solution exists when $A_0 > 0$). When $\omega = k\omega_0$ with $k \ge 2$, the forcing-period solution is unique.
- **Counterexample (`Sinusoidal.lean`)**:
  `unique_forcing_period_when_forcing_freq_double_natural` proves that for $\omega_0 = 1$, $\omega = 2$ (so $\omega = 2\omega_0$), and $A_0 = 1$, `sinusoidalOscillator 1 2 1 x₀ x₁` is $(2\pi/2)$-periodic if and only if $(x_0, x_1) = (-1/3, 0)$.
- **Amended statements (`Sinusoidal.lean`)**:
  `periodic_sinusoidalOscillator_forcing_period_unique_of_not_nat_mul` (uniqueness when $\omega_0 \notin \mathbb{N}_+ \omega$) and `periodic_sinusoidalOscillator_forcing_period_of_nat_mul` (multiplicity when $\omega_0 = k\omega$ for an integer $k \ge 2$).

---

### 5. Section 4.2.1 (line 484): Period of the Rational Non-Integer Sawtooth Example

- **Source statement (`arXiv:2407.17144v1`, Section 4.2.1, line 484)**:
  For the sawtooth forcing $f_{st}$ with $T_2 = 2\pi$ and natural period $T_1 = 4\pi$ ($\omega_0 = 1/2$, $\alpha = T_2/T_1 = 1/2$), the text states: *"We expect boundedness of the solution, with period $T_3 = 2\pi$ from case (2.) of Theorem 3.1."*
- **Note**:
  With $\alpha = m/n = 1/2$ in lowest terms ($m = 1, n = 2$), the formula $T_3 = n T_2 = m T_1$ gives $T_3 = 4\pi$, not $2\pi$. Moreover, $\int_0^{2\pi} f_{st}(t)\cos(t/2)\,dt = \frac{16(\sqrt{2} - 1)}{\pi} > 0$, so the solution is genuinely not $2\pi$-periodic and has minimal period $4\pi$.
- **Counterexample and amended statement (`ForcingFunctions.lean`, `Examples.lean`)**:
  `integral_sawtoothForcing_two_pi_cos_half_pos` evaluates the nonzero cosine projection; `example_sawtooth_rational_noninteger_periodic` proves boundedness and minimal period $4\pi$; and `example_sawtooth_rational_noninteger_not_two_pi_periodic` proves $\neg\,\mathrm{IsPeriodicOnIci}\,(\mathrm{duhamelParticular}\,(1/2)\,(\mathrm{sawtoothForcing}\,(2\pi)))\,(2\pi)$.

---

### 6. Regularity and Domain Clarifications (Sections 3.1–3.2 and Section 6, line 1068)

- **Piecewise-continuous minimal period vs. right-continuity (`VariationOfParameters.lean`, `MainTheorem.lean`)**:
  If a piecewise-continuous forcing $f$ is allowed to be either left-continuous or right-continuous at each jump discontinuity, changing $f$ at isolated jump points can increase its pointwise minimal period without changing the Duhamel integral. Accordingly, the general versions of Theorem 3.1 (`MainTheorem.lean`) use `HasAeMinimalPeriodOnIci f T₂`, while `mainTheorem_case1_of_rightContinuous`, `mainTheorem_case2_hasMinimalPeriodOnIci_of_rightContinuous`, `mainTheorem_case3_of_rightContinuous`, and `mainTheorem_case4_of_rightContinuous` recover the pointwise `HasMinimalPeriodOnIci f T₂` hypothesis under `IsPiecewiseRightContinuousOnIci f`.
- **Laplace transform abscissa of convergence (`LaplaceTransform.lean`, Section 6, line 1068)**:
  Under $|f(t)| \le C e^{at}$, the text writes $F(s) \equiv \int_0^\infty e^{-st} f(t)\,dt$ for $s \in [a, \infty)$ (and prints $ds$ in place of $dt$). At the boundary $s = a$, $f(t) = e^{at}$ gives $e^{-at} f(t) = 1 \notin L^1(0, \infty)$, so `integrableOn_exp_neg_mul_of_exp_bound` requires strict $a < s$.

## Source & Attribution

- **Title**: *Resonance and Periodic Solutions for Harmonic Oscillators with General Forcing*
- **Author(s)**: Isaac Benson, Justin T. Webster
- **Copyright**: Copyright © 2024 Isaac Benson, Justin T. Webster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17144 (`arXiv:2407.17144v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2407.17144v1` (`BensonWebsterArXivVersion1.tex`).
- **Coverage**: Every mathematical definition, lemma, theorem, example, and appendix result of `arXiv:2407.17144v1` (Sections 1–6) is formalized inside `namespace Papers.arxiv_2407_17144`, including sharp amended statements and compiling counterexamples for the five statement/proof discrepancies and two minor regularity/domain clarifications documented in `## Formalization Notes`. Sections 1.1–1.2 provide informal physical and PDE motivation, and the paper's figures are illustrative plots of the analyzed forcing functions and oscillator responses.

## Module Structure

| Module | Source sections & labels | Main results |
|:--- |:--- |:--- |
| `PeriodicCalculus.lean` | §2.1, §3.1, §5.1 | Minimal periods on `ℝ` and `[0, ∞)` (pointwise and a.e.), commensurability, sums & products of continuous periodic functions, periodic derivatives and zero-mean antiderivatives, multiples of minimal periods, Dirichlet sine/cosine sums, $L^2(0, T)$ harmonic orthogonality |
| `Sinusoidal.lean` | §2.1–2.2 | Undamped homogeneous oscillator, energy conservation, well-posedness, non-resonant sinusoidal forcing, beats, limit to resonance, full periodicity dichotomies, resonant cosine/sine examples, counterexample to the §2.2 integer-multiple remark |
| `Damped.lean` | §2.3 | Damped energy identity, uniqueness, uniform exponential decay across underdamped/critically damped/overdamped regimes, counterexamples to printed Eqs. (2.12) & (2.14), exact steady-state periodic solution, asymptotic convergence, initial-data periodicity iff |
| `VariationOfParameters.lean` | §1.3, §3.1, §3.3 | Piecewise continuity & right-limit regularization on `[0, ∞)`, Sturm–Liouville modes, Duhamel convolution and variation-of-parameters formulas, $C^1([0, \infty))$ and right-$C^2$ regularity, mild ODE uniqueness, inhomogeneous energy balance, Grönwall estimate, resonance definition, multi-cycle integral growth |
| `MainTheorem.lean` | §3.2 & §5.2–5.5 | Exact period-shift identity, Wronskian criterion, period pullback, Dirichlet rotation matrix, complete proof of Cases 1–4 of the Main Theorem (at both a.e. and piecewise-right-continuous generality), plus smooth counterexamples and adjusted formulations for Case 1 non-periodicity and Case 2 minimal-periodicity |
| `ForcingFunctions.lean` | §4.1, §4.2.1–4.2.5 | Explicit constructions, regularity, boundedness, minimal periods, and exact Fourier mode integrals for sawtooth $f_{st}$, symmetric step $f_s$, half-wave rectified sine $f_a$, mode-cancelling step $f_m$, and irrational-ratio forcings $f_i, f_j$ |
| `Examples.lean` | §4.1, §4.2.1–4.2.5 | Vertical-translation invariance of resonance and concrete oscillator responses illustrating all four cases of the Main Theorem, including the corrected minimal period $T_3 = 4\pi$ (and non-$2\pi$-periodicity) for the rational sawtooth example |
| `LaplaceTransform.lean` | §6 (Appendix, Lemma 6.1) | Real Laplace transform integrability under exponential growth, periodic Laplace transform identity (Lemma 6.1), and Duhamel oscillator Laplace transform identity $X(s) = F(s)/(s^2 + \omega_0^2)$ |

## Entrypoint

Import the modules under `Papers.arxiv_2407_17144.*` (for example, `Papers.arxiv_2407_17144.MainTheorem` and `Papers.arxiv_2407_17144.Examples`) to access declarations under `namespace Papers.arxiv_2407_17144`.
