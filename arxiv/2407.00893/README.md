# Formalization of `arXiv:2407.00893`: *Mittag-Leffler Stability of Complete Monotonicity-Preserving Schemes for Time-Dependent Coefficients Sub-Diffusion Equations*

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Wen Dong and Dongling Wang, *Mittag-Leffler stability of complete monotonicity-preserving schemes for time-dependent coefficients sub-diffusion equations*, `arXiv:2407.00893` (`CM-preserving_final.tex`), together with the counterexamples and amended statements proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Non-homogeneous continuous lower decay bound (`Theorem \ref{t-nonli-f}`, Section 2, lines 186–294)

- **Source statement**: Theorem `\ref{t-nonli-f}` states that for $D_t^\alpha \varphi(t) + \nu t^\beta \varphi^\gamma(t) = f(t)$ with $\varphi(0) = \varphi_0 > 0$, $0 < \alpha < 1$, $\beta > -\alpha$, $\gamma > 0$, $\nu > 0$, and $|f(t)| < K t^\beta / (t + 1)^{\alpha + \beta}$ ($K > 0$), there exist constants $\breve{C}_1, \breve{C}_2 > 0$ such that
  \[
    \frac{\breve{C}_1}{1 + t^{(\alpha+\beta)/\gamma}} \le \varphi(t) \le \frac{\breve{C}_2}{1 + t^{(\alpha+\beta)/\gamma}} \quad \text{for } t \ge 0.
  \]
- **Note**: While the upper bound holds unconditionally, the unquantified lower bound fails for general $\varphi_0 > 0$, $\gamma > 0$, and $K > 0$. In the proof (line 201), $\varphi_0^\gamma$ is set equal to $\max\{K/\nu, (4\nu\Gamma(1-\alpha))^{\gamma/(1-\gamma)}\}$, which overwrites the prescribed initial condition $\varphi(0) = \varphi_0 > 0$ and divides by $1 - \gamma$ (which is undefined at $\gamma = 1$ and reverses the inequality when $\gamma > 1$). For $\alpha = 1/2$, $\beta = 0$, $\gamma = 1$, $\nu = 1$, $K = 4$, and $\varphi_0 = 1$, the smooth positive function $\varphi(t) = (1 + t)^{-3/2}$ satisfies $D_{0^+}^{1/2} \varphi(t) + \varphi(t) = f(t)$ with $|f(t)| < 4 / (1 + t)^{1/2}$ for all $t \ge 0$, yet decays as $O(t^{-3/2})$ rather than $\Omega(t^{-1/2})$.
- **Formalized counterexample and repair** (`Papers/arxiv_2407_00893/ContinuousDecay.lean`):
  - `not_nonhomogeneous_fode_lower_unconditional` proves that $\varphi(t) = (1 + t)^{-3/2}$ satisfies all standing hypotheses of Theorem `\ref{t-nonli-f}` while admitting no $\breve{C}_1 > 0$ with $\breve{C}_1 / (1 + t^{1/2}) \le \varphi(t)$.
  - `nonhomogeneous_fode_upper` proves the unconditional upper bound for all $\varphi_0 > 0$, $\gamma > 0$, and $K > 0$.
  - `nonhomogeneous_fode_lower_of_threshold`, `nonhomogeneous_fode_decay_of_sublinear_large_init` ($0 < \gamma < 1$ with $\varphi_0^\gamma \ge \max\{K/\nu, (4\nu\Gamma(1-\alpha))^{\gamma/(1-\gamma)}\}$), and `nonhomogeneous_fode_decay_of_nonneg_source` ($f \ge 0$ a.e.) establish the sharp repaired two-sided decay estimates.

---

### 2. Coercivity constant and zero-norm branch in `Corollary \ref{c-decay-f-N}` (Section 2, lines 299–334)

- **Source statement**: Corollary `\ref{c-decay-f-N}` derives the $L^s(\Omega)$ decay estimate $\|u(t, \cdot)\|_{L^s(\Omega)} \le C / (1 + t^{(\alpha+\beta)/\gamma})$ from the structural assumption `\eqref{str-ass1}` ($\|w\|_{L^s(\Omega)}^{s-1+\gamma} \le C_N \int_\Omega w^{s-1} \mathcal{N}(w)\,dx$, $C_N > 0$).
- **Note**: Lines 318, 326, and 331 omit the factor $C_N^{-1}$ when substituting `\eqref{str-ass1}` into the energy identity, writing coefficient $\nu$ instead of $\nu / C_N$ in the scalar differential inequality for $\|u(t)\|_{L^s(\Omega)}$. In addition, line 329 asserts the inequality immediately when $\|u(t, \cdot)\|_{L^s(\Omega)} = 0$ without invoking the sign property $D_{0^+}^\alpha \psi(t) \le 0$ at a zero minimum of a nonnegative function $\psi$.
- **Formalized repair** (`Papers/arxiv_2407_00893/ContinuousBarriers.lean`, `Papers/arxiv_2407_00893/ContinuousDecay.lean`):
  - `caputoDeriv_nonpos_of_nonneg_of_eq_zero` proves $D_{0^+}^\alpha \psi(t) \le 0$ whenever $\psi \ge 0$ is absolutely continuous on $[0, t]$ and $\psi(t) = 0$.
  - `lp_pde_decay_of_measure` and `nonhomogeneous_pde_decay` establish the $L^s(\Omega)$ decay bound with the exact effective coercivity ratio $\nu / C_N > 0$.

---

### 3. Uniformity in $\tau$ for the homogeneous discrete scheme (`Theorem \ref{uni-decay}`, Subsection 4.2, lines 434–652)

- **Source statement**: Theorem `\ref{uni-decay}` asserts that the constants $C_5, C_6 > 0$ in $C_5 / (1 + t_n^{(\alpha+\beta)/\gamma}) \le y_n \le C_6 / (1 + t_n^{(\alpha+\beta)/\gamma})$ are independent of $n$ and $\tau > 0$.
- **Note**: In lines 531 and 649, the discrete transition indices $n_1, n_2$ are implicitly treated as positive integers ($n_1, n_2 \ge 1$), which only holds when $\tau^{\alpha+\beta}$ is sufficiently small (and line 612 writes $n - n_1$ instead of $n - n_2$ in the upper summation limit of $I_4$). When $\tau^{\alpha+\beta}$ exceeds the subsolution or supersolution threshold, $n_1 = 0$ or $n_2 = 0$ is required.
- **Formalized repair** (`Papers/arxiv_2407_00893/DiscreteBarriers.lean`, `Papers/arxiv_2407_00893/DiscreteDecay.lean`):
  - `exists_subsolution_barrier` and `exists_supersolution_barrier` handle both the small-$\tau$ ($n_1, n_2 \ge 1$) and large-$\tau$ ($n_1 = 0$ or $n_2 = 0$) regimes, yielding constants $C_5, C_6 > 0$ in `homogeneous_ml_stability` that are strictly independent of both $n$ and $\tau > 0$.

---

### 4. Non-homogeneous discrete lower decay bound (`Theorem \ref{dis-nonli-f}`, Subsection 4.3, lines 662–761)

- **Source statement**: Theorem `\ref{dis-nonli-f}` asserts that under the parameter and source assumptions of Theorem `\ref{t-nonli-f}`, the discrete solution $\varphi_n$ satisfies $\breve{C}_5 / (1 + t_n^{(\alpha+\beta)/\gamma}) \le \varphi_n \le \breve{C}_6 / (1 + t_n^{(\alpha+\beta)/\gamma})$ for all $n \ge 0$ with $\breve{C}_5, \breve{C}_6 > 0$ independent of $n$ and $\tau$.
- **Note**: As in Theorem `\ref{t-nonli-f}`, the unquantified lower bound fails for general $\varphi_0 > 0$ and $K > 0$: for the Grünwald–Letnikov scheme at $\alpha = 1/2$, $\beta = 0$, $\gamma = 1$, $\nu = 1$, and $\tau = 1$, taking $\varphi_0 = 1/10$, $K = 4$, and $f_n = -(n + 1)^{-1/2}$ produces $\varphi_1 < 0$; even among strictly positive discrete solutions, $\varphi_n = 2^{-n}$ at $\varphi_0 = 1$ and $K = 5$ satisfies $|f_n| < 5 / (n + 1)^{1/2}$ while decaying exponentially faster than any $C_5 / (1 + n^{1/2})$. Moreover, in the proof, line 693 overwrites $\varphi_0^\gamma$ and defines $t_{n_3}$ using $\min$ with $\ge$ (the reverse direction of the subsolution threshold), line 717 writes $C_3 \varphi_0$ instead of $\nu \varphi_0^\gamma$, and line 759 cites Theorem `\ref{uni-decay}` instead of Lemma `\ref{dis-com-prin}`.
- **Formalized counterexamples and repairs** (`Papers/arxiv_2407_00893/DiscreteDecay.lean`):
  - `nonhomogeneous_lower_bound_counterexample_sign` and `nonhomogeneous_lower_bound_counterexample_pos` construct the sign-changing and strictly positive discrete counterexamples.
  - `nonhomogeneous_ml_upper` proves the unconditional upper bound for all $\varphi_0 > 0$, $\gamma > 0$, and $K > 0$.
  - `nonhomogeneous_ml_stability_large_init` (for $\varphi_0 \ge \max\{(K/\nu)^{1/\gamma}, 2^{\alpha+\beta+2} K / C_3\}$) and `nonhomogeneous_ml_stability_of_nonneg_source` (for $f_n \ge 0$) establish the repaired two-sided discrete bounds.

---

### 5. Coercivity constant in semi-discrete PDE decay (`Theorem \ref{t42}`, Subsection 4.4, lines 784–808) and Section 5 typos

- **Source statement**: Theorem `\ref{t42}` establishes $\|U_n\|_{L^s(\Omega)} \le \breve{C} / (1 + t_n^{(\alpha+\beta)/\gamma})$ for semi-discrete solutions of `\eqref{Un}`.
- **Note**: In the proof of Theorem `\ref{t42}`, line 800 omits the factor $\nu t_n^\beta / C_N$ from the second term on the left-hand side, and line 806 writes $C_N \nu$ instead of $\nu / C_N$. In Section 5, lines 814 and 826 print $O(t_n^{(\alpha+\beta)/\gamma})$ with a missing minus sign in the exponent, and line 900 writes $\mathcal{N}(u) = \Delta u$ instead of $\mathcal{N}(u) = -\Delta u$ for Eq. `\eqref{pde_1}`.
- **Formalized repair** (`Papers/arxiv_2407_00893/DiscreteDecay.lean`, `Papers/arxiv_2407_00893/Examples.lean`, `Papers/arxiv_2407_00893/PDEExamples.lean`):
  - `pde_semidiscrete_ml_decay` proves the semi-discrete $L^s(\Omega)$ decay estimate using the exact coercivity ratio $\nu / C_N > 0$, and `Examples.lean` / `PDEExamples.lean` formalize the negative decay exponent $-(\alpha + \beta)/\gamma$ and positive-definite operator $\mathcal{N}(u) = -\Delta u$ on $(0, 1)^2$.

## Source & Attribution

- **Title**: *Mittag-Leffler stability of complete monotonicity-preserving schemes for time-dependent coefficients sub-diffusion equations*
- **Author(s)**: Wen Dong, Dongling Wang
- **Copyright**: Copyright © 2024 Wen Dong, Dongling Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00893 (`arXiv:2407.00893`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical results of `arXiv:2407.00893` (`CM-preserving_final.tex`, Sections 1–5) in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `axiom`s, and zero open-conjecture hypotheses:

- **Formalized under standard Lean axioms**:
  - **Continuous fractional comparison and barriers (Section 2)**: the continuous left-sided Caputo fractional comparison principle (`\ref{lem-conti}`) on $[0, T]$ and $[0, \infty)$ for time-dependent monotone nonlinearities (`PaperLib.Analysis.SpecialFunctions.CaputoComparison` and `ContinuousBarriers.lean`), the Caputo sign inequality at zero minima of nonnegative absolutely continuous functions, and the piecewise subsolution and supersolution barriers used in Theorem `\ref{t-nonli-f}`.
  - **Continuous Mittag-Leffler decay for time-dependent FODEs and PDEs (Section 2)**: two-sided algebraic decay $C_1 / (1 + t^{(\alpha+\beta)/\gamma}) \le y(t) \le C_2 / (1 + t^{(\alpha+\beta)/\gamma})$ for the homogeneous equation $D_{0^+}^\alpha y(t) + \nu t^\beta y(t)^\gamma = 0$ (`\ref{l-c-decay}`), the unconditional upper decay bound for the non-homogeneous equation $D_{0^+}^\alpha \varphi(t) + \nu t^\beta \varphi(t)^\gamma = f(t)$ (`\ref{t-nonli-f}`), a counterexample disproving the unquantified lower bound together with sharp repaired two-sided bounds under initial-datum thresholds or $f \ge 0$, the continuous Caputo $L^s$-norm inequality for $1 < s < \infty$, and the $L^s(\Omega)$ algebraic decay estimate for nonnegative weak solutions of the nonlinear sub-diffusion PDE (`\ref{c-decay-f-N}`, incorporating the coercivity constant $C_N$ into the effective rate $\nu / C_N$).
  - **$\mathcal{CM}$-preserving discrete schemes and weights (Section 3)**: the discrete convolution Caputo operator $\mathcal{D}_\tau^\alpha$ and boundary weights $\delta_n$, Abel summation by parts, the $\mathcal{CM}$-preserving weight axioms (`PaperLib.NumericalAnalysis.TimeIntegration.CMPreserving`), verification for the L1 scheme (`\ref{exp1}`) and the Grünwald–Letnikov scheme (`\ref{exp2}`), and two-sided algebraic decay bounds for $|\omega_n|$, $|\delta_n|$, and tail sums (`\eqref{coe-pro1}`–`\eqref{coe-pro2}`).
  - **Discrete and semi-discrete Mittag-Leffler stability (Section 4)**: the variable-coefficient discrete fractional comparison principle (`\ref{dis-com-prin}`), well-posedness and uniqueness of nonnegative discrete solutions for arbitrary $\gamma > 0$, uniform-in-$\tau$ discrete subsolution and supersolution barriers, uniform two-sided Mittag-Leffler stability for the homogeneous scheme (`\ref{uni-decay}`), the unconditional discrete upper bound plus sign-changing and strictly positive counterexamples and repaired two-sided bounds for the non-homogeneous scheme (`\ref{dis-nonli-f}`), the discrete $L^s$-norm Caputo inequality (`\ref{num-dut}`), and semi-discrete $L^s(\Omega)$ PDE Mittag-Leffler decay (`\ref{t42}`).
  - **Section 5 model configurations and decay rates**: exact and asymptotic properties of the observed numerical decay index $r_\alpha^*(t_n)$ (`\eqref{q_alpha}`), Grünwald–Letnikov FODE well-posedness and exact decay orders for the Table 1 and Table 2 parameter sets (Subsection 5.1), and the 2D Dirichlet Laplacian setup on $(0, 1)^2$ with initial datum $u_0(x_1, x_2) = 10\sin(\pi x_1)\sin(\pi x_2)$, sharp Poincaré constant $\lambda_1((0, 1)^2) = 2\pi^2$, Lax–Milgram existence/uniqueness/nonnegativity of semi-discrete $H^1_0((0, 1)^2)$ solutions, and exact decay rates for the Table 3 and Table 4 parameter sets (Subsection 5.2).
- **Computational boundary**: Floating-point numerical runs and log-log plots reported in Tables 1–4 and Figures 1–2 of Section 5 are empirical simulation outputs rather than formal theorem claims.

## Module Mapping

| Source Section (`CM-preserving_final.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 2 (`\label{sec1}`, Lemma `\ref{lem-conti}`, Proof of Theorem `\ref{t-nonli-f}`) | Continuous Caputo comparison principle, zero-point sign lemma, piecewise subsolution & supersolution barriers | [`ContinuousBarriers.lean`](Papers/arxiv_2407_00893/ContinuousBarriers.lean) |
| Section 2 (`\label{sec1}`, Lemma `\ref{l-c-decay}`, Theorem `\ref{t-nonli-f}`, Corollary `\ref{c-decay-f-N}`) | Homogeneous & non-homogeneous FODE decay, formalization note counterexample & repairs, continuous $L^s(\Omega)$ PDE decay | [`ContinuousDecay.lean`](Papers/arxiv_2407_00893/ContinuousDecay.lean) |
| Section 4.1–4.3 (`\label{sec3}`, Lemma `\ref{dis-com-prin}`, Proofs of Theorems `\ref{uni-decay}`, `\ref{dis-nonli-f}`) | Variable-coefficient discrete comparison principle, uniform-in-$\tau$ discrete subsolution & supersolution barriers | [`DiscreteBarriers.lean`](Papers/arxiv_2407_00893/DiscreteBarriers.lean) |
| Sections 3 & 4 (`\label{sec2}`, Examples `\ref{exp1}`–`\ref{exp2}`, Theorems `\ref{uni-decay}`, `\ref{dis-nonli-f}`, `\ref{t42}`, Lemma `\ref{num-dut}`) | L1 & Grünwald–Letnikov $\mathcal{CM}$-preserving weights, discrete existence/uniqueness, homogeneous & non-homogeneous discrete ML stability, formalization note counterexamples & repairs, discrete $L^s$ inequality & semi-discrete PDE decay | [`DiscreteDecay.lean`](Papers/arxiv_2407_00893/DiscreteDecay.lean) |
| Section 5.1 & 5.2 geometry (`\label{sec5}`, Eq. `\eqref{q_alpha}`, Tables 1–2) | Observed decay index $r_\alpha^*(t_n)$, Grünwald–Letnikov FODE decay for Tables 1–2, $(0, 1)^2$ Dirichlet eigenmode & sharp Poincaré constant $2\pi^2$ | [`Examples.lean`](Papers/arxiv_2407_00893/Examples.lean) |
| Section 5.2 (`\label{sec5}`, Eq. `\eqref{pde_1}`, Tables 3–4) | 2D fractional diffusion on $(0, 1)^2$, Lax–Milgram semi-discrete well-posedness, continuous & semi-discrete decay for Tables 3–4 | [`PDEExamples.lean`](Papers/arxiv_2407_00893/PDEExamples.lean) |
| Section 5.2 (`\label{sec5}`, Eq. `\eqref{pde_1}`) | Explicit Caputo derivative bound and joint non-vacuity benchmark on $(0, 1)^2$ | [`PDEWitness.lean`](Papers/arxiv_2407_00893/PDEWitness.lean) |
| Top-level export | Re-exports all seven modules under `namespace Papers.arxiv_2407_00893` | [`Papers/arxiv_2407_00893.lean`](Papers/arxiv_2407_00893/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2407_00893'
lake exe module-system 'Papers.arxiv_2407_00893'
```
