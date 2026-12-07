# Derivative-Free Data-Driven Control of Continuous-Time Linear Time-Invariant Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Derivative-Free Data-Driven Control of Continuous-Time Linear Time-Invariant Systems* (`arXiv:2410.24167`).

## Formalization Notes

1. **Section 3.2 (unnumbered derivation above Eq. (12), `arxiv_continuous_time_data_driven.tex`, lines 331–338)**:
   In the intermediate display calculation for the time derivative of the mismatch error $\epsilon(t) := x(t) - \gamma^{-1}[A + \lambda I_n \;\; B]\hat{\zeta}(t)$ (defined in Eq. (10) at line 323) above Eq. (12), lines 332 and 337 print $[A + I_n \;\; B]$ twice instead of $[A + \lambda I_n \;\; B]$:
   $$\dot{\epsilon} = Ax + Bu - \frac{1}{\gamma}\begin{bmatrix} A + I_n & B \end{bmatrix}\left(-\lambda \hat{\zeta} + \gamma\begin{bmatrix} x \\ u \end{bmatrix}\right) = -\lambda x + \frac{\lambda}{\gamma}\begin{bmatrix} A + I_n & B \end{bmatrix}\hat{\zeta} = -\lambda \epsilon.$$
   For $\lambda \neq 1$, neither of the first two expressions with $[A + I_n \;\; B]$ equals $-\lambda \epsilon$ in general (for instance, for $n = m = 1$, $A = [0]$, $B = [1]$, $\lambda = 2$, $\gamma = 1$, $x = [1]$, $u = [0]$, $\hat{\zeta} = (1, 0)$, the three expressions evaluate to $[1]$, $[-1]$, and $[-2]$, respectively; formalized in `Papers.arxiv_2410_24167.errata_open_loop_state_unit_matrix_false` in `Examples.lean`). Replacing $[A + I_n \;\; B]$ by $[A + \lambda I_n \;\; B]$ matches Eq. (10) and yields $\dot{\epsilon} = -\lambda \epsilon$ identically (formalized in `Papers.arxiv_2410_24167.stateMismatchError_hasDerivWithinAt` in `StateFeedback.lean`).

## Source & Attribution

- **Title**: *Derivative-Free Data-Driven Control of Continuous-Time Linear Time-Invariant Systems*
- **Author(s)**: Alessandro Bosso, Marco Borghesi, Andrea Iannelli, Giuseppe Notarstefano, Andrew R. Teel
- **Copyright**: Copyright © 2024 Alessandro Bosso, Marco Borghesi, Andrea Iannelli, Giuseppe Notarstefano, Andrew R. Teel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.24167 (`arXiv:2410.24167v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations live in `namespace Papers.arxiv_2410_24167` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `TauCeti`, and `PaperLib`.

The formalization covers every compiled mathematical definition, lemma, algorithm, and theorem in `arxiv_continuous_time_data_driven.tex` (`arXiv:2410.24167`):

1. **Preliminaries (Section 2)**: continuous-time LTI trajectories on `[0, T]` and `ℝ`, global exponential stability from Hurwitz stability, sampled data batches and stacked rank excitation (Definition 1), continuous-time De Persis–Tesi LMI soundness and stabilizable feasibility (Eqs. (6) and (5)), similarity invariance, and Kalman observable subsystem ODE correspondence.
2. **State-Feedback Data-Driven Control (Section 3)**: non-minimal low-pass filter realization (Eqs. (7) and (8)), input-output trajectory equivalence (Lemma 1), augmented controllability (Lemma 2), Algorithm 1, mismatch error dynamics (Eqs. (10)–(12)), and Theorem 1 (LMI feasibility under rank excitation, closed-loop Hurwitz stability, and global exponential stability regardless of initial filter state).
3. **SISO Output-Feedback Data-Driven Control (Section 4)**: SISO non-minimal observer realization (Section 4.1), Sylvester-type realization intertwiner (Lemma 3), input-output trajectory equivalence (Lemma 4), augmented controllability (Lemma 5), diagonal filter tuning, mismatch error factorization via auxiliary exponential dynamics in Algorithm 2, virtual augmented system (Section 4.2), Algorithm 2, and Theorem 2 (LMI feasibility, closed-loop Hurwitz stability, and global exponential stability).
4. **Benchmarks & Intended-Domain Witnesses (Section 5)**: structural controllability and observability verifications for the Section 5.1 batch reactor and Section 5.2 non-minimum phase SISO systems, together with concrete unstable open-loop instantiations jointly satisfying all hypotheses of Theorems 1 and 2. Floating-point MATLAB/YALMIP/MOSEK numerical solver outputs and rounded approximate closed-loop eigenvalues reported in Section 5 are empirical simulation outputs and are not formalized as exact algebraic equalities.

## Module Map

- [`Papers/arxiv_2410_24167.lean`](Papers/arxiv_2410_24167/): top-level umbrella module re-exporting all submodules.
- [`Preliminaries.lean`](Papers/arxiv_2410_24167/Preliminaries.lean): continuous-time LTI trajectories, global exponential stability, sampled data batches, excitation, De Persis–Tesi LMI soundness/feasibility, similarity invariance, and Kalman observable ODE correspondence.
- [`PolePlacement.lean`](Papers/arxiv_2410_24167/PolePlacement.lean): cyclic similarity for separable characteristic polynomials, SISO Krylov surjectivity, controllability matrix invertibility, and pole placement over fields.
- [`StateFeedback.lean`](Papers/arxiv_2410_24167/StateFeedback.lean): Section 3 non-minimal realization, Lemmas 1–2, Algorithm 1, mismatch error dynamics, and Theorem 1.
- [`OutputFeedbackRealization.lean`](Papers/arxiv_2410_24167/OutputFeedbackRealization.lean): Section 4.1 SISO non-minimal observer realization, Lemma 3 (`lemma_Pi`), Lemma 4, and Lemma 5.
- [`OutputFeedbackControl.lean`](Papers/arxiv_2410_24167/OutputFeedbackControl.lean): Section 4.2 diagonal tuning, auxiliary exponential dynamics, virtual augmented system, Algorithm 2, and Theorem 2.
- [`Examples.lean`](Papers/arxiv_2410_24167/Examples.lean): intended-domain joint-satisfiability witnesses for Theorems 1 and 2, Section 5 benchmark system verifications, and counterexample verification for the display typo documented in `## Formalization Notes`.
