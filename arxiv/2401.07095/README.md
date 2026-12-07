# Kon'kov–Shishkov (`arXiv:2401.07095v4`): On Global Solutions of Quasilinear Second-Order Elliptic Inequalities

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, lemma, corollary, theorem, and example in A. A. Kon'kov and A. E. Shishkov, *"On global solutions of quasilinear second-order elliptic inequalities"*, `arXiv:2401.07095` (`v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On global solutions of quasilinear second-order elliptic inequalities*
- **Author(s)**: A. A. Kon'kov, A. E. Shishkov
- **Copyright**: Copyright © 2024 A. A. Kon'kov, A. E. Shishkov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.07095 (`arXiv:2401.07095v4`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Formalized Results

For `1 < p < N` and a Carathéodory `p`-elliptic vector field $A : \mathbb{R}^N \times \mathbb{R}^N \to \mathbb{R}^N$ satisfying coercivity $\langle A(x,\xi), \xi \rangle \ge C_1 \lvert\xi\rvert^p$ and growth $\lvert A(x,\xi)\rvert \le C_2 \lvert\xi\rvert^{p-1}$, consider nonnegative global weak supersolutions $u \in W^{1,p}_{\mathrm{loc}}(\mathbb{R}^N)$ of
$$-\mathrm{div}\, A(x, \nabla u) \ge f(u) \quad \text{in } \mathbb{R}^N$$
with $f \ge 0$ nondecreasing on $[0, \varepsilon]$ ($\varepsilon > 0$). The paper establishes a sharp dichotomy governed by convergence or divergence of the critical integral near zero:
$$\int_0^\varepsilon \frac{f(\zeta)}{\zeta^{1 + \frac{N(p-1)}{N-p}}} \, d\zeta.$$

- **Theorem 2.1 (`theorem_2_1`, `theorem_2_1_lintegral`)**: If the critical integral diverges, every nonnegative global weak supersolution with $\mathrm{ess\,inf}_{\mathbb{R}^N} u = 0$ vanishes almost everywhere ($u = 0$ a.e.).
- **Theorem 2.2 (`theorem_2_2`)**: If the critical integral converges, the $p$-Laplace inequality $-\Delta_p u \ge f(u)$ in $\mathbb{R}^N$ admits an everywhere-positive radial global weak supersolution $u$ with $\mathrm{ess\,inf}_{\mathbb{R}^N} u = 0$.
- **Example 2.1 (`example_2_1_nonexistence`, `example_2_1_existence`)**: For $f(u) = u^\lambda$ ($\lambda \in \mathbb{R}$), every nonnegative global supersolution of $-\mathrm{div}\, A(x,\nabla u) \ge u^\lambda$ vanishes a.e. whenever $\lambda \le N(p-1)/(N-p)$ (with no zero-infimum assumption), whereas $-\Delta_p u \ge u^\lambda$ has an everywhere-positive global supersolution for $\lambda > N(p-1)/(N-p)$.
- **Example 2.2 (`example_2_2_nonexistence`, `example_2_2_existence`)**: For the critical logarithmic nonlinearity $f(u) = u^{N(p-1)/(N-p)} \log^\mu(e + 1/u)$ ($f(0)=0$), every nonnegative global supersolution vanishes a.e. whenever $\mu \ge -1$, whereas $-\Delta_p u \ge f(u)$ has an everywhere-positive global supersolution whenever $\mu < -1$.

## Module Structure

### Reusable Carathéodory Elliptic PDE Library (`PaperLib/Analysis/EllipticPDE/`, `namespace EllipticPDE`)

- `PaperLib/Analysis/EllipticPDE/CaratheodoryKato.lean`: Carathéodory $p$-elliptic operators, local weak $W^{1,p}_{\mathrm{loc}}$ supersolutions and subsolutions, generalized Kato inequality (`caratheodory_generalized_kato`), and constant-level truncation (`caratheodory_supersol_min_const`).
- `PaperLib/Analysis/EllipticPDE/QuasilinearCaccioppoli.lean`: Master negative-power Caccioppoli estimate (`caratheodory_negPow_caccioppoli`) and scale-invariant annular Caccioppoli estimate (`caratheodory_annular_caccioppoli`).
- `PaperLib/Analysis/EllipticPDE/CaratheodoryMoser.lean`: Sobolev–Poincaré ball inequality, John–Nirenberg and logarithmic crossover, negative and positive Moser iterations (`caratheodory_negMoser`, `caratheodory_posMoser_iter_of_le`).
- `PaperLib/Analysis/EllipticPDE/CaratheodoryWeakHarnack.lean`: Local and global scale-invariant weak Harnack inequality (`caratheodory_weakHarnack_global_real`) and positivity dichotomy (`caratheodory_ae_pos_of_not_ae_zero`).

### Paper Formalization (`Papers/arxiv-2401.07095/`, `namespace Papers.arxiv_2401_07095`)

- `Papers/arxiv-2401.07095/Basic.lean`: `pLaplaceOp`, `IsGlobalSupersol`, `IsGlobalPLaplaceSupersol`, `IsGlobalHomogSupersol`, essential infima (`essInfUniv`, `essInfSet`, `essInfBall`), infimum shifting (`IsGlobalSupersol.shift_essInfUniv`), sublevel sets and truncations (`sublevelSet`, `sublevelTrunc`).
- `Papers/arxiv-2401.07095/PreliminaryEstimates.lean`: Section 3 results — `lemma_3_1`, `corollary_3_1`, `lemma_3_2`, `ae_pos_of_isGlobalHomogSupersol_of_not_ae_zero`, `lemma_3_3`, `lemma_3_4`, `exists_r0_sublevel_ball_annulus_density`, `corollary_3_2`.
- `Papers/arxiv-2401.07095/Nonexistence.lean`: `lintegral_eq_top_iff_not_integrableOn_of_monotoneOn`, `theorem_2_1`, `theorem_2_1_lintegral`.
- `Papers/arxiv-2401.07095/Existence.lean`: `radialSupersolProfile`, `theorem_2_2`.
- `Papers/arxiv-2401.07095/Examples.lean`: `example_2_1_nonexistence`, `example_2_1_existence`, `criticalLogRHS`, `example_2_2_nonexistence`, `example_2_2_existence`, and concrete non-vacuity witnesses at $N = 3, p = 2$.
- `Papers/arxiv-2401.07095.lean`: Umbrella entry point.

## Fidelity Table

| Paper Item | Source Location | Lean Declaration | Status | Axioms | Notes |
| --- | --- | --- | --- | --- | --- |
| Defs (1.1)–(1.4) | `main.tex` L117–215 | `pLaplaceOp`, `IsGlobalSupersol`, `IsGlobalPLaplaceSupersol`, `essInfUniv` | Proved | Standard Lean axioms | Exact Carathéodory $p$-elliptic & $W^{1,p}_{\mathrm{loc}}(\mathbb{R}^N)$ weak supersolutions |
| Theorem 2.1 | `main.tex` L219–235 | `theorem_2_1`, `theorem_2_1_lintegral` | Proved | Standard Lean axioms | Exact dichotomy with `theorem_2_2` (`¬ IntegrableOn` and `∫⁻ = ⊤` forms) |
| Theorem 2.2 | `main.tex` L237–254 | `theorem_2_2` | Proved | Standard Lean axioms | Explicit radial profile `radialSupersolProfile`; holds without continuity of $f$ |
| Example 2.1 | `main.tex` L259–315 | `example_2_1_nonexistence`, `example_2_1_existence` | Proved | Standard Lean axioms | Full range $\lambda \in \mathbb{R}$ (including $\lambda \le 0$ and $\mathrm{ess\,inf}\, u > 0$ via shifting) |
| Example 2.2 | `main.tex` L317–371 | `criticalLogRHS`, `example_2_2_nonexistence`, `example_2_2_existence` | Proved | Standard Lean axioms | Full range $\mu \in \mathbb{R}$ (including $\mathrm{ess\,inf}\, u > 0$ via shifting) |
| Lemma 3.1 | `main.tex` L396–415 | `lemma_3_1` | Proved | Standard Lean axioms | Generalized Kato inequality (`EllipticPDE.caratheodory_generalized_kato`) |
| Corollary 3.1 | `main.tex` L417–436 | `corollary_3_1` | Proved | Standard Lean axioms | Sublevel truncation $u_\varepsilon = \min(u, \varepsilon)$ supersolution |
| Lemma 3.2 | `main.tex` L438–475 | `lemma_3_2`, `ae_pos_of_isGlobalHomogSupersol_of_not_ae_zero` | Proved | Standard Lean axioms | Scale-invariant weak Harnack inequality & positivity dichotomy |
| Lemma 3.3 | `main.tex` L477–505 | `lemma_3_3` | Proved | Standard Lean axioms | Scale-invariant annular Caccioppoli estimate ($\lambda > p - 1$) |
| Lemma 3.4 | `main.tex` L507–556 | `lemma_3_4`, `exists_r0_sublevel_ball_annulus_density` | Proved | Standard Lean axioms | Asymptotic full density $\lim_{r\to\infty} \lvert\Omega_\varepsilon \cap B_r\rvert / \lvert B_r\rvert = 1$ |
| Corollary 3.2 | `main.tex` L558–606 | `corollary_3_2` | Proved | Standard Lean axioms | Combined ball-integral to sublevel-infimum estimate |

## Verification

All modules build cleanly with zero `sorry`s, zero warnings, and zero linter errors under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Formalization notes (`## Formalization Notes`): `None.`
