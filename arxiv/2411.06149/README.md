# Formalization of `arXiv:2411.06149`: *An elementary proof of the existence and uniqueness of solutions to an initial value problem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Every definition, lemma, proposition, corollary, and theorem statement in `main.tex` holds as stated under the paper's standing assumptions. A few minor expositional slips appear solely inside proof text and are resolved cleanly in the formalization:

- **Proposition 1 (`main.tex`, lines 99–110)**: The recurrence expansion writes $(1+\alpha)^k$ where the geometric factor multiplying $\beta$ is $\sum_{i=0}^{k-1} (1+\alpha)^i$, and the final telescoping bound $< C / 2^{n_0 - 1}$ assumes $n_0 \ge 1$ (written generally as $2C / 2^{m}$ for $m \ge m_d$ in `abs_eulerIterOnDyadic_sub_dyadicLimit_le`).
- **Proposition 2 (`main.tex`, line 145)**: The display writes `(x_{c_n} - x_{d_n}) / (c_n - d_n)` while the right-hand side denominator on line 151 drops the sign (`(a / 2^m) k_n^m` instead of `-(a / 2^m) k_n^m`), and the numerator at the right endpoint omits `$a$` in `\frac{}{2^m}`; both are typographical slips in the intermediate algebra and the stated equality holds (`tendsto_dyadicLimit_slope`).
- **Proposition 3 (`main.tex`, lines 170 and 183)**: The proof writes $t \in ]0, 1[$ and $t = 1$ for the general interval $t \in (0, a)$ and $t = a$; the formalization handles the full interval $[0, a]$ (`hasDerivWithinAt_ivpSol`).
- **Theorem 1 (`main.tex`, line 199)**: The proof defines $t = \min\{\tau \in [0, a[ : |x_i(\tau) - x_0| \ge Ma\}$ and seeks $s \in ]0, t[$ with $|x_i(s) - x_0| = M \frac{a + t}{2} > Mt$; if the exit occurs only at $\tau = a$ with $|x_i(a) - x_0| > Ma$ (and $|x_i(\tau) - x_0| < Ma$ for all $\tau < a$), this contradicts continuity at $a$, while for $t < a$ we have $Mt < M \frac{a + t}{2} < Ma$ and the intermediate-value / mean-value argument goes through directly (`solution_mem_rect`).

## Source & Attribution

- **Title**: *An elementary proof of the existence and uniqueness of solutions to an initial value problem*
- **Author(s)**: Luca Tanganelli Castrillón
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2411.06149 (`arXiv:2411.06149v1`); arXiv math.CA (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2411.06149` (staged from `main.tex`) in Lean 4 (`v4.36.0`, `module` system), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Formalized under standard Lean axioms**:
  - Problem setup and domain rectangle $U = [t_0, t_0 + a] \times [x_0 - Ma, x_0 + Ma] \subset D$ with $L$-Lipschitz ($\ell^1$) and $M$-bounded right-hand side $f$ (`rect`, `IsLipschitzBoundedOnRect`), together with translation reduction from $t_0$ to $0$.
  - Level-$m$ dyadic Cauchy–Euler iterates $x_{ak/2^m}^m$ (`eulerIter`) and the dense dyadic grid $\mathbf{D} \subset [0, a]$ (`dyadicGrid`, `dense_dyadicGrid`).
  - Box invariant and discrete $M$-Lipschitz regularity (Lemma 1: `eulerIter_mem_rect`, `abs_eulerIter_sub_le`), step-doubling recurrence and uniform geometric convergence rate $C / 2^m$ on $\mathbf{D}$ (Proposition 1: `eulerStepErr_le_const_div_two_pow`, `tendsto_eulerIterOnDyadic`, `abs_eulerIterOnDyadic_sub_dyadicLimit_le`).
  - Limit function $x_d = \lim_{m \to \infty} x_d^m$ on $\mathbf{D}$, $M$-Lipschitz continuity on $\mathbf{D}$, and convergent-sequence invariance (Definition 3 and Lemmas 2–4: `dyadicLimit`, `abs_dyadicLimit_sub_le`, `dyadicLimit_seq_convergent`, `dyadicLimit_seq_lim_eq`).
  - Continuous extension $x : [0, a] \to \mathbb{R}$ (`ivpSol`), agreement on $\mathbf{D}$, $M$-Lipschitz continuity, and box containment (Definition 4, Lemma 5, Corollary 1: `ivpSol_eq_dyadicLimit`, `abs_ivpSol_sub_le`, `ivpSol_mem_rect`).
  - Dyadic difference-quotient convergence (Proposition 2: `tendsto_dyadicLimit_slope`) and differentiability everywhere on $[0, a]$ solving $x'(t) = f(t, x(t))$ (Proposition 3: `hasDerivWithinAt_ivpSol`, `hasDerivAt_ivpSol`, `exists_ivpSol_translated`).
  - Iterative Mean Value Theorem vanishing lemma without integration (Lemma 6: `eqOn_zero_of_abs_deriv_le`), a priori box containment for arbitrary solutions (`solution_mem_rect`), local existence and uniqueness of solutions to the IVP at $t_0 = 0$ and arbitrary $t_0 \in \mathbb{R}$ (Theorem 1: `existsUnique_ivpSol`, `existsUnique_ivpSol_translated`), and an explicit non-vacuity witness for $x'(t) = x(t)$, $x(0) = 1$ on $[0, 1/2]$ (`expExample_satisfies_isLipschitzBoundedOnRect`).

## Module Mapping

| Source Section (`main.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 1, Setup, Definitions 1–3, Lemma 1, Proposition 1, Lemmas 2–4 | Rectangle setup, dyadic Euler iterates, uniform convergence on $\mathbf{D}$, and dyadic limit $x_d$ | [`Defs.lean`](Papers/arxiv_2411_06149/Defs.lean) |
| Section 1, Definition 4, Lemma 5, Corollary 1, Propositions 2–3 | Continuous extension $x : [0, a] \to \mathbb{R}$, dyadic slope convergence, and differentiability on $[0, a]$ and $[t_0, t_0 + a]$ | [`Existence.lean`](Papers/arxiv_2411_06149/Existence.lean) |
| Section 1, Lemma 6, Theorem 1 | Iterative MVT vanishing lemma, a priori box containment, existence and uniqueness on $[0, a]$ and $[t_0, t_0 + a]$, and exponential witness | [`Uniqueness.lean`](Papers/arxiv_2411_06149/Uniqueness.lean) |
| Umbrella re-export | Re-exports `Defs`, `Existence`, and `Uniqueness` | [`Papers/arxiv-2411.06149.lean`](Papers/arxiv_2411_06149/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2411_06149'
lake exe module-system 'Papers.arxiv_2411_06149'
```
