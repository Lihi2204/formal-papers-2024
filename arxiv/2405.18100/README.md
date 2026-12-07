# A Pontryagin Perspective on Reinforcement Learning (`arXiv:2405.18100v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, with no `sorry` or custom axioms) of the mathematical theory in *A Pontryagin Perspective on Reinforcement Learning* (`arXiv:2405.18100v3`).

## Formalization Notes

Formalized source: Onno Eberhard, Claire Vernade, and Michael Muehlebach, *A Pontryagin Perspective on Reinforcement Learning*, `arXiv:2405.18100v3` (<https://arxiv.org/abs/2405.18100>).

None.

## Source & Attribution

- **Title**: *A Pontryagin Perspective on Reinforcement Learning*
- **Author(s)**: Onno Eberhard, Claire Vernade, Michael Muehlebach
- **Copyright**: Copyright © 2025 Onno Eberhard, Claire Vernade, Michael Muehlebach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18100 (`arXiv:2405.18100v3`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, structural derivations, and convergence theorems in `main.tex` (`arXiv:2405.18100v3`) under standard Lean axioms:

- **Finite-Horizon Optimal Control & Pontryagin's Principle** (Section 2): forward rollouts $x_{0:T}$, value functions $v_t$, total return $J(u_{0:T-1})$, dynamic programming recursion, exact costates $\lambda_{1:T}$, and the Pontryagin action gradient $\nabla_{u_t} J(u_{0:T-1})$.
- **State Augmentation & Variational / Backpropagation Derivations** (Section 3.1 `\label{ass:reward}`, Section 3.2 `\label{sec:model-based}`, Appendix A.1 `\label{app:lagrange}`, Appendix A.2 `\label{app:backprop}`): reduction of general running rewards to zero running rewards via state augmentation, trajectory Lagrangian stationarity equivalence, reverse-mode chain-rule derivation of Pontryagin's gradient, and equivalence between model-based planning backpropagation and approximate backward passes along imagined rollouts.
- **Augmented Recursive Least Squares Stability** (Section 3.4 `\label{sec:off-policy}`): closed-form expansions for unregularized and prior-anchored forgetting-factor RLS precision matrices, proving uniform positive definiteness ($Q_k \succeq q_0 I \succ 0$) and invertibility for all $q_0 > 0$ and $\alpha \ge 0$.
- **Convergence of Open-Loop RL with Inaccurate Jacobians** (Section 3.1 `\label{ass:error}`, Appendix A.3 `\label{lem:cauchy}`): backward-induction costate error bound, gradient alignment and norm bounds ($\langle g_t, \nabla J_t \rangle \ge \mu \|\nabla J_t\|^2$ and $\|g_t\| \le \nu \|\nabla J_t\|$), implication from coordinate-wise $L$-smoothness to trajectory Hilbert space $L$-smoothness, the $O(1/N)$ Cesàro stationarity bound, and a concrete non-vacuity witness with strictly inexact Jacobians.
- **Inverted Pendulum Task Specification** (Appendix A.4 `\label{app:pendulum}`): running and terminal reward definitions and global upper bound on total return.

Empirical benchmarks, stochastic rollouts, and learning-curve plots on the inverted pendulum and MuJoCo environments (`Ant-v4`, `HalfCheetah-v4`) in Section 4 and Appendices A.4–A.7 are outside the scope of this formalization.

## Module Map

- [`Papers/arxiv_2405_18100.lean`](Papers/arxiv_2405_18100/): top-level umbrella importing all paper modules.
- [`Papers/arxiv_2405_18100/Defs.lean`](Papers/arxiv_2405_18100/Defs.lean): trajectory types, singular value and inverse condition number helpers, rollout/value/return definitions, Euclidean gradients and Jacobian transposes, exact and approximate Pontryagin backward passes, Algorithm 1 iterates, and Assumptions 1–3 (`ZeroRunningReward`, `JacobianErrorBound`, `SmoothObjective`, `ComponentwiseSmoothObjective`).
- [`Papers/arxiv_2405_18100/PontryaginPrinciple.lean`](Papers/arxiv_2405_18100/PontryaginPrinciple.lean): dynamic programming recursion, state-augmentation equivalence, Lagrange multiplier stationarity derivation, backpropagation chain-rule derivation, model-based planning equivalence, and RLS precision matrix closed forms and positive definiteness.
- [`Papers/arxiv_2405_18100/Convergence.lean`](Papers/arxiv_2405_18100/Convergence.lean): Lemmas 1–2 (`abs_inner_le_of_norm_le`, `norm_toEuclideanLin_le_of_smax_mul_le_smin_mul`), costate error recursion (`costate_error_bound`), Theorem 2 (`approxGrad_inner_ge_and_norm_le`), Theorem 1 (`cesaro_grad_norm_sq_le`), non-vacuity witness (`nonvacuity_witness_cesaro_grad_norm_sq_le`), and inverted pendulum reward specification.
- `## Formalization Notes`: formalization notes on source statements (`None.`).
