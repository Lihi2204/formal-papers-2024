# Adam on Local Time: Addressing Nonstationarity in RL with Relative Adam Timesteps (`arXiv:2412.17113v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the theoretical analysis of Adam and Adam with Relative Timesteps (`Adam-Rel`) in nonstationary step-change optimization from Ellis et al. (`arXiv:2412.17113v1`).

## Source & Attribution

- **Title**: *Adam on Local Time: Addressing Nonstationarity in RL with Relative Adam Timesteps*
- **Author(s)**: Benjamin Ellis, Matthew T. Jackson, Andrei Lupu, Alexander D. Goldie, Mattie Fellows, Shimon Whiteson, Jakob Foerster
- **Copyright**: Copyright © 2024 Benjamin Ellis, Matthew T. Jackson, Andrei Lupu, Alexander D. Goldie, Mattie Fellows, Shimon Whiteson, Jakob Foerster (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.17113 (`arXiv:2412.17113v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

Built directly on `PaperLib.Optimization.FirstOrder.Adam` (`Optimization.AdamParams`, `Optimization.AdamState`, `Optimization.adamStep`, `Optimization.adamRollout`, `Optimization.adamFirstMomentHat`, `Optimization.adamSecondMomentHat`), this formalization covers the analytical definitions, equations, limits, and update bounds of Sections 3–4 and Appendix A of `main_neurips.tex` (`arXiv:2412.17113v1`) under standard Lean axioms:

- `Papers/arxiv_2412_17113/AdamRel.lean`:
  - Piecewise-constant step-change gradient schedule (`stepChangeGrad`, Eq. (1) / `\eqref{eq:gradient_step}`).
  - Episodic relative-timestep reset (`resetStep`, `adamRelEpisodicRollout`, Algorithm 1 / `\label{alg:adam-cr}`).
  - Closed-form finite-horizon moment accumulators (`adamRollout_stepChange_firstMoment`, `adamRollout_stepChange_secondMoment`) and exact finite-horizon update ratios (`adamCoordinateUpdate_stepChange_eq`, `adamRel_coordinateUpdate_stepChange_eq`, Appendix A / `\label{appendix:proof}`).
- `Papers/arxiv_2412_17113/NonstationaryLimits.lean`:
  - **Theorem 1** (`adam_stepChange_update_tendsto`): convergence of standard Adam's step-change update as $t' \to \infty$ under $\varepsilon = 0$, $g > 0$, and $\beta_1, \beta_2 \in [0, 1)$.
  - **Large-$k$ and large-$t$ limits for standard Adam**: convergence as $k \to \infty$ to $(1 - \beta_1^{t+1}) / \sqrt{1 - \beta_2^{t+1}}$ (`tendsto_adamAsymptoticUpdate_atTop_k`), evaluation at $t = 0$ giving $\sqrt{10} > 3$ for $\beta_1 = 0.9, \beta_2 = 0.999$ (`adamAsymptoticUpdate_default_large_k_t_zero`), and long-horizon recovery to $1$ as $t \to \infty$ (`tendsto_adamAsymptoticUpdate_atTop_time`).
  - **Equation (3) and stability of Adam-Rel**: convergence of Adam-Rel's step-change update as $t' \to \infty$ (`adamRel_stepChange_update_tendsto`), unit large-$k$ limit $1$ as $k \to \infty$ (`tendsto_adamRelAsymptoticUpdate_atTop_k`), long-horizon limit $1$ as $t \to \infty$ (`tendsto_adamRelAsymptoticUpdate_atTop_time`), uniform Cauchy–Schwarz update bound over all $k \in \mathbb{R}$ (`abs_adamRelAsymptoticUpdate_le`, `< 1.05` at $t = 0$ for $\beta_1 = 0.9, \beta_2 = 0.999$ in `abs_adamRelAsymptoticUpdate_default_t_zero_le`), and stationary ($k = 1$) reduction to the bias-correction schedule $\sqrt{1 - \beta_2^{t+1}} / (1 - \beta_1^{t+1})$ (`adamRelAsymptoticUpdate_one`, `adamRelAsymptoticUpdate_one_lt_one`).
  - Intended-domain witness on `Fin 2 → ℝ` (`exists_nonstationary_stepChange_regime`).
- `Papers/arxiv_2412_17113.lean`: Root export module importing both submodules.

Empirical reinforcement learning benchmarks on Atari-10, Atari-57, and Craftax-1B (Section 5 and Appendices B–C) are outside the scope of this formalization.
