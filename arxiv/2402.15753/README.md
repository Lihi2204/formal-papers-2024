# A Simple but Effective Bushfire Model: Analysis and Real-Time Simulations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical content of `arXiv:2402.15753v2`, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source paper: Serena Dipierro, Enrico Valdinoci, Glen Wheeler, and Valentina-Mira Wheeler,
*A simple but effective bushfire model: analysis and real-time simulations*, `arXiv:2402.15753v2`.

### 1. Normalization of the Wind and Convection Term in Equation (3.1) (`paper1b.tex`, lines 347–351 and 422–423)

In Section 3 (`paper1b.tex`, lines 347–351, Equation (3.1)) and in the summary display in
Section 4 (`paper1b.tex`, lines 422–423), the outward normal velocity of the moving level set
`{u = Θ₀}` is written as

$$-cH + \frac{c\partial^2_\nu u}{\lvert\nabla u\rvert} + \frac{1}{\lvert\nabla u\rvert}\int_{\mathbb{R}^n}\big(u(y,t)-\Theta_0\big)_+\,K(x,y)\,dy + \left(\left(\omega - \frac{\beta(u)\nabla u}{\lvert\nabla u\rvert^\alpha}\right)\cdot\nabla u\right)_-\,.$$

In the derivation at the end of Section 3 (`paper1b.tex`, lines 403–407), dividing `\partial_t u`
by `\lvert\nabla u\rvert` yields the normalized final term

$$\left(\left(\omega - \frac{\beta(u)\nabla u}{\lvert\nabla u\rvert^\alpha}\right)\cdot\frac{\nabla u}{\lvert\nabla u\rvert}\right)_-\,,$$

which uses positive 1-homogeneity `a_- / b = (a / b)_-` for `b = \lvert\nabla u\rvert > 0`.
When `\lvert\nabla u\rvert \neq 1` and the wind/convection term is nonzero, the unnormalized
expression in Equation (3.1) differs from `-∂_t γ` by a factor of `\lvert\nabla u\rvert` on the
last summand:

- **Sharp normalized theorem**: `Papers.arxiv_2402_15753.neg_partialT_gamma_eq_frontNormalVelocity`
  (and `neg_partialT_gamma_eq_frontNormalVelocity_coord`) in
  `Papers/arxiv_2402_15753/HybridFront.lean` proves the normalized formula from lines 405–407 of
  `paper1b.tex`, and `neg_partialT_gamma_eq_displayedFrontVelocity_of_norm_eq_one` records its
  agreement with Equation (3.1) when `\lvert\nabla u(0, 0)\rvert = 1`.
- **Counterexample to the unnormalized display**:
  `Papers.arxiv_2402_15753.exists_counterexample_displayedFrontVelocity` in
  `Papers/arxiv_2402_15753/HybridFront.lean` constructs `u(x, t) = 2 x_2 + 2 t` and
  `γ(x_1, t) = -t` on `ℝ^2 × ℝ` with `c = 1`, `Θ₀ = 0`, `K = 0`, `ω = -e_2`, `β = 0`, and
  `α = 1`, satisfying `IsBushfireSolution` everywhere on `ℝ^2 × ℝ` and all Section 3 level-set
  assumptions (`γ(0, 0) = 0`, `∇_{x'} γ(0, 0) = 0`, `u(x', γ(x', t), t) = Θ₀`, and
  `{u > Θ₀} = {x_2 > γ(x_1, t)}`), with `\lvert\nabla u(0, 0)\rvert = 2`, `-∂_t γ(0, 0) = 1`,
  whereas the literal display in Equation (3.1) evaluates to `2`.

## Source & Attribution

- **Title**: *A simple but effective bushfire model: analysis and real-time simulations*
- **Author(s)**: Serena Dipierro, Enrico Valdinoci, Glen Wheeler, Valentina-Mira Wheeler
- **Copyright**: Copyright © 2024 Serena Dipierro, Enrico Valdinoci, Glen Wheeler, Valentina-Mira Wheeler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15753 (`arXiv:2402.15753v2`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2402_15753/` are verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, megatheorems, or external
conjecture hypotheses.

- **Section 1 (`Papers/arxiv_2402_15753/Model.lean`)**: Formalizes the scalar bushfire evolution
  equation (1.1), positive and negative parts (1.2), cumulative burned fuel (1.4),
  memory-dependent effective ignition temperature (1.3) and vanishing of combustion upon fuel
  depletion, the zero-wind pyrogenic convection reduction (Footnote 1), and the pointwise
  heat-equation supersolution inequality (`IsBushfireSolutionAt.sub_laplacian_nonneg`).
- **Section 2 (numerical validation boundary)**: Section 2 of `arXiv:2402.15753v2` reports C++ /
  FreeFEM++ finite-element simulations compared with CSIRO field and laboratory fire experiments
  (Figures 1–4) and contains no mathematical theorems or proofs.
- **Sections 3–4 (`Papers/arxiv_2402_15753/LevelSetGeometry.lean`,
  `Papers/arxiv_2402_15753/HybridFront.lean`)**: Formalizes the local level-set parameterization
  `{u = Θ₀}` via `x_n = γ(x', t)` on `ℝ^{m+1}`, equality of `TauCeti.graphMeanCurvature` with the
  tangential Laplacian `Δ_{x'} γ(0, 0)` at a critical point `∇_{x'} γ(0, 0) = 0`, first- and
  second-order tangential differentiation along `{u = Θ₀}`, the Laplacian–mean-curvature
  decomposition (3.3), temporal differentiation along the moving front, and the outward
  normal velocity law (`neg_partialT_gamma_eq_frontNormalVelocity`), together with a curved
  moving-front witness on `ℝ^2 × ℝ` (`exists_bushfire_front_witness`) and a formalization note
  with counterexample (`exists_counterexample_displayedFrontVelocity`, documented in
  `## Formalization Notes`) for the missing `1 / ‖∇ u‖` factor in the displayed wind
  term of Equation (3.1) when `‖∇ u‖ ≠ 1`.

## Module Map

- `Papers/arxiv_2402_15753.lean`: Umbrella module re-exporting all formalization modules.
- `Papers/arxiv_2402_15753/Model.lean`: Bushfire PDE, fuel memory threshold, zero-wind pyrogenic
  flow, and heat supersolution property.
- `Papers/arxiv_2402_15753/LevelSetGeometry.lean`: Coordinate partial derivatives, critical-point
  graphical mean curvature, tangential second-derivative relation, Equation (3.3), and temporal
  level-set transport.
- `Papers/arxiv_2402_15753/HybridFront.lean`: Hybrid geometric normal-velocity formula, unit-norm
  comparison with Equation (3.1), non-vacuity witness, and unnormalized-display counterexample.
- `## Formalization Notes`: Formalization note on Equation (3.1).
