# Speed and Shape of Population Fronts with Density-Dependent Diffusion

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the analytical results in Beth M. Stokes, Tim Rogers, and Richard James,
*Speed and shape of population fronts with density-dependent diffusion* (`arXiv:2407.07915v2`,
Bull. Math. Biol. 86, 147 (2024)), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Speed and shape of population fronts with density-dependent diffusion*
- **Author(s)**: Beth M. Stokes, Tim Rogers, Richard James
- **Copyright**: Copyright © 2024 Beth M. Stokes, Tim Rogers, Richard James (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.07915 (`arXiv:2407.07915v2`); DOI: https://doi.org/10.1007/s11538-024-01381-2; Bull Math Biol 86, 147 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Map

1. **`Papers/arxiv_2407_07915/TravellingWave.lean`** (Sections 1 and 2.1):
   - Travelling-wave reduction of the density-dependent Fisher–KPP PDE
     $\partial_t u = \partial_x(D(u)\,\partial_x u) + f(u)$ to the second-order ODE
     $D(U)U'' + D'(U)(U')^2 + c U' + f(U) = 0$, the coupled $(u, v)$ phase-plane system, and the
     eliminated phase-plane ODE $v\,\frac{d}{du}[D(u)v] - c v + f(u) = 0$.
   - Linearisation at $(u, v) = (0, 0)$ and equivalence between real eigenvalues (non-oscillatory
     non-negative density) and the minimal linear wavespeed threshold $c \ge c_L = 2\sqrt{f'(0)D(0)}$.

2. **`Papers/arxiv_2407_07915/VariationalPrinciple.lean`** (Section 2.2):
   - Benguria–Depassier integration-by-parts identity on $(0, 1)$, pointwise quadratic bound
     $\phi(v) \le c^2 / (2 s')$ with unique maximizer $v_{\max} = c s / (s' D)$, and variational
     lower bound $c^2 \ge 2 \left(\int_0^1 \frac{f D}{s}\,du\right) / \left(\int_0^1 \frac{1}{s'}\,du\right)$.
   - Optimality ODE $\hat{s}' = c \hat{s} / (D v)$, exponential integral construction of $\hat{s}$,
     and equivalence with the inverse-coordinate Euler–Lagrange equation
     $c^2 u''(s) + \frac{f(u(s)) D(u(s))}{s^2} = 0$.

3. **`Papers/arxiv_2407_07915/NegativeAndBaseline.lean`** (Sections 1, 3.1, and 3.2):
   - Negative density-dependent diffusion $D(u) = 1 - \alpha u$ ($c_L = 2$), the $\alpha \to \infty$
     limiting profile $u(z) = \frac{1}{2}(1 - \tanh(z/4))$, and the variational upper bound
     $c^2 \le 4 f'(0) D(0) = c_L^2$ whenever $D(u)$ attains its maximum at $u = 0$.
   - Positive density dependence over a baseline $D(u) = u + \delta$ ($\delta \ge 0$): Beta-function
     evaluation of the trial family $s_\beta(u) = (u / (1 - u))^\beta$ for $\beta \in (0, 2)$,
     supremum transition at $\delta = 1/2$ between $(1 + 2\delta)/\sqrt{2}$ and $2\sqrt{\delta}$,
     variational speed lower bound and tightness via the exact phase-plane solution
     $v(u) = \frac{u(1-u)}{\sqrt{2}(u+\delta)}$ for $0 \le \delta < 1/2$,
     implicit wavefront profile $z(u)$, and the $\delta = 0$ sharp-fronted wave
     $u(z) = \max\{0, 1 - \frac{1}{2}\exp(z/\sqrt{2})\}$.

4. **`Papers/arxiv_2407_07915/ThresholdDiffusion.lean`** (Section 3.3):
   - Positive density dependence above a threshold $D(u) = \max\{0, u - \theta\}$ ($\theta \in (0, 1)$):
     flux-variable ODE $w(w' - c) + f D = 0$ for $w = D v$, $C^1$-glued piecewise linear/quadratic
     flux approximation $\tilde{w}(u)$, $C^1$ piecewise trial function $\tilde{s}(u)$ on $(0, 1)$,
     exact hypergeometric evaluation and variational speed lower bound in terms of Gauss's
     ${}_2F_1$ (including equivalence over $\mathbb{C}$ with the principal-branch Mathematica
     expression printed in Section 3.3), and the approximate sharp-fronted inverse wavefront $z(u)$.

5. **`Papers/arxiv_2407_07915.lean`**:
   - Top-level module re-exporting all four formalization components.

## Scope & Notes

- Every analytical equation, identity, variational bound, and exact or approximate profile in
  Sections 1–3 of `arXiv:2407.07915v2` is formalized and proved under standard Lean axioms. Finite-difference
  PDE simulations used in Figures 1–5 for numerical comparison are outside the formal scope.
- In Section 3.3 (`main.tex` lines 295–302), the Mathematica expression for the threshold-diffusion
  variational bound involves fractional powers of negative quantities $\theta - 1$ and $\theta^2 - 1$
  for $\theta \in (0, 1)$; `thresholdPaperComplexFormula_eq` proves that under Mathematica's
  principal complex branch (`Complex.cpow`), this printed formula cancels the common phase factor
  $-e^{-i\pi(1-\theta)/(1+\theta)}$ identically and equals the real positive-base expression
  `thresholdHypergeomBound θ`.
