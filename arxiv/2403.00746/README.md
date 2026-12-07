# A time-stepping deep gradient flow method for option pricing in (rough) diffusion models

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Antonis Papapantoleon and Jasper Rou, *A time-stepping deep gradient flow
method for option pricing in (rough) diffusion models* (`arXiv:2403.00746v2`).

## Formalization Notes

- **Implicit regularity, integrability, and positivity hypotheses in Lemma 3.2 (`lem_var-form`)**:
  In Section 3.2 (`main.tex`), Lemma 3.2 is stated without explicitly listing the domain
  topology, coefficient/solution regularity, integrability, or step-size positivity assumptions,
  and its proof considers smooth perturbations `v` vanishing on `∂Ω`. In
  `VariationalFormulation.lean`, `lemma_variational_formulation` (and
  `lemma_variational_uniqueness`) make these hypotheses explicit: an open spatial domain
  (`IsOpen Ω`), `ContDiff ℝ 1` regularity for `A` and `U_prev`, `ContDiff ℝ 2` regularity for
  `U_curr`, `ContinuousOn b Ω`, finite baseline energy (`HasFiniteEnergy A b r U_prev Ω U_curr`),
  `0 < h` and `0 < 1 + r * h` (required for positivity of `(i^k)''`), and smooth compactly
  supported perturbations `v ∈ C_c^∞(Ω)` (`ContDiff ℝ ∞ v`, `HasCompactSupport v`,
  `tsupport v ⊆ Ω`).
- **Time step size in Section 3.1 (`sec:time`)**: In Section 3.1 (`main.tex`), dividing `(0, T]`
  into `N` equally spaced subintervals `(t_{k-1}, t_k]` is written with `h = t_k - t_{k-1} = 1/N`
  (omitting the factor `T`, which equals `1.0` in the Section 5 experiments). In
  `VariationalFormulation.lean`, this is formalized as `timeStepSize T N = T / N`, so that
  `timeGridPoint T N N = T` for `N ≠ 0`.

## Source & Attribution

- **Title**: *A time-stepping deep gradient flow method for option pricing in (rough) diffusion models*
- **Author(s)**: Antonis Papapantoleon, Jasper Rou
- **Copyright**: Copyright © 2025 Antonis Papapantoleon, Jasper Rou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00746 (`arXiv:2403.00746v2`); arXiv q-fin.CP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All formalized mathematical definitions, derivations, and theorems are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); empirical GPU runtime
tables and error plots in Section 6 are outside formal proof scope:

1. **Problem Formulation & Divergence-Form Splitting (Section 2, `sec:problem`)**:
   - Coordinate partial derivatives, gradient $\nabla u$, second partial derivatives
     $\partial^2 u / (\partial x_i \partial x_j)$, divergence $\nabla \cdot F$, and the initial-value
     option pricing PDE $u_t + \mathcal{A} u + r u = 0$, $u(0, x) = \Psi(x)$ (`eq:non_linear_pde`).
   - Exact product-rule equivalence (`generator_eq_div_form`) rewriting the non-divergence
     generator $\mathcal{A} u = -\sum_{i,j} a^{ij} \partial^2 u / (\partial x_i \partial x_j) +
     \sum_i \beta^i \partial u / \partial x_i$ (`eq:generator`) into divergence form
     $\mathcal{A} u = -\nabla \cdot (A \nabla u) + \mathbf{b} \cdot \nabla u$ (`eq:operator_form`)
     with modified drift $b^i = \beta^i + \sum_j \partial a^{ij} / \partial x_j$ (`eq:coefficients`)
     for symmetric $C^1$ diffusion matrices $A$ and $C^2$ functions $u$.
2. **Time Discretization, Variational Equivalence & TDGF Algorithm (Section 3, `sec:TDGF`)**:
   - Uniform time stepping $t_k = k h$ with $h = T/N$ and the semi-implicit backward-Euler
     discretization (`eq:discretization`, `eq:discretization2`) treating the convection term
     $F(u) = \mathbf{b} \cdot \nabla u$ explicitly (`SolvesTimeStepPDE`, `TimeSteppingScheme`).
   - Divergence-form integration by parts (`integration_by_parts_symmetric`), exact quadratic
     perturbation identity (`energyFunctional_perturbation_eq`), **Lemma 3.2 (`lem_var-form`,
     `lemma_variational_formulation`)** proving equivalence between solving the time-discretized
     PDE on an open domain $\Omega$ and minimizing the energy functional $I^k(u)$ over smooth
     compactly supported perturbations in $\Omega$ when $A$ is symmetric and positive
     semi-definite, $h > 0$, and $1 + r h > 0$, plus strict minimizer uniqueness
     (`lemma_variational_uniqueness`).
   - Equivalence of the continuous loss $L^k(u)$ and energy functional $I^k(u)$, the Monte Carlo
     empirical cost functional $L^k(\theta; \mathbf{x})$ (`empiricalCost`), and the iterative
     Time Deep Gradient Flow algorithm (`tdgfAlgorithm`, Algorithm 1 `alg:time_DNM`).
3. **Diffusion & Rough-Volatility Lift Models (Section 4, `sec:examples`)**:
   - **Black–Scholes model (`sec:BS`, $n = 0$)**: Divergence-form splitting with $a(x) = \frac{1}{2}
     \sigma^2 x^2$ and $b(x) = (\sigma^2 - r) x$, plus symmetry and positive semi-definiteness of
     the diffusion matrix.
   - **Heston model (`sec:heston`, $n = 1$)**: Divergence-form splitting on $(x, v) \in \mathbb{R}^2$
     with $a^{00} = \frac{1}{2} x^2 v$, $a^{01} = a^{10} = \frac{1}{2} \rho \eta x v$,
     $a^{11} = \frac{1}{2} \eta^2 v$, $b^0 = (-r + v + \frac{1}{2} \rho \eta) x$, and
     $b^1 = \lambda(v - \kappa) + \frac{1}{2} \eta^2 + \frac{1}{2} \rho \eta v$, plus symmetry and
     positive semi-definiteness for $v \ge 0$ and $|\rho| \le 1$.
   - **Lifted Heston model (`sec:lifted_Heston`, general $n$)**: Mean curve $g^n(t)$ and closed-form
     integral evaluation for $\gamma_i^n \neq 0$, time-reversed aggregate variance
     $\tilde{V}_\tau^n(x)$, $(n + 1)$-dimensional divergence-form splitting (`eq:Vni`, `eq:Vn`), and
     symmetry and positive semi-definiteness for $\tilde{V}_\tau^n(x) \ge 0$ and $|\rho| \le 1$.
4. **DGM Architecture, Qualitative Bounds & Analytical Reference (Sections 5–6)**:
   - Recurrent-gated Deep Galerkin Method (DGM) network architecture (`DGMParams`, `dgmLayerStep`,
     `dgmHiddenState`, `dgmCallOutput`), proof that the softplus readout strictly preserves the
     European call lower no-arbitrage bound $(x - K e^{-r t})^+$ (`dgmCallOutput_gt_noArbitrageBound`),
     large-moneyness linear extrapolation $u(x_p + y) = u(x_p) + y$ (`asymptoticLinearExtrap`), and
     lifted Heston variance sampling half-width $V_i^{\mathrm{high}}$ (`liftedHestonVarianceHigh`).
   - Analytical Black–Scholes European call option formula $x \Phi(d_1) - K e^{-r \tau} \Phi(d_2)$
     (`bsExactCallPrice`), its lower no-arbitrage bound via put–call parity
     (`bsExactCallPrice_ge_noArbitrageBound`), and PDE satisfaction (`bsExactCallPrice_solves_pde`).

## Section-to-Module Map

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2 (`sec:problem`, `eq:non_linear_pde`–`eq:coefficients`) | [`DivergenceOperator.lean`](Papers/arxiv_2403_00746/DivergenceOperator.lean) | `partialDeriv`, `grad`, `secondPartialDeriv`, `divergence`, `nonDivGenerator`, `divGenerator`, `modifiedDrift`, `OptionPricingPDE`, `generator_eq_div_form` |
| Section 3 (`sec:TDGF`, Lemma 3.2 `lem_var-form`, Algorithm 1 `alg:time_DNM`) | [`VariationalFormulation.lean`](Papers/arxiv_2403_00746/VariationalFormulation.lean) | `SolvesTimeStepPDE`, `TimeSteppingScheme`, `energyFunctional`, `integration_by_parts_symmetric`, `energyFunctional_perturbation_eq`, `lemma_variational_formulation`, `lemma_variational_uniqueness`, `continuousCost`, `empiricalCost`, `tdgfAlgorithm` |
| Section 4 (`sec:examples`: Black–Scholes, Heston, Lifted Heston) | [`DiffusionModels.lean`](Papers/arxiv_2403_00746/DiffusionModels.lean) | `bsDiffusionMatrix`, `bsModifiedDrift`, `bs_generator_eq_div_form`, `bs_diffusionMatrix_posSemidef`, `hestonDiffusionMatrix`, `hestonModifiedDrift`, `heston_generator_eq_div_form`, `heston_diffusionMatrix_posSemidef`, `liftedHestonMeanVariance`, `liftedHestonDiffusionMatrix`, `liftedHestonModifiedDrift`, `liftedHeston_generator_eq_div_form`, `liftedHeston_diffusionMatrix_posSemidef` |
| Sections 5–6 (`sec:implementation_details`, `sec:results` analytical BS) | [`NeuralArchitecture.lean`](Papers/arxiv_2403_00746/NeuralArchitecture.lean) | `DGMParams`, `dgmLayerStep`, `dgmHiddenState`, `callPayoffLowerBound`, `dgmCallOutput`, `dgmCallOutput_gt_noArbitrageBound`, `asymptoticLinearExtrap`, `liftedHestonVarianceHigh`, `bsExactCallPrice`, `bsExactCallPrice_ge_noArbitrageBound`, `bsExactCallPrice_solves_pde` |
