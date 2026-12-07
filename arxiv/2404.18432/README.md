# Formalization of `arXiv:2404.18432v1`: Structure-Preserving Particle Methods for the Landau Collision Operator

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Structure-preserving particle methods for the Landau collision operator using the metriplectic framework*
- **Author(s)**: Sandra Jeyakumar, Michael Kraus, Matthew J. Hole, David Pfefferlé
- **Copyright**: Copyright © 2024 Sandra Jeyakumar, Michael Kraus, Matthew J. Hole, David Pfefferlé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18432 (`arXiv:2404.18432v1`); arXiv physics.plasm-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, identities,
conservation laws, and H-theorems in Sandra Jeyakumar, Michael Kraus, Matthew J. Hole, and David
Pfefferlé, *Structure-preserving particle methods for the Landau collision operator using the
metriplectic framework* (`arXiv:2404.18432v1`, `body.tex`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper derives a structure-preserving particle discretisation of the nonlinear Landau collision
operator by discretising its metriplectic bracket formulation rather than its strong PDE form:

1. **Abstract metriplectic framework and continuous Landau operator (Section 2)**:
   - General metriplectic evolution $\dot{\mathcal{A}} = \{\mathcal{A}, \mathcal{F}\} + (\mathcal{A}, \mathcal{F})$
     with free energy $\mathcal{F} = \mathcal{H} - \mathcal{S}$ (Section 2.1, Eq. 1),
     First Law ($\dot{\mathcal{H}} = 0$), Second Law / H-theorem ($\dot{\mathcal{S}} = -(\mathcal{S}, \mathcal{S}) \le 0$),
     and the Energy-Casimir equilibrium condition (Section 2.2, Eq. 4).
   - Landau collision tensor $U_{ij}(w) = |w|^{-3}(\delta_{ij} - w_i w_j / |w|^2)$ on $\mathbb{R}^d$
     (Section 2.3, Eq. 9), symmetry, kernel identity $U(w)w = 0$, positive semi-definiteness, and
     rescaled orthogonal projector idempotency $(|w|^3 U(w))^2 = |w|^3 U(w)$ for $w \neq 0$.
   - Continuous Boltzmann entropy $\mathcal{S}[f] = -\int f \log f\,dv$ (Section 2.4),
     continuous Landau metric bracket (Section 2.4), Casimir invariance of mass,
     momentum, and kinetic energy (Section 2.4), and characterization of
     positive Energy-Casimir equilibria as Maxwellians.
2. **Semi-discretisation via $L^2$ basis projection (Section 3)**:
   - Auxiliary spline/finite-element basis $\{\varphi_i\}_{i=1}^M$ on $\mathbb{R}^d$, symmetric
     positive semi-definite mass matrix $\mathbb{M}_{ij} = \int \varphi_i(v)\varphi_j(v)\,dv$,
     projected coefficients $f_i(V)$ (Section 3.1), weak $L^2$ projection
     property $\int f_s \varphi_j\,dv = \sum_\alpha w_\alpha \varphi_j(v_\alpha)$, and exact
     particle velocity gradients (Section 3.1).
   - Discrete Landau metric bracket $(A, B)_h$ (Section 3.2), symmetry,
     positive semi-definiteness for $w_\alpha \ge 0$, and momentum/energy Casimir invariance.
   - Discrete entropy $S_h(V) = -\int f_s \log f_s\,dv$ (Section 3.3), dual entropy
     coefficients $\mathbb{L}_k$ (Section 3.3), and rigorous Bochner differentiation under
     the integral sign proving $\partial S_h / \partial v_\alpha = -\sum_k w_\alpha \mathbb{L}_k \nabla \varphi_k(v_\alpha)$
     (Section 3.3).
   - Equivalence of the bracket, split, and gradient-form semi-discrete equations
     $\dot{v}_\gamma = -(v_\gamma, S_h)_h = \sum_\sigma \mathbb{G}_{\gamma\sigma} \partial S_h / \partial v_\sigma$
     (Section 3.4), symmetry and negative semi-definiteness of $\mathbb{G}(V)$ (Section 3.4),
     instantaneous and trajectory conservation of mass, momentum, and kinetic energy (Section 3.5),
     semi-discrete H-theorem $\dot{S}_h = -(S_h, S_h)_h \le 0$, and the discrete Energy-Casimir
     equilibrium condition (Section 3.6).
3. **Discrete-gradient time discretisation (Section 4)**:
   - Discrete-gradient update rule $(v_\gamma^{n+1} - v_\gamma^n)/\Delta t = \sum_\sigma \tilde{\mathbb{G}}_{\gamma\sigma}(v_n, v_{n+1}) \bar{\nabla}_\sigma S_h(v_n, v_{n+1})$
     (Section 4) with midpoint operator
     $\tilde{\mathbb{G}}(v_n, v_{n+1}) = \mathbb{G}((v_n + v_{n+1})/2)$ (Section 4).
   - Exact preservation of mass ($\Delta M = 0$), total momentum ($\Delta P = 0$), and total kinetic
     energy ($\Delta E = 0$, via the quadratic splitting identity in Section 4.1).
   - Discrete H-theorem $S_h(v_{n+1}) - S_h(v_n) \le 0$ for $\Delta t \ge 0$ and $w_\gamma > 0$
     (Section 4.2), including both a local-domain version on the positivity set
     $\{V \mid \forall i,\; 0 < f_i(V)\}$ and specialization to Gonzalez's midpoint discrete
     gradient (Section 4).

## Module Structure

- `Papers/arxiv_2404_18432/MetriplecticLandau.lean`: Abstract metriplectic framework, First and
  Second Laws, Energy-Casimir principle, Landau tensor $U(w)$, continuous entropy, mass/momentum/energy
  invariants, continuous Landau bracket, Casimirs, Maxwellian equilibrium characterization, and
  smooth-observable `MetriplecticBracketSystem` witnesses (Section 2).
- `Papers/arxiv_2404_18432/SemiDiscreteProjection.lean`: Basis mass matrix $\mathbb{M}$, weak
  $L^2$ projection, discrete Landau metric bracket $(A, B)_h$ with smooth collisionless observable
  algebra `CollisionlessSmoothObservable` and `MetriplecticBracketSystem` witness, discrete entropy
  $S_h$, and exact particle velocity gradients (Subsections 3.1–3.3).
- `Papers/arxiv_2404_18432/SemiDiscreteLandau.lean`: Semi-discrete equations of motion, block
  operator $\mathbb{G}(V)$, negative semi-definiteness, semi-discrete mass/momentum/energy
  conservation, H-theorem, discrete equilibrium, and smooth bump-function witness (Subsections 3.4–3.6).
- `Papers/arxiv_2404_18432/TimeDiscreteLandau.lean`: Discrete-gradient time-stepping scheme,
  midpoint operator $\tilde{\mathbb{G}}$ with diagonal consistency and collisionless continuity limit,
  exact momentum and energy conservation, local-domain and global discrete H-theorems, Gonzalez
  midpoint specialization, and two-particle collision witness (Section 4).

## Formalization Notes

- **Abstract metriplectic brackets (`MetriplecticBracketSystem`)**: Following Section 2.1,
  `MetriplecticBracketSystem R P` models a partially ordered commutative observable algebra `P` over
  a commutative ring `R` equipped with an antisymmetric bilinear Poisson bracket satisfying the
  Jacobi identity (`poisson_jacobi`) and Leibniz' rule (`poisson_leibniz`,
  `poisson_leibniz_right`) and a symmetric positive semi-definite bilinear metric bracket satisfying
  Leibniz' rule (`metric_leibniz`, `metric_leibniz_right`). Concrete `C^∞` observable-algebra
  instances are provided by `constMetriplecticBracketSystem` / `landauTwoParticleBracketSystem` /
  `landauJointMetriplecticWitness` on `SmoothObservable` and by `discreteLandauBracketSystem` on
  `CollisionlessSmoothObservable d N` (smooth on the open collisionless domain
  `collisionlessVelDomain d N = {V | ∀ α β, α ≠ β → V α ≠ V β}`, zero-extended outside so the
  algebraic axioms hold globally without evaluating the singular collision tensor at `V α = V β`).
- **Continuous Landau bracket and invariants (`continuousLandauBracket`)**: `continuousLandauBracket`
  takes velocity-gradient vector fields `dA, dB : (Fin d → ℝ) → (Fin d → ℝ)` directly rather than
  infinite-dimensional functional derivatives, avoiding ambient topological-vector-space machinery
  while faithfully proving symmetry, positive semi-definiteness, and Casimir vanishing against the
  explicit velocity gradients of the functional derivatives of `continuousMass`, `continuousMomentum`,
  and `continuousEnergy` (`continuousLandauBracket_grad_{mass,momentum,energy}_eq_zero`).
- **Midpoint collision operator consistency (`midpointBlockG`)**: Beyond algebraic diagonal
  consistency `midpointBlockG_diag` ($\tilde{\mathbb{G}}(v, v) = \mathbb{G}(v)$),
  `midpointBlockG_tendsto` proves $\tilde{\mathbb{G}}(v, v') \to \mathbb{G}(v)$ as $v' \to v$ at
  every collisionless velocity configuration $v \in \mathrm{collisionlessVelDomain}$.
- **Regularity domain of `discreteEntropy` and Gonzalez's midpoint discrete gradient**: For
  nontrivial compactly supported nonnegative basis functions $\varphi_i$, global $C^1$ regularity
  `ContDiff ℝ 1 (discreteEntropy φ w)` does not hold on all of $(\mathbb{R}^d)^N$, because
  projected basis coefficients vanish when particles lie outside the basis supports and
  $y \mapsto y \log y$ fails to be $C^1$ at $0$. Accordingly, `SemiDiscreteProjection.lean` and
  `TimeDiscreteLandau.lean` establish differentiability of `discreteEntropy φ w` on the open
  positivity domain `projectedPositivityDomain φ w = {V | ∀ i, 0 < projectedBasisCoeff φ w V i}`
  (`hasFDerivAt_discreteEntropy`, `differentiableOn_discreteEntropy_positivityDomain`), provide
  a local-domain discrete H-theorem (`timeDiscrete_entropy_mono_on_positivity`) for any local
  discrete gradient (`IsParticleDiscreteGradientOn`) on this positivity domain, and prove
  `timeDiscrete_gonzalez_entropy_mono` for Gonzalez's midpoint discrete gradient directly from its
  pointwise direction-exactness identity (`dotProduct_gonzalezParticleDiscreteGradient_sub`) without
  assuming global `ContDiff ℝ 1 (discreteEntropy φ w)`.
- **Entropy sign convention**: Following Sections 2.1 and 2.4 of the paper, the Boltzmann entropy is
  defined as $\mathcal{S}[f] = -\int f \log f\,dv$ with free energy $\mathcal{F} = \mathcal{H} - \mathcal{S}$,
  so entropy dissipates monotonically ($\dot{\mathcal{S}} = -(\mathcal{S}, \mathcal{S}) \le 0$ and
  $S_h(v_{n+1}) \le S_h(v_n)$).
