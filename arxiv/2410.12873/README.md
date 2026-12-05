# Exact Travelling Wave Solutions of a KPP Equation

Formalization in Lean 4 of Eugene Kogan, *"The exact travelling wave solutions of a KPP equation"*.

## Formalization Notes

The following minor typographical and algebraic discrepancies appear in the compiled source `main.tex` (`arXiv:2410.12873v1`). Each nontrivial discrepancy is documented by a compiling counterexample and its amended formulation in the Lean 4 modules.

1. **Section 3, Eq. (29), line 270 — Derivative order typo on the damping term**:
   - **Source statement**: Writes $u_{\xi\xi} + c u_{\xi\xi} + F'(0) u = 0$ for the linearization of $u_{\xi\xi} + c u_\xi = -F(u)$ near $u = 0$.
   - **Resolution**: Corrected to $u_{\xi\xi} + c u_\xi + F'(0) u = 0$, matching the characteristic equation $s^2 + c s + F'(0) = 0$ in Eq. (35) (`overdampedTail_ode`, `criticallyDampedTail_ode`, `underdampedTail_ode` in `BoundaryAsymptotics.lean`).

2. **Section 3, Eqs. (32)–(33), lines 286–293 — Sign discrepancy in the characteristic roots at $\xi \to -\infty$**:
   - **Source statement**: For $v_{\xi\xi} + c v_\xi - |F'(1)| v = 0$ (Eq. (30)), writes the characteristic equation $s^2 - c s - |F'(1)| = 0$ (Eq. (32)) and roots $s_{1,2} = \frac{c \pm \sqrt{c^2 + 4|F'(1)|}}{2}$ (Eq. (33)).
   - **Counterexample**: `Papers.arxiv_2410_12873.leftPaperRoot_counterexample` (`BoundaryAsymptotics.lean`). For $n = 1$, $a = 1$, $c = 3/\sqrt{2}$, and $|F'(1)| = 2$, the unamended formula gives $s_1 = 4/\sqrt{2}$, whereas $p_0'(1) = 1/\sqrt{2}$.
   - **Resolution**: Using the true characteristic equation $s^2 + c s - |F'(1)| = 0$ yields $s_{1,2} = \frac{-c \pm \sqrt{c^2 + 4|F'(1)|}}{2}$ (`leftRootPos`, `leftRootNeg`, `leftRootPos_charEq`, `leftRootNeg_charEq`), which matches $p_0'(1) = n / \sqrt{n + 1}$ identically (`exactAbelPhase_deriv_one_eq_leftRootPos`).

3. **Section 3, Eq. (39), line 330 — Missing square root in the underdamped oscillation frequency**:
   - **Source statement**: For $c^2 < 4 F'(0)$, writes $u = e^{-c\xi/2}[A \cos(\alpha \xi) + B \sin(\alpha \xi)]$ with $\alpha = [4 F'(0) - c^2] / 2$.
   - **Counterexample**: `Papers.arxiv_2410_12873.underdampedPaperFreq_counterexample` (`BoundaryAsymptotics.lean`). At $F'(0) = 1$, $c = 0$, $A = 1$, $B = 0$, $\alpha = 2$ gives $u(\xi) = \cos(2\xi)$, which fails $u''(0) + c u'(0) + F'(0) u(0) = 0$ ($-4 + 1 = -3 \neq 0$).
   - **Resolution**: Corrected to $\alpha = \sqrt{4 F'(0) - c^2} / 2$ (`underdampedFreq`, `underdampedTail_ode`).

4. **Appendix C, Eq. (61), line 533 — Consecutive vs. odd powers of $1/c$ in the large-speed series**:
   - **Source statement**: Writes the large-speed expansion of $p p_u + c p = -F(u)$ as $p(u) = \sum_{k=1} c^{-k} p^{(k)}(u)$ with $p^{(1)} = -F(u)$ and $p^{(k)} = -\sum_{m=1}^{k-1} p^{(m)} p^{(k-m)}_u$.
   - **Counterexample**: `Papers.arxiv_2410_12873.largeSpeed_paper_exponent_counterexample` (`PerturbationTheory.lean`). For $N = 2$, $F(u) = u(1 - u)$, $u = 1/4$, and $c = 10$, the consecutive-power expansion leaves an uncanceled $O(1/c)$ term and nonzero residual $159 / 160000$.
   - **Resolution**: Because $p^{(m)} p^{(j)}_u$ pairs terms of orders $c^{-(2m-1)}$ and $c^{-(2j-1)}$ to produce order $c^{-(2(m+j)-2)}$, the expansion proceeds in odd powers $p_N(u) = \sum_{k=1}^N c^{-(2k-1)} p^{(k)}(u)$ (`largeSpeedTrunc`, `largeSpeedTrunc_abel_residual`).

5. **Appendix D, Eq. (72), line 603 — Missing factors of $\sqrt{2}$ in the near-critical linearization**:
   - **Source statement**: Substituting $p(u) = p_0(u) + \frac{\delta c}{\sqrt{2}} p_1(u)$ (Eq. (71)) with $p_0(u) = \frac{1}{\sqrt{2}} u(u - 1)$ into $p p_u + (c_0 + \delta c) p = u(u - 1)(u + a)$ yields at order $O(\delta c)$ the equation $u(u - 1) p_{1,u} + (2 u - 1 + \sqrt{2} c_0) p_1 + \sqrt{2} u(u - 1) = 0$, whereas Eq. (72) omits the two factors of $\sqrt{2}$ and writes $u(u - 1) p_{1,u} + (2 u - 1 + c_0) p_1 + u(u - 1) = 0$.
   - **Counterexample**: `Papers.arxiv_2410_12873.nearCritical_paper_ode_counterexample` (`NearCriticalPerturbation.lean`), evaluating both linearized operators at $a = 1$, $c_0 = 1/\sqrt{2} + \sqrt{2}$, $u = 1/2$, $p_1(1/2) = 1$, $p_1'(1/2) = 0$.
   - **Resolution**: Both the exact $O(\delta c)$ expansion with the $\sqrt{2}$ factors (`nearCritical_linearization_identity`) and the exact integrating-factor solution and boundary asymptotics of Eq. (72) as written (`nearCriticalSol`, `hasDerivAt_nearCriticalSol`, `tendsto_nearCriticalSol_div_one_sub`, `tendsto_nearCriticalSol_div_self_of_two_lt`, `tendsto_nearCriticalSol_div_rpow_of_lt_two`) are proved in `NearCriticalPerturbation.lean`.

## Source & Attribution

- **Title**: *The exact travelling wave solutions of a KPP equation*
- **Author(s)**: Eugene Kogan
- **Copyright**: Copyright © 2024 Eugene Kogan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12873 (`arXiv:2410.12873v1`); DOI: https://doi.org/10.3390/sym1010000; Symmetry 16, 1621 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, derivations, exact solutions, boundary asymptotics, and perturbation expansions in `arXiv:2410.12873v1` (Sections 1–3 and Appendices A–D) are formalized in `Papers/arxiv_2410_12873/` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without additional axioms.

Where the source paper contains minor algebraic or typographical slips in intermediate formulas (specifically in Eqs. (33), (39), (61), and (72) of `arXiv:2410.12873v1`), both compiling counterexamples to the unamended expressions and proofs of the corrected statements are included; see `## Formalization Notes`. Heuristic remarks in Section 3 concerning the global single-/double-valuedness of $p(u)$ and front speed selection are noted as open discussion in the paper rather than formal theorems.

## Module Structure

- [`Papers/arxiv_2410_12873.lean`](Papers/arxiv_2410_12873/): root module re-exporting all submodules below.
- [`Papers/arxiv_2410_12873/ReductionAndFactorization.lean`](Papers/arxiv_2410_12873/ReductionAndFactorization.lean) (Sections 1 & 2):
  - Nondimensionalization of the dimensional Fisher PDE $u_t - \nu u_{xx} = k u (1 - u/\kappa)$ to $u^*_{t^*} - u^*_{x^* x^*} = u^*(1 - u^*)$ (`dimensionalFisher_pde_iff`).
  - Traveling-wave ODE reduction $u_{\xi\xi} + c u_\xi = -F(u)$ (`kpp_isGlobalClassicalSolution_of_ode`), Newtonian mechanical potential $U(u) = \int_0^u F(s)\,ds$, frictional energy dissipation rate $-c u_\xi^2$ (`deriv_kppMechanicalEnergy`), and equilibrium concavity/convexity (`kppMechanicalPotential_equilibria`).
  - Bidirectional phase-space exclusion of $\xi$ via $p(u) = u_\xi$ reducing the second-order ODE to the Abel equation of the second kind $p p_u + c p = -F(u)$ (`abel_ode_iff_of_phase_relation`, `travelingWave_ode_of_abel_ode`), general factorization $p(u) = P\Phi(u)$ (`abel_general_factorization`), and constant-damping factorization (`abel_factorization_linear_combo`).
  - Exact analytical traveling waves $u(\xi) = (\exp(n P \xi) + 1)^{-1/n}$ with slope $P = 1/\sqrt{n+1}$ and speed $c_0 = P + a/P$ for $F(u) = u(1 - u^n)(u^n + a)$ (`genKppPhase_abel_ode`, `genKppWave_ode`, `isGlobalClassicalSolution_genKppWave`, `isFisherKPP_genKppReaction`, `isTravelingFront_genKppWave`), specializing at $n = 1/2, a = 1$ to the Ablowitz–Zeppetella Fisher wave with $c = 5/\sqrt{6}$ (`genKppWave_fisher`, `genKppWaveSpeed_fisher`).
- [`Papers/arxiv_2410_12873/BoundaryAsymptotics.lean`](Papers/arxiv_2410_12873/BoundaryAsymptotics.lean) (Section 3):
  - Linearized tail ODEs as $\xi \to +\infty$ (`overdampedTail_ode`, `criticallyDampedTail_ode`, `underdampedTail_ode`), decay as $\xi \to +\infty$, oscillatory sign changes for $c^2 < 4 F'(0)$ (`underdampedTail_sign_change`), and as $\xi \to -\infty$ (`leftLinearTail_ode`, `leftLinearTail_tendsto_atBot_iff`).
  - Asymptotic Abel boundary conditions near $u = 1$ and $u = 0$ (`abelNearOne_linear_iff`, `abelNearZero_linear_iff`) and slope matching for the exact phase profile $p_0(u)$ (`exactAbelPhase_deriv_one_eq_leftRootPos`, `abelNearZero_exact_roots`, `exactAbelPhase_derivWithin_zero`).
- [`Papers/arxiv_2410_12873/DuffingVanDerPolAndBurgersHuxley.lean`](Papers/arxiv_2410_12873/DuffingVanDerPolAndBurgersHuxley.lean) (Appendices A & B):
  - Generalized Duffing–Van der Pol phase-plane reduction under $a b = 1$ (`duffingFirstOrder_of_mul_eq_one`, `duffingSecondOrder_of_hasDerivAt`), quadrature (`duffing_quadrature`), and Kudryashov's exact trajectory $X(t) = \sqrt{g} / \sqrt{1 - e^{-2\beta g t / 3}}$ (`kudryashovSol_second_order_ode`, `tendsto_kudryashovSol_atTop`).
  - Exact traveling-wave solutions of the generalized Burgers–Huxley PDE $u_t - \lambda u^n u_x - u_{xx} = u(1 - u^n)(u^n + a)$ (`bhPhase_abel_ode`, `bhWave_second_order_ode`, `bhWave_burgersHuxley_pde`) and the $a = 0$ generalized Huxley PDE (`bhWave_huxley_pde`).
- [`Papers/arxiv_2410_12873/PerturbationTheory.lean`](Papers/arxiv_2410_12873/PerturbationTheory.lean) (Appendix C):
  - Recursive large-speed coefficient hierarchy $p^{(k)}$ (`largeSpeedCoeff`), $N$-term series residual identity (`largeSpeedTrunc_abel_residual`), implicit quadrature derivative (`hasDerivAt_largeSpeedQuadrature`), and $O(1/c^2)$ asymptotic residual of the two-term Fisher wave profile (`fisherPerturbSol_implicit_asymptotic`).
- [`Papers/arxiv_2410_12873/NearCriticalPerturbation.lean`](Papers/arxiv_2410_12873/NearCriticalPerturbation.lean) (Appendix D):
  - Exact $O(\delta c)$ linearization around $p_0(u) = \frac{1}{\sqrt{2}} u(u - 1)$ (`nearCritical_linearization_identity`), integrating-factor solution $p_1(u)$ (`hasDerivAt_nearCriticalSol`), and boundary asymptotics as $u \to 1^-$ (`tendsto_nearCriticalSol_div_one_sub`) and as $u \to 0^+$ for $c_0 > 2$ (`tendsto_nearCriticalSol_div_self_of_two_lt`) and $0 < c_0 < 2$ (`tendsto_nearCriticalSol_div_rpow_of_lt_two`).
