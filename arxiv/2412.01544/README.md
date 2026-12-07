# Steady States of the Spherically Symmetric Vlasov-Poisson System as Fixed Points of a Mass-Preserving Algorithm

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2412.01544v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms and zero conditional or conjecture hypotheses.

## Formalization Notes

The notes below record two minor statement discrepancies encountered while formalizing Håkan Andréasson, Markus Kunze, and Gerhard Rein, *"Steady states of the spherically symmetric Vlasov-Poisson system as fixed points of a mass-preserving algorithm"* (`arXiv:2412.01544v1`, `main.tex`), under standard Lean axioms, together with their compiling counterexamples and repairs.

### 1. Section 2 (`main.tex`, lines 188–193) — Prefactor in the Steady-State Formula

- **Compiled source text (`arXiv:2412.01544v1`, Section 2, lines 177–193)**:
  For a target mass $M > 0$ and spatial density $\rho$, the induced density is $\tilde{\rho}(x) = \int \Phi(\frac{1}{2}\lvert v\rvert^2 + U_\rho(x), L)\,dv$, the normalizing amplitude is defined on line 177 as
  $$A(\tilde{\rho}) = M \left(\int \tilde{\rho}(x)\,dx\right)^{-1},$$
  and the mass-preserving map on lines 184–186 is $T(\rho) = A(\tilde{\rho})\,\tilde{\rho}$. On lines 189–193, for a fixed point $\rho^*$ of $T$, the preprint writes
  $$\rho^* = A(\rho^*)^{-1} \int \Phi\left(\frac{1}{2}\lvert v\rvert^2 + U_{\rho^*}, L\right) dv, \qquad f^* = A(\rho^*)^{-1} \Phi(E, L).$$
- **Mathematical note**:
  Since $\int \rho^*(x)\,dx = M$, one has $A(\rho^*) = M \cdot M^{-1} = 1$, whereas the fixed-point equation $T(\rho^*) = \rho^*$ expands to $\rho^* = A(\tilde{\rho}^*)\,\tilde{\rho}^*$. Thus the constant prefactor multiplying $\Phi(E, L)$ in $f^*$ is $A(\tilde{\rho}^*)$ rather than $A(\rho^*)^{-1}$ (or $A(\tilde{\rho}^*)^{-1}$). Note that Section 3 (line 258) writes $A(\tilde{\rho}) = (\int \tilde{\rho}\,dx)^{-1}$ and multiplies $\tilde{\rho}$ by $A(\tilde{\rho})$ without taking an inverse.
- **Compiling counterexample**:
  `Papers.arxiv_2412_01544.exists_section2_prefactor_counterexample` (in `Papers/arxiv-2412.01544/MainTheorem.lean`, specializing `Papers.arxiv_2412_01544.section2_prefactor_counterexample` in `Papers/arxiv-2412.01544/Defs.lean`) constructs an actual continuous, nonnegative, spherically symmetric, compactly supported density $\rho$ of unit mass $M = 1$ on $\mathbb{R}^3$ and a nonnegative ansatz $\Phi$ such that $\rho$ is a pointwise fixed point of `massPreservingOpGen 1 Φ sphericalAngMomSq`, $(A(\tilde{\rho})\Phi(E, L), \rho, U_\rho)$ is a Vlasov-Poisson steady state of mass $1$, and yet neither $A(\rho)^{-1}\tilde{\rho}$ nor $A(\tilde{\rho})^{-1}\tilde{\rho}$ equals $\rho$.
- **Formalization**:
  `Papers.arxiv_2412_01544.isVlasovPoissonSteadyState_of_fixedPt` and `Papers.arxiv_2412_01544.exists_polytropic_vlasovPoissonSteadyState` define $f^*(x, v) = A(\tilde{\rho}^*)\,\Phi(E(x, v), L(x, v))$ using `amplitudeGen M (inducedDensityGen Φ L (gravPotential ρ*))`.

### 2. Section 5, Lemma 5.1 (`main.tex`, lines 411–413) — Upper Exponent Bound $p < \frac{3}{k + 3/2}$

- **Compiled source text (`arXiv:2412.01544v1`, Section 3, line 228 & Section 5, lines 411–422)**:
  Section 3 (lines 221–228) introduces the domain $D \subset L^p(B)$ under the standing condition $p > 3/2$. Lemma 5.1 (lines 411–413) states:
  > *Let $-1 < k < 1/2$. Then the range $T(D) \subset L^p(B)$ is bounded.*

  In the proof of Lemma 5.1 (lines 418–422), the $L^p(B)$ norm is estimated via $\lVert\tilde{\rho}\rVert_p^p \le C \int_0^1 r^{2 - p(k + 3/2)}\,dr < \infty$ explicitly *"provided $p < \frac{3}{k + 3/2}$"*, noting that compatibility with $p > 3/2$ restricts $k$ to $-1 < k < 1/2$.
- **Mathematical note**:
  For a given $-1 < k < 1/2$ and an arbitrary exponent $p > 3/2$ that violates $p < \frac{3}{k + 3/2}$, the range $T(D)$ need not be bounded in $L^p(B)$. For example, when $k = 0 \in (-1, 1/2)$ and $p = 2 > 3/2$, one has $p = \frac{3}{0 + 3/2} = 2$; concentrating unit-mass step densities $\rho_\varepsilon \in D \subset L^2(B)$ on small balls $B_\varepsilon(0)$ yields $U_{\rho_\varepsilon}(x) = -1/\lVert x\rVert$ for $\lVert x\rVert \ge \varepsilon$, so $T(\rho_\varepsilon)(x) \gtrsim \lVert x\rVert^{-3/2}$ on $\{\varepsilon < \lVert x\rVert < 1/2\}$ and $\lVert T(\rho_\varepsilon)\rVert_{L^2(B)}^2 \gtrsim \log(1/(2\varepsilon)) \to \infty$ as $\varepsilon \to 0^+$.
- **Compiling counterexample**:
  `Papers.arxiv_2412_01544.not_isBounded_image_polytropicOperator_zero_two` (in `Papers/arxiv-2412.01544/AmplitudeAndOperator.lean`) proves unconditionally that `polytropicOperator hp hk '' polytropeSpace 2` is unbounded in $L^2(B)$ for $k = 0$ and $p = 2$.
- **Formalized repair (with Theorem 5.2 preserved for all $p > 3/2$)**:
  `Papers.arxiv_2412_01544.isBounded_image_polytropicOperator` includes the proof's condition `p < ENNReal.ofReal (3 / (k + 3 / 2))`. Because every fixed point in $D_{p_0}$ for $p_0 = \frac{1}{2}(\frac{3}{2} + \frac{3}{k + 3/2}) \in (\frac{3}{2}, \frac{3}{k + 3/2})$ admits a continuous bounded representative on $\overline{B}$, **Theorem 5.2** (`Papers.arxiv_2412_01544.exists_fixedPt_polytropicOperator`, and in particular `exists_fixedPt_polytropicOperator_zero_two` at $k = 0, p = 2$) holds as stated for **all** $-1 < k < 1/2$ and **all** $p > 3/2$ without requiring an upper bound on $p$.

## Source & Attribution

- **Title**: *Steady states of the spherically symmetric Vlasov-Poisson system as fixed points of a mass-preserving algorithm*
- **Author(s)**: Håkan Andréasson, Markus Kunze, Gerhard Rein
- **Copyright**: Copyright © 2024 Håkan Andréasson, Markus Kunze, Gerhard Rein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.01544 (`arXiv:2412.01544v1`); *Nonlinear Anal. Real World Appl.* 88 (2026), 104467.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2412.01544v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, intermediate estimate, lemma, and main theorem in Sections 2–5 of `arXiv:2412.01544v1` is formalized inside `namespace Papers.arxiv_2412_01544` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (General mass-preserving fixed-point framework)**: particle energy $E(x, v) = \frac{1}{2}\lvert v\rvert^2 + U(x)$, spherical and axial angular momentum invariants $\lvert x \times v\rvert^2$ and $x_1 v_2 - x_2 v_1$, Newtonian gravitational potential $U_\rho(x) = -\int_{\mathbb{R}^3} \rho(y)/\lvert x - y\rvert\,dy$, induced spatial density $\tilde{\rho}$, mass-normalizing amplitude $A(\tilde{\rho}) = M (\int \tilde{\rho}\,dx)^{-1}$, fixed-point operator $T(\rho) = A(\tilde{\rho})\,\tilde{\rho}$, distributional and classical stationary Vlasov-Poisson steady-state predicates (`IsDistributionalVlasovSol`, `IsVlasovPoissonSteadyState`, `IsClassicalVlasovPoissonSteadyState`), and the implication from fixed points of $T$ to Vlasov-Poisson steady states (`isVlasovPoissonSteadyState_of_fixedPt`, using the prefactor $A(\tilde{\rho}^*)$; see `## Formalization Notes`).
- **Section 3 (Spherically symmetric polytropic operator $T : D \to D$)**: the polytropic ansatz $f(x, v) = (E_0 - E)_+^k$ (`k > -1`) with $M = 1, R = 1, E_0 = -1$; the nonempty, closed, convex domain $D \subset L^p(B)$ (`polytropeSpace p`, $p > 3/2$) of nonnegative, spherically symmetric, radially decreasing unit-mass densities on $B = B_1(0) \subset \mathbb{R}^3$; Newton's spherical shell formula for $U_\rho$, radial monotonicity, boundary value $U_\rho = -1$ on $\partial B$, exterior point-mass formula $U_\rho(x) = -1/\lvert x\rvert > -1$ for $\lvert x\rvert > 1$, distributional Poisson equation $\Delta U_\rho = 4\pi \rho$ and Dirichlet boundary-value uniqueness on $\overline{B}$; continuity and compactness of $\rho \mapsto U_\rho \in C(\overline{B})$ for $p > 3/2$ (proved directly via explicit fractional-kernel Hölder bounds and Arzelà–Ascoli); and the velocity integral $\tilde{\rho}(x) = c_k (-1 - U_\rho(x))_+^{k + 3/2}$ with $c_k = 4\pi\sqrt{2} \int_0^1 \eta^k \sqrt{1 - \eta}\,d\eta > 0$.
- **Section 4 (Lemma 4.1 — Uniform bound close to the center)**: existence of explicit constants $r_0 = \frac{1}{10} \in (0, 1]$ and $\delta = \frac{1}{198} > 0$ (`r₁ = 19/20`) such that $U_\rho(x) \le -1 - \delta$ for all $\rho \in D$ and $\lvert x\rvert \le r_0$ (`exists_potential_center_bound`).
- **Section 5 (Amplitude bounds, Lemma 5.1, and Theorem 5.2)**: radial derivative identity and bound $U_\rho'(r) = \frac{4\pi}{r^2} \int_0^r s^2 \rho(s)\,ds \le \frac{1}{r^2}$, pointwise lower bound $U_\rho(x) \ge -1/\lvert x\rvert$, uniform positive amplitude bounds $C_1 \le A(\tilde{\rho}) \le C_2$ for $-1 < k < 3/2$ (`exists_polytropicAmplitude_bounds`), continuity and compactness of $T : D \to D$, **Lemma 5.1** (`isBounded_image_polytropicOperator` under $-1 < k < 1/2$ and $3/2 < p < \frac{3}{k + 3/2}$; see `## Formalization Notes` for the $k = 0, p = 2$ counterexample), and **Theorem 5.2** (`exists_fixedPt_polytropicOperator_truncatedPolytropeSpace` via `TauCeti.schauderFixedPoint_closedConvex_continuousOn` on $D_r = D \cap \overline{B}_r(0)$, `exists_fixedPt_polytropicOperator` bootstrapping to all $p > 3/2$ without upper restriction on $p$, and `exists_polytropic_vlasovPoissonSteadyState` establishing a continuous radial density $\rho^*$, $C^2(\mathbb{R}^3)$ gravitational potential $U_{\rho^*}$ solving $\Delta U_{\rho^*} = 4\pi \rho^*$ classically with $U_{\rho^*}(x) \to 0$ as $\lvert x\rvert \to \infty$, and distributional stationary Vlasov solution $f^*$).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2412.01544/Defs.lean` | Positive-part real power `posPartRpow`, Section 2 Vlasov-Poisson definitions, `IsDistributionalVlasovSol`, `IsVlasovPoissonSteadyState`, `IsClassicalVlasovPoissonSteadyState`, `isVlasovPoissonSteadyState_of_fixedPt`, `section2_prefactor_counterexample`, `polytropicAnsatz`, and `polytropicConst`. |
| `Papers/arxiv-2412.01544/PolytropeSpace.lean` | 3D spherical polar integration, `IsRadiallyDecreasingOnUnitBall` (and null-set radial equivalence), and `polytropeSpace p` (`nonempty_polytropeSpace`, `convex_polytropeSpace`, `isClosed_polytropeSpace`, `polytropeSpace_mono`). |
| `Papers/arxiv-2412.01544/Potential.lean` | Zero extension `extendZeroLp`, Householder orthogonal invariance, Newton's shell theorem (`sphere_newtonianKernel_integral_eq`, `gravPotential_radial_formula`), radial monotonicity, exterior formula, and Poisson's equation (`integral_laplacian_mul_gravPotential_extendZeroLp`, `laplacian_gravPotential_of_contDiff`). |
| `Papers/arxiv-2412.01544/PotentialCompactness.lean` | Uniform $L^\infty$ and $C^{0,\alpha}$ bounds on `gravPotential (extendZeroLp ρ)` for $p > 3/2$, `potentialContinuousMap`, continuity, and Arzelà–Ascoli compactness (`isCompact_closure_potentialContinuousMap_image`). |
| `Papers/arxiv-2412.01544/VelocityAndCenterBound.lean` | Velocity integral `polytropicInducedDensity_eq_inducedDensityGen`, `polytropicInducedDensityMap` continuity, radial decrease and support of $\tilde{\rho}$, and Lemma 4.1 (`exists_potential_center_bound`). |
| `Papers/arxiv-2412.01544/AmplitudeAndOperator.lean` | Radial derivative bound, $U_\rho(x) \ge -1/\lvert x\rvert$, `polytropicAmplitude` bounds and continuity, `polytropicOperator` invariance, continuity, and compactness, Lemma 5.1 (`isBounded_image_polytropicOperator`), and `not_isBounded_image_polytropicOperator_zero_two`. |
| `Papers/arxiv-2412.01544/SteadyStateRegularity.lean` | Dirichlet BVP uniqueness (`eqOn_gravPotential_extendZeroLp_of_dirichlet_bvp`), global $C^2(\mathbb{R}^3)$ regularity and classical Poisson equation for continuous radial profiles, decay at infinity, and distributional Vlasov equation (`isDistributionalVlasovSol_polytropicAnsatz`). |
| `Papers/arxiv-2412.01544/MainTheorem.lean` | Truncated domain `truncatedPolytropeSpace`, Theorem 5.2 (`exists_fixedPt_polytropicOperator_truncatedPolytropeSpace`, `exists_fixedPt_polytropicOperator`, `exists_polytropic_vlasovPoissonSteadyState`), critical benchmark `exists_fixedPt_polytropicOperator_zero_two`, and `exists_section2_prefactor_counterexample`. |
| `Papers/arxiv-2412.01544.lean` | Top-level umbrella re-exporting all modules above. |
