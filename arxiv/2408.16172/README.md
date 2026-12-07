# Deformations of Acid-Mediated Invasive Tumors in a Model with Allee Effect

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical results of **Paul Carter, Arjen Doelman, Peter van Heijster, Daniel Levy, Philip Maini, Erin Okey, and Paige Yeung**, *Deformations of acid-mediated invasive tumors in a model with Allee effect* (`arXiv:2408.16172`), in `namespace Papers.arxiv_2408_16172` under standard Lean axioms.

## Formalization Notes

The notes below record four mathematical statement discrepancies encountered while formalizing `arXiv:2408.16172` (*Deformations of acid-mediated invasive tumors in a model with Allee effect*, `main.tex`). Each item below is accompanied by a compiling counterexample on genuine model carriers satisfying all standing parameter inequalities ($0 < a < 1$, $0 < \kappa < 1$, $0 < \varepsilon < \kappa$, $0 < \rho$, $0 < \delta_3$, $0 \le \delta_2 < \delta_1$, positive steady-state discriminant, $0 < V^- < V^+ \le 1$, and positive diffusivity $1 + \kappa - U_0 > 0$) in `Papers/arxiv_2408_16172/Errata.lean`, together with its sharp amended statement.

---

### 1. Upper Bound on $\delta_2$ for Linear Stability of $P_3^+, P_4^+$ and $(V^+, 0) \in \mathcal{M}^+$

- **Compiled source location (`arXiv:2408.16172`)**:
  - `main.tex`, Section 1, lines 155–156 (asserting that for positive $V^\pm$, $P_3^+$ is linearly stable when $\delta_1 V^+ < 1$ and $P_4^+$ is linearly stable when $\delta_1 V^+ > 1$).
  - `main.tex`, Section 2.2, line 382 (asserting that the reduced slow system Eq. (2.6) on $\mathcal{M}^+$ admits a saddle equilibrium at $(V^+, 0)$).
  - `main.tex`, Appendix A, lines 1161–1165 (concluding from the trace/determinant conditions $G_v < 0$, $G_v + H_w < 0$, and $G_v H_w - G_w H_v > 0$ that $P_3^+$ is stable for $\delta_1 V^+ < 1$ and $P_4^+$ is stable for $\delta_1 V^+ > 1$).
- **Note**:
  Distinct positive steady-state roots $0 < V^- < V^+$ exist whenever $0 \le \delta_2 < \rho(1 - \sqrt{a})^2$. However, at $(V, W) = (V^+, V^+)$ one has
  $$G_v(U_0, V^+, V^+) = \sqrt{(\rho(1+a) - \delta_2)^2 - 4\rho^2 a} - \delta_2,$$
  so $G_v(U_0, V^+, V^+) < 0$ holds if and only if
  $$\delta_2 < \frac{\rho(1 - a)^2}{2(1 + a)},$$
  which is strictly smaller than $\rho(1 - \sqrt{a})^2$ for every $a \in (0, 1)$. When $\frac{\rho(1 - a)^2}{2(1 + a)} < \delta_2 < \rho(1 - \sqrt{a})^2$:
  1. $2 V^+ < 1 + a$, so $V^+$ lies on the middle critical-manifold branch $v^-(V^+) = V^+ < v^+(V^+)$ rather than $v^+$, and $(V^+, 0)$ is not an equilibrium of $p_\zeta = \delta_3(w - v^+(w))$ on $\mathcal{M}^+$.
  2. $G_v(U_0, V^+, V^+) > 0$, so for $0 < \delta_3 < G_v(U_0, V^+, V^+)$ the homogeneous ($\ell_1 = \ell_2 = 0$) $(V, W)$-block has positive trace $G_v - \delta_3 > 0$, rendering $P_3^+$ (with $\delta_1 V^+ < 1$) and $P_4^+$ (with $\delta_1 V^+ > 1$) linearly unstable.
- **Counterexamples & amended theorems**:
  - Counterexamples at $(a, \kappa, \delta_1, \delta_2, \delta_3, \rho, \varepsilon) = (1/100, 1/10, 5, 3/5, 1/100, 1, 1/1000)$ (malignant $P_4^+$) and $(1/100, 1/10, 2, 3/5, 1/100, 1, 1/1000)$ (benign $P_3^+$): `vPlusBranch_vEquilPlus_ne_of_gt_threshold`, `not_isHurwitzStable_P4Plus_counterexample`, and `not_isHurwitzStable_P3Plus_counterexample` in `Papers/arxiv_2408_16172/Errata.lean`.
  - Sharp repaired characterization and stability theorems: `delta2_lt_sqrt_steadyDisc_iff`, `delta2_le_sqrt_steadyDisc_iff`, `isHurwitzStable_P3Plus_of_benign`, and `isHurwitzStable_P4Plus_of_malignant` in `Papers/arxiv_2408_16172/Model.lean`, and `sharp_delta2_lt_fold_threshold` and `vPlusBranch_vEquilPlus_eq_iff` in `Papers/arxiv_2408_16172/ReducedAndSingularOrbits.lean`.

---

### 2. Factor of $\rho$ vs. $1/\rho$ in the Layer Front Speeds $c_1(w)$ and $c_0(w)$

- **Compiled source location (`arXiv:2408.16172`)**:
  - `main.tex`, Section 2.1, line 331 (display defining $c_1(w) := \sqrt{\frac{2(\kappa + \delta_1 w)}{\rho}}\bigl(\frac{v^+(w)}{2} - v^-(w)\bigr)$).
  - `main.tex`, Section 2.1, line 354 (display defining $c_0(w) := \sqrt{\frac{2(1 + \kappa)}{\rho}}\bigl(\frac{v^+(w)}{2} - v^-(w)\bigr)$).
- **Note**:
  For the Huxley cubic $D v'' - c v' + \rho v(v^+(w) - v)(v - v^-(w)) = 0$ (where $D = \kappa + \delta_1 w$ on $\{u = 1 - \delta_1 w\}$ and $D = 1 + \kappa$ on $\{u = 0\}$), the profile
  $$v(\xi; w) = \frac{v^+(w)}{2}\left(1 + \tanh\left(\frac{v^+(w)}{2}\sqrt{\frac{\rho}{2D}}\,\xi\right)\right)$$
  satisfies the planar $(v, q)$ layer ODE if and only if the wave speed is
  $$c(w) = \sqrt{2 \rho D}\left(\frac{v^+(w)}{2} - v^-(w)\right),$$
  with $\rho$ multiplying $2D$ in the numerator rather than dividing $2D$ inside the square root. Whenever $\rho \ne 1$ and $\frac{v^+(w)}{2} \ne v^-(w)$, the printed prefactor $\sqrt{2D/\rho}$ differs from $\sqrt{2\rho D}$ by a factor of $\rho$ and admits no companion profile $q$ solving the planar layer system. (For $\rho = 1$, used in several numerical examples in Section 4, the two expressions coincide.)
- **Counterexamples & amended theorems**:
  - Speed uniqueness and concrete counterexample at $(a, \kappa, \delta_1, \delta_2, \rho, w) = (1/4, 1/10, 1/2, 0, 2, 0)$: `planarVQODE_speed_unique`, `paperFastFrontSpeed_ne_fastFrontSpeed`, `not_satisfiesPlanarVQODE_paperFastFrontSpeed`, and `paperFastFrontSpeed_counterexample` in `Papers/arxiv_2408_16172/Errata.lean`.
  - Repaired layer-front speed and heteroclinic orbit theorems: `fastFrontSpeed`, `fastFront_satisfiesPlanarVQODE`, `fastFront1_satisfiesLayerODE`, and `fastFront0_satisfiesLayerODE` in `Papers/arxiv_2408_16172/TravelingWaveODE.lean`.

---

### 3. Sign and Coefficient Typos in Eq. (2.2) Equilibria, Remark 2.1, and the Layer Jacobian of Eq. (2.4)

- **Compiled source location (`arXiv:2408.16172`)**:
  - `main.tex`, Section 2, line 205 (fixed-point display below the 5D slow-fast system Eq. (2.2), distinct from the traveling-wave ODE Eq. (2.1), writing $p_3^\pm = (1 - \delta_1 V^\pm, V^\pm, c V^\pm, V^\pm, 0)$ and $p_4^\pm = (0, V^\pm, c V^\pm, V^\pm, 0)$).
  - `main.tex`, Section 2, Remark 2.1 (rescaled fast-front remark, distinct from Eq. (2.1) and the layer problem Eq. (2.4)), line 269 (rescaled $\nu = -1$ equation $\dot{q} = -\rho v(1 - v)(v - a) + \varepsilon^2 \delta_2 v w$).
  - `main.tex`, Section 2.1, lines 314 and 317 (layer Jacobian matrix $J$ of Eq. (2.4) with $(3,2)$ entry $\rho(3v^2 - 2av + a) + \delta_2 w$ and fold condition $\rho(3v^2 - 2av + a) + \delta_2 w = 0$).
- **Note**:
  1. In Eq. (2.2) (line 195), $v' = \varepsilon^\nu \frac{q + c v}{1 + \kappa - u}$ vanishes at $v = V^\pm$ if and only if $q = -c V^\pm$ (matching $q = -c v$ in Eq. (2.3) on lines 241–242); at $q = +c V^\pm$ with $c \ne 0$, $v' = \frac{2 \varepsilon^\nu c V^\pm}{1 + \kappa - u} \ne 0$.
  2. In Remark 2.1, setting $\nu = -1$ and $\bar{\xi} = \varepsilon \xi$ in $\varepsilon^\nu q_\xi = -\rho v(1 - v)(v - a) + \delta_2 v w$ gives $\dot{q} = -\rho v(1 - v)(v - a) + \delta_2 v w$ without an $\varepsilon^2$ factor on $\delta_2 v w$ (matching the reduced equation $c\dot{v} = \rho v(1 - v)(v - a) - \delta_2 v w$ on line 283).
  3. Expanding $-\rho v(1 - v)(v - a) + \delta_2 v w = \rho(v^3 - (1+a)v^2 + av) + \delta_2 v w$ in the layer problem Eq. (2.4) and differentiating with respect to $v$ yields $\rho(3v^2 - 2(1+a)v + a) + \delta_2 w$ rather than $\rho(3v^2 - 2av + a) + \delta_2 w$. Along the fold curve $w = \frac{\rho(1-a)^2}{4\delta_2}$, $v^+(w) = v^-(w) = \frac{1+a}{2}$, the true derivative vanishes while the printed polynomial evaluates to $\rho(1 + a) > 0$.
- **Counterexamples & amended theorems**:
  - Counterexamples on genuine standing parameters: `paperFastEqP3Plus_not_equilibrium`, `paperFastEqP4Plus_not_equilibrium`, `paperFastEq_counterexample`, `not_paperFastFrontRescaledODE_of_fastSlow`, `paperRemark21_counterexample`, `paperLayerJacobian_ne_fderiv`, `paperFoldPoly_ne_zero`, and `paperLayerJacobian_fold_counterexample` in `Papers/arxiv_2408_16172/Errata.lean`.
  - Amended definitions and theorems: `fastEqP3Plus`..`fastEqP4Minus`, `fastSlowVectorField_eq_zero_iff`, `SatisfiesFastFrontRescaled`, `satisfiesFastSlowSystem_negOne_iff_rescaled`, `layerJacobian`, `hasFDerivAt_layerVectorField`, and `layerVQBlock_saddle_plus` in `Papers/arxiv_2408_16172/TravelingWaveODE.lean`.

---

### 4. Wave-Speed Sign $c_* > 0$ in the Integral Representation of $\bar{u}_*(\xi)$

- **Compiled source location (`arXiv:2408.16172`)**:
  - `main.tex`, Section 3.2, lines 849, 940, and 948 (expressing the bounded solution of $c_* \bar{u}_{*,\xi} + F_u(u_*, w_*)\bar{u}_* + v_{*,\xi}\bar{v}_{*,\xi} = 0$ as $-\frac{1}{c_*}\int_\infty^\xi e^{-\frac{1}{c_*}(1 - 2u_* - \delta_1 w_*)(\xi - s)} v_{*,s}(s)\bar{v}_{*,s}(s)\,\mathrm{d}s = \frac{1}{c_*}\int_\xi^\infty e^{-\frac{1}{c_*}(1 - 2u_* - \delta_1 w_*)(\xi - s)} v_{*,s}(s)\bar{v}_{*,s}(s)\,\mathrm{d}s$).
- **Note**:
  Away from the transcritical curve $\delta_1 w_* = 1$, $F_u(u_*, w_*) = 1 - 2u_* - \delta_1 w_* = -|1 - \delta_1 w_*| < 0$. When $c_* > 0$, the homogeneous mode $e^{-(F_u / c_*)\xi}$ grows as $\xi \to +\infty$, so integrating over $[\xi, \infty)$ produces the unique bounded solution $\bar{u}_*(\xi)$. However, under a strong Allee effect ($a > 1/2$ when $\delta_2 = 0$, or more generally $\frac{v^+(w_*)}{2} < v^-(w_*)$), the bistable front speed satisfies $c_* < 0$. In that regime $-\frac{F_u(u_*, w_*)}{c_*} < 0$, and the printed integrand grows exponentially as $s \to +\infty$ and fails to be integrable on $(\xi, \infty)$ (for instance, at $(a, \kappa, \delta_1, \delta_2, \rho, w_*) = (3/5, 1/10, 1/2, 0, 1, 1/2)$, where $c_* = -\frac{\sqrt{7/10}}{10} < 0$ and the integrand dominates $C e^{5s}$ as $s \to +\infty$). For $c_* < 0$, the unique bounded solution is obtained instead by integrating over $(-\infty, \xi]$:
  $$\bar{u}_*(\xi) = -\frac{1}{c_*}\int_{-\infty}^\xi e^{-\frac{1}{c_*}(1 - 2u_* - \delta_1 w_*)(\xi - s)} v_{*,s}(s)\bar{v}_{*,s}(s)\,\mathrm{d}s.$$
  Integrating the ODE directly over $\mathbb{R}$ also shows that $\int_{\mathbb{R}} \bar{u}_*(\xi)\,\mathrm{d}\xi = -\frac{1}{F_u(u_*, w_*)}\int_{\mathbb{R}} v_{*,s}(s)\bar{v}_{*,s}(s)\,\mathrm{d}s$ holds uniformly for every $c_* \ne 0$.
- **Counterexamples & amended theorems**:
  - Divergence on $(\xi, \infty)$ and repaired $(-\infty, \xi]$ representation for $c_* < 0$: `erratum4_noGap_params_valid`, `not_integrableOn_paperUBarIntegrand_Ioi`, `integrableOn_paperUBarIntegrand_Iic`, `hasDerivAt_repairedUBar`, and `repairedUBar_satisfies_ode_and_bounded` in `Papers/arxiv_2408_16172/Errata.lean`.
  - Unified $c_* \ne 0$ definition, exponential decay, and exact $L^1(\mathbb{R})$ identity: `uBarStar`, `uBarStarGeneral`, `uBarStarGeneral_solves_adjointODE`, `uBarStarGeneral_le_exp_neg_abs`, and `integral_uBarStarGeneral` in `Papers/arxiv_2408_16172/FastAdjoint.lean`.

## Source & Attribution

- **Title**: *Deformations of acid-mediated invasive tumors in a model with Allee effect*
- **Author(s)**: Paul Carter, Arjen Doelman, Peter van Heijster, Daniel Levy, Philip Maini, Erin Okey, Paige Yeung
- **Copyright**: Copyright © 2024 Paul Carter, Arjen Doelman, Peter van Heijster, Daniel Levy, Philip Maini, Erin Okey, Paige Yeung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.16172 (`arXiv:2408.16172v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2408_16172/` compile without `sorry` and depend exclusively on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.

### Formalized Analytical Results

1. **Reaction-Diffusion PDE, Steady States, and Fourier Linear Stability (Section 1 & Appendix A, `Model.lean`)**:
   - Classical two-dimensional formulation `SatisfiesGGPDE` of the modified Gatenby–Gawlinski reaction-diffusion system with Allee effect on tumor cells and regularized cross-diffusion $\nabla \cdot ((1 + \kappa - U)\nabla V)$.
   - Exhaustive characterization (`const_satisfiesGGPDE_iff`, `eq_steadyState_iff`) of spatially homogeneous background states $P_1 = (0,0,0)$, $P_2 = (1,0,0)$, $P_3^\pm = (1 - \delta_1 V^\pm, V^\pm, V^\pm)$, and $P_4^\pm = (0, V^\pm, V^\pm)$.
   - Exact Routh–Hurwitz linear stability analysis across all Fourier wavenumbers $(\ell_1, \ell_2) \in \mathbb{R}^2$: uniform Hurwitz stability of the healthy state $P_2$ (`isHurwitzStable_P2`), instability of $P_1, P_3^-, P_4^-$ (`not_isHurwitzStable_P1`, `not_isHurwitzStable_P3Minus_zero`, `not_isHurwitzStable_P4Minus_zero`), instability of $P_3^+$ in the malignant regime and $P_4^+$ in the benign regime, and sharp Hurwitz stability of $P_3^+$ in the benign regime $\delta_1 V^+ < 1$ (`isHurwitzStable_P3Plus_of_benign`) and $P_4^+$ in the malignant regime $\delta_1 V^+ > 1$ (`isHurwitzStable_P4Plus_of_malignant`) under $\delta_2 \le \frac{\rho(1-a)^2}{2(1+a)}$.

2. **Traveling-Wave Reduction, Slow-Fast Geometry, and Layer Problem Fronts (Section 2 & Section 2.1, `TravelingWaveODE.lean`)**:
   - One-dimensional traveling-wave ODE (`SatisfiesTravelingWaveODE`, Eq. (2.1)) in $\xi = x + \varepsilon^\nu c \tau$, equivalence with `SatisfiesGGPDE` (`satisfiesGGPDE_travelingWave_iff`), equivalence with the 5-dimensional slow-fast ODE (`SatisfiesFastSlowSystem`, Eq. (2.2), `satisfiesTravelingWaveODE_iff_fastSlow`), and full equilibrium correspondence (`fastSlowVectorField_eq_zero_iff`).
   - Spatial rescaling $\bar{\xi} = \varepsilon \xi$ for fast fronts ($\nu = -1$) and exact $\varepsilon = 0$ reduction onto the critical manifold $\{v = -q/c\}$ (`satisfiesFastSlowSystem_negOne_iff_rescaled`, `satisfiesFastFrontRescaled_zero_iff_reduced`, Remark 2.1).
   - Layer problem ($\nu = 0, \varepsilon = 0$, Eq. (2.4)), critical manifold branches $\mathcal{M}_0^{0,\pm}$ and $\mathcal{M}_1^{0,\pm}$ (Eq. (2.3)), Fréchet derivative and $3 \times 3$ layer Jacobian (`hasFDerivAt_layerVectorField`, `layerJacobian`), saddle hyperbolicity of $\mathcal{M}_{0,1}^0$ and $\mathcal{M}_{0,1}^+$ away from the transcritical ($w = \delta_1^{-1}$) and fold ($w = \frac{\rho(1-a)^2}{4\delta_2}$) curves, and explicit Huxley $\tanh$ heteroclinic fronts $(v_1, q_1)$ and $(v_0, q_0)$ with speeds $c_1(w), c_0(w)$, asymptotic limits, and exponential derivative decay (`fastFront_satisfiesPlanarVQODE`, `fastFront1_satisfiesLayerODE`, `fastFront0_satisfiesLayerODE`).

3. **Reduced Slow Dynamics, Transverse Intersection $w_*$, and Singular Heteroclinic Orbits (Sections 2.2 & 2.3, `ReducedAndSingularOrbits.lean`)**:
   - Reduced slow-field ODEs on $\mathcal{M}^0$ (`SatisfiesReducedM0`, Eq. (2.5)) and $\mathcal{M}^+$ (`SatisfiesReducedMPlusOn`, Eq. (2.6)), explicit unstable-manifold orbit $w^-(\zeta) = w_* e^{\sqrt{\delta_3}\zeta}$ on $(-\infty, 0]$, conserved Hamiltonians $E_0(w,p)$ and $E_+(w,p)$, and phase-plane vector-field orientation bounds along the bounding segments of $(0, V^+) \times (0, \sqrt{\delta_3} V^+)$.
   - Existence and uniqueness of the jump coordinate $w_* \in (0, V^+)$ solving $E_+(w_*, \sqrt{\delta_3} w_*) = 0$ (Eq. (2.7), `existsUnique_wStar`, `wStar`), exact evaluation $w_* = 1/2$ for all $a \in (0, 1)$ when $\delta_2 = 0$ (`wStar_eq_half_zero_acid`), and non-zero transverse slope difference between $\mathcal{W}^u(0,0)$ and $\mathcal{W}^s(V^+, 0)$ at $(w_*, \sqrt{\delta_3} w_*)$ (`transverse_intersection_at_wStar`).
   - Global existence on $[0, \infty)$, monotonicity, Hamiltonian identity $E_+(w^+(\zeta), (w^+)'(\zeta)) = 0$, exponential convergence $(w^+(\zeta), (w^+)'(\zeta)) \to (V^+, 0)$ as $\zeta \to +\infty$, and $L^2(0, \infty)$ integrability of $(w^+)'$ (`wPlusOrbit_satisfiesReducedMPlusOn`, `vEquilPlus_sub_wPlusOrbit_le_exp`, `integrableOn_wPlusOrbitP_sq`, `integral_wPlusOrbitP_sq_pos`).
   - Multi-segment singular heteroclinic concatenations in the benign (`singular_benign_concatenation`), malignant no-gap (`singular_malignant_nogap_concatenation`), and malignant gap (`singular_malignant_gap_concatenation`) regimes, malignant trichotomy (`malignant_regime_trichotomy`), and explicit singular acellular gap width $\frac{1}{\sqrt{\delta_3}}\log(\delta_1 w_*)$ with strict monotonicity in $\delta_1$ (`acellularGapWidth`, `strictMonoOn_acellularGapWidth_delta1`, `integral_inv_sqrt_mul_eq_acellularGapWidth`).

4. **Comoving Linearization, Formal Adjoint $\mathbb{L}^A$, and Fredholm Formula for $\lambda_{c,2}$ (Section 3.1, `LinearStability.lean`)**:
   - Comoving-frame PDE (`SatisfiesComovingGGPDE`, Eq. (3.1)) and equivalence with `SatisfiesGGPDE` (`satisfiesGGPDE_iff_comoving`).
   - Linearized spatial operator `linearOpL` ($\mathbb{L}$), formal $L^2(\mathbb{R})$-adjoint `adjointOpLA` ($\mathbb{L}^A$), transverse dispersion multiplier `transverseMultiplier`, exact Fréchet/directional linearization along transverse modes $\cos(\ell y)$ (`linearization_comovingGGPDE`), and translation-invariance kernel $\mathbb{L}(u_h', v_h', w_h') = 0$ (`linearOpL_deriv_eq_zero`).
   - Integration-by-parts $L^2(\mathbb{R})$ adjoint identity $\langle \mathbb{L}\phi, \psi \rangle_{L^2} = \langle \phi, \mathbb{L}^A \psi \rangle_{L^2}$ (`integral_linearOpL_dot_eq_dot_adjointOpLA`), $O(\ell^2)$ asymptotic perturbation reduction (`linearOpL_solvability_of_expansion`), and the Fredholm solvability formula `lambdaC2Formula` (Eq. (3.9), `eq_lambdaC2Formula_of_solvability`).

5. **Matched-Asymptotic Adjoint Analysis and Regime Stability Criteria (Section 3.2 & Section 4, `FastAdjoint.lean`, `AsymptoticStability.lean`)**:
   - Fast ($\xi$, Eq. (3.10)) and slow ($\zeta = \varepsilon \xi$, Eq. (3.11)) formulations of $\mathbb{L}^A(u,v,w) = 0$ (`adjointOpLA_zero_iff_fastForm`, `adjointFastForm_iff_slowForm`).
   - Leading-order fast reduced adjoint $\bar{v}_*(\xi) = v_*'(\xi) e^{-c_* \xi / D_*}$, solvability forcing $\bar{w}_* = 0$ (`wBar_eq_zero_of_fastReducedAdjoint`), fast $u$-adjoint `uBarStar` (for $c_* > 0$) and `uBarStarGeneral` (for arbitrary $c_* \ne 0$), uniform exponential decay, and exact $L^1(\mathbb{R})$ integral identities (`integral_deriv_vStar_mul_deriv_vBarStar`, `integral_uBarStarGeneral`).
   - Leading-order slow adjoint ODEs solved by $(w^-)'(\zeta)$ on $(-\infty, 0]$ and $(w^+)'(\zeta)$ on $[0, \infty)$ (`slowOrbitZero_solves_slow_adjoint`, `wPlusOrbit_solves_slow_adjoint`), continuity at $\zeta = 0$, slow derivative jump $-\varepsilon^2 \bar{\alpha} \delta_3 v^+(w_*)$, and slow/fast jump-matching ratio `alphaRatio` (Eq. (3.15), `alphaRatio_jump_matching`).
   - Singular-limit ($\varepsilon \to 0^+$) derivation of `lambdaC2Asymp` (Eq. (3.16)) from `lambdaC2Formula` under explicit matched-asymptotic remainder hypotheses (`lambdaC2Asymp_eq_leading_lambdaC2Formula`), sign equivalence with `lambdaC2SignIntegral` (Eq. (3.17), `lambdaC2Asymp_pos_iff`, `lambdaC2Asymp_neg_iff`), universal transversal instability $\lambda_{c,2} > 0$ in the malignant gap regime for $\delta_2 > 0$ (`lambdaC2Asymp_pos_of_malignantGap`), stability and instability theorems in the benign and malignant no-gap regimes (`lambdaC2Asymp_neg_of_nogap_zero_acid`, `lambdaC2Asymp_pos_of_nogap_zero_acid_of_half_lt`, `lambdaC2Asymp_pos_of_small_delta1`, `lambdaC2Asymp_neg_of_small_delta2`), strict decrease of the front speed $c_*(w_*)$ in the Allee parameter $a$ at $\delta_2 = 0$ (`strictAntiOn_cStar_zero_acid`), and concrete intended-domain parameter witnesses (`all_regimes_stability_witnesses`).

### Scope Boundaries

In accordance with the source paper:
- **$\varepsilon > 0$ Front Persistence & Blow-Up Desingularization**: Section 2 constructs singular ($\varepsilon = 0$) slow-fast heteroclinic concatenations and notes that persistence for $0 < \varepsilon \ll 1$ (especially across the nonhyperbolic transcritical curve $w = \delta_1^{-1}$ in the malignant case via geometric blow-up) is assumed rather than proved in the paper; accordingly, Section 3.1 takes a smooth traveling wave $(u_h, v_h, w_h)$ as an explicit hypothesis, and `lambdaC2Asymp_eq_leading_lambdaC2Formula` takes the formal $O(\varepsilon)$ matched-asymptotic integral approximations of Section 3.2 as explicit hypotheses.
- **1D Longitudinal Spectral Stability & Nonlinear 2D Patterning**: As stated in Sections 1, 3, and 4 of the paper, one-dimensional longitudinal spectral stability of the traveling fronts is supported numerically rather than proved analytically, and the stability analysis is purely linear/spectral around planar interfaces.
- **Numerical Simulations (Section 4)**: MATLAB/`AUTO07p` numerical continuations and two-dimensional `ode15s` finite-difference simulations (Figures 1 and 7–11) are empirical illustrations outside formal scope; the analytical parameter regime predictions discussed alongside them in Section 4 are formalized in `AsymptoticStability.lean`.

## Module Structure

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_16172/Model.lean` | §1 (Eqs. (1.1)–(1.3)), §3.1 (Eqs. (3.2)–(3.4)), Appendix A | 2D reaction-diffusion PDE, steady states $P_1, P_2, P_3^\pm, P_4^\pm$, Routh–Hurwitz Fourier linear stability |
| `Papers/arxiv_2408_16172/TravelingWaveODE.lean` | §2 (Eqs. (2.1)–(2.3), Remark 2.1), §2.1 (Eq. (2.4)) | Traveling-wave ODE, 5D slow-fast ODE, $\nu = -1$ rescaling, critical manifolds, layer Jacobian, Huxley $\tanh$ fronts |
| `Papers/arxiv_2408_16172/ReducedAndSingularOrbits.lean` | §2.2 (Eqs. (2.5)–(2.7)), §2.3 | Reduced slow ODEs, Hamiltonians $E_0, E_+$, unique $w_*$, global slow orbit $w^+(\zeta)$, singular concatenations, gap width |
| `Papers/arxiv_2408_16172/LinearStability.lean` | §3.1 (Eqs. (3.1)–(3.9)) | Comoving PDE, linearized operator $\mathbb{L}$, formal $L^2$-adjoint $\mathbb{L}^A$, translation kernel, Fredholm $\lambda_{c,2}$ formula |
| `Papers/arxiv_2408_16172/FastAdjoint.lean` | §3.2 (Eqs. (3.10)–(3.15)) | Fast/slow adjoint systems, $\bar{v}_*$, $\bar{w}_* = 0$, $\bar{u}_*$, slow reduced adjoints, $\bar{\alpha}/\alpha_*$ jump matching |
| `Papers/arxiv_2408_16172/AsymptoticStability.lean` | §3.2 (Eqs. (3.16)–(3.17)), §4 | Leading-order $\lambda_{c,2}$ asymptotics, malignant-gap instability, benign/no-gap stability & instability criteria, Allee transition |
| `Papers/arxiv_2408_16172/Errata.lean` | §1, §2, §2.1, §2.2, §3.2, Appendix A | Genuine-carrier counterexamples and amended statements for four statement discrepancies (see `## Formalization Notes`) |
| `Papers/arxiv_2408_16172.lean` | All analytical sections | Top-level umbrella exporting all modules |
