# The Impact of a Wind Switch on the Stability of Traveling Fronts in a Reaction-Diffusion Model of Fire Propagation

Lean 4 formalization of the analytical theory in Olivia Chandrasekhar, Christopher K. R. T. Jones, Blake Barker, and Rodman Linn, *The impact of a wind switch on the stability of traveling fronts in a reaction-diffusion model of fire propagation* (`arXiv:2410.19824v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record typographical and sign discrepancies identified in the compiled LaTeX source (`main.tex`) of Olivia Chandrasekhar, Christopher K. R. T. Jones, Blake Barker, and Rodman Linn, *The impact of a wind switch on the stability of traveling fronts in a reaction-diffusion model of fire propagation* (`arXiv:2410.19824v1`), together with minimal Lean 4 counterexamples and the amended statements formalized in this repository.

---

### 1. Sign of the unstable eigenvalue at $(0, 0)$ in eq. (17) (`main.tex`, lines 366–369)

- **Source text**: For the linearization $M_- = \begin{bmatrix} 0 & 1 \\ l & -c_1^* \end{bmatrix}$ at $(0, 0)$, eq. (17) writes
  $$\lambda_s = \frac{-c_1^* - \sqrt{(c_1^*)^2 + 4l}}{2}$$
  for the unstable eigenvalue (repeating the symbol $\lambda_s$ from eq. (15) and placing a minus sign before the square root), whereas eq. (18) immediately afterwards writes $\vec{v}_{us} = \binom{1}{\lambda_{us}}$ and Section 6.1.1 (line 405) uses $c_1^* > \hat{c} \implies \lambda_{us}(c_1^*) < \lambda_{us}(\hat{c})$.
- **Note**: With $l > 0$, $\frac{-c_1^* - \sqrt{(c_1^*)^2 + 4l}}{2} < 0$ is the negative (stable) eigenvalue of $M_-$, while the positive (unstable) eigenvalue is
  $$\lambda_{us} = \frac{-c_1^* + \sqrt{(c_1^*)^2 + 4l}}{2} > 0.$$
- **Counterexample (Lean 4)**:
  ```lean
  import Mathlib.Analysis.Real.Sqrt

  example : ∃ l c1Star : ℝ,
      l = 1 ∧ c1Star = 0 ∧
      (-c1Star - Real.sqrt (c1Star ^ 2 + 4 * l)) / 2 < 0 ∧
      0 < (-c1Star + Real.sqrt (c1Star ^ 2 + 4 * l)) / 2 := by
    refine ⟨1, 0, rfl, rfl, ?_⟩
    have h4 : Real.sqrt (0 ^ 2 + 4 * 1) = 2 := by
      rw [show (0 ^ 2 + 4 * 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    norm_num
  ```
- **Amended formalization**: `unstableEigenvalueBot` in `Papers/arxiv_2410_19824/WindSwitchFronts.lean` defines $\lambda_{us}(c_1^*, l) = \frac{-c_1^* + \sqrt{(c_1^*)^2 + 4l}}{2} > 0$.

---

### 2. Reversed wave-speed intervals and Case 2 $c \le \alpha$ restriction in Proposition 1 (`main.tex`, lines 377–379, 419–428) and Section 8 (`main.tex`, line 531)

- **Source text**: Proposition 1 first states the conditions $c_1^* < \hat{c}$ and $c_2^* > \hat{c}$ when $\alpha > \beta$, and $c_1^* > \hat{c}$ and $c_2^* < \hat{c}$ when $\alpha < \beta$, where $c_1^* = c - \alpha$ and $c_2^* = c - \beta$. Its concluding sentence then writes:
  > "This corresponds to $\hat{c} + \alpha < c < \hat{c} + \beta$ when $\alpha > \beta$ and $\hat{c} + \beta < c < \hat{c} + \alpha$ when $\alpha < \beta$."

  Section 8 (line 531) repeats "$\hat{c} + \alpha < c < \hat{c} + \beta$" in the $\alpha > \beta$ regime, and Section 6.1.2 (lines 419–428) asserts intersection of $W^u_0(c_1^*)$ and $W^s_1(c_2^*)$ for all $c \in (\hat{c} + \alpha, \hat{c} + \beta)$ when $\alpha < \beta$ without restricting the sign of $c_1^* = c - \alpha$.
- **Note**:
  1. When $\alpha > \beta$, the interval $(\hat{c} + \alpha, \hat{c} + \beta)$ is empty; solving $c - \alpha < \hat{c} < c - \beta$ for $c$ yields $\hat{c} + \beta < c < \hat{c} + \alpha$ (as derived in Section 6.1.1, line 407). Symmetrically, when $\alpha < \beta$, $c - \beta < \hat{c} < c - \alpha$ yields $\hat{c} + \alpha < c < \hat{c} + \beta$ (as derived in Section 6.1.2, line 419).
  2. In Case 2 ($\alpha < \beta$), when $c > \alpha$ ($c_1^* = c - \alpha > 0$), the linearization of system (12) at $(u_1, 0)$ has trace $-c_1^* < 0$ and determinant $f'(u_1) > 0$, so $(u_1, 0)$ is a **stable** node or **stable** focus (a sink in forward $z$), rather than an unstable node or unstable spiral as assumed in `main.tex` (lines 421–428). Specifically, in the stable-node regime $(c_1^*)^2 \ge 4 f'(u_1)$ with $c_1^* > 0$, the unstable manifold $W^u_0(c_1^*)$ from $(0, 0)$ is trapped below $u_1$ (approaching the stable node $(u_1, 0)$ monotonically without reaching $u = u_1$ with $s > 0$), whereas in the stable-focus regime $(c_1^*)^2 < 4 f'(u_1)$ a spiraling trajectory still crosses $u = u_1$ with $s > 0$. Equivalently, for the Hamiltonian $H(u, s) = \frac{1}{2} s^2 + V(u)$ with $V(u) = \int_0^u f(r)\,dr$, the value $V(u_1) < 0$ is a **potential well** (a strict local minimum of $V$, since $f < 0$ on $(0, u_1)$ and $f > 0$ on $(u_1, u_2)$), and positive damping $\frac{dH}{dz} = -c_1^* s^2 < 0$ dissipates energy into this potential well around $(u_1, 0)$ instead of driving $W^u_0(c_1^*)$ past $u_1$. Thus $(\hat{c} + \alpha, \hat{c} + \beta)$ is necessary for all $\alpha < \beta$, while sufficiency holds unconditionally for $c \le \alpha$ ($c_1^* \le 0$).
- **Counterexample (Lean 4)**:
  ```lean
  import Mathlib.Data.Real.Basic
  import Mathlib.Tactic.Linarith
  import Mathlib.Tactic.NormNum

  example :
      (∃ cHat α β : ℝ,
        cHat = -0.1 ∧ α = 0.05 ∧ β = -0.05 ∧ α > β ∧
        ¬ ∃ c : ℝ, cHat + α < c ∧ c < cHat + β) ∧
      (∃ cHat α β c dfu₁ λ₁ λ₂ : ℝ,
        cHat = -1 ∧ α = 0 ∧ β = 4 ∧ c = 2.5 ∧ dfu₁ = 1 ∧
        cHat + α < c ∧ c < cHat + β ∧ α < β ∧
        0 < c - α ∧ 4 * dfu₁ ≤ (c - α) ^ 2 ∧
        λ₁ < 0 ∧ λ₂ < 0 ∧
        λ₁ ^ 2 + (c - α) * λ₁ + dfu₁ = 0 ∧
        λ₂ ^ 2 + (c - α) * λ₂ + dfu₁ = 0) := by
    refine ⟨⟨-0.1, 0.05, -0.05, rfl, rfl, rfl, by norm_num, ?_⟩,
      ⟨-1, 0, 4, 2.5, 1, -0.5, -2, rfl, rfl, rfl, rfl, rfl,
        by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
    rintro ⟨c, hc1, hc2⟩
    linarith
  ```
- **Amended formalization**: `exists_isWindSwitchFront_iff_of_gt` (for $\beta < \alpha$) and `speed_mem_Ioo_of_isWindSwitchFront_of_lt` / `exists_isWindSwitchFront_of_lt_of_le` (for $\alpha < \beta$, with sufficiency proved under $c \le \alpha$) in `Papers/arxiv_2410_19824/WindSwitchFronts.lean`.

---

### 3. Swapped $\alpha, \beta$ inequalities and opposite sign of $\det(A)$ in Section 6.2 (`main.tex`, lines 437, 452–455, 478)

- **Source text**: Line 437 writes "either $\alpha < \beta$, resulting in 'type 1' intersections, or $\beta < \alpha$, resulting in 'type 2' intersections," reversing Section 5 (line 304) and the subsection headings of Section 6.2.1 ($\alpha > \beta$: Type 1) and Section 6.2.2 ($\alpha < \beta$: Type 2). Furthermore, in Section 6.2.1 ($\alpha > \beta$, lines 452–455), eq. (20) computes
  $$\det(A) = u'_- s'_+ - s'_- u'_+ = (c_1^* - c_2^*) s^2$$
  and states that $c_2^* < \hat{c} < c_1^*$ and $\det(A) > 0$ for Type 1 intersections (and $c_1^* < \hat{c} < c_2^*$, $\det(A) < 0$ for Type 2 intersections on line 478).
- **Note**: At an intersection $(u, s)$ with $s > 0$, $u'_- = u'_+ = s$, $s'_- = -c_1^* s - f(u)$, and $s'_+ = -c_2^* s - f(u)$, so $\det(A) = (c_1^* - c_2^*) s^2 = (\beta - \alpha) s^2$. For Type 1 intersections ($\alpha > \beta$), $c_1^* = c - \alpha < \hat{c} < c - \beta = c_2^*$, which gives $\det(A) = (\beta - \alpha) s^2 < 0$ (and $\det(A) > 0$ for Type 2 intersections $\alpha < \beta$). The stability conclusions of Proposition 2 itself remain valid: $\alpha > \beta$ (Type 1) has no eigenvalues $\omega \ge 0$, while $\alpha < \beta$ (Type 2) admits an unstable eigenvalue $\omega > 0$.
- **Counterexample (Lean 4)**:
  ```lean
  import Mathlib.Data.Real.Basic
  import Mathlib.Tactic.NormNum

  example : ∃ α β c s : ℝ,
      α = 0.05 ∧ β = -0.05 ∧ c = -0.1 ∧ s = 1 ∧
      α > β ∧ ((c - α) - (c - β)) * s ^ 2 < 0 := by
    refine ⟨0.05, -0.05, -0.1, 1, rfl, rfl, rfl, rfl, by norm_num, by norm_num⟩
  ```
- **Amended formalization**: `IsType1Intersection` ($\beta < \alpha$), `IsType2Intersection` ($\alpha < \beta$), `windSwitchTangentDet_neg_of_type1`, and `windSwitchTangentDet_pos_of_type2` in `Papers/arxiv_2410_19824/AngularSystem.lean`, together with `type1_no_nonneg_eigenvalue` and `type2_exists_pos_eigenvalue` in `Papers/arxiv_2410_19824/SpectralStability.lean`.

---

### 4. Sign of $(c \pm \alpha)$ and $(c \pm \beta)$ in the angular equilibria eq. (22) (`main.tex`, lines 461–466)

- **Source text**: For the angular eigenvalue ODE (eq. (21))
  $$\dot{\theta} = -(f'(\hat{u}) - \omega)\cos^2\theta - (c - w(z))\cos\theta\sin\theta - \sin^2\theta,$$
  eq. (22) writes the asymptotic equilibria as
  $$\theta^+_{u/s} = \arctan\left(\frac{-(c + \beta) \pm \sqrt{(c + \beta)^2 + 4(\omega - f'(u_2))}}{2}\right), \quad \theta^-_{u/s} = \arctan\left(\frac{-(c + \alpha) \pm \sqrt{(c + \alpha)^2 + 4(\omega + l)}}{2}\right).$$
- **Note**: Since $c - w(z) = c - \beta$ as $z \to +\infty$ and $c - w(z) = c - \alpha$ as $z \to -\infty$, the equilibria satisfy $\tan^2\theta + (c - w)\tan\theta + (f' - \omega) = 0$, which requires $c - \beta$ and $c - \alpha$ in place of $c + \beta$ and $c + \alpha$.
- **Counterexample (Lean 4)**:
  ```lean
  import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

  example : ∃ c α l ω : ℝ,
      c = 0 ∧ α = 1 ∧ l = 2 ∧ ω = 0 ∧
      (let θPaper := Real.arctan ((-(c + α) + Real.sqrt ((c + α) ^ 2 + 4 * (ω + l))) / 2);
       -(-l - ω) * Real.cos θPaper ^ 2 - (c - α) * Real.cos θPaper * Real.sin θPaper -
         Real.sin θPaper ^ 2 ≠ 0) := by
    refine ⟨0, 1, 2, 0, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only
    have h9 : Real.sqrt ((0 + 1 : ℝ) ^ 2 + 4 * (0 + 2)) = 3 := by
      rw [show ((0 + 1 : ℝ) ^ 2 + 4 * (0 + 2) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1 : (-(0 + 1 : ℝ) + Real.sqrt ((0 + 1 : ℝ) ^ 2 + 4 * (0 + 2))) / 2 = 1 := by
      rw [h9]; norm_num
    rw [h1, Real.arctan_one, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring_nf
    norm_num
  ```
- **Amended formalization**: `thetaRightUnstable`, `thetaRightStable`, `thetaLeftUnstable`, and `thetaLeftStable` in `Papers/arxiv_2410_19824/AngularSystem.lean` use $c - \beta$ and $c - \alpha$, and `angularEigenRhs_theta*_eq_zero` verify that each equilibrium annihilates `angularEigenRhs`.

---

### 5. Location of the wind switch ($z = 0$) versus the fireline ($z = z_F$) (`main.tex`, lines 494–498 and line 556)

- **Source text**: In Section 7 (lines 494–498), the wind switch is fixed at $z = 0$ (eq. (12)) and the phase condition $\mathrm{phase}(\gamma) = \gamma u_2 + (1 - \gamma) u_0$ is imposed at $z = 0$ in the doubled BVP (eq. (26)), where the text states that this "corresponds exactly to the position of the fireline as determined by the point where the derivative $u' = s$ is at a maximum." In Section 8 (line 556), the text writes: "We parameterize the front solutions so that $z = 0$ corresponds to the fireline."
- **Note**: With the wind switch fixed at $z = 0$, the condition $u(0) = \gamma u_2$ prescribes the temperature at the wind switch $z = 0$, whereas the fireline $z_F$ (the unique maximizer of $u'$) coincides with $z = 0$ only at a single wave speed in $(\hat{c} + \beta, \hat{c} + \alpha)$. At general wave speeds, $z_F \ne 0$ and the signed distance $\mathbf{d} = u(0) - u(z_F)$ varies across both negative and positive values (consistent with Figure 7(a)–(c), which reports $\mathbf{d} = -0.82683, +1.41559, +0.58459$).
- **Counterexample (Lean 4)**:
  ```lean
  import Mathlib.Data.Real.Basic
  import Mathlib.Tactic.NormNum

  example : ∃ uSwitch uFireline : ℝ,
      uSwitch = 0.01 ∧ uFireline = 0.50 ∧
      uSwitch - uFireline < 0 ∧ uSwitch ≠ uFireline := by
    refine ⟨0.01, 0.50, rfl, rfl, by norm_num, by norm_num⟩
  ```
- **Amended formalization**: `phaseCondition` in `Papers/arxiv_2410_19824/DoubledBVP.lean` enforces $u(0) = \gamma u_2$ at the wind switch $z = 0$, while `IsFirelinePosition` and `signedFirelineDistance` in `Papers/arxiv_2410_19824/SelectionMechanism.lean` distinguish the fireline $z_F$ from $z = 0$ and prove `signedFirelineDistance_endpoint_signs` ($\mathbf{d} < 0$ near $\hat{c} + \beta$ and $\mathbf{d} > 0$ near $\hat{c} + \alpha$).

---

### 6. Derivative symbol in the doubled BVP system eq. (26) (`main.tex`, lines 501–509)

- **Source text**: On $z \in [0, L]$, eq. (26) prints the doubled first-order system as
  $$u_0' = s_0, \quad s_0' = -(c - w(z)) u_0 - f(u_0), \quad u_1' = -s_1, \quad s_1' = (c - w(z)) u_1 + f(u_1), \quad c' = 0,$$
  writing $u_0$ and $u_1$ in the advection terms in place of $s_0$ and $s_1$.
- **Note**: Rewriting $u'' + (c - w(z)) u' + f(u) = 0$ for $u_0(z) = u(z)$ ($z \ge 0$) and $u_1(z) = u(-z)$ ($z \ge 0$) with $s_0 = u_0'$ and $s_1 = -u_1'$ yields $s_0' = -(c - \beta) s_0 - f(u_0)$ and $s_1' = (c - \alpha) s_1 + f(u_1)$. Using $u_0$ instead of $s_0$ fails even at the constant equilibrium $(u_0, s_0) \equiv (u_2, 0)$ when $c - \beta \ne 0$.
- **Counterexample (Lean 4)**:
  ```lean
  import Mathlib.Data.Real.Basic
  import Mathlib.Tactic.NormNum

  example : ∃ u₂ cMinusBeta fAtU₂ : ℝ,
      u₂ = 1 ∧ cMinusBeta = 1 ∧ fAtU₂ = 0 ∧
      -(cMinusBeta) * u₂ - fAtU₂ ≠ 0 := by
    refine ⟨1, 1, 0, rfl, rfl, rfl, by norm_num⟩
  ```
- **Amended formalization**: `IsDoubledBVPSol` and `isWindSwitchFront_iff_exists_doubledBVP` in `Papers/arxiv_2410_19824/DoubledBVP.lean` use $s_0' = -(c - \beta) s_0 - f(u_0)$ and $s_1' = (c - \alpha) s_1 + f(u_1)$.

## Source & Attribution

- **Title**: *The impact of a wind switch on the stability of traveling fronts in a reaction-diffusion model of fire propagation*
- **Author(s)**: Olivia Chandrasekhar, Christopher K. R. T. Jones, Blake Barker, Rodman Linn
- **Copyright**: Copyright © 2024 Olivia Chandrasekhar, Christopher K. R. T. Jones, Blake Barker, Rodman Linn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.19824 (`arXiv:2410.19824v1`); arXiv nlin.PS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All analytical definitions, differential equations, existence and uniqueness theorems, angular eigenvalue classifications, spectral stability results, doubled-domain boundary value formulations, and spectral wave-speed selection theorems in Sections 2–8 of `arXiv:2410.19824v1` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms:

- **Sections 2–4 (Fire-Layer PDE, Arrhenius Bistability & Constant Wind)**: Formalizes the one-dimensional temperature evolution PDE $\partial_t u = \partial_x^2 u - w \partial_x u + v^* r(u) - l u$ with $r(u) = e^{-1/u}$ for $u > 0$ and $r(u) = 0$ for $u \le 0$, establishes the exact bistability threshold $v^* > e \cdot l$ yielding three roots $0 < u_1 < u_2$, and proves existence, uniqueness, and strict negativity $\hat{c} < 0$ of the constant-wind traveling front.
- **Sections 5–6.1 (Step Wind & Proposition 1)**: Introduces the discontinuous step wind $w(z) = \alpha$ ($z < 0$), $0$ ($z = 0$), $\beta$ ($z > 0$), characterizes wind-switch traveling fronts via left/right damped second-order ODEs and the derivative jump condition $u''(0^+) - u''(0^-) = (\beta - \alpha) u'(0)$ at the switch, and proves the amended Proposition 1 existence intervals: $(\hat{c} + \beta, \hat{c} + \alpha)$ in the convergent-wind regime ($\alpha > \beta$) and $(\hat{c} + \alpha, \hat{c} + \beta)$ in the divergent-wind regime ($\alpha < \beta$), together with uniqueness of the front at each wave speed in $(\hat{c} + \beta, \hat{c} + \alpha)$ and strict monotonicity of $c \mapsto u_c(0)$.
- **Section 6.2 (Proposition 2 — Spectral Stability Dichotomy)**: Classifies Type 1 ($\alpha > \beta$) and Type 2 ($\alpha < \beta$) intersections via the tangent orientation determinant $\det(A) = (\beta - \alpha) s^2$, establishes equivalence between the linearized eigenvalue problem $\omega p = p'' + (c - w(z)) p' + f'(u(z)) p$, the polar angular ODE, and Sturm–Liouville form $(p_{\mathrm{SL}} p')' + q_{\mathrm{SL}} p = 0$, and proves Proposition 2: Type 1 fronts admit no real eigenvalue $\omega \ge 0$, whereas Type 2 fronts admit a strictly positive unstable eigenvalue $\omega > 0$.
- **Sections 7–8 (Doubled BVP, Phase Condition & Preferred Wave Speed)**: Proves equivalence between wind-switch fronts on $(-\infty, \infty)$ and the doubled-domain system on $(0, \infty)$ with matching conditions at $z = 0$, establishes strict monotonicity of the phase parameter $\gamma(c) = u_c(0)/u_2$ and endpoint limits $u_c(0) \to 0$ as $c \to (\hat{c} + \beta)^+$ and $u_c(0) \to u_2$ as $c \to (\hat{c} + \alpha)^-$, characterizes the fireline position $z_F$ maximizing $u'$, proves sign reversal of the signed distance $\mathbf{d} = u(0) - u(z_F)$ near the endpoints, and proves that the weighted Rayleigh quotient achieves its minimum at an interior wave speed $c_{\mathrm{pref}} \in (\hat{c} + \beta, \hat{c} + \alpha)$.

*Boundary of formalization*: Numerical continuation plots and floating-point computations reported in the figures (such as the numerical parameter benchmarks in Figures 2, 4, 5, 6, and 7, including the numerical values $c = -0.08995$ and $\mathbf{d} = 0.58459$ in Section 8) are not executed via numerical ODE solvers; the analytical statements proved in Sections 2–8 are formalized directly.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2–§4 (Model, Traveling Waves & Constant Wind) | `Papers/arxiv_2410_19824/ModelAndReaction.lean` | `arrheniusRate`, `fireReaction`, `IsFirePDEModelSol`, `exists_unique_bistable_roots_fireReaction`, `IsFireBistableNonlinearity`, `IsConstantWindFront`, `exists_unique_isConstantWindFront`, `constWindSpeed_neg_iff` |
| §5–§6.1 (Step Wind & Proposition 1) | `Papers/arxiv_2410_19824/WindSwitchFronts.lean` | `stepWind`, `IsWindSwitchFront`, `second_deriv_jump_at_zero`, `windSwitchHamiltonian`, `exists_isWindSwitchFront_iff_of_gt`, `exists_isWindSwitchFront_of_lt_of_le`, `unique_isWindSwitchFront_of_gt`, `windSwitchFront_zero_strictMono_of_gt` |
| §4 & §6.2 (Intersection Types, Angular ODE & Weight) | `Papers/arxiv_2410_19824/AngularSystem.lean` | `IsType1Intersection`, `IsType2Intersection`, `windSwitchTangentDet`, `angularEigenRhs`, `IsAngularEigenSol`, `thetaRightUnstable`, `thetaRightStable`, `thetaLeftUnstable`, `thetaLeftStable`, `slWeight`, `IsLinearizedEigenSol`, `IsLinearizedEigenvalue` |
| §7 (Doubled BVP, Phase Condition & Endpoint Limits) | `Papers/arxiv_2410_19824/DoubledBVP.lean` | `IsDoubledBVPSol`, `isWindSwitchFront_iff_exists_doubledBVP`, `phaseCondition`, `isWindSwitchFront_phase_mem_Ioo`, `windSwitchFront_phase_strictMono_of_gt`, `tendsto_windSwitchFront_zero_at_endpoints`, `tendsto_windSwitchFront_phase_at_endpoints` |
| §6 & §8 (Fireline, Signed Distance & Preferred Speed) | `Papers/arxiv_2410_19824/SelectionMechanism.lean` | `IsFirelinePosition`, `exists_isFirelinePosition`, `signedFirelineDistance`, `signedFirelineDistance_endpoint_signs`, `frontWeightedRayleigh`, `tendsto_frontWeightedRayleigh_zero_at_left_endpoint`, `tendsto_frontWeightedRayleigh_zero_at_right_endpoint`, `exists_spectrallyPreferredWaveSpeed` |
| §6.2 (Sturm–Liouville Bridge & Wronskian Monotonicity) | `Papers/arxiv_2410_19824/SturmLiouvilleBridge.lean` | `slPotential`, `isSturmLiouvilleSolOn_of_isLinearizedEigenSol`, `isLinearizedEigenSol_of_isSturmLiouvilleSolOn`, `slFlow`, `slSol`, `phiZero`, `wronskian_phiZero_hasDerivAt` |
| §6.2 (Dirichlet Shooting & Prüfer Phase) | `Papers/arxiv_2410_19824/PruferShooting.lean` | `dirichletSol`, `isSturmLiouvilleSolOn_dirichletSol`, `pruferPhase`, `isPruferSolOn_dirichlet`, `pruferPhase_gt_pi_of_exists_zero`, `pruferPhase_lt_pi_of_ne_zero` |
| §6.2 (Proposition 2 — Spectral Stability Dichotomy) | `Papers/arxiv_2410_19824/SpectralStability.lean` | `type1_no_nonneg_eigenvalue`, `type2_exists_pos_eigenvalue` |
| Umbrella Export | `Papers/arxiv_2410_19824.lean` | Re-exports all eight modules above |
