# Bifurcations in Latch-Mediated Spring Actuation (LaMSA) Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vittal Srinivasan and Nak-seung Patrick Hyun,
*"Bifurcations in Latch-Mediated Spring Actuation (LaMSA) Systems"*, `arXiv:2405.18421v1` (2024).

## Formalization Notes

This document records statement discrepancies and algebraic formalization notes encountered while
formalizing Vittal Srinivasan and Nak-seung Patrick Hyun, *"Bifurcations in Latch-Mediated Spring
Actuation (LaMSA) Systems"*, `arXiv:2405.18421v1` (`initial_submission.tex`).

### 1. Section 2 (`initial_submission.tex:124`) & Propositions 3.1–3.2 (`initial_submission.tex:208-358`): Contact-Force Term $g_2$ and Stationary Boundary Root vs. Moving Branch

- **Source location**: Section 2, `initial_submission.tex:124`, and Section 3.2, Propositions 3.1–3.2, Equations (3)–(6) ($E_{F_L^*}$), `initial_submission.tex:208-358` (`arXiv:2405.18421v1`).
- **Note**:
  1. In Section 2, line 124 displays
     $g_2(q, R) = -\left(\frac{(R - p)^2}{m} + \frac{l^2}{M}\right)^{-1}\frac{l}{m}$ with mass
     denominator $m$ in the final factor rather than the latch mass $M$ arising from
     $\frac{d^2 h}{dt^2} = 0$ (where $g_2^{\mathrm{Lag}}(q, R) = -\left(\frac{(R - p)^2}{m} +
     \frac{l^2}{M}\right)^{-1}\frac{l}{M}$). Because of this factor, when the full 4-component
     Equation (2) is evaluated on the moving branch of Equation (3), the fourth component is
     $\dot{x}_4 = \frac{F_L^*}{M}\left(1 - \frac{M}{m}\right)$ rather than $0$ unless $m = M$,
     whereas under the exact Lagrangian formula `latchedVectorFieldLagrangian`, all four components
     vanish simultaneously on the moving branch (`latchedVectorFieldLagrangian_eq_zero_of_balance`).
  2. In Section 3.2, line 208 introduces latched equilibria via $f(x^*, F_L^*) = 0$, while the
     proof of Proposition 3.1 (line 216) solves the 1-DoF constrained projectile equilibrium
     equations $\dot{p}^* = 0$, $\dot{l}^* = 0$, $\frac{1}{m}(F_s + (p^* - R)\lambda) = 0$ on the
     holonomic constraint surface $h(q^*) = 0$, factoring the numerator as
     $$\sqrt{R^2 - (R - p^*)^2}\left(F_s\frac{\sqrt{R^2 - (R - p^*)^2}}{M} -
     \frac{p^* - R}{m}F_L^*\right) = 0$$
     to obtain Equation (3):
     $$p^* = 0, \quad p^* = 2R, \quad \text{or} \quad
     F_s\left(\frac{\sqrt{R^2 - (R - p^*)^2}}{M}\right) = \frac{p^* - R}{m}F_L^*.$$
     The proof then deduces $F_L^* \le 0$ from the moving-branch factor. For the stationary boundary
     root $p^* = 0$ ($x^* = (0, 0, 0, 0)^\top \in \mathrm{M}$, where $\tau = kp_0/R > 0$), the
     first factor $\sqrt{R^2 - (R - p^*)^2} = 0$ vanishes regardless of $F_L^*$, so
     $(0, 0, 0, 0)^\top$ satisfies the 3-component projectile equilibrium condition for every
     $F_L^* \in \mathbb{R}$, including $F_L^* > 0$ (as noted later in Section 5,
     `initial_submission.tex:667`) and $F_L^* < 0$ (in Proposition 3.2, `initial_submission.tex:250`).
     Under the full 4-component equilibrium $f(x^*, F_L^*) = 0$, $(0, 0, 0, 0)^\top$ has fourth
     component $\dot{x}_4 = F_L^*/M \neq 0$ whenever $F_L^* \neq 0$
     (`origin_vectorField_ne_zero_of_ne_zero`), forcing $F_L^* = 0$, and every 4-component latched
     equilibrium in $\mathrm{M}$ with $p^* \in [0, R]$ and $l^* \ge 0$ satisfies $F_L^* \le 0$
     (`latchForce_nonpos_of_vectorField_eq_zero`).
  3. In the proof of Proposition 3.2 (`initial_submission.tex:285-326`), the differentiated
     expressions for $D'(p^*)$, $D''(p^*)$, and $D'''(p^*)$ omit factors or swap signs (in
     particular, the true third derivative $D'''(p^*) = -\frac{24k^2}{M^2}p^* +
     \frac{12k^2(R + p_0)}{M^2}$ is positive rather than negative on $[0, R]$). Proposition 3.2's
     statement itself holds cleanly and is proved unconditionally via strict monotonicity of
     $D(p)/(R - p)^2$ on $(0, R)$ (`existsUnique_movingLatchedEquilibrium_Ioo`).
- **Formalization & repair** (`Papers.arxiv_2405_18421.Model`, `FixedPoints`):
  - `activeContactForceLagrangian` and `latchedVectorFieldLagrangian` formalize the exact
    Lagrangian contact dynamics alongside the displayed Equation (2) vector field
    `latchedVectorField`.
  - `latchForce_nonpos_of_movingLatchedEquilibrium`,
    `latchForce_neg_of_pos_movingLatchedEquilibrium`, `latchForce_neg_of_isProjectileLatchedEquilibrium`,
    and `latchForce_nonpos_of_vectorField_eq_zero` prove $F_L^* \le 0$ (and $F_L^* < 0$ for
    $p^* \in (0, R)$).
  - `origin_isProjectileLatchedEquilibrium`, `origin_vectorField_ne_zero_of_ne_zero`,
    `latchedVectorField_latchAccel_of_movingLatchedEquilibrium`, and
    `latchedVectorFieldLagrangian_eq_zero_of_balance` record both the stationary boundary state and
    the fourth-component behavior.

### 2. Equation (7) (`initial_submission.tex:377-409`): Displayed Jacobian Entries vs. True Fréchet Derivative

- **Source location**: Section 3.3, Equation (7),
  `initial_submission.tex:377-409` (`arXiv:2405.18421v1`).
- **Note**: Linearizing `latchedVectorField` at any equilibrium $x^* = (p^*, 0, l^*, 0)^\top$
  genuinely produces the $4 \times 4$ block matrix
  $$J = \begin{bmatrix} 0 & 1 & 0 & 0 \\ \mathrm{A} & 0 & \mathrm{B} & 0 \\
  0 & 0 & 0 & 1 \\ \Gamma & 0 & \Delta & 0 \end{bmatrix}$$
  (`hasFDerivAt_latchedVectorField`, `fderiv_latchedVectorField_eq_latchedJacobian`). However, the
  displayed algebraic formulas for $\mathrm{A}, \mathrm{B}, \Gamma, \Delta$ in lines 389–408
  disagree with the true partial derivatives of `latchedVectorField` (for instance, in $\mathrm{A}$
  and $\Delta$ the mass factors and signs in the quotient-rule expansion do not match
  $\frac{\partial f_2}{\partial p}$ and $\frac{\partial f_4}{\partial l}$). Under the true Fréchet
  derivative, every moving latched equilibrium $p^* \in [0, R)$ satisfies $h_{1,\mathrm{true}} = 0$
  and $h_{2,\mathrm{true}} > 0$ identically, reflecting the holonomic constraint direction with
  eigenvalues $\{0, 0, \pm\sqrt{h_{2,\mathrm{true}}}\}$.
- **Counterexample & amended theorems** (`Papers.arxiv_2405_18421.Linearization`):
  - `hasFDerivAt_latchedVectorField` and `fderiv_latchedVectorField_eq_latchedJacobian` prove the
    exact Fréchet derivative of `latchedVectorField` in terms of `trueJacobianA`, `trueJacobianB`,
    `trueJacobianGamma`, and `trueJacobianDelta`.
  - `Papers.arxiv_2405_18421.displayed_jacobian_ne_true_jacobian` witnesses on the Section 5 parameters
    $(m, M, R, k, p_0) = (1, 5, 5, 1, 10)$ at $(p^*, l^*, F_L^*) = (0, 0, 0)$ that the displayed
    Equation (7) entry `jacobianDelta` disagrees with `trueJacobianDelta`, and
    `Papers.arxiv_2405_18421.displayed_jacobian_ne_true_jacobian_interior` shows that the displayed Equation (7)
    invariants also disagree with `trueSaddleH1 = 0` on the interior moving equilibrium
    $(p^*, l^*, F_L^*) = (1/8, 3/8, -9/4)$.
  - `trueSaddleH1_eq_zero_of_movingLatchedEquilibrium`,
    `trueSaddleH2_pos_of_movingLatchedEquilibrium`, and
    `trueJacobian_hasRealSaddleEigenvalues_of_movingLatchedEquilibrium` prove that every moving
    latched equilibrium $p^* \in [0, R)$ lies in the saddle set and has genuine real saddle
    eigenvalues under the true Fréchet Jacobian.

### 3. Lemma 3.3 (`initial_submission.tex:428-483`): Quadratic Discriminant in Case 2 (`h_1 > 0 ∧ h_2 > 0`)

- **Source location**: Section 3.3, Lemma 3.3,
  `initial_submission.tex:428-483` (`arXiv:2405.18421v1`).
- **Note**: Lemma 3.3 states that a latched fixed point $(p^*, F_L^*)$ satisfying Equations
  (4)–(6) is a saddle (characterized in lines 448–476 of the proof as having at least one pair of
  real eigenvalues of the Jacobian $J$ with opposite signs, i.e., real roots $\lambda_1 < 0 <
  \lambda_2$ of Equation (8), $\lambda^4 - h_2\lambda^2 + h_1 = 0$) if and only if
  $(p^*, F_L^*) \in S = \{(p^*, F_L^*) \mid h_1 < 0 \vee (h_1 \ge 0 \wedge h_2 > 0)\}$, where
  $h_1 = \mathrm{A}\Delta - \mathrm{B}\Gamma$ and $h_2 = \mathrm{A} + \Delta$. In Case 2 of the
  $(\Leftarrow)$ proof (`h_1 > 0 ∧ h_2 > 0`, lines 450–453), Descartes' Rule of Signs is invoked to
  conclude that two sign changes in $\lambda^4 - h_2\lambda^2 + h_1 = 0$ always yield two positive
  and two negative real roots. Because Descartes' Rule of Signs bounds the number of positive real
  roots up to an even deficit (2 or 0), real roots in Case 2 exist if and only if the quadratic
  discriminant $h_2^2 - 4h_1$ is non-negative (so that the factorization
  $(\lambda^2 - r_1)(\lambda^2 - r_2) = 0$ in line 461 has real roots $r_1, r_2 \in \mathbb{R}$).
  As stated without the quadratic discriminant condition $h_2^2 - 4h_1 \ge 0$, the literal
  biconditional admits counterexamples in Lean. No downstream results were left unformalized due
  to Lemma 3.3: under the true Fréchet Jacobian, every moving equilibrium satisfies $h_1 = 0$ and
  $h_2 > 0$ (so $h_2^2 - 4h_1 = h_2^2 > 0$ holds automatically), and Corollary 4.1.1 holds
  unconditionally for all physical parameters (`Papers.arxiv_2405_18421.corollary_bifurcation_trueJacobian`).
- **Counterexamples & amended theorems** (`Papers.arxiv_2405_18421.Linearization`):
  - `Papers.arxiv_2405_18421.lemma_saddles_counterexample` exhibits positive physical parameters
    $(m, M, R, k, p_0) = (2, 2, 5/8, 1, 25/8)$ (with $p_0 > R$) and the genuine latched fixed point
    $p^* = 1/8 \in (0, R)$, $l^* = 3/8 \in (0, R)$, $F_L^* = -9/4 < 0$ satisfying Equations (1)–(4)
    and (6) and $(p^*, 0, l^*, 0)^\top \in \mathrm{M}$ for which $(p^*, F_L^*) \in S$
    ($h_1 = \frac{142863}{2500000} > 0$, $h_2 = \frac{1723}{40000} > 0$), yet
    $h_2^2 - 4h_1 = -\frac{362760551}{1600000000} < 0$, so $\lambda^4 - h_2\lambda^2 + h_1 = 0$ has
    no real roots.
  - `Papers.arxiv_2405_18421.lemma_saddles_counterexample_alt` provides the analogous counterexample
    $(m, M, R, k, p_0) = (1, 1, 5, 1, 25)$, $p^* = 1$, $l^* = 3$, $F_L^* = -18$ when both terms of
    $\Delta$ in lines 397–398 are placed over $(l^{*2}m + M(p^* - R)^2)^2$.
  - `Papers.arxiv_2405_18421.hasRealSaddleEigenvalues_iff_isInSaddleSet_of_disc_nonneg` proves the exact biconditional of
    Lemma 3.3 under the real-factorization condition $h_2^2 - 4h_1 \ge 0$, and
    `Papers.arxiv_2405_18421.hasRealSaddleEigenvalues_iff` proves the unconditional characterization over $\mathbb{R}$.

### 4. Equation (9) (`initial_submission.tex:537-548`), Equation (10) (`initial_submission.tex:581-583`), and Corollary 4.1.1 (`initial_submission.tex:572-589`)

- **Source location**: Section 4, Equation (9),
  `initial_submission.tex:537-548`, and Corollary 4.1.1 / Equations (10)–(11),
  `initial_submission.tex:572-589` (`arXiv:2405.18421v1`).
- **Note**:
  1. Implicitly differentiating $D(p^*, F_L) = \mathrm{E}p^{*4} + \mathrm{Z}p^{*3} +
     \mathrm{H}p^{*2} + \Theta p^* + \mathrm{I} = 0$ with respect to $F_L$ gives
     $\frac{dp^*}{dF_L} = \frac{\Lambda}{\Sigma + \Pi}$ where $\Lambda = -M^2(p^* - R)^2 F_L$,
     $\Sigma = F_L^2 M^2(p^* - R)$, and
     $$\Pi = m^2\left(2k^2 p^{*3} + k^2 p^*(p_0^2 + 4Rp_0 - 3p^*(p_0 + R)) - p_0^2 R k^2\right).$$
     At $(p^*, F_L^*) = (0, 0)$, this true denominator evaluates to
     $\Sigma + \Pi = -m^2 p_0^2 R k^2 < 0$ for every $p_0 > R > 0$. In line 547, the displayed
     expression
     $\Pi_{\mathrm{paper}} = m^2(2k^4 p^3 + k^2 p(p_0^2 - 3p(p_0 + R)) + (4R - p_0)p_0 R k^2)$
     merges the $4Rp_0 k^2 p$ linear term into the constant term. In the proof of Corollary 4.1.1
     (lines 577–579), the paper states that choosing $p_0 \in (R, 4R)$ ensures
     $(0, 0) \in U = \{(p^*, F_L^*) \mid \Sigma + \Pi < 0\}$ via
     $\Sigma + \Pi = m^2(4R - p_0)p_0 R k^2 < 0$; however, for $p_0 \in (R, 4R)$ and $m, R, k > 0$,
     one has $4R - p_0 > 0$ and thus $m^2(4R - p_0)p_0 R k^2 > 0$.
  2. In Equation (10) (`initial_submission.tex:581-583`), the displayed formula for $h_1(0, 0)$
     (`saddleH1OriginFormula`) disagrees with both the true Fréchet Jacobian invariant
     `truePlanarSaddleH1` (which equals $0$ at $(0, 0)$) and the displayed Equation (7) invariant
     `planarSaddleH1` (which equals $k^2 p_0 M R^3 (m - 1) / m^2$, also $0$ at $m = 1$).
     In particular, at the Section 5 parameters $(1, 5, 5, 1, 10)$, $(0, 0) \notin S$ under the
     displayed Equation (7) entries (`sim_not_mem_planarSaddleSet_origin`), whereas $(0, 0) \in
     S_{\mathrm{true}}$ under the true Fréchet Jacobian.
  3. Because the circular latch profile $l^* = \sqrt{R^2 - (R - p^*)^2}$ is real-valued only for
     $p^* \in [0, 2R]$ (and physically latched for $p^* \in [0, R)$), the planar saddle sets
     `truePlanarSaddleSet` and `planarSaddleSet` enforce $0 \le p^* \le 2R$, and the Corollary
     4.1.1 neighborhood inclusions are stated on the physical restriction
     $V \cap ([0, R) \times \mathbb{R}) \subseteq U \cap S$. Likewise, at $F_L = 0$ where the
     moving fixed point coalesces to $0$ and vanishes for $F_L > 0$, `movingFixedPointPos` has
     derivative $0$ (`hasDerivAt_movingFixedPointPos_zero` and left derivative
     `hasDerivWithinAt_movingFixedPointPos_zero`), and `Bifurcation.IsBifurcationPoint` is proved
     both for the reduced moving-equilibrium residual `movingEquilibriumResidual`
     (`isBifurcationPoint_movingEquilibriumResidual_zero`, under all physical parameters
     $m, M, R, k > 0$, $p_0 > R$ via the physical moving branch) and for the full 1-DoF
     projectile equilibrium residual `projectileEquilibriumResidual`
     (`isBifurcationPoint_projectileEquilibriumResidual_zero`), for which $p^* = 0$ is a genuine
     global trivial branch (`isTrivialBranch_projectileEquilibriumResidual`).
- **Counterexamples & amended theorems** (`Papers.arxiv_2405_18421.Bifurcation`):
  - `implicit_deriv_quotient_eq_nominal` and `hasDerivAt_movingFixedPointPos` prove that the
    moving fixed-point trajectory genuinely satisfies $\frac{dp^*}{dF_L} = \frac{\Lambda}
    {\Sigma + \Pi}$ with the exact denominator term `nominalPi`.
  - `Papers.arxiv_2405_18421.corollary_bifurcation_paper_denom_pos_of_Ioo` proves that for $p_0 \in (R, 4R)$,
    $\Sigma(0, 0) + \Pi_{\mathrm{paper}}(0) = m^2(4R - p_0)p_0 R k^2 > 0$, so
    $(0, 0) \notin U_{\mathrm{paper}}$.
  - `Papers.arxiv_2405_18421.eq10_ne_truePlanarSaddleH1_origin` proves at the Section 5 parameters $(1, 5, 5, 1, 10)$ that
    `saddleH1OriginFormula` disagrees with both `truePlanarSaddleH1` and `planarSaddleH1` at
    $(0, 0)$, and `sim_not_mem_planarSaddleSet_origin` confirms $(0, 0) \notin S$ for the
    displayed Equation (7) entries while $(0, 0) \in S_{\mathrm{true}}$.
  - `Papers.arxiv_2405_18421.corollary_bifurcation_trueJacobian` proves Corollary 4.1.1 unconditionally for **all**
    physical parameters $m, M, R, k > 0$ and $p_0 > R$ under the true Fréchet Jacobian (producing
    an open neighborhood $V \subseteq \mathbb{R}^2$ of $(0, 0)$ whose physical restriction
    $V \cap ([0, R) \times \mathbb{R}) \subseteq U \cap S_{\mathrm{true}}$ consists of points
    with genuine real saddle eigenvalues), while
    `exists_open_nhds_zero_subset_nominalNegDenomSet_inter_saddleSet` and
    `exists_open_nhds_zero_subset_nominalNegDenomSetPaper_inter_saddleSet` record the displayed
    Equation (7) / $\Pi_{\mathrm{paper}}$ versions.

## Source & Attribution

- **Title**: *Bifurcations in Latch-Mediated Spring Actuation (LaMSA) Systems*
- **Author(s)**: Vittal Srinivasan, Nak-seung Patrick Hyun
- **Copyright**: Copyright © 2024 Vittal Srinivasan, Nak-seung Patrick Hyun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18421 (`arXiv:2405.18421v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, corollary, lemma, remark, and analytical claim from Sections 2–5 of
`arXiv:2405.18421v1` is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external megatheorems and no unproven conjecture hypotheses. The numerical
phase-portrait and nominal-equation quiver simulation plots in Section 5 (Figures 2–4) are
empirical simulation figures, while the corresponding analytical fixed-point benchmark
$(p^*(-15) \approx 4.64383)$, saddle eigenvalue verification, and boundary sensitivity
characterization ($\Lambda = 0$ at $p^* = R$ or $F_L^* = 0$) are formally proved. Statement
discrepancies in `arXiv:2405.18421v1` (in Equation (2)/Propositions 3.1–3.2, Equation (7), Lemma
3.3, Equation (9), Equation (10), and Corollary 4.1.1) are documented in
`## Formalization Notes` together with compiling counterexamples on genuine LaMSA
parameters and sharp amended statements.

## Section-to-Module Mapping

| Paper Section (`arXiv:2405.18421v1`) | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2: Mathematical Model Description | `Papers.arxiv_2405_18421.Model` | 4D state vector $x = (p, \dot{p}, l, \dot{l}) \in \mathbb{R}^4$ (`mkState`, `projPos`, `projVel`, `latchPos`, `latchVel`), holonomic contact constraint $h(q) = l^2 + (R - p)^2 - R^2$ (Equation (1), `holonomicConstraint`), circular latch profile $l = \sqrt{R^2 - (R - p)^2}$ (`latchPosOfProjPos`), Hookean spring force $F_s = -k(p - p_0)$ (`springForce`), constrained Lagrangian contact force $\tau = n_1 + g_1 F_s + g_2 F_L$ (`activeContactForce` for the displayed formula and `activeContactForceLagrangian` / `latchedVectorFieldLagrangian` for the exact Lagrangian $g_2 = -l/M$ form), latched manifold $\mathrm{M}$ and switching manifold $\partial \mathrm{M}$ (`latchedManifold`, `switchingManifold`), Definitions 1–2 (`IsLatchedMode`, `IsUnlatchedMode`), switched vector field $f(x, F_L)$ (Equation (2), `vectorField`), Remark 1 (`latchPos_bounds_of_holonomicConstraint_eq_zero`, `vectorField_projAccel_at_takeoff`), qualitative design/switching Remarks 2–3, and Remark 5 (`unlatchedVectorField_eq_zero_iff`). |
| Sections 3.1–3.2: Fixed Points in Latched Mode | `Papers.arxiv_2405_18421.FixedPoints` | Derivation of Equation (3) (`projectile_equilibrium_iff`, `IsMovingLatchedEquilibrium`), Proposition 3.1 and Equation (4) (`latchForce_nonpos_of_movingLatchedEquilibrium`, `latchForce_neg_of_pos_movingLatchedEquilibrium`, `latchForce_nonpos_of_vectorField_eq_zero`, `origin_vectorField_ne_zero_of_ne_zero`, `latchedVectorFieldLagrangian_eq_zero_of_balance`), Corollary 3.1.1 (`projPos_eq_zero_of_latchForce_eq_zero`, `projPos_eq_zero_of_isProjectileLatchedEquilibrium_zero`), two-point equilibrium set $E_{F_L^*}$ (Equation (5), `latchedEquilibriumPair`), 4th-degree equilibrium polynomial $D(p^*)$ (Equation (6), `fixedPointQuartic`), and Proposition 3.2 (`existsUnique_movingLatchedEquilibrium_Ioo`, `latchedEquilibriumPair_subset_latchedManifold`, `projectileLatchedEquilibrium_set_eq_pair`). |
| Section 3.3: Linearization & Saddle Eigenvalues | `Papers.arxiv_2405_18421.Linearization` | True Fréchet derivatives of `latchedVectorField` and `unlatchedVectorField` (`hasFDerivAt_latchedVectorField`, `fderiv_latchedVectorField_eq_latchedJacobian`, `hasFDerivAt_unlatchedVectorField`), $4 \times 4$ linearized Jacobian matrix $J$ (Equation (7), `latchedJacobian`, `trueJacobianA`/`B`/`Gamma`/`Delta` vs. displayed `jacobianA`/`B`/`Gamma`/`Delta`, `displayed_jacobian_ne_true_jacobian`, `displayed_jacobian_ne_true_jacobian_interior`), biquadratic characteristic polynomial $\lambda^4 - (A + \Delta)\lambda^2 + (A\Delta - B\Gamma)$ (Equation (8), `det_sub_latchedJacobian`, `latchedCharPoly_eq_zero_iff_exists_eigenvector`), Lemma 3.3 (`hasRealSaddleEigenvalues_iff_isInSaddleSet_of_disc_nonneg`, `hasRealSaddleEigenvalues_iff`, `hasRealSaddleEigenvalues_iff_exists_opposite_eigenvectors`, `trueJacobian_hasRealSaddleEigenvalues_of_movingLatchedEquilibrium`, `lemma_saddles_counterexample`), Remark 4 (`not_hasFourNegEigenvalues`), and Remark 5 (`unlatchedCharPoly_no_real_saddle`). |
| Section 4: Bifurcations in Contact Latch Model | `Papers.arxiv_2405_18421.Bifurcation` | Definition 3 (`HasBifurcation`, `HasFixedPointVanishingBifurcation`, and canonical `Bifurcation.IsBifurcationPoint` via `isBifurcationPoint_movingEquilibriumResidual_zero` and `isBifurcationPoint_projectileEquilibriumResidual_zero`), implicit differentiation of $D(p^*, F_L) = 0$ and genuine differentiability of $p^*(F_L)$ solving the nominal ODE $\frac{dp^*}{dF_L} = \frac{\Lambda}{\Sigma + \Pi}$ (Equation (9), `implicit_deriv_quotient_eq_nominal`, `hasDerivAt_movingFixedPointPos`, `hasDerivAt_movingFixedPointPos_zero`, `hasDerivWithinAt_movingFixedPointPos_zero`, `continuousOn_movingFixedPointPos`), Proposition 4.1 (`movingFixedPoint_bifurcation`, `movingFixedPointPos_strictAntiOn`, `not_exists_movingLatchedEquilibrium_of_pos`), and Corollary 4.1.1 with Equations (10)–(11) and Remark 6 (`corollary_bifurcation_trueJacobian` unconditionally for all $m, M, R, k > 0$ and $p_0 > R$, plus displayed-entry variants `exists_open_nhds_zero_subset_nominalNegDenomSet_inter_saddleSet`, `exists_open_nhds_zero_subset_nominalNegDenomSetPaper_inter_saddleSet`, `eq10_ne_truePlanarSaddleH1_origin`, `sim_not_mem_planarSaddleSet_origin`, `sim_params_satisfy_eq10_eq11`). |
| Section 5: Numerical Simulations | `Papers.arxiv_2405_18421.Bifurcation` | Verification of the benchmark parameters $(m, M, R, k, p_0) = (1, 5, 5, 1, 10)$ at $F_L = -15$, establishing $4.64382 < p^*(-15) < 4.64384$ (`sim_movingFixedPointPos_at_neg15_bounds`, matching $(p^*, F_L^*) = (4.64383, -15)$ in Figures 2–4), confirming genuine real saddle eigenvalues under both the true Fréchet Jacobian at the exact root $p^*(-15)$ (`sim_trueSaddle_at_neg15`) and the displayed Equation (7) entries at $(4.64383, -15)$ (`sim_saddle_at_neg15`), and verifying minimal sensitivity ($\Lambda = 0$) at the boundary conditions $p^* = R$ and $F_L^* = 0$ (`nominalLambda_eq_zero_iff`). |
