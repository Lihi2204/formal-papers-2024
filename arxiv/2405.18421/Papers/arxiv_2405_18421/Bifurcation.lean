module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittal Srinivasan, Nak-seung Patrick Hyun,
   "Bifurcations in Latch-Mediated Spring Actuation (LaMSA) Systems", arXiv:2405.18421 (v1),
   https://arxiv.org/abs/2405.18421v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Bifurcation.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2405_18421.Linearization

/-!
# Bifurcations and Numerical Simulation Benchmarks in the Contact Latch Model

This module formalizes Section 4 and the analytical benchmarks of Section 5 of Vittal Srinivasan
and Nak-seung Patrick Hyun,
*"Bifurcations in Latch-Mediated Spring Actuation (LaMSA) Systems"* (`arXiv:2405.18421v1`).

## Main declarations

* `Papers.arxiv_2405_18421.HasFixedPointVanishingBifurcation`,
  `Papers.arxiv_2405_18421.HasBifurcation`,
  `Papers.arxiv_2405_18421.movingEquilibriumResidual`,
  `Papers.arxiv_2405_18421.isBifurcationPoint_movingEquilibriumResidual_zero`,
  `Papers.arxiv_2405_18421.projectileEquilibriumResidual`,
  `Papers.arxiv_2405_18421.isBifurcationPoint_projectileEquilibriumResidual_zero`: Definition 3
  (`initial_submission.tex:508-514`), capturing both clauses (fixed-point creation/vanishing and
  stability change) and connecting directly to the canonical `Bifurcation.IsBifurcationPoint`
  predicate from `PaperLib.Analysis.Bifurcation.Basic`.
* `Papers.arxiv_2405_18421.quarticCoeffE`, `quarticCoeffZ`, `quarticCoeffH`,
  `quarticCoeffTheta`, `quarticCoeffI`: the coefficients $\mathrm{E}, \mathrm{Z}, \mathrm{H},
  \Theta, \mathrm{I}$ of $D(p^*) = 0$ and their $F_L$-derivatives
  $\dot{\mathrm{H}}, \dot{\Theta}, \dot{\mathrm{I}}$.
* `Papers.arxiv_2405_18421.nominalLambda`, `nominalSigma`, `nominalPi`, `nominalPiPaper`:
  the numerator $\Lambda$ and denominator terms $\Sigma, \Pi$ of the nominal ODE Equation (9).
* `Papers.arxiv_2405_18421.implicit_deriv_quotient_eq_nominal`,
  `Papers.arxiv_2405_18421.hasDerivAt_equilibriumLatchForce`,
  `Papers.arxiv_2405_18421.continuousOn_movingFixedPointPos`,
  `Papers.arxiv_2405_18421.hasDerivAt_movingFixedPointPos`,
  `Papers.arxiv_2405_18421.hasDerivAt_movingFixedPointPos_zero`,
  `Papers.arxiv_2405_18421.hasDerivWithinAt_movingFixedPointPos_zero`: proves that
  `movingFixedPointPos` is continuous on $(-\infty, 0]$ and genuinely solves the nominal ODE
  $\frac{dp^*}{dF_L} = \frac{\Lambda}{\Sigma + \Pi}$ on $(-\infty, 0)$ with derivative $0$ at
  $F_L = 0$.
* `movingFixedPoint_bifurcation`: Proposition 4.1, proving that the moving fixed point exists,
  solves Equation (9)
  with strictly negative derivative $\frac{dp^*}{dF_L} = \frac{\Lambda}{\Sigma + \Pi} < 0$ for
  $F_L < 0$, reaches $(p^*, F_L^*) = (0, 0)$ continuously at $F_L = 0$, vanishes for $F_L > 0$,
  and exhibits a bifurcation in the sense of both Definition 3 and
  `Bifurcation.IsBifurcationPoint`.
* `Papers.arxiv_2405_18421.truePlanarSaddleH1`, `truePlanarSaddleH2`, `truePlanarSaddleSet`,
  `Papers.arxiv_2405_18421.corollary_bifurcation_trueJacobian`: Corollary 4.1.1
  (`initial_submission.tex:572-589`) under the true Fréchet Jacobian, proving for all physical
  parameters $m, M, R, k > 0$ and $p_0 > R$ an open neighborhood
  $V \subseteq \mathbb{R}^2$ of $(0, 0)$ whose physical restriction $V \cap ([0, R) \times
  \mathbb{R})$ lies in $U \cap S_{\mathrm{true}}$ and has genuine real saddle eigenvalues,
  alongside displayed-formula variants and counterexample witnesses
  (`corollary_bifurcation_paper_denom_pos_of_Ioo`, `eq10_ne_truePlanarSaddleH1_origin`).
* `Papers.arxiv_2405_18421.sim_movingFixedPointPos_at_neg15_bounds`,
  `Papers.arxiv_2405_18421.sim_trueSaddle_at_neg15`,
  `Papers.arxiv_2405_18421.sim_saddle_at_neg15`: Section 5 verification of
  the benchmark $(m, M, R, k, p_0) = (1, 5, 5, 1, 10)$ at $F_L = -15$.

## Source correspondence

* Definition 3 (`initial_submission.tex:508-514`): `HasFixedPointVanishingBifurcation`,
  `HasBifurcation`, `isBifurcationPoint_movingEquilibriumResidual_zero`,
  `isBifurcationPoint_projectileEquilibriumResidual_zero`.
* Equation (9) (`initial_submission.tex:534-549`):
  `implicit_deriv_quotient_eq_nominal`, `nominalDenom_lt_zero_of_fixedPointQuartic_eq_zero`,
  `nominalSlope_lt_zero_of_movingLatchedEquilibrium`, `hasDerivAt_movingFixedPointPos`,
  `hasDerivAt_movingFixedPointPos_zero`, `hasDerivWithinAt_movingFixedPointPos_zero`.
* Proposition 4.1 (`initial_submission.tex:553-559`):
  `movingFixedPoint_bifurcation`, `continuousOn_movingFixedPointPos`,
  `movingFixedPointPos_strictAntiOn`, `not_exists_movingLatchedEquilibrium_of_pos`.
* Corollary 4.1.1 (`initial_submission.tex:572-589`), Equations (10)–(11), and Remark 6:
  `corollary_bifurcation_trueJacobian`,
  `exists_open_nhds_zero_subset_nominalNegDenomSet_inter_saddleSet`,
  `exists_open_nhds_zero_subset_nominalNegDenomSetPaper_inter_saddleSet`,
  `corollary_bifurcation_paper_denom_pos_of_Ioo`, `eq10_ne_truePlanarSaddleH1_origin`,
  `sim_not_mem_planarSaddleSet_origin`, `sim_params_satisfy_eq10_eq11`.
* Section 5 (`initial_submission.tex:638-668`):
  `sim_movingFixedPointPos_at_neg15_bounds`, `sim_trueSaddle_at_neg15`, `sim_saddle_at_neg15`,
  `nominalLambda_eq_zero_iff`.

## Formalization Notes

1. In Equation (9) (`initial_submission.tex:537-547`), substituting the
   quartic coefficients $\mathrm{E}, \mathrm{Z}, \mathrm{H}, \Theta$ of Equation (6) into
   $4\mathrm{E}p^{*3} + 3\mathrm{Z}p^{*2} + 2\mathrm{H}p^* + \Theta$ yields
   $\Pi = m^2(2k^2 p^{*3} + k^2 p^*(p_0^2 + 4Rp_0 - 3p^*(p_0 + R)) - p_0^2 R k^2)$
   (`implicit_deriv_quotient_eq_nominal`), which evaluates at $(p^*, F_L^*) = (0, 0)$ to
   $-m^2 p_0^2 R k^2 < 0$ for all $p_0 > R > 0$. The displayed formula for $\Pi$ in line 547 writes
   $2k^4 p^3$ and merges the $4Rp_0 k^2 p$ term into the constant term to obtain
   $(4R - p_0)p_0 R k^2$. Consequently, in the proof of Corollary 4.1.1
   (`initial_submission.tex:577-579`), choosing $p_0 \in (R, 4R)$ makes the displayed value
   $m^2(4R - p_0)p_0 R k^2 > 0$ rather than $< 0$ (`corollary_bifurcation_paper_denom_pos_of_Ioo`).
2. In Equations (10)–(11) (`initial_submission.tex:582-586`), the displayed expression for
   $h_1(0, 0)$ disagrees with both the true Jacobian invariant $h_{1,\mathrm{true}}(0, 0) = 0$ and
   the displayed Eq. (7) invariant `planarSaddleH1` (`eq10_ne_truePlanarSaddleH1_origin`).
   Moreover, at the Section 5 benchmark parameters $(1, 5, 5, 1, 10)$, $(0, 0)$ fails to lie in
   the displayed saddle set `planarSaddleSet` while lying in `truePlanarSaddleSet`
   (`sim_not_mem_planarSaddleSet_origin`). Under the true Fréchet Jacobian of
   `latchedVectorField`, Corollary 4.1.1 holds unconditionally for all $m, M, R, k > 0$ and
   $p_0 > R$ (`corollary_bifurcation_trueJacobian`), restricted to the physical domain
   $0 \le p^* < R$ where $l^* = \sqrt{R^2 - (R - p^*)^2}$ is non-totalized.
-/

public section

namespace Papers.arxiv_2405_18421

/-! ### Definition 3 (Bifurcation) -/

/-- **Definition 3 (Bifurcation via fixed-point vanishing)** (`initial_submission.tex:508-514`):
a parameterized family of equilibrium predicates `IsEq : ℝ → ℝ → Prop` (indexed by control
parameter $F_L$ and state coordinate $p$ in a domain $D$) undergoes a fixed-point vanishing
bifurcation at $F_{L,c}$ if a unique interior fixed point exists in $D \setminus \{0\}$ for every
$F_L < F_{L,c}$, coalesces to $0 \in D$ at $F_L = F_{L,c}$, and no fixed point exists in $D$ for
any $F_L > F_{L,c}$. -/
@[expose] def HasFixedPointVanishingBifurcation
    (D : Set ℝ) (IsEq : ℝ → ℝ → Prop) (F_Lc : ℝ) : Prop :=
  (∀ F_L < F_Lc, ∃! p, p ∈ D ∧ p ≠ 0 ∧ IsEq F_L p) ∧
    (∀ p ∈ D, IsEq F_Lc p ↔ p = 0) ∧
    (∀ F_L > F_Lc, ¬∃ p ∈ D, IsEq F_L p)

/-- **Definition 3 (Bifurcation)** (`initial_submission.tex:508-514`): a parameterized family of
equilibria `IsEq : ℝ → ℝ → Prop` with stability predicate `IsStable : ℝ → ℝ → Prop` on a domain
$D$ undergoes a bifurcation at control parameter $F_{L,c}$ when either
1. a fixed point vanishes or is created across $F_{L,c}$, or
2. the stability of a fixed-point branch changes across $F_{L,c}$. -/
@[expose] def HasBifurcation (D : Set ℝ) (IsEq IsStable : ℝ → ℝ → Prop) (F_Lc : ℝ) : Prop :=
  (HasFixedPointVanishingBifurcation D IsEq F_Lc ∨
    ((∀ F_L < F_Lc, ¬∃ p ∈ D, IsEq F_L p) ∧
      (∀ F_L > F_Lc, ∃! p, p ∈ D ∧ p ≠ 0 ∧ IsEq F_L p))) ∨
  (∃ p : ℝ → ℝ, (∀ F_L, p F_L ∈ D ∧ IsEq F_L (p F_L)) ∧
    (((∀ F_L < F_Lc, IsStable F_L (p F_L)) ∧ (∀ F_L > F_Lc, ¬IsStable F_L (p F_L))) ∨
      ((∀ F_L < F_Lc, ¬IsStable F_L (p F_L)) ∧ (∀ F_L > F_Lc, IsStable F_L (p F_L)))))

lemma HasFixedPointVanishingBifurcation.hasBifurcation {D : Set ℝ} {IsEq IsStable : ℝ → ℝ → Prop}
    {F_Lc : ℝ} (h : HasFixedPointVanishingBifurcation D IsEq F_Lc) :
    HasBifurcation D IsEq IsStable F_Lc :=
  Or.inl (Or.inl h)

/-- The scalar moving-equilibrium residual
$F(F_L, p^*) = F_s(p^*)\frac{\sqrt{R^2 - (R - p^*)^2}}{M} - \frac{p^* - R}{m} F_L$ from
Equation (3), matching the canonical `Bifurcation.IsBifurcationPoint` interface
on $\mathbb{R} \times \mathbb{R}$. -/
@[expose] noncomputable def movingEquilibriumResidual (m M R k p₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  springForce k p₀ q.2 * (latchPosOfProjPos R q.2 / M) - (q.2 - R) / m * q.1

lemma movingEquilibriumResidual_eq_zero_iff (m M R k p₀ F_L p : ℝ) :
    movingEquilibriumResidual m M R k p₀ (F_L, p) = 0 ↔
      IsMovingLatchedEquilibrium m M R k p₀ F_L p := by
  rw [movingEquilibriumResidual, isMovingLatchedEquilibrium_iff]
  exact sub_eq_zero

/-- The 1-DoF scalar projectile equilibrium residual
$F(F_L, p^*) = \sqrt{R^2 - (R - p^*)^2}\left(F_s(p^*)\frac{\sqrt{R^2 - (R - p^*)^2}}{M} -
\frac{p^* - R}{m} F_L\right)$
from the derivation of Equation (3) (`initial_submission.tex:224`), for which the stationary
equilibrium $p^* = 0$ is a genuine trivial solution branch $F(F_L, 0) = 0$ for all
$F_L \in \mathbb{R}$. -/
@[expose] noncomputable def projectileEquilibriumResidual (m M R k p₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  latchPosOfProjPos R q.2 *
    (springForce k p₀ q.2 * (latchPosOfProjPos R q.2 / M) - (q.2 - R) / m * q.1)

lemma isTrivialBranch_projectileEquilibriumResidual (m M R k p₀ : ℝ) :
    Bifurcation.IsTrivialBranch (projectileEquilibriumResidual m M R k p₀) := by
  intro F_L
  simp [projectileEquilibriumResidual]

lemma projectileEquilibriumResidual_eq_zero_iff {m M R k p₀ F_L p : ℝ}
    (hp₀ : 0 ≤ p) (hp₂ : p ≤ 2 * R) :
    projectileEquilibriumResidual m M R k p₀ (F_L, p) = 0 ↔
      p = 0 ∨ p = 2 * R ∨ IsMovingLatchedEquilibrium m M R k p₀ F_L p := by
  unfold projectileEquilibriumResidual
  rw [mul_eq_zero, latchPosOfProjPos_eq_zero_iff hp₀ hp₂, sub_eq_zero,
    isMovingLatchedEquilibrium_iff]
  tauto

/-! ### Implicit differentiation of $D(p^*, F_L) = 0$ and Nominal Equation (9) -/

/-- Quartic coefficient $\mathrm{E} = -k^2 / M^2$ of $p^{*4}$ in Equation (6)
(`initial_submission.tex:534`). -/
@[expose] noncomputable def quarticCoeffE (M k : ℝ) : ℝ :=
  -k ^ 2 / M ^ 2

/-- Cubic coefficient $\mathrm{Z} = \frac{2Rk^2}{M^2} + \frac{2k^2 p_0}{M^2}$ of $p^{*3}$ in
Equation (6) (`initial_submission.tex:534`). -/
@[expose] noncomputable def quarticCoeffZ (M R k p₀ : ℝ) : ℝ :=
  2 * R * k ^ 2 / M ^ 2 + 2 * k ^ 2 * p₀ / M ^ 2

/-- Quadratic coefficient $\mathrm{H} = -\left(\frac{F_L^2}{m^2} + \frac{k^2 p_0^2}{M^2} +
\frac{4Rk^2 p_0}{M^2}\right)$ of $p^{*2}$ in Equation (6) (`initial_submission.tex:534`). -/
@[expose] noncomputable def quarticCoeffH (m M R k p₀ F_L : ℝ) : ℝ :=
  -(F_L ^ 2 / m ^ 2 + k ^ 2 * p₀ ^ 2 / M ^ 2 + 4 * R * k ^ 2 * p₀ / M ^ 2)

/-- Linear coefficient $\Theta = \frac{2F_L^2 R}{m^2} + \frac{2Rk^2 p_0^2}{M^2}$ of $p^*$ in
Equation (6) (`initial_submission.tex:534`). -/
@[expose] noncomputable def quarticCoeffTheta (m M R k p₀ F_L : ℝ) : ℝ :=
  2 * F_L ^ 2 * R / m ^ 2 + 2 * R * k ^ 2 * p₀ ^ 2 / M ^ 2

/-- Constant term $\mathrm{I} = -\frac{F_L^2 R^2}{m^2}$ in Equation (6)
(`initial_submission.tex:534`). -/
@[expose] noncomputable def quarticCoeffI (m R F_L : ℝ) : ℝ :=
  -(F_L ^ 2 * R ^ 2 / m ^ 2)

/-- Expansion $D(p^*) = \mathrm{E}p^{*4} + \mathrm{Z}p^{*3} + \mathrm{H}p^{*2} + \Theta p^* +
\mathrm{I}$ (`initial_submission.tex:534`). -/
lemma fixedPointQuartic_eq_coeffs (m M R k p₀ F_L p : ℝ) :
    fixedPointQuartic m M R k p₀ F_L p =
      quarticCoeffE M k * p ^ 4 +
        quarticCoeffZ M R k p₀ * p ^ 3 +
        quarticCoeffH m M R k p₀ F_L * p ^ 2 +
        quarticCoeffTheta m M R k p₀ F_L * p +
        quarticCoeffI m R F_L := by
  rw [fixedPointQuartic_def]
  unfold quarticCoeffE quarticCoeffZ quarticCoeffH quarticCoeffTheta quarticCoeffI
  ring

/-- Derivative $\dot{\mathrm{H}} = -2F_L / m^2$ of $\mathrm{H}$ with respect to $F_L$
(`initial_submission.tex:539`). -/
@[expose] noncomputable def quarticCoeffHDot (m F_L : ℝ) : ℝ :=
  -2 * F_L / m ^ 2

/-- Derivative $\dot{\Theta} = 4RF_L / m^2$ of $\Theta$ with respect to $F_L$
(`initial_submission.tex:539`). -/
@[expose] noncomputable def quarticCoeffThetaDot (m R F_L : ℝ) : ℝ :=
  4 * R * F_L / m ^ 2

/-- Derivative $\dot{\mathrm{I}} = -2F_L R^2 / m^2$ of $\mathrm{I}$ with respect to $F_L$
(`initial_submission.tex:539`). -/
@[expose] noncomputable def quarticCoeffIDot (m R F_L : ℝ) : ℝ :=
  -2 * F_L * R ^ 2 / m ^ 2

/-- The numerator $\Lambda = -M^2(p^* - R)^2 F_L$ of the nominal ODE Equation (9)
(`initial_submission.tex:546`). -/
@[expose] def nominalLambda (M R p F_L : ℝ) : ℝ :=
  -M ^ 2 * (p - R) ^ 2 * F_L

/-- The force-dependent denominator term $\Sigma = F_L^2 M^2(p^* - R)$ of the nominal ODE
Equation (9) (`initial_submission.tex:546`). -/
@[expose] def nominalSigma (M R p F_L : ℝ) : ℝ :=
  F_L ^ 2 * M ^ 2 * (p - R)

/-- The exact spring-dependent denominator term
$\Pi = m^2\left(2k^2 p^{*3} + k^2 p^*(p_0^2 + 4Rp_0 - 3p^*(p_0 + R)) - p_0^2 R k^2\right)$
obtained by substituting $\mathrm{E}, \mathrm{Z}, \mathrm{H}, \Theta$ into
$4\mathrm{E}p^{*3} + 3\mathrm{Z}p^{*2} + 2\mathrm{H}p^* + \Theta$ in Equation (9). -/
@[expose] def nominalPi (m R k p₀ p : ℝ) : ℝ :=
  m ^ 2 * (2 * k ^ 2 * p ^ 3 + k ^ 2 * p * (p₀ ^ 2 + 4 * R * p₀ - 3 * p * (p₀ + R)) -
    p₀ ^ 2 * R * k ^ 2)

/-- The displayed spring-dependent denominator term
$\Pi_{\mathrm{paper}} = m^2\left(2k^4 p^3 + k^2 p(p_0^2 - 3p(p_0 + R)) +
(4R - p_0)p_0 R k^2\right)$ as written in `initial_submission.tex:547`. -/
@[expose] def nominalPiPaper (m R k p₀ p : ℝ) : ℝ :=
  m ^ 2 * (2 * k ^ 4 * p ^ 3 + k ^ 2 * p * (p₀ ^ 2 - 3 * p * (p₀ + R)) +
    (4 * R - p₀) * p₀ * R * k ^ 2)

/-- **Derivation of Equation (9)** (`initial_submission.tex:537-547`):
for $m \neq 0$ and $M \neq 0$, the implicit derivative quotient
$\frac{-(\dot{\mathrm{H}}p^{*2} + \dot{\Theta}p^* + \dot{\mathrm{I}})}{4\mathrm{E}p^{*3} +
3\mathrm{Z}p^{*2} + 2\mathrm{H}p^* + \Theta}$ simplifies to $\frac{\Lambda}{\Sigma + \Pi}$. -/
theorem implicit_deriv_quotient_eq_nominal {m M : ℝ} (R k p₀ p F_L : ℝ)
    (hm : m ≠ 0) (hM : M ≠ 0) (hden_ne : nominalSigma M R p F_L + nominalPi m R k p₀ p ≠ 0) :
    -(quarticCoeffHDot m F_L * p ^ 2 + quarticCoeffThetaDot m R F_L * p +
        quarticCoeffIDot m R F_L) /
      (4 * quarticCoeffE M k * p ^ 3 + 3 * quarticCoeffZ M R k p₀ * p ^ 2 +
        2 * quarticCoeffH m M R k p₀ F_L * p + quarticCoeffTheta m M R k p₀ F_L) =
      nominalLambda M R p F_L / (nominalSigma M R p F_L + nominalPi m R k p₀ p) := by
  have _ := hden_ne
  have hnum :
      -(quarticCoeffHDot m F_L * p ^ 2 + quarticCoeffThetaDot m R F_L * p +
          quarticCoeffIDot m R F_L) =
        (-2 / (m ^ 2 * M ^ 2)) * nominalLambda M R p F_L := by
    unfold quarticCoeffHDot quarticCoeffThetaDot quarticCoeffIDot nominalLambda
    field_simp [hm, hM]
    ring
  have hden :
      4 * quarticCoeffE M k * p ^ 3 + 3 * quarticCoeffZ M R k p₀ * p ^ 2 +
          2 * quarticCoeffH m M R k p₀ F_L * p + quarticCoeffTheta m M R k p₀ F_L =
        (-2 / (m ^ 2 * M ^ 2)) * (nominalSigma M R p F_L + nominalPi m R k p₀ p) := by
    unfold quarticCoeffE quarticCoeffZ quarticCoeffH quarticCoeffTheta nominalSigma nominalPi
    field_simp [hm, hM]
    ring
  rw [hnum, hden, mul_div_mul_left]
  exact div_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 2 hm) (pow_ne_zero 2 hM))

/-- Fundamental polynomial identity relating the nominal denominator $\Sigma + \Pi$ and the
quartic polynomial $D(p^*, F_L^*)$:
$$(R - p)(\Sigma + \Pi) - m^2 M^2 D(p, F_L) =
-m^2 k^2 (p_0 - p)\left((p_0 - R)R^2 + (R - p)^3\right).$$ -/
lemma sub_radius_mul_nominalDenom_sub_quartic {m M : ℝ} (R k p₀ p F_L : ℝ)
    (hm : m ≠ 0) (hM : M ≠ 0) :
    (R - p) * (nominalSigma M R p F_L + nominalPi m R k p₀ p) -
        m ^ 2 * M ^ 2 * fixedPointQuartic m M R k p₀ F_L p =
      -m ^ 2 * k ^ 2 * (p₀ - p) * ((p₀ - R) * R ^ 2 + (R - p) ^ 3) := by
  rw [fixedPointQuartic_def]
  unfold nominalSigma nominalPi
  field_simp [hm, hM]
  ring

/-- At every root $D(p^*, F_L^*) = 0$ with $p^* < R$, the nominal denominator $\Sigma + \Pi$ is
strictly negative ($\Sigma + \Pi < 0$). -/
theorem nominalDenom_lt_zero_of_fixedPointQuartic_eq_zero {m M R k p₀ p F_L : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) (hpR : p < R)
    (hD : fixedPointQuartic m M R k p₀ F_L p = 0) :
    nominalSigma M R p F_L + nominalPi m R k p₀ p < 0 := by
  have hid := sub_radius_mul_nominalDenom_sub_quartic R k p₀ p F_L hm.ne' hM.ne'
  rw [hD, mul_zero, sub_zero] at hid
  have hRp : 0 < R - p := sub_pos.mpr hpR
  have hp₀p : 0 < p₀ - p := by linarith
  have hinner : 0 < (p₀ - R) * R ^ 2 + (R - p) ^ 3 :=
    add_pos (mul_pos (sub_pos.mpr hp₀) (sq_pos_of_pos hR)) (pow_pos hRp 3)
  have hrhs : -m ^ 2 * k ^ 2 * (p₀ - p) * ((p₀ - R) * R ^ 2 + (R - p) ^ 3) < 0 := by
    have hpos : 0 < m ^ 2 * k ^ 2 * (p₀ - p) * ((p₀ - R) * R ^ 2 + (R - p) ^ 3) :=
      mul_pos (mul_pos (mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos hk)) hp₀p) hinner
    linarith
  rw [← hid] at hrhs
  exact neg_of_mul_neg_right hrhs hRp.le

/-- Along any interior moving fixed point $(p^*, F_L^*)$ with $p^* \in (0, R)$ and $F_L^* < 0$,
the nominal rate of change $\frac{dp^*}{dF_L} = \frac{\Lambda}{\Sigma + \Pi}$ is strictly
negative. -/
theorem nominalSlope_lt_zero_of_movingLatchedEquilibrium {m M R k p₀ p F_L : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀)
    (hp : p ∈ Set.Ioo 0 R) (hFL : F_L < 0)
    (heq : IsMovingLatchedEquilibrium m M R k p₀ F_L p) :
    nominalLambda M R p F_L / (nominalSigma M R p F_L + nominalPi m R k p₀ p) < 0 := by
  have hD : fixedPointQuartic m M R k p₀ F_L p = 0 :=
    (isMovingLatchedEquilibrium_iff_fixedPointQuartic_eq_zero hm hM hk hp₀
      hp.1.le hp.2.le hFL.le).mp heq
  have hden : nominalSigma M R p F_L + nominalPi m R k p₀ p < 0 :=
    nominalDenom_lt_zero_of_fixedPointQuartic_eq_zero hm hM hR hk hp₀ hp.2 hD
  have hnum : 0 < nominalLambda M R p F_L := by
    unfold nominalLambda
    have h1 : 0 < M ^ 2 * (p - R) ^ 2 :=
      mul_pos (sq_pos_of_pos hM) (sq_pos_of_ne_zero (sub_ne_zero.mpr hp.2.ne))
    nlinarith
  exact div_neg_of_pos_of_neg hnum hden

/-- **Sensitivity at boundary conditions** (`initial_submission.tex:661-664`): the numerator
$\Lambda = -M^2(p^* - R)^2 F_L$ of the nominal equation vanishes if and only if $p^* = R$ or
$F_L = 0$. -/
theorem nominalLambda_eq_zero_iff {M R p F_L : ℝ} (hM : 0 < M) :
    nominalLambda M R p F_L = 0 ↔ p = R ∨ F_L = 0 := by
  unfold nominalLambda
  simp only [mul_eq_zero, neg_eq_zero, sq_eq_zero_iff, sub_eq_zero, hM.ne', false_or]

/-! ### Moving Fixed-Point Trajectory and Proposition 4.1 -/

/-- The unique moving fixed-point position $p^*(F_L) \in [0, R)$ in the Latched Mode for
$F_L \le 0$ (and $0$ when $F_L \ge 0$ or the physical parameters are outside the valid domain). -/
@[expose] noncomputable def movingFixedPointPos (m M R k p₀ F_L : ℝ) : ℝ :=
  by
    classical
    exact if h : 0 < m ∧ 0 < M ∧ 0 < R ∧ 0 < k ∧ R < p₀ ∧ F_L < 0 then
      (existsUnique_movingLatchedEquilibrium_Ioo h.1 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2.1 h.2.2.2.2.2).choose
    else
      0

/-- The explicit equilibrium latch force
$F_L^*(p^*) = -\frac{m F_s(p^*) \sqrt{R^2 - (R - p^*)^2}}{M(R - p^*)}$ obtained by solving
Equation (3) for $F_L^*$ as a function of $p^* \in [0, R)$. -/
@[expose] noncomputable def equilibriumLatchForce (m M R k p₀ p : ℝ) : ℝ :=
  -(m * springForce k p₀ p * latchPosOfProjPos R p) / (M * (R - p))

lemma movingFixedPointPos_of_nonneg {m M R k p₀ F_L : ℝ} (hFL : 0 ≤ F_L) :
    movingFixedPointPos m M R k p₀ F_L = 0 := by
  unfold movingFixedPointPos
  split_ifs with h
  · linarith [h.2.2.2.2.2]
  · rfl

@[simp]
lemma movingFixedPointPos_zero (m M R k p₀ : ℝ) :
    movingFixedPointPos m M R k p₀ 0 = 0 :=
  movingFixedPointPos_of_nonneg le_rfl

lemma movingFixedPointPos_spec {m M R k p₀ F_L : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) (hFL : F_L < 0) :
    movingFixedPointPos m M R k p₀ F_L ∈ Set.Ioo 0 R ∧
      IsMovingLatchedEquilibrium m M R k p₀ F_L (movingFixedPointPos m M R k p₀ F_L) := by
  have hcond : 0 < m ∧ 0 < M ∧ 0 < R ∧ 0 < k ∧ R < p₀ ∧ F_L < 0 :=
    ⟨hm, hM, hR, hk, hp₀, hFL⟩
  unfold movingFixedPointPos
  split_ifs
  exact (existsUnique_movingLatchedEquilibrium_Ioo hm hM hR hk hp₀ hFL).choose_spec.1

lemma movingFixedPointPos_eq_of_isMovingLatchedEquilibrium {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) (hFL : F_L < 0)
    (hp : p ∈ Set.Ioo 0 R) (heq : IsMovingLatchedEquilibrium m M R k p₀ F_L p) :
    p = movingFixedPointPos m M R k p₀ F_L := by
  have hcond : 0 < m ∧ 0 < M ∧ 0 < R ∧ 0 < k ∧ R < p₀ ∧ F_L < 0 :=
    ⟨hm, hM, hR, hk, hp₀, hFL⟩
  unfold movingFixedPointPos
  split_ifs
  exact (existsUnique_movingLatchedEquilibrium_Ioo hm hM hR hk hp₀ hFL).choose_spec.2 p ⟨hp, heq⟩

lemma isMovingLatchedEquilibrium_iff_eq_equilibriumLatchForce {m M R k p₀ F_L p : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hpR : p < R) :
    IsMovingLatchedEquilibrium m M R k p₀ F_L p ↔
      F_L = equilibriumLatchForce m M R k p₀ p := by
  rw [isMovingLatchedEquilibrium_iff]
  unfold equilibriumLatchForce
  have hRp : R - p ≠ 0 := (sub_pos.mpr hpR).ne'
  have hmR : p - R ≠ 0 := (sub_neg.mpr hpR).ne
  constructor
  · intro h
    rw [eq_div_iff (mul_ne_zero hM.ne' hRp)]
    have h1 :
        springForce k p₀ p * (latchPosOfProjPos R p / M) * (m * M) =
          (p - R) / m * F_L * (m * M) := by
      rw [h]
    have h2 : springForce k p₀ p * (latchPosOfProjPos R p / M) * (m * M) =
        m * springForce k p₀ p * latchPosOfProjPos R p := by
      field_simp [hM.ne']
    have h3 : (p - R) / m * F_L * (m * M) = F_L * (M * (p - R)) := by
      field_simp [hm.ne']
    rw [h2, h3] at h1
    linarith
  · rintro rfl
    field_simp [hm.ne', hM.ne', hRp, hmR]
    ring

/-- The equilibrium latch force $F_L^*(p^*)$ is strictly decreasing as $p^*$ increases in
$[0, R)$. -/
theorem equilibriumLatchForce_strictAntiOn {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hk : 0 < k) (hp₀ : R < p₀) :
    StrictAntiOn (equilibriumLatchForce m M R k p₀) (Set.Ico 0 R) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  unfold equilibriumLatchForce
  have hRp₁ : 0 < R - p₁ := sub_pos.mpr hp₁.2
  have hRp₂ : 0 < R - p₂ := sub_pos.mpr hp₂.2
  have hFs₁ : 0 < springForce k p₀ p₁ := springForce_pos hk (lt_trans hp₁.2 hp₀)
  have hrat_lt : springForce k p₀ p₁ / (R - p₁) < springForce k p₀ p₂ / (R - p₂) := by
    rw [springForce_eq_mul_sub, springForce_eq_mul_sub, div_lt_div_iff₀ hRp₁ hRp₂]
    have hdiff :
        k * (p₀ - p₂) * (R - p₁) - k * (p₀ - p₁) * (R - p₂) =
          k * (p₀ - R) * (p₂ - p₁) := by ring
    have hpos : 0 < k * (p₀ - R) * (p₂ - p₁) :=
      mul_pos (mul_pos hk (sub_pos.mpr hp₀)) (sub_pos.mpr hlt)
    linarith
  have hl_nonneg : 0 ≤ latchPosOfProjPos R p₁ := latchPosOfProjPos_nonneg R p₁
  have hl_lt : latchPosOfProjPos R p₁ < latchPosOfProjPos R p₂ :=
    latchPosOfProjPos_lt_latchPosOfProjPos hp₁.1 hp₂.2.le hlt
  have hprod_lt :
      springForce k p₀ p₁ / (R - p₁) * latchPosOfProjPos R p₁ <
        springForce k p₀ p₂ / (R - p₂) * latchPosOfProjPos R p₂ :=
    mul_lt_mul'' hrat_lt hl_lt (div_pos hFs₁ hRp₁).le hl_nonneg
  have hmM : 0 < m / M := div_pos hm hM
  have hscaled := mul_lt_mul_of_pos_left hprod_lt hmM
  have hrew : ∀ p (hRp : R - p ≠ 0),
      -(m * springForce k p₀ p * latchPosOfProjPos R p) / (M * (R - p)) =
        -(m / M * (springForce k p₀ p / (R - p) * latchPosOfProjPos R p)) := by
    intro p hRp
    field_simp [hM.ne', hRp]
  rw [hrew p₂ hRp₂.ne', hrew p₁ hRp₁.ne']
  linarith

/-- As the latch force $F_L \le 0$ increases toward $0$, the moving fixed point
$p^*(F_L) \in [0, R)$ strictly decreases toward $0$. -/
theorem movingFixedPointPos_strictAntiOn {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) :
    StrictAntiOn (movingFixedPointPos m M R k p₀) (Set.Iic 0) := by
  intro F₁ hF₁ F₂ hF₂ hlt
  have hF₁_neg : F₁ < 0 := lt_of_lt_of_le hlt hF₂
  have hspec₁ := movingFixedPointPos_spec hm hM hR hk hp₀ hF₁_neg
  have hF₁_eq : F₁ = equilibriumLatchForce m M R k p₀ (movingFixedPointPos m M R k p₀ F₁) :=
    (isMovingLatchedEquilibrium_iff_eq_equilibriumLatchForce hm hM hspec₁.1.2).mp hspec₁.2
  rcases eq_or_lt_of_le hF₂ with rfl | hF₂_neg
  · rw [movingFixedPointPos_zero]
    exact hspec₁.1.1
  · have hspec₂ := movingFixedPointPos_spec hm hM hR hk hp₀ hF₂_neg
    have hF₂_eq : F₂ = equilibriumLatchForce m M R k p₀ (movingFixedPointPos m M R k p₀ F₂) :=
      (isMovingLatchedEquilibrium_iff_eq_equilibriumLatchForce hm hM hspec₂.1.2).mp hspec₂.2
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with heq | hgt
    · rw [hF₁_eq, hF₂_eq, heq] at hlt
      exact lt_irrefl _ hlt
    · have hanti := equilibriumLatchForce_strictAntiOn hm hM hk hp₀
        ⟨hspec₁.1.1.le, hspec₁.1.2⟩ ⟨hspec₂.1.1.le, hspec₂.1.2⟩ hgt
      rw [← hF₁_eq, ← hF₂_eq] at hanti
      linarith

/-- Exact derivative of the equilibrium latch force $F_L^*(p)$ for $p \in (0, R)$:
$$\frac{d F_L^*}{dp}(p) =
-\frac{m k ((p_0 - R) R^2 + (R - p)^3)}{M (R - p)^2 \sqrt{R^2 - (R - p)^2}}.$$ -/
theorem hasDerivAt_equilibriumLatchForce {m M R k p₀ p : ℝ}
    (hM : 0 < M) (hp : p ∈ Set.Ioo 0 R) :
    HasDerivAt (equilibriumLatchForce m M R k p₀)
      (-(m * k * ((p₀ - R) * R ^ 2 + (R - p) ^ 3)) /
        (M * (R - p) ^ 2 * latchPosOfProjPos R p)) p := by
  have hRp : 0 < R - p := sub_pos.mpr hp.2
  have hrad_pos : 0 < R ^ 2 - (R - p) ^ 2 := by
    have hfac : R ^ 2 - (R - p) ^ 2 = p * (2 * R - p) := by ring
    rw [hfac]
    exact mul_pos hp.1 (by linarith [hp.1, hp.2])
  have hl_pos : 0 < latchPosOfProjPos R p := by
    rw [latchPosOfProjPos_def]
    exact Real.sqrt_pos.mpr hrad_pos
  have hl_sq : (latchPosOfProjPos R p) ^ 2 = R ^ 2 - (R - p) ^ 2 :=
    sq_latchPosOfProjPos hp.1.le (by linarith [hp.1, hp.2])
  have h_sub : HasDerivAt (fun x : ℝ => R - x) (-1) p := by
    simpa using (hasDerivAt_const p R).fun_sub (hasDerivAt_id p)
  have h_sq : HasDerivAt (fun x : ℝ => (R - x) ^ 2) (2 * (R - p) * (-1)) p := by
    simpa using h_sub.fun_pow 2
  have h_rad : HasDerivAt (fun x : ℝ => R ^ 2 - (R - x) ^ 2) (2 * (R - p)) p := by
    convert (hasDerivAt_const p (R ^ 2)).fun_sub h_sq using 1
    ring
  have h_l : HasDerivAt (fun x : ℝ => latchPosOfProjPos R x)
      ((2 * (R - p)) / (2 * latchPosOfProjPos R p)) p := by
    simpa [latchPosOfProjPos_def] using h_rad.sqrt hrad_pos.ne'
  have h_Fs : HasDerivAt (fun x : ℝ => springForce k p₀ x) (-k) p := by
    have h1 : HasDerivAt (fun x : ℝ => k * (p₀ - x)) (k * (0 - 1)) p :=
      ((hasDerivAt_const p p₀).fun_sub (hasDerivAt_id p)).const_mul k
    convert h1 using 1
    · ext x
      exact springForce_eq_mul_sub k p₀ x
    · ring
  have h_prod : HasDerivAt (fun x : ℝ => -(m * springForce k p₀ x * latchPosOfProjPos R x))
      (-(m * (-k * latchPosOfProjPos R p +
        springForce k p₀ p * ((2 * (R - p)) / (2 * latchPosOfProjPos R p))))) p := by
    have hmul := (h_Fs.const_mul m).fun_mul h_l
    convert hmul.fun_neg using 1
    ring
  have h_den : HasDerivAt (fun x : ℝ => M * (R - x)) (-M) p := by
    convert h_sub.const_mul M using 1
    ring
  have h_div := h_prod.fun_div h_den (mul_ne_zero hM.ne' hRp.ne')
  unfold equilibriumLatchForce
  convert h_div using 1
  rw [springForce_eq_mul_sub]
  field_simp [hM.ne', hRp.ne', hl_pos.ne']
  ring_nf
  rw [hl_sq]
  ring

/-- Quadratic upper bound on `movingFixedPointPos` near $F_L = 0$: for all $F_L \in \mathbb{R}$,
$$0 \le p^*(F_L) \le \frac{M^2 R}{m^2 k^2 (p_0 - R)^2} F_L^2.$$ -/
theorem movingFixedPointPos_le_quadratic {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) (F_L : ℝ) :
    0 ≤ movingFixedPointPos m M R k p₀ F_L ∧
      movingFixedPointPos m M R k p₀ F_L ≤
        M ^ 2 * R / (m ^ 2 * k ^ 2 * (p₀ - R) ^ 2) * F_L ^ 2 := by
  have hC_nonneg : 0 ≤ M ^ 2 * R / (m ^ 2 * k ^ 2 * (p₀ - R) ^ 2) := by
    apply div_nonneg (mul_nonneg (sq_nonneg M) hR.le)
    exact mul_nonneg (mul_nonneg (sq_nonneg m) (sq_nonneg k)) (sq_nonneg _)
  by_cases hFL : F_L < 0
  · set p := movingFixedPointPos m M R k p₀ F_L
    have hspec := movingFixedPointPos_spec hm hM hR hk hp₀ hFL
    have hF_eq : F_L = equilibriumLatchForce m M R k p₀ p :=
      (isMovingLatchedEquilibrium_iff_eq_equilibriumLatchForce hm hM hspec.1.2).mp hspec.2
    have hRp_pos : 0 < R - p := sub_pos.mpr hspec.1.2
    have hRp_le : R - p ≤ R := by linarith [hspec.1.1]
    have hl_sq : (latchPosOfProjPos R p) ^ 2 = p * (2 * R - p) := by
      rw [sq_latchPosOfProjPos hspec.1.1.le (by linarith [hspec.1.1, hspec.1.2])]
      ring
    have hF_sq :
        F_L ^ 2 =
          m ^ 2 * k ^ 2 * (p₀ - p) ^ 2 * (p * (2 * R - p)) / (M ^ 2 * (R - p) ^ 2) := by
      rw [hF_eq, equilibriumLatchForce, springForce_eq_mul_sub, div_pow, neg_sq]
      have h1 : (m * (k * (p₀ - p)) * latchPosOfProjPos R p) ^ 2 =
          m ^ 2 * k ^ 2 * (p₀ - p) ^ 2 * (latchPosOfProjPos R p) ^ 2 := by ring
      rw [h1, hl_sq]
      ring
    have h_p₀p_ge : (p₀ - R) ^ 2 ≤ (p₀ - p) ^ 2 :=
      pow_le_pow_left₀ (sub_pos.mpr hp₀).le (by linarith [hspec.1.2]) 2
    have h_2Rp_ge : R ≤ 2 * R - p := by linarith [hspec.1.2]
    have h_num_ge :
        m ^ 2 * k ^ 2 * (p₀ - R) ^ 2 * (p * R) ≤
          m ^ 2 * k ^ 2 * (p₀ - p) ^ 2 * (p * (2 * R - p)) := by
      have h1 : (p₀ - R) ^ 2 * (p * R) ≤ (p₀ - p) ^ 2 * (p * (2 * R - p)) :=
        mul_le_mul h_p₀p_ge (mul_le_mul_of_nonneg_left h_2Rp_ge hspec.1.1.le)
          (mul_nonneg hspec.1.1.le hR.le) (sq_nonneg _)
      have hmk : 0 ≤ m ^ 2 * k ^ 2 := mul_nonneg (sq_nonneg m) (sq_nonneg k)
      have := mul_le_mul_of_nonneg_left h1 hmk
      linarith
    have h_den_le : M ^ 2 * (R - p) ^ 2 ≤ M ^ 2 * R ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRp_pos.le hRp_le 2) (sq_nonneg M)
    have h_den_pos : 0 < M ^ 2 * (R - p) ^ 2 :=
      mul_pos (sq_pos_of_pos hM) (sq_pos_of_pos hRp_pos)
    have h_lb : m ^ 2 * k ^ 2 * (p₀ - R) ^ 2 * (p * R) / (M ^ 2 * R ^ 2) ≤ F_L ^ 2 := by
      rw [hF_sq]
      calc
        m ^ 2 * k ^ 2 * (p₀ - R) ^ 2 * (p * R) / (M ^ 2 * R ^ 2)
            ≤ m ^ 2 * k ^ 2 * (p₀ - R) ^ 2 * (p * R) / (M ^ 2 * (R - p) ^ 2) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg m) (sq_nonneg k)) (sq_nonneg _))
              (mul_nonneg hspec.1.1.le hR.le))
            h_den_pos h_den_le
        _ ≤ m ^ 2 * k ^ 2 * (p₀ - p) ^ 2 * (p * (2 * R - p)) / (M ^ 2 * (R - p) ^ 2) :=
          div_le_div_of_nonneg_right h_num_ge h_den_pos.le
    refine ⟨hspec.1.1.le, ?_⟩
    have hden_c : 0 < m ^ 2 * k ^ 2 * (p₀ - R) ^ 2 :=
      mul_pos (mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos hk)) (sq_pos_of_pos (sub_pos.mpr hp₀))
    have hMR2 : 0 < M ^ 2 * R ^ 2 := mul_pos (sq_pos_of_pos hM) (sq_pos_of_pos hR)
    have hmul : m ^ 2 * k ^ 2 * (p₀ - R) ^ 2 * (p * R) ≤ F_L ^ 2 * (M ^ 2 * R ^ 2) :=
      (div_le_iff₀ hMR2).mp h_lb
    have hmul' : p * (m ^ 2 * k ^ 2 * (p₀ - R) ^ 2) ≤ M ^ 2 * R * F_L ^ 2 := by
      nlinarith
    calc
      p ≤ M ^ 2 * R * F_L ^ 2 / (m ^ 2 * k ^ 2 * (p₀ - R) ^ 2) :=
        (le_div_iff₀ hden_c).mpr hmul'
      _ = M ^ 2 * R / (m ^ 2 * k ^ 2 * (p₀ - R) ^ 2) * F_L ^ 2 := by ring
  · push Not at hFL
    rw [movingFixedPointPos_of_nonneg hFL]
    exact ⟨le_rfl, mul_nonneg hC_nonneg (sq_nonneg F_L)⟩

/-- At the bifurcation point $F_L = 0$, the moving fixed point trajectory $p^*(F_L)$ is
differentiable with derivative $0$ (matching $\Lambda(0, 0) = 0$ in Equation (9)). -/
theorem hasDerivAt_movingFixedPointPos_zero {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) :
    HasDerivAt (movingFixedPointPos m M R k p₀) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set C := M ^ 2 * R / (m ^ 2 * k ^ 2 * (p₀ - R) ^ 2)
  have hC : 0 ≤ C := by
    apply div_nonneg (mul_nonneg (sq_nonneg M) hR.le)
    exact mul_nonneg (mul_nonneg (sq_nonneg m) (sq_nonneg k)) (sq_nonneg _)
  have h_tendsto_zero : Filter.Tendsto (fun t : ℝ => C * |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
    have hcont : ContinuousAt (fun t : ℝ => C * |t|) 0 :=
      (continuous_const.mul continuous_abs).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h_tendsto_zero
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_ne : t ≠ 0 := ht
  have hbound := movingFixedPointPos_le_quadratic hm hM hR hk hp₀ t
  rw [zero_add, movingFixedPointPos_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_inv, abs_of_nonneg hbound.1]
  have habs_pos : 0 < |t| := abs_pos.mpr ht_ne
  calc
    |t|⁻¹ * movingFixedPointPos m M R k p₀ t
        ≤ |t|⁻¹ * (C * t ^ 2) := mul_le_mul_of_nonneg_left hbound.2 (inv_nonneg.mpr habs_pos.le)
    _ = |t|⁻¹ * (C * |t| ^ 2) := by rw [sq_abs]
    _ = C * |t| := by
      field_simp [habs_pos.ne']

/-- At the bifurcation point $F_L = 0$, the moving fixed point trajectory $p^*(F_L)$ has
left derivative $0$ along $(-\infty, 0]$ (matching $\Lambda(0, 0) = 0$ in Equation (9)). -/
theorem hasDerivWithinAt_movingFixedPointPos_zero {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) :
    HasDerivWithinAt (movingFixedPointPos m M R k p₀) 0 (Set.Iic 0) 0 :=
  (hasDerivAt_movingFixedPointPos_zero hm hM hR hk hp₀).hasDerivWithinAt

/-- The moving fixed-point position $p^*(F_L)$ is continuous at every $F_L < 0$. -/
theorem continuousAt_movingFixedPointPos_of_neg {m M R k p₀ F_L : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) (hFL : F_L < 0) :
    ContinuousAt (movingFixedPointPos m M R k p₀) F_L := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set p := movingFixedPointPos m M R k p₀ F_L with hp_def
  have hspec := movingFixedPointPos_spec hm hM hR hk hp₀ hFL
  have hF_eq : F_L = equilibriumLatchForce m M R k p₀ p :=
    (isMovingLatchedEquilibrium_iff_eq_equilibriumLatchForce hm hM hspec.1.2).mp hspec.2
  set p₁ := max (p / 2) (p - ε / 2)
  set p₂ := min ((p + R) / 2) (p + ε / 2)
  have hp₁_pos : 0 < p₁ := lt_max_of_lt_left (half_pos hspec.1.1)
  have hp₁_lt : p₁ < p := max_lt (half_lt_self hspec.1.1) (by linarith)
  have hp_lt₂ : p < p₂ := lt_min (by linarith [hspec.1.2]) (by linarith)
  have hp₂_ltR : p₂ < R := lt_of_le_of_lt (min_le_left _ _) (by linarith [hspec.1.2])
  set F₁ := equilibriumLatchForce m M R k p₀ p₂
  set F₂ := equilibriumLatchForce m M R k p₀ p₁
  have hanti := equilibriumLatchForce_strictAntiOn hm hM hk hp₀
  have hF₁_lt : F₁ < F_L := by
    rw [hF_eq]
    exact hanti ⟨hspec.1.1.le, hspec.1.2⟩ ⟨(lt_trans hspec.1.1 hp_lt₂).le, hp₂_ltR⟩ hp_lt₂
  have hF_lt₂ : F_L < F₂ := by
    rw [hF_eq]
    exact hanti ⟨hp₁_pos.le, lt_trans hp₁_lt hspec.1.2⟩ ⟨hspec.1.1.le, hspec.1.2⟩ hp₁_lt
  have hF₂_neg : F₂ < 0 := by
    have h0 : equilibriumLatchForce m M R k p₀ 0 = 0 := by
      unfold equilibriumLatchForce
      simp [latchPosOfProjPos_zero]
    rw [← h0]
    exact hanti ⟨le_rfl, hR⟩ ⟨hp₁_pos.le, lt_trans hp₁_lt hspec.1.2⟩ hp₁_pos
  have hpF₁ : movingFixedPointPos m M R k p₀ F₁ = p₂ :=
    (movingFixedPointPos_eq_of_isMovingLatchedEquilibrium hm hM hR hk hp₀
      (lt_trans hF₁_lt hFL) ⟨lt_trans hspec.1.1 hp_lt₂, hp₂_ltR⟩
      ((isMovingLatchedEquilibrium_iff_eq_equilibriumLatchForce hm hM hp₂_ltR).mpr rfl)).symm
  have hpF₂ : movingFixedPointPos m M R k p₀ F₂ = p₁ :=
    (movingFixedPointPos_eq_of_isMovingLatchedEquilibrium hm hM hR hk hp₀
      hF₂_neg ⟨hp₁_pos, lt_trans hp₁_lt hspec.1.2⟩
      ((isMovingLatchedEquilibrium_iff_eq_equilibriumLatchForce hm hM
        (lt_trans hp₁_lt hspec.1.2)).mpr rfl)).symm
  refine ⟨min (F_L - F₁) (F₂ - F_L), lt_min (sub_pos.mpr hF₁_lt) (sub_pos.mpr hF_lt₂), ?_⟩
  intro F hF
  rw [Real.dist_eq] at hF ⊢
  have hF_abs := abs_lt.mp hF
  have hF₁_lt_F : F₁ < F := by linarith [min_le_left (F_L - F₁) (F₂ - F_L)]
  have hF_lt_F₂ : F < F₂ := by linarith [min_le_right (F_L - F₁) (F₂ - F_L)]
  have hanti_p := movingFixedPointPos_strictAntiOn hm hM hR hk hp₀
  have hp_gt : p₁ < movingFixedPointPos m M R k p₀ F := by
    rw [← hpF₂]
    exact hanti_p (lt_trans hF_lt_F₂ hF₂_neg).le hF₂_neg.le hF_lt_F₂
  have hp_lt : movingFixedPointPos m M R k p₀ F < p₂ := by
    rw [← hpF₁]
    exact hanti_p (lt_trans hF₁_lt hFL).le (lt_trans hF_lt_F₂ hF₂_neg).le hF₁_lt_F
  rw [abs_lt]
  constructor
  · linarith [le_max_right (p / 2) (p - ε / 2)]
  · linarith [min_le_right ((p + R) / 2) (p + ε / 2)]

/-- The moving fixed-point trajectory $p^*(F_L)$ is continuous on $(-\infty, 0]$. -/
theorem continuousOn_movingFixedPointPos {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) :
    ContinuousOn (movingFixedPointPos m M R k p₀) (Set.Iic 0) := by
  intro F hF
  rcases eq_or_lt_of_le hF with rfl | hF_neg
  · exact (hasDerivAt_movingFixedPointPos_zero hm hM hR hk hp₀).continuousAt.continuousWithinAt
  · exact (continuousAt_movingFixedPointPos_of_neg hm hM hR hk hp₀ hF_neg).continuousWithinAt

/-- **Solution of the nominal ODE Equation (9)** (`initial_submission.tex:534-549`): for every
$F_L < 0$, the moving fixed-point trajectory $p^*(F_L) \in (0, R)$ is differentiable with exact
derivative $\frac{dp^*}{dF_L}(F_L) = \frac{\Lambda(p^*(F_L), F_L)}{\Sigma(p^*(F_L), F_L) +
\Pi(p^*(F_L))}$. -/
theorem hasDerivAt_movingFixedPointPos {m M R k p₀ F_L : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) (hFL : F_L < 0) :
    let p := movingFixedPointPos m M R k p₀ F_L
    HasDerivAt (movingFixedPointPos m M R k p₀)
      (nominalLambda M R p F_L / (nominalSigma M R p F_L + nominalPi m R k p₀ p)) F_L := by
  dsimp only
  set p := movingFixedPointPos m M R k p₀ F_L with hp_def
  have hspec := movingFixedPointPos_spec hm hM hR hk hp₀ hFL
  rw [← hp_def] at hspec
  have hcont : ContinuousAt (movingFixedPointPos m M R k p₀) F_L :=
    continuousAt_movingFixedPointPos_of_neg hm hM hR hk hp₀ hFL
  have hf := hasDerivAt_equilibriumLatchForce (m := m) (k := k) (p₀ := p₀) hM hspec.1
  have hRp : 0 < R - p := sub_pos.mpr hspec.1.2
  have hl_pos : 0 < latchPosOfProjPos R p := by
    rw [latchPosOfProjPos_def]
    apply Real.sqrt_pos.mpr
    have : R ^ 2 - (R - p) ^ 2 = p * (2 * R - p) := by ring
    rw [this]
    exact mul_pos hspec.1.1 (by linarith [hspec.1.1, hspec.1.2])
  have hinner_pos : 0 < (p₀ - R) * R ^ 2 + (R - p) ^ 3 :=
    add_pos (mul_pos (sub_pos.mpr hp₀) (sq_pos_of_pos hR)) (pow_pos hRp 3)
  have hf'_ne :
      -(m * k * ((p₀ - R) * R ^ 2 + (R - p) ^ 3)) /
        (M * (R - p) ^ 2 * latchPosOfProjPos R p) ≠ 0 := by
    apply div_ne_zero
    · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hm.ne' hk.ne') hinner_pos.ne')
    · exact mul_ne_zero (mul_ne_zero hM.ne' (pow_ne_zero 2 hRp.ne')) hl_pos.ne'
  have hfg :
      ∀ᶠ y in nhds F_L,
        equilibriumLatchForce m M R k p₀ (movingFixedPointPos m M R k p₀ y) = y := by
    filter_upwards [Iio_mem_nhds hFL] with y hy
    have hsy := movingFixedPointPos_spec hm hM hR hk hp₀ hy
    exact ((isMovingLatchedEquilibrium_iff_eq_equilibriumLatchForce hm hM hsy.1.2).mp hsy.2).symm
  have hf' : HasDerivAt (equilibriumLatchForce m M R k p₀)
      (-(m * k * ((p₀ - R) * R ^ 2 + (R - p) ^ 3)) /
        (M * (R - p) ^ 2 * latchPosOfProjPos R p)) (movingFixedPointPos m M R k p₀ F_L) := by
    rwa [← hp_def]
  have hinv := HasDerivAt.of_local_left_inverse hcont hf' hf'_ne hfg
  convert hinv using 1
  have hD : fixedPointQuartic m M R k p₀ F_L p = 0 :=
    (isMovingLatchedEquilibrium_iff_fixedPointQuartic_eq_zero hm hM hk hp₀
      hspec.1.1.le hspec.1.2.le hFL.le).mp hspec.2
  have hden_id := sub_radius_mul_nominalDenom_sub_quartic R k p₀ p F_L hm.ne' hM.ne'
  rw [hD, mul_zero, sub_zero] at hden_id
  have hden_eq :
      nominalSigma M R p F_L + nominalPi m R k p₀ p =
        -m ^ 2 * k ^ 2 * (p₀ - p) * ((p₀ - R) * R ^ 2 + (R - p) ^ 3) / (R - p) := by
    rw [eq_div_iff hRp.ne']
    linarith
  have hF_eq : F_L = -(m * k * (p₀ - p) * latchPosOfProjPos R p) / (M * (R - p)) := by
    have h1 := (isMovingLatchedEquilibrium_iff_eq_equilibriumLatchForce hm hM hspec.1.2).mp hspec.2
    rw [h1, equilibriumLatchForce, springForce_eq_mul_sub]
    ring
  have hp₀p : p₀ - p ≠ 0 := (by linarith [hspec.1.2, hp₀] : 0 < p₀ - p).ne'
  rw [hden_eq, nominalLambda, hF_eq]
  field_simp [hm.ne', hM.ne', hk.ne', hRp.ne', hl_pos.ne', hinner_pos.ne', hp₀p]
  ring

/-- For any positive latch force $F_L > 0$, no fixed point $p^* \in [0, R)$ satisfies Equation (3)
(`initial_submission.tex:558`). -/
theorem not_exists_movingLatchedEquilibrium_of_pos {m M R k p₀ F_L : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hk : 0 < k) (hp₀ : R < p₀) (hFL : 0 < F_L) :
    ¬∃ p ∈ Set.Ico 0 R, IsMovingLatchedEquilibrium m M R k p₀ F_L p := by
  rintro ⟨p, hp, heq⟩
  have hle := latchForce_nonpos_of_movingLatchedEquilibrium hm hM hk hp₀ hp.1 hp.2 heq
  linarith

/-- **Canonical bifurcation point at $F_{L,c} = 0$** (Definition 3,
`initial_submission.tex:508-514`): the scalar moving-equilibrium residual
`movingEquilibriumResidual m M R k p₀` has a bifurcation point at $F_L = 0$ in the sense of
`Bifurcation.IsBifurcationPoint` from `PaperLib.Analysis.Bifurcation.Basic`, witnessed by the
physical moving fixed-point branch $s \mapsto (-s^2, p^*(-s^2))$ converging to $(0, 0)$. -/
theorem isBifurcationPoint_movingEquilibriumResidual_zero {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) :
    Bifurcation.IsBifurcationPoint (movingEquilibriumResidual m M R k p₀) 0 := by
  refine Bifurcation.IsBifurcationPoint.of_real_curve
    (μ := fun s : ℝ => -(s ^ 2))
    (x := fun s : ℝ => movingFixedPointPos m M R k p₀ (-(s ^ 2))) ?_ ?_ ?_ ?_ ?_ ?_
  · unfold movingEquilibriumResidual
    simp [latchPosOfProjPos_zero]
  · exact (continuous_neg.comp (continuous_pow 2)).continuousAt
  · exact ContinuousAt.comp (g := movingFixedPointPos m M R k p₀) (f := fun s : ℝ => -(s ^ 2))
      (by simpa using (hasDerivAt_movingFixedPointPos_zero hm hM hR hk hp₀).continuousAt)
      (continuous_neg.comp (continuous_pow 2)).continuousAt
  · simp
  · simp
  · rw [eventually_nhdsWithin_iff]
    filter_upwards with s hs
    have hneg : -(s ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero hs)
    have hspec := movingFixedPointPos_spec hm hM hR hk hp₀ hneg
    refine ⟨?_, hspec.1.1.ne'⟩
    rw [movingEquilibriumResidual_eq_zero_iff]
    exact hspec.2

/-- **Canonical bifurcation point at $F_{L,c} = 0$** (Definition 3,
`initial_submission.tex:508-514`): the 1-DoF scalar projectile equilibrium residual
`projectileEquilibriumResidual m M R k p₀` has $p^* = 0$ as a genuine global trivial branch
(`isTrivialBranch_projectileEquilibriumResidual`) and undergoes a bifurcation at $F_L = 0$ in the
sense of `Bifurcation.IsBifurcationPoint` from `PaperLib.Analysis.Bifurcation.Basic`, witnessed by
the physical moving fixed-point branch $s \mapsto (-s^2, p^*(-s^2))$ converging to $(0, 0)$. -/
theorem isBifurcationPoint_projectileEquilibriumResidual_zero {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) :
    Bifurcation.IsBifurcationPoint (projectileEquilibriumResidual m M R k p₀) 0 := by
  refine Bifurcation.IsBifurcationPoint.of_real_curve
    (μ := fun s : ℝ => -(s ^ 2))
    (x := fun s : ℝ => movingFixedPointPos m M R k p₀ (-(s ^ 2))) ?_ ?_ ?_ ?_ ?_ ?_
  · exact isTrivialBranch_projectileEquilibriumResidual m M R k p₀ 0
  · exact (continuous_neg.comp (continuous_pow 2)).continuousAt
  · exact ContinuousAt.comp (g := movingFixedPointPos m M R k p₀) (f := fun s : ℝ => -(s ^ 2))
      (by simpa using (hasDerivAt_movingFixedPointPos_zero hm hM hR hk hp₀).continuousAt)
      (continuous_neg.comp (continuous_pow 2)).continuousAt
  · simp
  · simp
  · rw [eventually_nhdsWithin_iff]
    filter_upwards with s hs
    have hneg : -(s ^ 2) < 0 := neg_lt_zero.mpr (sq_pos_of_ne_zero hs)
    have hspec := movingFixedPointPos_spec hm hM hR hk hp₀ hneg
    refine ⟨?_, hspec.1.1.ne'⟩
    rw [projectileEquilibriumResidual_eq_zero_iff hspec.1.1.le (by linarith [hspec.1.2])]
    exact Or.inr (Or.inr hspec.2)

/-- **Proposition 4.1 (Bifurcation in the Latched Mode)** (`initial_submission.tex:553-559`):
1. For every $\beta > 0$ and every $F_L^* \in [-\beta, 0)$, the moving fixed point
   $p^*(F_L^*) \in (0, R)$ exists, satisfies Equation (3), is differentiable and genuinely solves
   the nominal ODE Equation (9) with strictly negative derivative
   $\frac{dp^*}{dF_L}(F_L^*) = \frac{\Lambda}{\Sigma + \Pi} < 0$.
2. As $F_L^*$ increases to $0$, $p^*(F_L^*)$ strictly decreases and continuously reaches
   $(p^*, F_L^*) = (0, 0)$ with derivative $0$ at $F_L^* = 0$.
3. After $F_L^*$ becomes positive ($F_L^* > 0$), the moving fixed point vanishes, so the system
   exhibits a bifurcation at $F_{L,c} = 0$ in the sense of both Definition 3 and
   `Bifurcation.IsBifurcationPoint`. -/
theorem movingFixedPoint_bifurcation {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) :
    (∀ β > 0, ∀ F_L ∈ Set.Ico (-β) 0,
      let p := movingFixedPointPos m M R k p₀ F_L
      p ∈ Set.Ioo 0 R ∧
        IsMovingLatchedEquilibrium m M R k p₀ F_L p ∧
        HasDerivAt (movingFixedPointPos m M R k p₀)
          (nominalLambda M R p F_L / (nominalSigma M R p F_L + nominalPi m R k p₀ p)) F_L ∧
        nominalLambda M R p F_L / (nominalSigma M R p F_L + nominalPi m R k p₀ p) < 0) ∧
      movingFixedPointPos m M R k p₀ 0 = 0 ∧
      ContinuousOn (movingFixedPointPos m M R k p₀) (Set.Iic 0) ∧
      HasDerivAt (movingFixedPointPos m M R k p₀) 0 0 ∧
      StrictAntiOn (movingFixedPointPos m M R k p₀) (Set.Iic 0) ∧
      HasFixedPointVanishingBifurcation (Set.Ico 0 R)
        (IsMovingLatchedEquilibrium m M R k p₀) 0 ∧
      Bifurcation.IsBifurcationPoint (movingEquilibriumResidual m M R k p₀) 0 ∧
      Bifurcation.IsBifurcationPoint (projectileEquilibriumResidual m M R k p₀) 0 := by
  refine ⟨?_, movingFixedPointPos_zero m M R k p₀,
    continuousOn_movingFixedPointPos hm hM hR hk hp₀,
    hasDerivAt_movingFixedPointPos_zero hm hM hR hk hp₀,
    movingFixedPointPos_strictAntiOn hm hM hR hk hp₀, ?_,
    isBifurcationPoint_movingEquilibriumResidual_zero hm hM hR hk hp₀,
    isBifurcationPoint_projectileEquilibriumResidual_zero hm hM hR hk hp₀⟩
  · intro β _ F_L hFL
    have hspec := movingFixedPointPos_spec hm hM hR hk hp₀ hFL.2
    exact ⟨hspec.1, hspec.2,
      hasDerivAt_movingFixedPointPos hm hM hR hk hp₀ hFL.2,
      nominalSlope_lt_zero_of_movingLatchedEquilibrium hm hM hR hk hp₀ hspec.1 hFL.2 hspec.2⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro F_L hFL
      rcases existsUnique_movingLatchedEquilibrium_Ioo hm hM hR hk hp₀ hFL with
        ⟨p, ⟨hpIoo, hpEq⟩, huniq⟩
      refine ⟨p, ⟨⟨hpIoo.1.le, hpIoo.2⟩, hpIoo.1.ne', hpEq⟩, ?_⟩
      rintro q ⟨hqIco, hqNe, hqEq⟩
      exact huniq q ⟨⟨lt_of_le_of_ne hqIco.1 hqNe.symm, hqIco.2⟩, hqEq⟩
    · intro p hp
      exact movingLatchedEquilibrium_zero_iff hm hM hk hp₀ hp.1 hp.2.le
    · intro F_L hFL
      exact not_exists_movingLatchedEquilibrium_of_pos hm hM hk hp₀ hFL

/-! ### Open Set $U$, Saddle Neighborhood Corollary 4.1.1, and Equations (10)–(11) -/

/-- The open set $U = \{(p^*, F_L^*) \in \mathbb{R}^2 \mid \Sigma + \Pi < 0\}$ where the
denominator of the nominal equation is strictly negative (`initial_submission.tex:569`). -/
@[expose] def nominalNegDenomSet (m M R k p₀ : ℝ) : Set (ℝ × ℝ) :=
  {q | nominalSigma M R q.1 q.2 + nominalPi m R k p₀ q.1 < 0}

/-- The open set $U_{\mathrm{paper}} = \{(p^*, F_L^*) \in \mathbb{R}^2 \mid
\Sigma + \Pi_{\mathrm{paper}} < 0\}$ using the displayed expression $\Pi_{\mathrm{paper}}$ from
`initial_submission.tex:547`. -/
@[expose] def nominalNegDenomSetPaper (m M R k p₀ : ℝ) : Set (ℝ × ℝ) :=
  {q | nominalSigma M R q.1 q.2 + nominalPiPaper m R k p₀ q.1 < 0}

/-- The planar invariant $h_{1,\mathrm{true}}(p^*, F_L^*) =
\mathrm{A}_{\mathrm{true}}\Delta_{\mathrm{true}} - \mathrm{B}_{\mathrm{true}}\Gamma_{\mathrm{true}}$
of the true Fréchet Jacobian of `latchedVectorField` evaluated at
$l^* = \sqrt{R^2 - (R - p^*)^2}$. -/
@[expose] noncomputable def truePlanarSaddleH1 (m M R k p₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  let l := latchPosOfProjPos R q.1
  saddleH1 (trueJacobianA m M R k p₀ q.2 q.1 l) (trueJacobianB m M R k p₀ q.2 q.1 l)
    (trueJacobianGamma m M R k p₀ q.2 q.1 l) (trueJacobianDelta m M R k p₀ q.2 q.1 l)

/-- The planar invariant $h_{2,\mathrm{true}}(p^*, F_L^*) =
\mathrm{A}_{\mathrm{true}} + \Delta_{\mathrm{true}}$ of the true Fréchet Jacobian of
`latchedVectorField` evaluated at $l^* = \sqrt{R^2 - (R - p^*)^2}$. -/
@[expose] noncomputable def truePlanarSaddleH2 (m M R k p₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  let l := latchPosOfProjPos R q.1
  saddleH2 (trueJacobianA m M R k p₀ q.2 q.1 l) (trueJacobianDelta m M R k p₀ q.2 q.1 l)

/-- The physical-domain planar saddle set
$S_{\mathrm{true}} \subseteq [0, 2R] \times \mathbb{R}$ for the true Fréchet Jacobian of
`latchedVectorField`. -/
@[expose] def truePlanarSaddleSet (m M R k p₀ : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ q.1 ≤ 2 * R ∧
    IsInSaddleSet (truePlanarSaddleH1 m M R k p₀ q) (truePlanarSaddleH2 m M R k p₀ q)}

/-- The planar invariant $h_1(p^*, F_L^*) = \mathrm{A}\Delta - \mathrm{B}\Gamma$ of the displayed
Equation (7) entries evaluated at $l^* = \sqrt{R^2 - (R - p^*)^2}$. -/
@[expose] noncomputable def planarSaddleH1 (m M R k p₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  let l := latchPosOfProjPos R q.1
  saddleH1 (jacobianA m M R k p₀ q.2 q.1 l) (jacobianB m M R q.2 q.1 l)
    (jacobianGamma m M R k p₀ q.2 q.1 l) (jacobianDelta m M R k p₀ q.2 q.1 l)

/-- The planar invariant $h_2(p^*, F_L^*) = \mathrm{A} + \Delta$ of the displayed Equation (7)
entries evaluated at $l^* = \sqrt{R^2 - (R - p^*)^2}$. -/
@[expose] noncomputable def planarSaddleH2 (m M R k p₀ : ℝ) (q : ℝ × ℝ) : ℝ :=
  let l := latchPosOfProjPos R q.1
  saddleH2 (jacobianA m M R k p₀ q.2 q.1 l) (jacobianDelta m M R k p₀ q.2 q.1 l)

/-- The physical-domain planar saddle set $S \subseteq [0, 2R] \times \mathbb{R}$ from Lemma 3.3
and Corollary 4.1.1 (`initial_submission.tex:431, 574`). -/
@[expose] def planarSaddleSet (m M R k p₀ : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ q.1 ≤ 2 * R ∧
    IsInSaddleSet (planarSaddleH1 m M R k p₀ q) (planarSaddleH2 m M R k p₀ q)}

private lemma origin_denom_ne_zero {m M R : ℝ} (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) :
    let d := (Real.sqrt (R ^ 2 - (R - (0 : ℝ)) ^ 2)) ^ 2 * m + M * ((0 : ℝ) - R) ^ 2
    d ≠ 0 ∧ d ^ 2 ≠ 0 ∧ m * d ^ 2 ≠ 0 := by
  have hd : ((Real.sqrt (R ^ 2 - (R - (0 : ℝ)) ^ 2)) ^ 2 * m + M * ((0 : ℝ) - R) ^ 2) ≠ 0 := by
    simp [hM.ne', hR.ne']
  exact ⟨hd, pow_ne_zero 2 hd, mul_ne_zero hm.ne' (pow_ne_zero 2 hd)⟩

private lemma continuousAt_truePlanarSaddleH1_origin {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) :
    ContinuousAt (truePlanarSaddleH1 m M R k p₀) (0, 0) := by
  unfold truePlanarSaddleH1
  simp only [saddleH1_def, trueJacobianA_def, trueJacobianB_def, trueJacobianGamma_def,
    trueJacobianDelta_def, latchPosOfProjPos_def]
  obtain ⟨hden, hden2, hm_den2⟩ := origin_denom_ne_zero hm hM hR
  fun_prop (disch := assumption)

private lemma continuousAt_truePlanarSaddleH2_origin {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) :
    ContinuousAt (truePlanarSaddleH2 m M R k p₀) (0, 0) := by
  unfold truePlanarSaddleH2
  simp only [saddleH2_def, trueJacobianA_def, trueJacobianDelta_def, latchPosOfProjPos_def]
  obtain ⟨hden, hden2, hm_den2⟩ := origin_denom_ne_zero hm hM hR
  fun_prop (disch := assumption)

/-- **Corollary 4.1.1 (True Fréchet Jacobian)** (`initial_submission.tex:572-589`): for **all**
physical parameters $m, M, R, k > 0$ and $p_0 > R$ (with no restriction $m < 1$ or $p_0 > 4R$),
there exists an open neighborhood $V \subseteq \mathbb{R}^2$ of $(p^*, F_L^*) = (0, 0)$ whose
physical-domain restriction $V \cap ([0, R) \times \mathbb{R})$ satisfies
$V \cap ([0, R) \times \mathbb{R}) \subseteq U \cap S_{\mathrm{true}}$, every point in
$V \cap ([0, R) \times \mathbb{R})$ has genuine real saddle eigenvalues under the true Fréchet
Jacobian of `latchedVectorField`, and the latched system undergoes a saddle-node vanishing
bifurcation at $(p^*, F_L^*) = (0, 0)$. -/
theorem corollary_bifurcation_trueJacobian {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) :
    (∃ V : Set (ℝ × ℝ), IsOpen V ∧ ((0 : ℝ), (0 : ℝ)) ∈ V ∧
      V ∩ (Set.Ico 0 R ×ˢ Set.univ) ⊆
        nominalNegDenomSet m M R k p₀ ∩ truePlanarSaddleSet m M R k p₀ ∧
      ∀ q ∈ V ∩ (Set.Ico 0 R ×ˢ Set.univ), HasRealSaddleEigenvalues
        (truePlanarSaddleH1 m M R k p₀ q) (truePlanarSaddleH2 m M R k p₀ q)) ∧
      HasFixedPointVanishingBifurcation (Set.Ico 0 R)
        (IsMovingLatchedEquilibrium m M R k p₀) 0 ∧
      Bifurcation.IsBifurcationPoint (movingEquilibriumResidual m M R k p₀) 0 ∧
      Bifurcation.IsBifurcationPoint (projectileEquilibriumResidual m M R k p₀) 0 := by
  have hbif := movingFixedPoint_bifurcation hm hM hR hk hp₀
  refine ⟨?_, hbif.2.2.2.2.2.1, hbif.2.2.2.2.2.2⟩
  have hU_open : IsOpen (nominalNegDenomSet m M R k p₀) := by
    unfold nominalNegDenomSet nominalSigma nominalPi
    exact isOpen_lt (by fun_prop) continuous_const
  have hU_mem : ((0 : ℝ), (0 : ℝ)) ∈ nominalNegDenomSet m M R k p₀ := by
    simp only [nominalNegDenomSet, Set.mem_ofPred_eq, nominalSigma, nominalPi]
    have hval : (0 : ℝ) ^ 2 * M ^ 2 * (0 - R) +
        m ^ 2 * (2 * k ^ 2 * 0 ^ 3 + k ^ 2 * 0 * (p₀ ^ 2 + 4 * R * p₀ - 3 * 0 * (p₀ + R)) -
          p₀ ^ 2 * R * k ^ 2) = -(m ^ 2 * p₀ ^ 2 * R * k ^ 2) := by ring
    rw [hval, neg_lt_zero]
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos (lt_trans hR hp₀))) hR)
      (sq_pos_of_pos hk)
  have heq0 : IsMovingLatchedEquilibrium m M R k p₀ 0 0 :=
    (movingLatchedEquilibrium_zero_iff hm hM hk hp₀ le_rfl hR.le).mpr rfl
  have hH1_zero : truePlanarSaddleH1 m M R k p₀ (0, 0) = 0 :=
    trueSaddleH1_eq_zero_of_movingLatchedEquilibrium hm hM le_rfl hR heq0
  have hH2_pos : 0 < truePlanarSaddleH2 m M R k p₀ (0, 0) :=
    trueSaddleH2_pos_of_movingLatchedEquilibrium hm hM hk hp₀ le_rfl hR heq0
  have hdisc_pos :
      0 < (truePlanarSaddleH2 m M R k p₀ (0, 0)) ^ 2 -
        4 * truePlanarSaddleH1 m M R k p₀ (0, 0) := by
    rw [hH1_zero]
    nlinarith
  have hcont1 := continuousAt_truePlanarSaddleH1_origin (k := k) (p₀ := p₀) hm hM hR
  have hcont2 := continuousAt_truePlanarSaddleH2_origin (k := k) (p₀ := p₀) hm hM hR
  have hcont_disc :
      ContinuousAt (fun q : ℝ × ℝ =>
        (truePlanarSaddleH2 m M R k p₀ q) ^ 2 - 4 * truePlanarSaddleH1 m M R k p₀ q) (0, 0) :=
    (hcont2.pow 2).sub (hcont1.const_mul 4)
  have hW2_nhds : {q : ℝ × ℝ | 0 < truePlanarSaddleH2 m M R k p₀ q} ∈ nhds ((0 : ℝ), (0 : ℝ)) :=
    hcont2.preimage_mem_nhds (Ioi_mem_nhds hH2_pos)
  have hWd_nhds :
      {q : ℝ × ℝ | 0 < (truePlanarSaddleH2 m M R k p₀ q) ^ 2 -
        4 * truePlanarSaddleH1 m M R k p₀ q} ∈ nhds ((0 : ℝ), (0 : ℝ)) :=
    hcont_disc.preimage_mem_nhds (Ioi_mem_nhds hdisc_pos)
  rcases mem_nhds_iff.mp hW2_nhds with ⟨W₂, hW₂_sub, hW₂_open, hW₂_mem⟩
  rcases mem_nhds_iff.mp hWd_nhds with ⟨W_d, hWd_sub, hWd_open, hWd_mem⟩
  refine ⟨nominalNegDenomSet m M R k p₀ ∩ (W₂ ∩ W_d),
    hU_open.inter (hW₂_open.inter hWd_open), ⟨hU_mem, hW₂_mem, hWd_mem⟩, ?_, ?_⟩
  · rintro q ⟨⟨hqU, hq₂, _⟩, hqIco, _⟩
    refine ⟨hqU, hqIco.1, by linarith [hqIco.2], ?_⟩
    by_cases h1 : truePlanarSaddleH1 m M R k p₀ q < 0
    · exact Or.inl h1
    · exact Or.inr ⟨not_lt.mp h1, hW₂_sub hq₂⟩
  · rintro q ⟨⟨_, hq₂, hqd⟩, _⟩
    rw [hasRealSaddleEigenvalues_iff]
    by_cases h1 : truePlanarSaddleH1 m M R k p₀ q < 0
    · exact Or.inl h1
    · exact Or.inr ⟨not_lt.mp h1, hW₂_sub hq₂, (hWd_sub hqd).le⟩

/-- **Discrepancy note on Corollary 4.1.1 (`initial_submission.tex:577-579`)**: at
$(p^*, F_L^*) = (0, 0)$, the displayed denominator $\Sigma + \Pi_{\mathrm{paper}}$ equals
$m^2(4R - p_0)p_0 R k^2$, which is strictly positive (rather than $< 0$) whenever
$p_0 \in (R, 4R)$ and $m, R, k > 0$. -/
theorem corollary_bifurcation_paper_denom_pos_of_Ioo {m M R k p₀ : ℝ}
    (hm : 0 < m) (hR : 0 < R) (hk : 0 < k) (hp₀ : p₀ ∈ Set.Ioo R (4 * R)) :
    nominalSigma M R 0 0 + nominalPiPaper m R k p₀ 0 =
      m ^ 2 * (4 * R - p₀) * p₀ * R * k ^ 2 ∧
    0 < nominalSigma M R 0 0 + nominalPiPaper m R k p₀ 0 ∧
    ((0 : ℝ), (0 : ℝ)) ∉ nominalNegDenomSetPaper m M R k p₀ := by
  have heq : nominalSigma M R 0 0 + nominalPiPaper m R k p₀ 0 =
      m ^ 2 * (4 * R - p₀) * p₀ * R * k ^ 2 := by
    unfold nominalSigma nominalPiPaper
    ring
  have hpos : 0 < m ^ 2 * (4 * R - p₀) * p₀ * R * k ^ 2 :=
    mul_pos
      (mul_pos
        (mul_pos (mul_pos (sq_pos_of_pos hm) (sub_pos.mpr hp₀.2)) (lt_trans hR hp₀.1))
        hR)
      (sq_pos_of_pos hk)
  refine ⟨heq, by rwa [heq], ?_⟩
  simp only [nominalNegDenomSetPaper, Set.mem_ofPred_eq, heq, not_lt]
  exact hpos.le

private lemma continuousAt_planarSaddleH1_origin {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) :
    ContinuousAt (planarSaddleH1 m M R k p₀) (0, 0) := by
  unfold planarSaddleH1
  simp only [saddleH1_def, jacobianA_def, jacobianB_def, jacobianGamma_def, jacobianDelta_def,
    latchPosOfProjPos_def]
  obtain ⟨hden, hden2, hm_den2⟩ := origin_denom_ne_zero hm hM hR
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm.ne'
  fun_prop (disch := assumption)

private lemma planarSaddleH1_origin_eq {m M R k p₀ : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hR : 0 < R) :
    planarSaddleH1 m M R k p₀ (0, 0) = k ^ 2 * p₀ * M * R ^ 3 * (m - 1) / m ^ 2 := by
  unfold planarSaddleH1
  simp only [saddleH1_def, jacobianA_def, jacobianB_def, jacobianGamma_def, jacobianDelta_def,
    latchPosOfProjPos_zero]
  field_simp [hm.ne', hM.ne', hR.ne']
  ring

/-- **Corollary 4.1.1 (Displayed Eq. (7) entries with true implicit-derivative denominator $\Pi$)**
(`initial_submission.tex:572-589`): for any design parameters with $0 < m < 1$, $0 < M$, $0 < R$,
$0 < k$, and $p_0 > R$, there exists an open neighborhood $V \subseteq \mathbb{R}^2$ of
$(p^*, F_L^*) = (0, 0)$ whose physical-domain restriction $V \cap ([0, R) \times \mathbb{R})$
satisfies $V \cap ([0, R) \times \mathbb{R}) \subseteq U \cap S$. -/
theorem exists_open_nhds_zero_subset_nominalNegDenomSet_inter_saddleSet {m M R k p₀ : ℝ}
    (hm_pos : 0 < m) (hm_lt : m < 1) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : R < p₀) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ ((0 : ℝ), (0 : ℝ)) ∈ V ∧
      V ∩ (Set.Ico 0 R ×ˢ Set.univ) ⊆
        nominalNegDenomSet m M R k p₀ ∩ planarSaddleSet m M R k p₀ := by
  have hU_open : IsOpen (nominalNegDenomSet m M R k p₀) := by
    unfold nominalNegDenomSet nominalSigma nominalPi
    exact isOpen_lt (by fun_prop) continuous_const
  have hU_mem : ((0 : ℝ), (0 : ℝ)) ∈ nominalNegDenomSet m M R k p₀ := by
    simp only [nominalNegDenomSet, Set.mem_ofPred_eq, nominalSigma, nominalPi]
    have hval : (0 : ℝ) ^ 2 * M ^ 2 * (0 - R) +
        m ^ 2 * (2 * k ^ 2 * 0 ^ 3 + k ^ 2 * 0 * (p₀ ^ 2 + 4 * R * p₀ - 3 * 0 * (p₀ + R)) -
          p₀ ^ 2 * R * k ^ 2) = -(m ^ 2 * p₀ ^ 2 * R * k ^ 2) := by ring
    rw [hval, neg_lt_zero]
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos hm_pos) (sq_pos_of_pos (lt_trans hR hp₀))) hR)
      (sq_pos_of_pos hk)
  have hH1_neg : planarSaddleH1 m M R k p₀ (0, 0) < 0 := by
    rw [planarSaddleH1_origin_eq hm_pos hM hR]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hm_pos)
    have hpos : 0 < k ^ 2 * p₀ * M * R ^ 3 :=
      mul_pos (mul_pos (mul_pos (sq_pos_of_pos hk) (lt_trans hR hp₀)) hM) (pow_pos hR 3)
    have hneg : m - 1 < 0 := sub_neg.mpr hm_lt
    exact mul_neg_of_pos_of_neg hpos hneg
  have hH1_cont : ContinuousAt (planarSaddleH1 m M R k p₀) (0, 0) :=
    continuousAt_planarSaddleH1_origin hm_pos hM hR
  have hS_nhds : {q : ℝ × ℝ | planarSaddleH1 m M R k p₀ q < 0} ∈ nhds ((0 : ℝ), (0 : ℝ)) :=
    hH1_cont.preimage_mem_nhds (Iio_mem_nhds hH1_neg)
  rcases mem_nhds_iff.mp hS_nhds with ⟨W, hW_sub, hW_open, hW_mem⟩
  refine ⟨nominalNegDenomSet m M R k p₀ ∩ W, hU_open.inter hW_open, ⟨hU_mem, hW_mem⟩, ?_⟩
  rintro q ⟨⟨hqU, hqW⟩, hqIco, _⟩
  exact ⟨hqU, hqIco.1, by linarith [hqIco.2], Or.inl (hW_sub hqW)⟩

/-- **Corollary 4.1.1 (Displayed Eq. (7) entries with displayed $\Pi_{\mathrm{paper}}$ and
$p_0 > 4R$)** (`initial_submission.tex:572-589`): for any design parameters with $0 < m < 1$,
$0 < M$, $0 < R$, $0 < k$, and $p_0 > 4R$, there exists an open neighborhood
$V \subseteq \mathbb{R}^2$ of $(p^*, F_L^*) = (0, 0)$ whose physical-domain restriction
$V \cap ([0, R) \times \mathbb{R})$ satisfies
$V \cap ([0, R) \times \mathbb{R}) \subseteq U_{\mathrm{paper}} \cap S$. -/
theorem exists_open_nhds_zero_subset_nominalNegDenomSetPaper_inter_saddleSet {m M R k p₀ : ℝ}
    (hm_pos : 0 < m) (hm_lt : m < 1) (hM : 0 < M) (hR : 0 < R) (hk : 0 < k) (hp₀ : 4 * R < p₀) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ ((0 : ℝ), (0 : ℝ)) ∈ V ∧
      V ∩ (Set.Ico 0 R ×ˢ Set.univ) ⊆
        nominalNegDenomSetPaper m M R k p₀ ∩ planarSaddleSet m M R k p₀ := by
  have hU_open : IsOpen (nominalNegDenomSetPaper m M R k p₀) := by
    unfold nominalNegDenomSetPaper nominalSigma nominalPiPaper
    exact isOpen_lt (by fun_prop) continuous_const
  have hU_mem : ((0 : ℝ), (0 : ℝ)) ∈ nominalNegDenomSetPaper m M R k p₀ := by
    simp only [nominalNegDenomSetPaper, Set.mem_ofPred_eq, nominalSigma, nominalPiPaper]
    have hval : (0 : ℝ) ^ 2 * M ^ 2 * (0 - R) +
        m ^ 2 * (2 * k ^ 4 * 0 ^ 3 + k ^ 2 * 0 * (p₀ ^ 2 - 3 * 0 * (p₀ + R)) +
          (4 * R - p₀) * p₀ * R * k ^ 2) = -(m ^ 2 * (p₀ - 4 * R) * p₀ * R * k ^ 2) := by ring
    rw [hval, neg_lt_zero]
    have hp₀_pos : 0 < p₀ := by linarith
    exact mul_pos
      (mul_pos (mul_pos (mul_pos (sq_pos_of_pos hm_pos) (sub_pos.mpr hp₀)) hp₀_pos) hR)
      (sq_pos_of_pos hk)
  have hH1_neg : planarSaddleH1 m M R k p₀ (0, 0) < 0 := by
    rw [planarSaddleH1_origin_eq hm_pos hM hR]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hm_pos)
    have hp₀_pos : 0 < p₀ := by linarith
    have hpos : 0 < k ^ 2 * p₀ * M * R ^ 3 :=
      mul_pos (mul_pos (mul_pos (sq_pos_of_pos hk) hp₀_pos) hM) (pow_pos hR 3)
    exact mul_neg_of_pos_of_neg hpos (sub_neg.mpr hm_lt)
  have hH1_cont : ContinuousAt (planarSaddleH1 m M R k p₀) (0, 0) :=
    continuousAt_planarSaddleH1_origin hm_pos hM hR
  have hS_nhds : {q : ℝ × ℝ | planarSaddleH1 m M R k p₀ q < 0} ∈ nhds ((0 : ℝ), (0 : ℝ)) :=
    hH1_cont.preimage_mem_nhds (Iio_mem_nhds hH1_neg)
  rcases mem_nhds_iff.mp hS_nhds with ⟨W, hW_sub, hW_open, hW_mem⟩
  refine ⟨nominalNegDenomSetPaper m M R k p₀ ∩ W, hU_open.inter hW_open, ⟨hU_mem, hW_mem⟩, ?_⟩
  rintro q ⟨⟨hqU, hqW⟩, hqIco, _⟩
  exact ⟨hqU, hqIco.1, by linarith [hqIco.2], Or.inl (hW_sub hqW)⟩

/-- The displayed algebraic formula for $h_1$ in Equation (10)
(`initial_submission.tex:582`). -/
@[expose] noncomputable def saddleH1OriginFormula (m M R k p₀ : ℝ) : ℝ :=
  k ^ 2 * p₀ * (m + M * R) / (m * (m + M) ^ 2 * R ^ 2) *
    (1 + M * (2 * (1 - M * R ^ 2) * p₀ - R) / (m * (m + M) ^ 2 * R ^ 3))

/-- The natural-length threshold $\frac{m(m + M)^2 R^2 - R}{2M(MR^2 - 1)}$ in Equation (11)
(`initial_submission.tex:586`). -/
@[expose] noncomputable def saddleH1OriginBound (m M R : ℝ) : ℝ :=
  (m * (m + M) ^ 2 * R ^ 2 - R) / (2 * M * (M * R ^ 2 - 1))

/-- **Discrepancy witness for Equation (10)** (`initial_submission.tex:582`): at the Section 5
simulation parameters $(m, M, R, k, p_0) = (1, 5, 5, 1, 10)$, the displayed Equation (10)
expression `saddleH1OriginFormula` evaluates to a strictly negative value, whereas both the true
Fréchet Jacobian invariant `truePlanarSaddleH1` and the displayed Equation (7) invariant
`planarSaddleH1` vanish at $(p^*, F_L^*) = (0, 0)$. -/
theorem eq10_ne_truePlanarSaddleH1_origin :
    truePlanarSaddleH1 1 5 5 1 10 (0, 0) = 0 ∧
      planarSaddleH1 1 5 5 1 10 (0, 0) = 0 ∧
      saddleH1OriginFormula 1 5 5 1 10 ≠ truePlanarSaddleH1 1 5 5 1 10 (0, 0) := by
  have h1 : truePlanarSaddleH1 1 5 5 1 10 (0, 0) = 0 := by
    unfold truePlanarSaddleH1
    simp only [saddleH1_def, trueJacobianA_def, trueJacobianB_def, trueJacobianGamma_def,
      trueJacobianDelta_def, latchPosOfProjPos_zero]
    norm_num
  have h2 : planarSaddleH1 1 5 5 1 10 (0, 0) = 0 := by
    rw [planarSaddleH1_origin_eq (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1]
  unfold saddleH1OriginFormula
  norm_num

/-- **Discrepancy witness for the displayed saddle set at the origin**: at the benchmark parameters
$(m, M, R, k, p_0) = (1, 5, 5, 1, 10)$, the origin $(p^*, F_L^*) = (0, 0)$ does not lie in the
displayed Equation (7) saddle set `planarSaddleSet` (since `planarSaddleH1` vanishes and
`planarSaddleH2` is strictly negative there), whereas it does lie in the true Fréchet Jacobian
saddle set `truePlanarSaddleSet`. -/
theorem sim_not_mem_planarSaddleSet_origin :
    ((0 : ℝ), (0 : ℝ)) ∉ planarSaddleSet 1 5 5 1 10 ∧
      ((0 : ℝ), (0 : ℝ)) ∈ truePlanarSaddleSet 1 5 5 1 10 := by
  have h1 : planarSaddleH1 1 5 5 1 10 (0, 0) = 0 :=
    eq10_ne_truePlanarSaddleH1_origin.2.1
  have h2 : planarSaddleH2 1 5 5 1 10 (0, 0) < 0 := by
    unfold planarSaddleH2
    simp only [saddleH2_def, jacobianA_def, jacobianDelta_def, latchPosOfProjPos_zero]
    norm_num
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, hneg | ⟨_, hpos⟩⟩
    · linarith
    · linarith
  · rcases (corollary_bifurcation_trueJacobian (m := 1) (M := 5) (R := 5) (k := 1) (p₀ := 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1 with
      ⟨V, _, h0V, hVsub, _⟩
    exact (hVsub ⟨h0V, ⟨le_rfl, by norm_num⟩, trivial⟩).2

/-- The Section 5 numerical simulation design parameters
$(m, M, R, k, p_0) = (1, 5, 5, 1, 10)$ satisfy $p_0 \in (R, 4R)$, Equation (11), and
$h_1 < 0$ in Equation (10) (`initial_submission.tex:581-588, 639`). -/
theorem sim_params_satisfy_eq10_eq11 :
    (10 : ℝ) ∈ Set.Ioo (5 : ℝ) (4 * 5) ∧
      saddleH1OriginBound 1 5 5 < 10 ∧
      saddleH1OriginFormula 1 5 5 1 10 < 0 := by
  unfold saddleH1OriginBound saddleH1OriginFormula
  norm_num

/-! ### Section 5 Numerical Simulation Benchmarks -/

/-- **Section 5 Numerical Benchmark (`initial_submission.tex:639, 659`)**: for the simulation
parameters $m = 1$, $M = 5$, $R = 5$, $k = 1$, $p_0 = 10$ and latch force $F_L^* = -15$, the
unique moving fixed point $p^*(-15) \in (0, 5)$ is bracketed by
$4.64382 < p^*(-15) < 4.64384$, matching the value $(p^*, F_L^*) = (4.64383, -15)$ reported in
Section 5 and Figures 2–4. -/
theorem sim_movingFixedPointPos_at_neg15_bounds :
    (4.64382 : ℝ) < movingFixedPointPos 1 5 5 1 10 (-15) ∧
      movingFixedPointPos 1 5 5 1 10 (-15) < (4.64384 : ℝ) := by
  have hD_low : fixedPointQuartic 1 5 5 1 10 (-15) (4.64382 : ℝ) < 0 := by
    rw [fixedPointQuartic_def]
    norm_num
  have hD_high : 0 < fixedPointQuartic 1 5 5 1 10 (-15) (4.64384 : ℝ) := by
    rw [fixedPointQuartic_def]
    norm_num
  have hcont : ContinuousOn (fixedPointQuartic 1 5 5 1 10 (-15)) (Set.Icc 4.64382 4.64384) :=
    (continuous_fixedPointQuartic 1 5 5 1 10 (-15)).continuousOn
  rcases intermediate_value_Ioo (by norm_num : (4.64382 : ℝ) ≤ 4.64384) hcont ⟨hD_low, hD_high⟩
    with ⟨p, hpIoo, hpRoot⟩
  have hp05 : p ∈ Set.Ioo (0 : ℝ) 5 := ⟨by linarith [hpIoo.1], by linarith [hpIoo.2]⟩
  have hmov : IsMovingLatchedEquilibrium 1 5 5 1 10 (-15) p :=
    (isMovingLatchedEquilibrium_iff_fixedPointQuartic_eq_zero
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hp05.1.le hp05.2.le (by norm_num)).mpr hpRoot
  have heq := movingFixedPointPos_eq_of_isMovingLatchedEquilibrium
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hp05 hmov
  rwa [← heq]

/-- **Section 5 Saddle Verification (True Fréchet Jacobian at exact moving fixed point)**
(`initial_submission.tex:653-659`): for $(m, M, R, k, p_0) = (1, 5, 5, 1, 10)$ at $F_L^* = -15$,
the exact moving fixed point $p^*(-15)$ lies in `truePlanarSaddleSet` and has genuine real saddle
eigenvalues under the true Fréchet Jacobian of `latchedVectorField`. -/
theorem sim_trueSaddle_at_neg15 :
    let p := movingFixedPointPos 1 5 5 1 10 (-15)
    ((p, (-15 : ℝ)) ∈ truePlanarSaddleSet 1 5 5 1 10) ∧
      HasRealSaddleEigenvalues
        (truePlanarSaddleH1 1 5 5 1 10 (p, -15))
        (truePlanarSaddleH2 1 5 5 1 10 (p, -15)) := by
  dsimp only
  have hspec := movingFixedPointPos_spec
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 5) (by norm_num : (0 : ℝ) < 5)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (5 : ℝ) < 10) (by norm_num : (-15 : ℝ) < 0)
  have hh := trueJacobian_hasRealSaddleEigenvalues_of_movingLatchedEquilibrium
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hspec.1.1.le hspec.1.2 hspec.2
  exact ⟨⟨hspec.1.1.le, by linarith [hspec.1.2], hh.1⟩, hh.2⟩

/-- **Section 5 Saddle Verification (Displayed Equation (7) entries)**
(`initial_submission.tex:653-659`): at the benchmark point $(p^*, F_L^*) = (4.64383, -15)$ with
$(m, M, R, k, p_0) = (1, 5, 5, 1, 10)$, the displayed Jacobian invariants satisfy
$(p^*, F_L^*) \in S$ ($h_1 > 0$ and $h_2 > 0$) and have positive discriminant $h_2^2 - 4h_1 > 0$,
confirming that the displayed characteristic polynomial has genuine real saddle eigenvalues. -/
theorem sim_saddle_at_neg15 :
    let m : ℝ := 1
    let M : ℝ := 5
    let R : ℝ := 5
    let k : ℝ := 1
    let p₀ : ℝ := 10
    let p : ℝ := 4.64383
    let F_L : ℝ := -15
    let h₁ := planarSaddleH1 m M R k p₀ (p, F_L)
    let h₂ := planarSaddleH2 m M R k p₀ (p, F_L)
    ((p, F_L) ∈ planarSaddleSet m M R k p₀) ∧ HasRealSaddleEigenvalues h₁ h₂ := by
  dsimp only
  set l := latchPosOfProjPos 5 (4.64383 : ℝ) with hl_def
  have hl_sq : l ^ 2 = (24.8731429311 : ℝ) := by
    rw [hl_def, sq_latchPosOfProjPos (R := 5) (p := 4.64383) (by norm_num) (by norm_num)]
    norm_num
  have hl_low : (4.987 : ℝ) < l := by
    rw [hl_def]
    calc
      (4.987 : ℝ) = Real.sqrt (4.987 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (5 ^ 2 - (5 - 4.64383) ^ 2) := by
        apply Real.sqrt_lt_sqrt (by norm_num)
        norm_num
      _ = latchPosOfProjPos 5 4.64383 := rfl
  have hl_high : l < (4.988 : ℝ) := by
    rw [hl_def]
    calc
      latchPosOfProjPos 5 4.64383 = Real.sqrt (5 ^ 2 - (5 - 4.64383) ^ 2) := rfl
      _ < Real.sqrt (4.988 ^ 2) := by
        apply Real.sqrt_lt_sqrt (by norm_num)
        norm_num
      _ = (4.988 : ℝ) := Real.sqrt_sq (by norm_num)
  have hH1_pos : 0 < planarSaddleH1 1 5 5 1 10 (4.64383, -15) := by
    unfold planarSaddleH1
    simp only [saddleH1_def, jacobianA_def, jacobianB_def, jacobianGamma_def, jacobianDelta_def]
    rw [← hl_def, hl_sq]
    ring_nf
    rw [hl_sq]
    linarith [hl_low, hl_high]
  have hH2_pos : 0 < planarSaddleH2 1 5 5 1 10 (4.64383, -15) := by
    unfold planarSaddleH2
    simp only [saddleH2_def, jacobianA_def, jacobianDelta_def]
    rw [← hl_def, hl_sq]
    ring_nf
    linarith [hl_low, hl_high]
  have hdisc_nonneg :
      0 ≤ (planarSaddleH2 1 5 5 1 10 (4.64383, -15)) ^ 2 -
        4 * planarSaddleH1 1 5 5 1 10 (4.64383, -15) := by
    unfold planarSaddleH1 planarSaddleH2
    simp only [saddleH1_def, saddleH2_def,
      jacobianA_def, jacobianB_def, jacobianGamma_def, jacobianDelta_def]
    rw [← hl_def, hl_sq]
    ring_nf
    rw [hl_sq]
    linarith [hl_low, hl_high]
  have hS : ((4.64383 : ℝ), (-15 : ℝ)) ∈ planarSaddleSet 1 5 5 1 10 :=
    ⟨by norm_num, by norm_num, Or.inr ⟨hH1_pos.le, hH2_pos⟩⟩
  exact ⟨hS, (hasRealSaddleEigenvalues_iff_isInSaddleSet_of_disc_nonneg hdisc_nonneg).mpr hS.2.2⟩

end Papers.arxiv_2405_18421
