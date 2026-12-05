module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Miroslav
   Krstic, Mohamed Maghenem, Emmanuel Witrant, "From Sontag s to Cardano-Lyapunov Formula for
   Systems Not Affine in the Control: Convection-Enabled PDE Stabilization", arXiv:2403.18071
   (v1), https://arxiv.org/abs/2403.18071. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Optimization.Control.InverseOptimality.Basic

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Universal Controllers and the Cardano-Lyapunov Formula for Non-Affine Control Systems

Formalization under standard Lean axioms of the algebraic and control-Lyapunov framework of
Belhadjoudja, Krstic, Maghenem, and Witrant, *"From Sontag's to Cardano-Lyapunov Formula for
Systems Not Affine in the Control: Convection-Enabled PDE Stabilization"* (`arXiv:2403.18071v1`,
Section I-B and the algebraic discriminant/root machinery used across Section II), built on the
canonical shared carriers `Real.signedCbrt`, `Real.depressedCubicRadicand`, `Real.cardanoRoot`
(`PaperLib.Analysis.Real.CardanoCubic`), `Dynamics.cardanoLyapunovQ`,
`Dynamics.cardanoLyapunovKappa` (`PaperLib.Optimization.Control.InverseOptimality.Basic`),
and `ODE.IsClassK` (`PaperLib.Analysis.ODE.ControlBarrier`):

1. **Non-affine polynomial CLF actuation structures**:
   `depressedCubicActuationPos` (`v ^ 3 + β * v`), `depressedCubicActuationNeg` (`-v ^ 3 + β * v`),
   `quadraticActuation` (`-v ^ 2 + β * v`), and `depressedQuarticActuation` (`-v ^ 4 + β * v`).
2. **The Cardano-Lyapunov universal formula**:
   `cardanoLyapunovQPos`, `cardanoLyapunovQNeg`, `cardanoLyapunovFeedbackPos`, and
   `cardanoLyapunovFeedbackNeg`, discriminant lower bounds
   `(|β| ^ 3 ± β ^ 3) / 27 ≤ Real.depressedCubicRadicand (±β) q`, origin vanishing, continuity,
   exact cubic identities, and universal CLF dissipation `φ + γ(β, v) ≤ -α(V)`.
3. **Quadratic and depressed quartic universal feedback controllers**:
   `quadraticUniversalFeedbackPos`, `quadraticUniversalFeedbackNeg`, `quarticUniversalFeedbackPos`,
   and `quarticUniversalFeedbackNeg`, Young's inequality reduction
   `mul_le_abs_mul_sq_div_two_add_abs_div_two`, origin vanishing, continuity, exact root equations,
   and universal CLF dissipation bounds.
4. **Class-$\mathcal{K}$ Lyapunov comparison and exponential stability**:
   monotonic decay under `V' t ≤ -α(V t)` for `ODE.IsClassK α`, and exponential decay
   `V t ≤ V 0 * Real.exp (-c * t)` (for linear class-$\mathcal{K}$ gains `α(V) = c * V`, `0 < c`)
   and `V t ≤ V 0 * Real.exp (-t)` (for the paper's canonical choice `α(V) = V`).

## Main declarations

* `Papers.arxiv_2403_18071.depressedCubicActuationPos`,
  `Papers.arxiv_2403_18071.depressedCubicActuationNeg`,
  `Papers.arxiv_2403_18071.quadraticActuation`,
  `Papers.arxiv_2403_18071.depressedQuarticActuation`
* `Papers.arxiv_2403_18071.cardanoLyapunovQPos`,
  `Papers.arxiv_2403_18071.cardanoLyapunovQNeg`,
  `Papers.arxiv_2403_18071.cardanoLyapunovFeedbackPos`,
  `Papers.arxiv_2403_18071.cardanoLyapunovFeedbackNeg`,
  `Papers.arxiv_2403_18071.cardanoLyapunovFeedbackPos_clf_le`,
  `Papers.arxiv_2403_18071.cardanoLyapunovFeedbackNeg_clf_le`
* `Papers.arxiv_2403_18071.quadraticUniversalFeedbackPos`,
  `Papers.arxiv_2403_18071.quadraticUniversalFeedbackNeg`,
  `Papers.arxiv_2403_18071.quadraticUniversalFeedbackPos_clf_le`,
  `Papers.arxiv_2403_18071.quadraticUniversalFeedbackNeg_clf_le`
* `Papers.arxiv_2403_18071.quarticUniversalFeedbackPos`,
  `Papers.arxiv_2403_18071.quarticUniversalFeedbackNeg`,
  `Papers.arxiv_2403_18071.quarticUniversalFeedbackPos_clf_le`,
  `Papers.arxiv_2403_18071.quarticUniversalFeedbackNeg_clf_le`
* `Papers.arxiv_2403_18071.antitoneOn_Icc_of_hasDerivWithinAt_le_neg_classK`,
  `Papers.arxiv_2403_18071.le_mul_exp_of_hasDerivWithinAt_le_neg_linear`,
  `Papers.arxiv_2403_18071.le_mul_exp_of_hasDerivAt_le_neg_id`

## Source correspondence

* `\label{non-affine}` (`ACC-paper-V2.tex`, lines 196–199): non-affine CLF dissipation bound
  $\dot{V}(u) \le \phi(u) + \gamma(v, u)$.
* `\label{control1}`, `\label{control3}` (`ACC-paper-V2.tex`, lines 206–210):
  `depressedCubicActuationPos`, `depressedCubicActuationNeg`, `quadraticActuation`,
  `depressedQuarticActuation`.
* `\label{universal}`, `\label{I3}` (`ACC-paper-V2.tex`, lines 212–219): universal continuous
  feedback $v(V(u), \beta(u), \phi(u))$ enforcing $\dot{V}(u) \le -\alpha(V(u))$ with
  $\alpha \in \mathcal{K}$ (`ODE.IsClassK`) and exponential decay for $\alpha(V) = V$.
* `\label{eq-Vdot-cubic}`, `\label{Cardano_Lyapunov}` (`ACC-paper-V2.tex`, lines 221–234):
  Cardano-Lyapunov universal formula `cardanoLyapunovFeedbackPos` and `cardanoLyapunovFeedbackNeg`.
* `\label{40}`, `\label{c1}` (`ACC-paper-V2.tex`, lines 405–418): quadratic universal
  feedback `quadraticUniversalFeedbackPos` and `quadraticUniversalFeedbackNeg`.
* `\label{final_new}`, `\label{c2}` (`ACC-paper-V2.tex`,
  lines 430–460): Young's inequality reduction `mul_le_abs_mul_sq_div_two_add_abs_div_two` and
  depressed quartic universal feedback `quarticUniversalFeedbackPos` and
  `quarticUniversalFeedbackNeg`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2403_18071

/-! ## 1. Abstract Non-Affine Polynomial CLF Actuation Structures -/

section PolynomialActuation

/-- Positive depressed cubic actuation $\gamma(v, u) = v^3 + \beta v$. -/
def depressedCubicActuationPos (β v : ℝ) : ℝ := v ^ 3 + β * v

theorem depressedCubicActuationPos_def (β v : ℝ) :
    depressedCubicActuationPos β v = v ^ 3 + β * v := by rfl

@[simp, grind =] theorem depressedCubicActuationPos_zero (β : ℝ) :
    depressedCubicActuationPos β 0 = 0 := by simp [depressedCubicActuationPos_def]

/-- Negative depressed cubic actuation $\gamma(v, u) = -v^3 + \beta v$. -/
def depressedCubicActuationNeg (β v : ℝ) : ℝ := -v ^ 3 + β * v

theorem depressedCubicActuationNeg_def (β v : ℝ) :
    depressedCubicActuationNeg β v = -v ^ 3 + β * v := by rfl

@[simp, grind =] theorem depressedCubicActuationNeg_zero (β : ℝ) :
    depressedCubicActuationNeg β 0 = 0 := by simp [depressedCubicActuationNeg_def]

/-- Sign duality between `depressedCubicActuationNeg` and `depressedCubicActuationPos`. -/
theorem depressedCubicActuationNeg_eq_neg (β v : ℝ) :
    depressedCubicActuationNeg β v = -depressedCubicActuationPos (-β) v := by
  rw [depressedCubicActuationNeg_def, depressedCubicActuationPos_def]; ring

/-- Quadratic actuation $\gamma(v, u) = -v^2 + \beta v$. -/
def quadraticActuation (β v : ℝ) : ℝ := -v ^ 2 + β * v

theorem quadraticActuation_def (β v : ℝ) : quadraticActuation β v = -v ^ 2 + β * v := by rfl

@[simp, grind =] theorem quadraticActuation_zero (β : ℝ) : quadraticActuation β 0 = 0 := by
  simp [quadraticActuation_def]

/-- Depressed quartic actuation $\gamma(v, u) = -v^4 + \beta v$. -/
def depressedQuarticActuation (β v : ℝ) : ℝ := -v ^ 4 + β * v

theorem depressedQuarticActuation_def (β v : ℝ) :
    depressedQuarticActuation β v = -v ^ 4 + β * v := by rfl

@[simp, grind =] theorem depressedQuarticActuation_zero (β : ℝ) :
    depressedQuarticActuation β 0 = 0 := by simp [depressedQuarticActuation_def]

end PolynomialActuation

/-! ## 2. Cardano-Lyapunov Universal Formula -/

section CardanoLyapunov

/-- For any real $\beta$, $(|\beta|^{3/2})^2 = |\beta|^3$. -/
theorem sq_abs_rpow_three_div_two (β : ℝ) : (|β| ^ ((3 : ℝ) / 2)) ^ 2 = |β| ^ 3 := by
  have hβ : 0 ≤ |β| := abs_nonneg β
  rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul hβ,
    show (3 : ℝ) / 2 * 2 = (3 : ℕ) by norm_num, Real.rpow_natCast]

/-- Key Cardano-Lyapunov discriminant cancellation:
$$\frac{1}{4}\left(\frac{2\sqrt{3}}{9}|\beta|^{3/2}\right)^2 = \frac{|\beta|^3}{27}.$$ -/
theorem sq_two_mul_sqrt_three_div_nine_rpow (β : ℝ) :
    (2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2)) ^ 2 / 4 = |β| ^ 3 / 27 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc (2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2)) ^ 2 / 4
      = 4 * √3 ^ 2 / 81 / 4 * (|β| ^ ((3 : ℝ) / 2)) ^ 2 := by ring
    _ = |β| ^ 3 / 27 := by rw [h3, sq_abs_rpow_three_div_two]; ring

/-- Nonnegativity of $|\beta|^3 + \beta^3$. -/
theorem abs_pow_three_add_pow_three_nonneg (β : ℝ) : 0 ≤ |β| ^ 3 + β ^ 3 := by
  rcases le_total 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ]; positivity
  · rw [abs_of_nonpos hβ]; linarith [show (-β) ^ 3 + β ^ 3 = 0 by ring]

/-- Nonnegativity of $|\beta|^3 - \beta^3$. -/
theorem abs_pow_three_sub_pow_three_nonneg (β : ℝ) : 0 ≤ |β| ^ 3 - β ^ 3 := by
  simpa [show (-β) ^ 3 = -β ^ 3 by ring, sub_eq_add_neg] using
    abs_pow_three_add_pow_three_nonneg (-β)

/-- Explicit expansion of `Real.depressedCubicRadicand β q` when
$q = A + \frac{2\sqrt{3}}{9}|\beta|^{3/2}$. -/
theorem depressedCubicRadicand_eq_of_add (A β : ℝ) :
    Real.depressedCubicRadicand β (A + 2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2)) =
      A ^ 2 / 4 + √3 / 9 * A * |β| ^ ((3 : ℝ) / 2) + (|β| ^ 3 + β ^ 3) / 27 := by
  have hsq := sq_two_mul_sqrt_three_div_nine_rpow β
  rw [Real.depressedCubicRadicand_def]
  linarith [show (A + 2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2)) ^ 2 / 4 =
    A ^ 2 / 4 + √3 / 9 * A * |β| ^ ((3 : ℝ) / 2) +
      (2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2)) ^ 2 / 4 by ring]

private theorem depressedCubicRadicand_ge_of_abs_le (β q : ℝ)
    (hq : 2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2) ≤ |q|) :
    (|β| ^ 3 + β ^ 3) / 27 ≤ Real.depressedCubicRadicand β q := by
  have hnonneg : 0 ≤ 2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2) := by positivity
  have hsq_le : (2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2)) ^ 2 ≤ q ^ 2 := by
    rw [← sq_abs q]; exact sq_le_sq.mpr (by rwa [abs_of_nonneg hnonneg, abs_abs])
  have hdiv : |β| ^ 3 / 27 ≤ q ^ 2 / 4 := by
    rw [← sq_two_mul_sqrt_three_div_nine_rpow β]; linarith
  rw [Real.depressedCubicRadicand_def]; linarith

/-- Auxiliary constant term
$q_+(\alpha; V, \beta, \phi) := |\phi| + \frac{2\sqrt{3}}{9}|\beta|^{3/2} + \alpha(V)$
in the Cardano-Lyapunov universal formula for $\dot{V} \le \phi + \beta v + v^3$,
defined as a direct wrapper around `Dynamics.cardanoLyapunovQ`. -/
noncomputable def cardanoLyapunovQPos (α : ℝ → ℝ) (V β φ : ℝ) : ℝ :=
  Dynamics.cardanoLyapunovQ φ β V α

theorem cardanoLyapunovQPos_def (α : ℝ → ℝ) (V β φ : ℝ) :
    cardanoLyapunovQPos α V β φ = |φ| + 2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2) + α V := by
  exact Dynamics.cardanoLyapunovQ_def φ β V α

/-- Auxiliary constant term
$q_-(\alpha; V, \beta, \phi) := -(|\phi| + \frac{2\sqrt{3}}{9}|\beta|^{3/2} + \alpha(V))$
in the Cardano-Lyapunov universal formula for $\dot{V} \le \phi + \beta v - v^3$. -/
noncomputable def cardanoLyapunovQNeg (α : ℝ → ℝ) (V β φ : ℝ) : ℝ :=
  -Dynamics.cardanoLyapunovQ φ β V α

theorem cardanoLyapunovQNeg_def (α : ℝ → ℝ) (V β φ : ℝ) :
    cardanoLyapunovQNeg α V β φ = -(|φ| + 2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2) + α V) := by
  rw [cardanoLyapunovQNeg, Dynamics.cardanoLyapunovQ_def]

/-- `cardanoLyapunovQNeg` is the negation of `cardanoLyapunovQPos`. -/
@[grind =] theorem cardanoLyapunovQNeg_eq_neg_pos (α : ℝ → ℝ) (V β φ : ℝ) :
    cardanoLyapunovQNeg α V β φ = -cardanoLyapunovQPos α V β φ := by rfl

@[simp, grind =] theorem cardanoLyapunovQPos_zero {α : ℝ → ℝ} (hα : α 0 = 0) :
    cardanoLyapunovQPos α 0 0 0 = 0 := by simp [cardanoLyapunovQPos_def, hα]

@[simp, grind =] theorem cardanoLyapunovQNeg_zero {α : ℝ → ℝ} (hα : α 0 = 0) :
    cardanoLyapunovQNeg α 0 0 0 = 0 := by simp [cardanoLyapunovQNeg_def, hα]

/-- Cardano-Lyapunov universal feedback controller for positive depressed cubic actuation
$\dot{V} \le \phi + \beta v + v^3$, reusing `Dynamics.cardanoLyapunovKappa`:
$v_+(V, \beta, \phi) = \mathrm{Real.cardanoRoot}(\beta, q_+(\alpha; V, \beta, \phi))$. -/
noncomputable def cardanoLyapunovFeedbackPos (α : ℝ → ℝ) (V β φ : ℝ) : ℝ :=
  Dynamics.cardanoLyapunovKappa φ β V α

theorem cardanoLyapunovFeedbackPos_def (α : ℝ → ℝ) (V β φ : ℝ) :
    cardanoLyapunovFeedbackPos α V β φ = Real.cardanoRoot β (cardanoLyapunovQPos α V β φ) := by
  exact Dynamics.cardanoLyapunovKappa_def φ β V α

/-- Cardano-Lyapunov universal feedback controller for negative depressed cubic actuation
$\dot{V} \le \phi + \beta v - v^3$:
$v_-(V, \beta, \phi) = \mathrm{Real.cardanoRoot}(-\beta, q_-(\alpha; V, \beta, \phi))$. -/
noncomputable def cardanoLyapunovFeedbackNeg (α : ℝ → ℝ) (V β φ : ℝ) : ℝ :=
  Real.cardanoRoot (-β) (cardanoLyapunovQNeg α V β φ)

theorem cardanoLyapunovFeedbackNeg_def (α : ℝ → ℝ) (V β φ : ℝ) :
    cardanoLyapunovFeedbackNeg α V β φ =
      Real.cardanoRoot (-β) (cardanoLyapunovQNeg α V β φ) := by rfl

/-- Lower bound $\frac{2\sqrt{3}}{9}|\beta|^{3/2} \le |q_+(\alpha; V, \beta, \phi)|$ when
`0 ≤ α V`. -/
theorem abs_cardanoLyapunovQPos_ge {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V) (β φ : ℝ) :
    2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2) ≤ |cardanoLyapunovQPos α V β φ| := by
  have h1 : 2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2) ≤ cardanoLyapunovQPos α V β φ := by
    rw [cardanoLyapunovQPos_def]; linarith [abs_nonneg φ]
  exact h1.trans (le_abs_self _)

/-- Lower bound $\frac{2\sqrt{3}}{9}|\beta|^{3/2} \le |q_-(\alpha; V, \beta, \phi)|$ when
`0 ≤ α V`. -/
theorem abs_cardanoLyapunovQNeg_ge {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V) (β φ : ℝ) :
    2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2) ≤ |cardanoLyapunovQNeg α V β φ| := by
  rw [cardanoLyapunovQNeg_eq_neg_pos, abs_neg]; exact abs_cardanoLyapunovQPos_ge hαV β φ

/-- Discriminant lower bound
$\frac{|\beta|^3 + \beta^3}{27} \le \Delta(\beta, q_+(\alpha; V, \beta, \phi))$ when `0 ≤ α V`. -/
theorem depressedCubicRadicand_cardanoLyapunovQPos_ge {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (β φ : ℝ) :
    (|β| ^ 3 + β ^ 3) / 27 ≤ Real.depressedCubicRadicand β (cardanoLyapunovQPos α V β φ) :=
  depressedCubicRadicand_ge_of_abs_le β _ (abs_cardanoLyapunovQPos_ge hαV β φ)

/-- Discriminant nonnegativity $0 \le \Delta(\beta, q_+(\alpha; V, \beta, \phi))$ when `0 ≤ α V`. -/
theorem depressedCubicRadicand_cardanoLyapunovQPos_nonneg {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (β φ : ℝ) :
    0 ≤ Real.depressedCubicRadicand β (cardanoLyapunovQPos α V β φ) :=
  (div_nonneg (abs_pow_three_add_pow_three_nonneg β) (by norm_num)).trans
    (depressedCubicRadicand_cardanoLyapunovQPos_ge hαV β φ)

/-- Discriminant lower bound
$\frac{|\beta|^3 - \beta^3}{27} \le \Delta(-\beta, q_-(\alpha; V, \beta, \phi))$ when `0 ≤ α V`. -/
theorem depressedCubicRadicand_cardanoLyapunovQNeg_ge {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (β φ : ℝ) :
    (|β| ^ 3 - β ^ 3) / 27 ≤ Real.depressedCubicRadicand (-β) (cardanoLyapunovQNeg α V β φ) := by
  have h := depressedCubicRadicand_ge_of_abs_le (-β) (cardanoLyapunovQNeg α V β φ)
    (by simpa only [abs_neg] using abs_cardanoLyapunovQNeg_ge hαV β φ)
  simpa only [abs_neg, show (-β) ^ 3 = -β ^ 3 by ring, ← sub_eq_add_neg] using h

/-- Discriminant nonnegativity $0 \le \Delta(-\beta, q_-(\alpha; V, \beta, \phi))$ when
`0 ≤ α V`. -/
theorem depressedCubicRadicand_cardanoLyapunovQNeg_nonneg {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (β φ : ℝ) :
    0 ≤ Real.depressedCubicRadicand (-β) (cardanoLyapunovQNeg α V β φ) :=
  (div_nonneg (abs_pow_three_sub_pow_three_nonneg β) (by norm_num)).trans
    (depressedCubicRadicand_cardanoLyapunovQNeg_ge hαV β φ)

/-- Origin vanishing of `cardanoLyapunovFeedbackPos` when `α 0 = 0`. -/
@[simp, grind =] theorem cardanoLyapunovFeedbackPos_zero {α : ℝ → ℝ} (hα : α 0 = 0) :
    cardanoLyapunovFeedbackPos α 0 0 0 = 0 := by
  rw [cardanoLyapunovFeedbackPos_def, cardanoLyapunovQPos_zero hα,
    Real.cardanoRoot_eq_zero_of_q_eq_zero le_rfl]

/-- Origin vanishing of `cardanoLyapunovFeedbackNeg` when `α 0 = 0`. -/
@[simp, grind =] theorem cardanoLyapunovFeedbackNeg_zero {α : ℝ → ℝ} (hα : α 0 = 0) :
    cardanoLyapunovFeedbackNeg α 0 0 0 = 0 := by
  rw [cardanoLyapunovFeedbackNeg_def, neg_zero, cardanoLyapunovQNeg_zero hα,
    Real.cardanoRoot_eq_zero_of_q_eq_zero le_rfl]

private lemma continuous_abs_rpow_three_div_two : Continuous fun β : ℝ ↦ |β| ^ ((3 : ℝ) / 2) :=
  continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)

/-- Continuity of `cardanoLyapunovQPos` on `ℝ × ℝ × ℝ` when `Continuous α`. -/
theorem continuous_cardanoLyapunovQPos {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovQPos α x.1 x.2.1 x.2.2 := by
  have heq : (fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovQPos α x.1 x.2.1 x.2.2) =
      fun x ↦ |x.2.2| + 2 * √3 / 9 * |x.2.1| ^ ((3 : ℝ) / 2) + α x.1 :=
    funext fun x ↦ cardanoLyapunovQPos_def α x.1 x.2.1 x.2.2
  rw [heq]
  refine Continuous.add (Continuous.add (continuous_abs.comp continuous_snd.snd) ?_)
    (hα.comp continuous_fst)
  exact continuous_const.mul (continuous_abs_rpow_three_div_two.comp continuous_snd.fst)

/-- Continuity of `cardanoLyapunovQNeg` on `ℝ × ℝ × ℝ` when `Continuous α`. -/
theorem continuous_cardanoLyapunovQNeg {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovQNeg α x.1 x.2.1 x.2.2 := by
  exact (continuous_cardanoLyapunovQPos hα).neg

/-- Continuity of `cardanoLyapunovFeedbackPos` on `ℝ × ℝ × ℝ` when `Continuous α`. -/
theorem continuous_cardanoLyapunovFeedbackPos {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovFeedbackPos α x.1 x.2.1 x.2.2 := by
  have heq : (fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovFeedbackPos α x.1 x.2.1 x.2.2) =
      fun x ↦ Real.cardanoRoot x.2.1 (cardanoLyapunovQPos α x.1 x.2.1 x.2.2) :=
    funext fun x ↦ cardanoLyapunovFeedbackPos_def α x.1 x.2.1 x.2.2
  rw [heq]
  exact Real.continuous_cardanoRoot.comp (continuous_snd.fst.prodMk
    (continuous_cardanoLyapunovQPos hα))

/-- Continuity of `cardanoLyapunovFeedbackNeg` on `ℝ × ℝ × ℝ` when `Continuous α`. -/
theorem continuous_cardanoLyapunovFeedbackNeg {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovFeedbackNeg α x.1 x.2.1 x.2.2 := by
  have heq : (fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovFeedbackNeg α x.1 x.2.1 x.2.2) =
      fun x ↦ Real.cardanoRoot (-x.2.1) (cardanoLyapunovQNeg α x.1 x.2.1 x.2.2) :=
    funext fun x ↦ cardanoLyapunovFeedbackNeg_def α x.1 x.2.1 x.2.2
  rw [heq]
  exact Real.continuous_cardanoRoot.comp (continuous_snd.fst.neg.prodMk
    (continuous_cardanoLyapunovQNeg hα))

/-- Continuity of `cardanoLyapunovFeedbackPos` on `Ici 0 ×ˢ univ` when `ContinuousOn α (Ici 0)`
(in particular for any `ODE.IsClassK α`). -/
theorem continuousOn_cardanoLyapunovFeedbackPos {α : ℝ → ℝ} (hα : ContinuousOn α (Ici 0)) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovFeedbackPos α x.1 x.2.1 x.2.2)
      (Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  have hQ : ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovQPos α x.1 x.2.1 x.2.2)
      (Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
    have heq : (fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovQPos α x.1 x.2.1 x.2.2) =
        fun x ↦ |x.2.2| + 2 * √3 / 9 * |x.2.1| ^ ((3 : ℝ) / 2) + α x.1 :=
      funext fun x ↦ cardanoLyapunovQPos_def α x.1 x.2.1 x.2.2
    rw [heq]
    refine ContinuousOn.add
      (Continuous.continuousOn (Continuous.add (continuous_abs.comp continuous_snd.snd)
        (continuous_const.mul (continuous_abs_rpow_three_div_two.comp continuous_snd.fst))))
      (hα.comp continuousOn_fst fun x hx ↦ hx.1)
  have heq : (fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovFeedbackPos α x.1 x.2.1 x.2.2) =
      fun x ↦ Real.cardanoRoot x.2.1 (cardanoLyapunovQPos α x.1 x.2.1 x.2.2) :=
    funext fun x ↦ cardanoLyapunovFeedbackPos_def α x.1 x.2.1 x.2.2
  rw [heq]
  exact Real.continuous_cardanoRoot.comp_continuousOn (continuousOn_snd.fst.prodMk hQ)

/-- Continuity of `cardanoLyapunovFeedbackNeg` on `Ici 0 ×ˢ univ` when `ContinuousOn α (Ici 0)`
(in particular for any `ODE.IsClassK α`). -/
theorem continuousOn_cardanoLyapunovFeedbackNeg {α : ℝ → ℝ} (hα : ContinuousOn α (Ici 0)) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovFeedbackNeg α x.1 x.2.1 x.2.2)
      (Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  have hQ : ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovQNeg α x.1 x.2.1 x.2.2)
      (Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
    have heq : (fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovQNeg α x.1 x.2.1 x.2.2) =
        fun x ↦ -(|x.2.2| + 2 * √3 / 9 * |x.2.1| ^ ((3 : ℝ) / 2) + α x.1) :=
      funext fun x ↦ cardanoLyapunovQNeg_def α x.1 x.2.1 x.2.2
    rw [heq]
    refine ContinuousOn.neg (ContinuousOn.add
      (Continuous.continuousOn (Continuous.add (continuous_abs.comp continuous_snd.snd)
        (continuous_const.mul (continuous_abs_rpow_three_div_two.comp continuous_snd.fst))))
      (hα.comp continuousOn_fst fun x hx ↦ hx.1))
  have heq : (fun x : ℝ × ℝ × ℝ ↦ cardanoLyapunovFeedbackNeg α x.1 x.2.1 x.2.2) =
      fun x ↦ Real.cardanoRoot (-x.2.1) (cardanoLyapunovQNeg α x.1 x.2.1 x.2.2) :=
    funext fun x ↦ cardanoLyapunovFeedbackNeg_def α x.1 x.2.1 x.2.2
  rw [heq]
  exact Real.continuous_cardanoRoot.comp_continuousOn (continuousOn_snd.fst.neg.prodMk hQ)

/-- Exact cubic equation satisfied by `cardanoLyapunovFeedbackPos`: whenever `0 ≤ α V`,
`depressedCubicActuationPos β (cardanoLyapunovFeedbackPos α V β φ) = -cardanoLyapunovQPos α V β φ`.
-/
theorem depressedCubicActuationPos_cardanoLyapunovFeedbackPos {α : ℝ → ℝ} {V : ℝ}
    (hαV : 0 ≤ α V) (β φ : ℝ) :
    depressedCubicActuationPos β (cardanoLyapunovFeedbackPos α V β φ) =
      -cardanoLyapunovQPos α V β φ := by
  have h := Dynamics.cardanoLyapunovKappa_cubic_eq (φ := φ) (β := β) hαV
  rw [depressedCubicActuationPos_def, cardanoLyapunovFeedbackPos, cardanoLyapunovQPos]
  linarith

/-- Exact cubic equation satisfied by `cardanoLyapunovFeedbackNeg`: whenever `0 ≤ α V`,
`depressedCubicActuationNeg β (cardanoLyapunovFeedbackNeg α V β φ) = cardanoLyapunovQNeg α V β φ`.
-/
theorem depressedCubicActuationNeg_cardanoLyapunovFeedbackNeg {α : ℝ → ℝ} {V : ℝ}
    (hαV : 0 ≤ α V) (β φ : ℝ) :
    depressedCubicActuationNeg β (cardanoLyapunovFeedbackNeg α V β φ) =
      cardanoLyapunovQNeg α V β φ := by
  have hΔ : Real.depressedCubicDiscriminant (-β) (cardanoLyapunovQNeg α V β φ) ≤ 0 :=
    (Real.depressedCubicRadicand_nonneg_iff_discriminant_nonpos _ _).mp
      (depressedCubicRadicand_cardanoLyapunovQNeg_nonneg hαV β φ)
  have hroot := Real.depressedCubic_cardanoRoot hΔ
  rw [Real.depressedCubic_def, ← cardanoLyapunovFeedbackNeg_def] at hroot
  rw [depressedCubicActuationNeg_def]; linarith

/-- **Universal CLF dissipation bound for `cardanoLyapunovFeedbackPos`**: whenever `0 ≤ α V`,
$\phi + (v_+^3 + \beta v_+) \le -\alpha(V)$. -/
theorem cardanoLyapunovFeedbackPos_clf_le {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V) (β φ : ℝ) :
    φ + depressedCubicActuationPos β (cardanoLyapunovFeedbackPos α V β φ) ≤ -α V := by
  rw [depressedCubicActuationPos_cardanoLyapunovFeedbackPos hαV β φ, cardanoLyapunovQPos_def]
  have hβ : 0 ≤ 2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2) := by positivity
  linarith [le_abs_self φ]

/-- **Universal CLF dissipation bound for `cardanoLyapunovFeedbackNeg`**: whenever `0 ≤ α V`,
$\phi + (-v_-^3 + \beta v_-) \le -\alpha(V)$. -/
theorem cardanoLyapunovFeedbackNeg_clf_le {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V) (β φ : ℝ) :
    φ + depressedCubicActuationNeg β (cardanoLyapunovFeedbackNeg α V β φ) ≤ -α V := by
  rw [depressedCubicActuationNeg_cardanoLyapunovFeedbackNeg hαV β φ, cardanoLyapunovQNeg_def]
  have hβ : 0 ≤ 2 * √3 / 9 * |β| ^ ((3 : ℝ) / 2) := by positivity
  linarith [le_abs_self φ]

end CardanoLyapunov

/-! ## 3. Quadratic and Depressed Quartic Universal Controllers -/

section QuadraticAndQuarticControllers

/-- Positive-branch universal feedback controller for quadratic actuation
$\gamma(v, u) = -v^2 + \beta v$:
$$v_+(V, \beta, \phi) = \frac{\beta + \sqrt{\beta^2 + 4(|\phi| + \alpha(V))}}{2}.$$ -/
noncomputable def quadraticUniversalFeedbackPos (α : ℝ → ℝ) (V β φ : ℝ) : ℝ :=
  (β + √(β ^ 2 + 4 * (|φ| + α V))) / 2

theorem quadraticUniversalFeedbackPos_def (α : ℝ → ℝ) (V β φ : ℝ) :
    quadraticUniversalFeedbackPos α V β φ = (β + √(β ^ 2 + 4 * (|φ| + α V))) / 2 := by rfl

/-- Negative-branch universal feedback controller for quadratic actuation
$\gamma(v, u) = -v^2 + \beta v$:
$$v_-(V, \beta, \phi) = \frac{\beta - \sqrt{\beta^2 + 4(|\phi| + \alpha(V))}}{2}.$$ -/
noncomputable def quadraticUniversalFeedbackNeg (α : ℝ → ℝ) (V β φ : ℝ) : ℝ :=
  (β - √(β ^ 2 + 4 * (|φ| + α V))) / 2

theorem quadraticUniversalFeedbackNeg_def (α : ℝ → ℝ) (V β φ : ℝ) :
    quadraticUniversalFeedbackNeg α V β φ = (β - √(β ^ 2 + 4 * (|φ| + α V))) / 2 := by rfl

private lemma quadraticUniversalDiscriminant_nonneg {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (β φ : ℝ) : 0 ≤ β ^ 2 + 4 * (|φ| + α V) := by positivity

/-- Origin vanishing of `quadraticUniversalFeedbackPos` when `α 0 = 0`. -/
@[simp, grind =] theorem quadraticUniversalFeedbackPos_zero {α : ℝ → ℝ} (hα : α 0 = 0) :
    quadraticUniversalFeedbackPos α 0 0 0 = 0 := by simp [quadraticUniversalFeedbackPos_def, hα]

/-- Origin vanishing of `quadraticUniversalFeedbackNeg` when `α 0 = 0`. -/
@[simp, grind =] theorem quadraticUniversalFeedbackNeg_zero {α : ℝ → ℝ} (hα : α 0 = 0) :
    quadraticUniversalFeedbackNeg α 0 0 0 = 0 := by simp [quadraticUniversalFeedbackNeg_def, hα]

/-- Continuity of `quadraticUniversalFeedbackPos` on `ℝ × ℝ × ℝ` when `Continuous α`. -/
theorem continuous_quadraticUniversalFeedbackPos {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun x : ℝ × ℝ × ℝ ↦ quadraticUniversalFeedbackPos α x.1 x.2.1 x.2.2 := by
  have heq : (fun x : ℝ × ℝ × ℝ ↦ quadraticUniversalFeedbackPos α x.1 x.2.1 x.2.2) =
      fun x ↦ (x.2.1 + √(x.2.1 ^ 2 + 4 * (|x.2.2| + α x.1))) / 2 :=
    funext fun x ↦ quadraticUniversalFeedbackPos_def α x.1 x.2.1 x.2.2
  rw [heq]
  refine (continuous_snd.fst.add (Real.continuous_sqrt.comp ?_)).div_const 2
  exact (continuous_snd.fst.pow 2).add
    (continuous_const.mul ((continuous_abs.comp continuous_snd.snd).add
      (hα.comp continuous_fst)))

/-- Continuity of `quadraticUniversalFeedbackNeg` on `ℝ × ℝ × ℝ` when `Continuous α`. -/
theorem continuous_quadraticUniversalFeedbackNeg {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun x : ℝ × ℝ × ℝ ↦ quadraticUniversalFeedbackNeg α x.1 x.2.1 x.2.2 := by
  have heq : (fun x : ℝ × ℝ × ℝ ↦ quadraticUniversalFeedbackNeg α x.1 x.2.1 x.2.2) =
      fun x ↦ (x.2.1 - √(x.2.1 ^ 2 + 4 * (|x.2.2| + α x.1))) / 2 :=
    funext fun x ↦ quadraticUniversalFeedbackNeg_def α x.1 x.2.1 x.2.2
  rw [heq]
  refine (continuous_snd.fst.sub (Real.continuous_sqrt.comp ?_)).div_const 2
  exact (continuous_snd.fst.pow 2).add
    (continuous_const.mul ((continuous_abs.comp continuous_snd.snd).add
      (hα.comp continuous_fst)))

/-- Continuity of `quadraticUniversalFeedbackPos` on `Ici 0 ×ˢ univ` when
`ContinuousOn α (Ici 0)`. -/
theorem continuousOn_quadraticUniversalFeedbackPos {α : ℝ → ℝ} (hα : ContinuousOn α (Ici 0)) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ quadraticUniversalFeedbackPos α x.1 x.2.1 x.2.2)
      (Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  have heq : (fun x : ℝ × ℝ × ℝ ↦ quadraticUniversalFeedbackPos α x.1 x.2.1 x.2.2) =
      fun x ↦ (x.2.1 + √(x.2.1 ^ 2 + 4 * (|x.2.2| + α x.1))) / 2 :=
    funext fun x ↦ quadraticUniversalFeedbackPos_def α x.1 x.2.1 x.2.2
  rw [heq]
  refine (continuousOn_snd.fst.add (Real.continuous_sqrt.comp_continuousOn ?_)).div_const 2
  exact (continuousOn_snd.fst.pow 2).add
    (continuousOn_const.mul ((continuous_abs.comp continuous_snd.snd).continuousOn.add
      (hα.comp continuousOn_fst fun x hx ↦ hx.1)))

/-- Continuity of `quadraticUniversalFeedbackNeg` on `Ici 0 ×ˢ univ` when
`ContinuousOn α (Ici 0)`. -/
theorem continuousOn_quadraticUniversalFeedbackNeg {α : ℝ → ℝ} (hα : ContinuousOn α (Ici 0)) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ quadraticUniversalFeedbackNeg α x.1 x.2.1 x.2.2)
      (Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  have heq : (fun x : ℝ × ℝ × ℝ ↦ quadraticUniversalFeedbackNeg α x.1 x.2.1 x.2.2) =
      fun x ↦ (x.2.1 - √(x.2.1 ^ 2 + 4 * (|x.2.2| + α x.1))) / 2 :=
    funext fun x ↦ quadraticUniversalFeedbackNeg_def α x.1 x.2.1 x.2.2
  rw [heq]
  refine (continuousOn_snd.fst.sub (Real.continuous_sqrt.comp_continuousOn ?_)).div_const 2
  exact (continuousOn_snd.fst.pow 2).add
    (continuousOn_const.mul ((continuous_abs.comp continuous_snd.snd).continuousOn.add
      (hα.comp continuousOn_fst fun x hx ↦ hx.1)))

/-- Exact quadratic equation satisfied by `quadraticUniversalFeedbackPos` when `0 ≤ α V`:
`-v ^ 2 + β * v + (|φ| + α V) = 0`. -/
theorem quadraticActuation_quadraticUniversalFeedbackPos {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (β φ : ℝ) :
    quadraticActuation β (quadraticUniversalFeedbackPos α V β φ) = -(|φ| + α V) := by
  have hsq := Real.sq_sqrt (quadraticUniversalDiscriminant_nonneg hαV β φ)
  rw [quadraticActuation_def, quadraticUniversalFeedbackPos_def]
  linarith [show -((β + √(β ^ 2 + 4 * (|φ| + α V))) / 2) ^ 2 +
      β * ((β + √(β ^ 2 + 4 * (|φ| + α V))) / 2) =
    (β ^ 2 - √(β ^ 2 + 4 * (|φ| + α V)) ^ 2) / 4 by ring]

/-- Exact quadratic equation satisfied by `quadraticUniversalFeedbackNeg` when `0 ≤ α V`:
`-v ^ 2 + β * v + (|φ| + α V) = 0`. -/
theorem quadraticActuation_quadraticUniversalFeedbackNeg {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (β φ : ℝ) :
    quadraticActuation β (quadraticUniversalFeedbackNeg α V β φ) = -(|φ| + α V) := by
  have hsq := Real.sq_sqrt (quadraticUniversalDiscriminant_nonneg hαV β φ)
  rw [quadraticActuation_def, quadraticUniversalFeedbackNeg_def]
  linarith [show -((β - √(β ^ 2 + 4 * (|φ| + α V))) / 2) ^ 2 +
      β * ((β - √(β ^ 2 + 4 * (|φ| + α V))) / 2) =
    (β ^ 2 - √(β ^ 2 + 4 * (|φ| + α V)) ^ 2) / 4 by ring]

/-- **Universal CLF dissipation bound for `quadraticUniversalFeedbackPos`**: whenever `0 ≤ α V`,
$$\phi + \left(-v_+^2 + \beta v_+\right) \le -\alpha(V).$$ -/
theorem quadraticUniversalFeedbackPos_clf_le {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V) (β φ : ℝ) :
    φ + quadraticActuation β (quadraticUniversalFeedbackPos α V β φ) ≤ -α V := by
  rw [quadraticActuation_quadraticUniversalFeedbackPos hαV β φ]; linarith [le_abs_self φ]

/-- **Universal CLF dissipation bound for `quadraticUniversalFeedbackNeg`**: whenever `0 ≤ α V`,
$$\phi + \left(-v_-^2 + \beta v_-\right) \le -\alpha(V).$$ -/
theorem quadraticUniversalFeedbackNeg_clf_le {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V) (β φ : ℝ) :
    φ + quadraticActuation β (quadraticUniversalFeedbackNeg α V β φ) ≤ -α V := by
  rw [quadraticActuation_quadraticUniversalFeedbackNeg hαV β φ]; linarith [le_abs_self φ]

/-- Young's inequality bound $\beta v \le \frac{1}{2}|\beta| v^2 + \frac{1}{2}|\beta|$ transforming
depressed quartic actuation into biquadratic actuation. -/
theorem mul_le_abs_mul_sq_div_two_add_abs_div_two (β v : ℝ) :
    β * v ≤ |β| * v ^ 2 / 2 + |β| / 2 := by
  have h1 : β * v ≤ |β| * |v| := by rw [← abs_mul]; exact le_abs_self (β * v)
  have h2 : 0 ≤ |β| / 2 * (|v| - 1) ^ 2 := by positivity
  have h3 : |β| * v ^ 2 / 2 + |β| / 2 - |β| * |v| = |β| / 2 * (|v| - 1) ^ 2 := by
    rw [← sq_abs v]; ring
  linarith

/-- Biquadratic upper bound on `depressedQuarticActuation` via Young's inequality:
$-v^4 + \beta v \le -v^4 + \frac{1}{2}|\beta| v^2 + \frac{1}{2}|\beta|$. -/
theorem depressedQuarticActuation_le_biquadratic (β v : ℝ) :
    depressedQuarticActuation β v ≤ -v ^ 4 + |β| * v ^ 2 / 2 + |β| / 2 := by
  rw [depressedQuarticActuation_def]
  linarith [mul_le_abs_mul_sq_div_two_add_abs_div_two β v]

/-- Positive-branch universal feedback controller for depressed quartic actuation
$\gamma(v, u) = -v^4 + \beta v$:
$$v_+(V, \beta, \phi) =
  \sqrt{\frac{|\beta| + \sqrt{|\beta|^2 + 16(|\phi| + |\beta|/2 + \alpha(V))}}{4}}.$$ -/
noncomputable def quarticUniversalFeedbackPos (α : ℝ → ℝ) (V β φ : ℝ) : ℝ :=
  √((|β| + √(|β| ^ 2 + 16 * (|φ| + |β| / 2 + α V))) / 4)

theorem quarticUniversalFeedbackPos_def (α : ℝ → ℝ) (V β φ : ℝ) :
    quarticUniversalFeedbackPos α V β φ =
      √((|β| + √(|β| ^ 2 + 16 * (|φ| + |β| / 2 + α V))) / 4) := by rfl

/-- Negative-branch universal feedback controller for depressed quartic actuation
$\gamma(v, u) = -v^4 + \beta v$:
$$v_-(V, \beta, \phi) =
  -\sqrt{\frac{|\beta| + \sqrt{|\beta|^2 + 16(|\phi| + |\beta|/2 + \alpha(V))}}{4}}.$$ -/
noncomputable def quarticUniversalFeedbackNeg (α : ℝ → ℝ) (V β φ : ℝ) : ℝ :=
  -√((|β| + √(|β| ^ 2 + 16 * (|φ| + |β| / 2 + α V))) / 4)

theorem quarticUniversalFeedbackNeg_def (α : ℝ → ℝ) (V β φ : ℝ) :
    quarticUniversalFeedbackNeg α V β φ =
      -√((|β| + √(|β| ^ 2 + 16 * (|φ| + |β| / 2 + α V))) / 4) := by rfl

/-- `quarticUniversalFeedbackNeg` is the negation of `quarticUniversalFeedbackPos`. -/
@[grind =] theorem quarticUniversalFeedbackNeg_eq_neg_pos (α : ℝ → ℝ) (V β φ : ℝ) :
    quarticUniversalFeedbackNeg α V β φ = -quarticUniversalFeedbackPos α V β φ := by rfl

/-- Origin vanishing of `quarticUniversalFeedbackPos` when `α 0 = 0`. -/
@[simp, grind =] theorem quarticUniversalFeedbackPos_zero {α : ℝ → ℝ} (hα : α 0 = 0) :
    quarticUniversalFeedbackPos α 0 0 0 = 0 := by simp [quarticUniversalFeedbackPos_def, hα]

/-- Origin vanishing of `quarticUniversalFeedbackNeg` when `α 0 = 0`. -/
@[simp, grind =] theorem quarticUniversalFeedbackNeg_zero {α : ℝ → ℝ} (hα : α 0 = 0) :
    quarticUniversalFeedbackNeg α 0 0 0 = 0 := by simp [quarticUniversalFeedbackNeg_def, hα]

/-- Continuity of `quarticUniversalFeedbackPos` on `ℝ × ℝ × ℝ` when `Continuous α`. -/
theorem continuous_quarticUniversalFeedbackPos {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun x : ℝ × ℝ × ℝ ↦ quarticUniversalFeedbackPos α x.1 x.2.1 x.2.2 := by
  have heq : (fun x : ℝ × ℝ × ℝ ↦ quarticUniversalFeedbackPos α x.1 x.2.1 x.2.2) =
      fun x ↦ √((|x.2.1| + √(|x.2.1| ^ 2 + 16 * (|x.2.2| + |x.2.1| / 2 + α x.1))) / 4) :=
    funext fun x ↦ quarticUniversalFeedbackPos_def α x.1 x.2.1 x.2.2
  rw [heq]
  have hβ : Continuous fun x : ℝ × ℝ × ℝ ↦ |x.2.1| := continuous_abs.comp continuous_snd.fst
  have hφ : Continuous fun x : ℝ × ℝ × ℝ ↦ |x.2.2| := continuous_abs.comp continuous_snd.snd
  refine Real.continuous_sqrt.comp ((hβ.add (Real.continuous_sqrt.comp ?_)).div_const 4)
  exact (hβ.pow 2).add
    (continuous_const.mul ((hφ.add (hβ.div_const 2)).add (hα.comp continuous_fst)))

/-- Continuity of `quarticUniversalFeedbackNeg` on `ℝ × ℝ × ℝ` when `Continuous α`. -/
theorem continuous_quarticUniversalFeedbackNeg {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun x : ℝ × ℝ × ℝ ↦ quarticUniversalFeedbackNeg α x.1 x.2.1 x.2.2 := by
  exact (continuous_quarticUniversalFeedbackPos hα).neg

/-- Continuity of `quarticUniversalFeedbackPos` on `Ici 0 ×ˢ univ` when
`ContinuousOn α (Ici 0)`. -/
theorem continuousOn_quarticUniversalFeedbackPos {α : ℝ → ℝ} (hα : ContinuousOn α (Ici 0)) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ quarticUniversalFeedbackPos α x.1 x.2.1 x.2.2)
      (Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  have heq : (fun x : ℝ × ℝ × ℝ ↦ quarticUniversalFeedbackPos α x.1 x.2.1 x.2.2) =
      fun x ↦ √((|x.2.1| + √(|x.2.1| ^ 2 + 16 * (|x.2.2| + |x.2.1| / 2 + α x.1))) / 4) :=
    funext fun x ↦ quarticUniversalFeedbackPos_def α x.1 x.2.1 x.2.2
  rw [heq]
  have hβ : ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ |x.2.1|)
      (Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) :=
    (continuous_abs.comp continuous_snd.fst).continuousOn
  have hφ : ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ |x.2.2|)
      (Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) :=
    (continuous_abs.comp continuous_snd.snd).continuousOn
  refine Real.continuous_sqrt.comp_continuousOn
    ((hβ.add (Real.continuous_sqrt.comp_continuousOn ?_)).div_const 4)
  exact (hβ.pow 2).add
    (continuousOn_const.mul ((hφ.add (hβ.div_const 2)).add
      (hα.comp continuousOn_fst fun x hx ↦ hx.1)))

/-- Continuity of `quarticUniversalFeedbackNeg` on `Ici 0 ×ˢ univ` when
`ContinuousOn α (Ici 0)`. -/
theorem continuousOn_quarticUniversalFeedbackNeg {α : ℝ → ℝ} (hα : ContinuousOn α (Ici 0)) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ ↦ quarticUniversalFeedbackNeg α x.1 x.2.1 x.2.2)
      (Ici (0 : ℝ) ×ˢ (univ : Set (ℝ × ℝ))) := by
  exact (continuousOn_quarticUniversalFeedbackPos hα).neg

/-- Exact biquadratic root equation satisfied by `quarticUniversalFeedbackPos` when `0 ≤ α V`:
$$-v_+^4 + \frac{1}{2}|\beta| v_+^2 + \frac{1}{2}|\beta| = -(|\phi| + \alpha(V)).$$ -/
theorem biquadratic_quarticUniversalFeedbackPos {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (β φ : ℝ) :
    -(quarticUniversalFeedbackPos α V β φ) ^ 4 +
      |β| * (quarticUniversalFeedbackPos α V β φ) ^ 2 / 2 + |β| / 2 = -(|φ| + α V) := by
  let Δ := |β| ^ 2 + 16 * (|φ| + |β| / 2 + α V)
  have hΔ : 0 ≤ Δ := by positivity
  let w := (|β| + √Δ) / 4
  have hw : 0 ≤ w := by positivity
  have hv2 : (quarticUniversalFeedbackPos α V β φ) ^ 2 = w := by
    rw [quarticUniversalFeedbackPos_def]; exact Real.sq_sqrt hw
  have hv4 : (quarticUniversalFeedbackPos α V β φ) ^ 4 = w ^ 2 := by
    rw [show (quarticUniversalFeedbackPos α V β φ) ^ 4 =
      ((quarticUniversalFeedbackPos α V β φ) ^ 2) ^ 2 by ring, hv2]
  have hsqΔ : √Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  rw [hv4, hv2]
  dsimp only [w, Δ] at hsqΔ ⊢
  linarith [show -((|β| + √(|β| ^ 2 + 16 * (|φ| + |β| / 2 + α V))) / 4) ^ 2 +
      |β| * ((|β| + √(|β| ^ 2 + 16 * (|φ| + |β| / 2 + α V))) / 4) / 2 + |β| / 2 =
    (|β| ^ 2 + 8 * |β| - √(|β| ^ 2 + 16 * (|φ| + |β| / 2 + α V)) ^ 2) / 16 by ring]

/-- Exact biquadratic root equation satisfied by `quarticUniversalFeedbackNeg` when `0 ≤ α V`:
$$-v_-^4 + \frac{1}{2}|\beta| v_-^2 + \frac{1}{2}|\beta| = -(|\phi| + \alpha(V)).$$ -/
theorem biquadratic_quarticUniversalFeedbackNeg {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (β φ : ℝ) :
    -(quarticUniversalFeedbackNeg α V β φ) ^ 4 +
      |β| * (quarticUniversalFeedbackNeg α V β φ) ^ 2 / 2 + |β| / 2 = -(|φ| + α V) := by
  rw [quarticUniversalFeedbackNeg_eq_neg_pos, Even.neg_pow (by decide : Even 4), neg_sq]
  exact biquadratic_quarticUniversalFeedbackPos hαV β φ

/-- **Universal CLF dissipation bound for `quarticUniversalFeedbackPos`**: whenever `0 ≤ α V`,
$$\phi + \left(-v_+^4 + \beta v_+\right) \le -\alpha(V).$$ -/
theorem quarticUniversalFeedbackPos_clf_le {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V) (β φ : ℝ) :
    φ + depressedQuarticActuation β (quarticUniversalFeedbackPos α V β φ) ≤ -α V := by
  have h1 := depressedQuarticActuation_le_biquadratic β (quarticUniversalFeedbackPos α V β φ)
  have h2 := biquadratic_quarticUniversalFeedbackPos hαV β φ
  linarith [le_abs_self φ]

/-- **Universal CLF dissipation bound for `quarticUniversalFeedbackNeg`**: whenever `0 ≤ α V`,
$$\phi + \left(-v_-^4 + \beta v_-\right) \le -\alpha(V).$$ -/
theorem quarticUniversalFeedbackNeg_clf_le {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V) (β φ : ℝ) :
    φ + depressedQuarticActuation β (quarticUniversalFeedbackNeg α V β φ) ≤ -α V := by
  have h1 := depressedQuarticActuation_le_biquadratic β (quarticUniversalFeedbackNeg α V β φ)
  have h2 := biquadratic_quarticUniversalFeedbackNeg hαV β φ
  linarith [le_abs_self φ]

end QuadraticAndQuarticControllers

/-! ## 4. Comparison Principles and Exponential Stability Bounds -/

section ComparisonAndStability

/-- If `V` is continuous and nonnegative on `[0, T]` and satisfies
`HasDerivWithinAt V (V' t) (Ici t) t` with `V' t ≤ -α(V t)` for a class-$\mathcal{K}$ function
`α`, then `V` is antitone on `[0, T]`. -/
theorem antitoneOn_Icc_of_hasDerivWithinAt_le_neg_classK {α V V' : ℝ → ℝ} {T : ℝ}
    (hα : ODE.IsClassK α) (hV_cont : ContinuousOn V (Icc 0 T))
    (hV_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ V t)
    (hVd : ∀ t ∈ Ico 0 T, HasDerivWithinAt V (V' t) (Ici t) t)
    (hle : ∀ t ∈ Ico 0 T, V' t ≤ -α (V t)) :
    AntitoneOn V (Icc 0 T) := by
  intro s hs t ht hst
  have hsub_Icc : Icc s t ⊆ Icc 0 T := fun r hr ↦ ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have hsub_Ico : Ico s t ⊆ Ico 0 T := fun r hr ↦ ⟨hs.1.trans hr.1, hr.2.trans_le ht.2⟩
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (a := s) (b := t) (lam := 0)
    (hV_cont.mono hsub_Icc) (fun r hr ↦ hVd r (hsub_Ico hr))
    (fun r hr ↦ by
      have h0 : 0 ≤ α (V r) := hα.nonneg (hV_nonneg r (hsub_Ico hr))
      simpa using (hle r (hsub_Ico hr)).trans (neg_nonpos.mpr h0))
    ⟨hst, le_rfl⟩
  simpa using hbound

/-- Two-sided derivative version of `antitoneOn_Icc_of_hasDerivWithinAt_le_neg_classK` on `[0, T]`.
-/
theorem antitoneOn_Icc_of_hasDerivAt_le_neg_classK {α V V' : ℝ → ℝ} {T : ℝ}
    (hα : ODE.IsClassK α) (hV_cont : ContinuousOn V (Icc 0 T))
    (hV_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ V t)
    (hVd : ∀ t ∈ Ico 0 T, HasDerivAt V (V' t) t)
    (hle : ∀ t ∈ Ico 0 T, V' t ≤ -α (V t)) :
    AntitoneOn V (Icc 0 T) :=
  antitoneOn_Icc_of_hasDerivWithinAt_le_neg_classK hα hV_cont hV_nonneg
    (fun t ht ↦ (hVd t ht).hasDerivWithinAt) hle

/-- If `V` is continuous and nonnegative on `[0, ∞)` and satisfies
`HasDerivWithinAt V (V' t) (Ici t) t` with `V' t ≤ -α(V t)` for `ODE.IsClassK α`, then `V` is
antitone on `[0, ∞)`. -/
theorem antitoneOn_Ici_of_hasDerivWithinAt_le_neg_classK {α V V' : ℝ → ℝ}
    (hα : ODE.IsClassK α) (hV_cont : ContinuousOn V (Ici 0))
    (hV_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t)
    (hVd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici t) t)
    (hle : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -α (V t)) :
    AntitoneOn V (Ici 0) := by
  intro s hs t ht hst
  exact antitoneOn_Icc_of_hasDerivWithinAt_le_neg_classK (T := t) hα
    (hV_cont.mono Icc_subset_Ici_self) (fun r hr ↦ hV_nonneg r hr.1)
    (fun r hr ↦ hVd r hr.1) (fun r hr ↦ hle r hr.1) ⟨hs, hst⟩ ⟨ht, le_rfl⟩ hst

/-- Two-sided derivative version of `antitoneOn_Ici_of_hasDerivWithinAt_le_neg_classK` on `[0, ∞)`.
-/
theorem antitoneOn_Ici_of_hasDerivAt_le_neg_classK {α V V' : ℝ → ℝ}
    (hα : ODE.IsClassK α) (hV_cont : ContinuousOn V (Ici 0))
    (hV_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ V t)
    (hVd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt V (V' t) t)
    (hle : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -α (V t)) :
    AntitoneOn V (Ici 0) :=
  antitoneOn_Ici_of_hasDerivWithinAt_le_neg_classK hα hV_cont hV_nonneg
    (fun t ht ↦ (hVd t ht).hasDerivWithinAt) hle

/-- Linear class-$\mathcal{K}$ gain $\alpha(r) = c r$ (`0 < c`) satisfies `ODE.IsClassK` and yields
exponential decay $V(t) \le V(0) e^{-c t}$ on `[0, T]`. -/
theorem le_mul_exp_of_hasDerivWithinAt_le_neg_linear_Icc {V V' : ℝ → ℝ} {c T : ℝ}
    (hc : 0 < c) (hV_cont : ContinuousOn V (Icc 0 T))
    (hVd : ∀ t ∈ Ico 0 T, HasDerivWithinAt V (V' t) (Ici t) t)
    (hle : ∀ t ∈ Ico 0 T, V' t ≤ -((fun r ↦ c * r) (V t))) :
    ODE.IsClassK (fun r ↦ c * r) ∧
      ∀ t ∈ Icc 0 T, V t ≤ V 0 * Real.exp (-c * t) := by
  refine ⟨ODE.isClassK_mul_left hc, fun t ht ↦ ?_⟩
  have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (a := 0) (b := T) (lam := c)
    hV_cont hVd (fun s hs ↦ by simpa [neg_mul] using hle s hs) ht
  simpa [neg_mul] using h

/-- Linear class-$\mathcal{K}$ gain $\alpha(r) = c r$ (`0 < c`) satisfies `ODE.IsClassK` and yields
exponential decay $V(t) \le V(0) e^{-c t}$ on `[0, ∞)`. -/
theorem le_mul_exp_of_hasDerivWithinAt_le_neg_linear {V V' : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hV_cont : ContinuousOn V (Ici 0))
    (hVd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici t) t)
    (hle : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -((fun r ↦ c * r) (V t))) :
    ODE.IsClassK (fun r ↦ c * r) ∧
      ∀ t, 0 ≤ t → V t ≤ V 0 * Real.exp (-c * t) := by
  refine ⟨ODE.isClassK_mul_left hc, fun t ht ↦ ?_⟩
  have h := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (a := 0) (lam := c)
    hV_cont hVd (fun s hs ↦ by simpa [neg_mul] using hle s hs) ht
  simpa using h

/-- Two-sided derivative version of `le_mul_exp_of_hasDerivWithinAt_le_neg_linear` on `[0, ∞)`. -/
theorem le_mul_exp_of_hasDerivAt_le_neg_linear {V V' : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hV_cont : ContinuousOn V (Ici 0))
    (hVd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt V (V' t) t)
    (hle : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -((fun r ↦ c * r) (V t))) :
    ODE.IsClassK (fun r ↦ c * r) ∧
      ∀ t, 0 ≤ t → V t ≤ V 0 * Real.exp (-c * t) :=
  le_mul_exp_of_hasDerivWithinAt_le_neg_linear hc hV_cont
    (fun t ht ↦ (hVd t ht).hasDerivWithinAt) hle

/-- The identity gain $\alpha = \mathrm{id}$ ($\alpha(V) := V$) belongs to `ODE.IsClassK` and
enforces exponential stability $V(t) \le V(0) e^{-t}$ on `[0, T]`. -/
theorem le_mul_exp_of_hasDerivWithinAt_le_neg_id_Icc {V V' : ℝ → ℝ} {T : ℝ}
    (hV_cont : ContinuousOn V (Icc 0 T))
    (hVd : ∀ t ∈ Ico 0 T, HasDerivWithinAt V (V' t) (Ici t) t)
    (hle : ∀ t ∈ Ico 0 T, V' t ≤ -(id (V t))) :
    ODE.IsClassK (id : ℝ → ℝ) ∧
      ∀ t ∈ Icc 0 T, V t ≤ V 0 * Real.exp (-t) := by
  refine ⟨ODE.isClassK_id, fun t ht ↦ ?_⟩
  have h := (le_mul_exp_of_hasDerivWithinAt_le_neg_linear_Icc zero_lt_one hV_cont hVd
    (fun s hs ↦ by simpa using hle s hs)).2 t ht
  simpa using h

/-- The identity gain $\alpha = \mathrm{id}$ ($\alpha(V) := V$) belongs to `ODE.IsClassK` and
enforces exponential stability $V(t) \le V(0) e^{-t}$ on `[0, ∞)`. -/
theorem le_mul_exp_of_hasDerivWithinAt_le_neg_id {V V' : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Ici 0))
    (hVd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt V (V' t) (Ici t) t)
    (hle : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -(id (V t))) :
    ODE.IsClassK (id : ℝ → ℝ) ∧
      ∀ t, 0 ≤ t → V t ≤ V 0 * Real.exp (-t) := by
  refine ⟨ODE.isClassK_id, fun t ht ↦ ?_⟩
  have h := (le_mul_exp_of_hasDerivWithinAt_le_neg_linear zero_lt_one hV_cont hVd
    (fun s hs ↦ by simpa using hle s hs)).2 t ht
  simpa using h

/-- Two-sided derivative version of `le_mul_exp_of_hasDerivWithinAt_le_neg_id` on `[0, ∞)`. -/
theorem le_mul_exp_of_hasDerivAt_le_neg_id {V V' : ℝ → ℝ}
    (hV_cont : ContinuousOn V (Ici 0))
    (hVd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt V (V' t) t)
    (hle : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -(id (V t))) :
    ODE.IsClassK (id : ℝ → ℝ) ∧
      ∀ t, 0 ≤ t → V t ≤ V 0 * Real.exp (-t) :=
  le_mul_exp_of_hasDerivWithinAt_le_neg_id hV_cont
    (fun t ht ↦ (hVd t ht).hasDerivWithinAt) hle

end ComparisonAndStability

end Papers.arxiv_2403_18071
