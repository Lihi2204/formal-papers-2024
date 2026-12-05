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

public import Papers.arxiv_2403_18071.ConvectionReactionDiffusion
public import Papers.arxiv_2403_18071.UniversalControllers

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convection-Enabled Boundary Stabilization of 1D CRD PDEs

This module formalizes the PDE boundary controller synthesis and main stabilization theorem of
Belhadjoudja, Krstic, Maghenem, and Witrant, *"From Sontag's to Cardano-Lyapunov Formula for
Systems Not Affine in the Control: Convection-Enabled PDE Stabilization"* (`arXiv:2403.18071v1`,
Sections I-D and II-B–II-D) under standard Lean axioms, built on `Real.cardanoRoot` and
`Real.depressedCubicRadicand` from `PaperLib.Analysis.Real.CardanoCubic`.

## Main declarations

* `Papers.arxiv_2403_18071.posFlowBeta`, `Papers.arxiv_2403_18071.posFlowQ`,
  `Papers.arxiv_2403_18071.posFlowQ_eq_q11`,
  `Papers.arxiv_2403_18071.depressedCubicRadicand_posFlow_eq`,
  `Papers.arxiv_2403_18071.delta1compu_literal_counterexample`,
  `Papers.arxiv_2403_18071.depressedCubicRadicand_posFlow_ge`,
  `Papers.arxiv_2403_18071.posFlowFeedback`,
  `Papers.arxiv_2403_18071.posFlowFeedback_cubic_eq_I10`,
  `Papers.arxiv_2403_18071.posFlowFeedback_l2Lyapunov_deriv_le_I11`,
  `Papers.arxiv_2403_18071.posFlowFeedback_l2Lyapunov_deriv_le_I3`
* `Papers.arxiv_2403_18071.negFlowBeta`, `Papers.arxiv_2403_18071.negFlowQ`,
  `Papers.arxiv_2403_18071.negFlowFeedback`,
  `Papers.arxiv_2403_18071.negFlowFeedback_cubic_eq_I10new`,
  `Papers.arxiv_2403_18071.negFlowFeedback_l2Lyapunov_deriv_le_I3`
* `Papers.arxiv_2403_18071.counterB`, `Papers.arxiv_2403_18071.counterC`,
  `Papers.arxiv_2403_18071.counterFeedbackPos`, `Papers.arxiv_2403_18071.counterFeedbackNeg`,
  `Papers.arxiv_2403_18071.counterFeedbackPos_quadratic_eq_40`,
  `Papers.arxiv_2403_18071.counterFeedbackPos_l2Lyapunov_deriv_le_I3`
* `Papers.arxiv_2403_18071.buckmaster_young_bound`, `Papers.arxiv_2403_18071.buckmasterB`,
  `Papers.arxiv_2403_18071.buckmasterC`, `Papers.arxiv_2403_18071.buckmasterFeedbackPos`,
  `Papers.arxiv_2403_18071.buckmasterFeedbackNeg`,
  `Papers.arxiv_2403_18071.buckmasterFeedbackPos_biquadratic_eq_400`,
  `Papers.arxiv_2403_18071.buckmasterFeedbackPos_l2Lyapunov_deriv_le_I3`
* `Papers.arxiv_2403_18071.exists_universal_crd_feedback_theorem1`,
  `Papers.arxiv_2403_18071.exists_universal_crd_feedback_exp_decay`

## Source correspondence

* Source: `arXiv:2403.18071v1` (`ACC-paper-V2.tex`), Sections I-D
  and II-B–II-D.
* `\label{theorem1}`, `\label{feedback}`: `exists_universal_crd_feedback_theorem1`,
  `exists_universal_crd_feedback_exp_decay`.
* `\label{I6}`–`\label{q2}`: Section II-B flow-convection declarations (including the repaired
  expansion of `\label{delta1compu}` and `delta1compu_literal_counterexample`).
* `\label{I6new}`, `\label{c1}`: Section II-C
  counter-convection declarations.
* `\label{I6new+}`, `\label{c2}`: Section II-D
  Buckmaster-convection declarations.

## Formalization Notes

In Section II-B (`ACC-paper-V2.tex`, lines 356–359), expanding the square
$q^2 = \bigl(\frac{3}{2}(\alpha(V) + |\phi|) + \frac{2\sqrt{3}}{9}|\beta|^{3/2}\bigr)^2$ produces
cross term $\frac{2\sqrt{3}}{3}(\alpha(V) + |\phi|)|\beta|^{3/2}$ inside $\frac{1}{4}(\cdots)$,
whereas line 358 omits the binomial factor of $2$ and writes
$\frac{\sqrt{3}}{3}(\alpha(V) + |\phi|)|\beta|^{3/2}$. The exact identity
(`depressedCubicRadicand_posFlow_eq`), a stationary classical PDE counterexample to the literal
line-358 equality (`delta1compu_literal_counterexample`), and the unchanged downstream lower bound
$\Delta \ge \frac{1}{27}(|\beta|^3 + \beta^3) \ge 0$ (`depressedCubicRadicand_posFlow_ge`) are
formalized below; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18071

open Filter Set Topology

/-! ### Section II-B: Flow Convection $C(u) = \pm u^2$ -/

/-- Exact depressed-cubic representation of $\dot{V}(t)$ along a left-Dirichlet classical CRD
solution with positive flow convection $C(s) = s^2$:
$\dot{V}(t) = \phi(u(\cdot, t)) - \frac{2}{3} v(t)^3 - \varepsilon v(t) u_x(0, t)$. -/
theorem hasDerivAt_l2Lyapunov_posFlow_eq_I6
    {ε : ℝ} {R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε posFlowConvection R u v S) (hR : Continuous R)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      (crdDriftFunctional ε R (fun x ↦ u x t) - (2 / 3 : ℝ) * v t ^ 3 -
        ε * v t * deriv (fun y ↦ u y t) 0) t := by
  have h := hasDerivAt_l2Lyapunov_leftDirichlet_eq_crdDriftFunctional hu hR
    contDiff_posFlowConvection ht
  refine h.congr_deriv ?_
  rw [convectiveBoundaryIntegral_posFlowConvection]; ring

/-- Linear depressed-cubic coefficient $\beta = \frac{3\varepsilon}{2} u_x(0)$ for positive flow
convection $C(u) = u^2$. -/
def posFlowBeta (ε ux0 : ℝ) : ℝ := (3 * ε / 2) * ux0

theorem posFlowBeta_def (ε ux0 : ℝ) : posFlowBeta ε ux0 = (3 * ε / 2) * ux0 := by rfl

@[simp, grind =] theorem posFlowBeta_zero_right (ε : ℝ) : posFlowBeta ε 0 = 0 := by
  simp [posFlowBeta_def]

/-- Constant depressed-cubic coefficient
$q = -\frac{3}{2}\bigl(\alpha(V) + |\phi|\bigr) - \frac{\sqrt{2\varepsilon^3}}{2}|u_x(0)|^{3/2}$
for positive flow convection $C(u) = u^2$. -/
def posFlowQ (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) : ℝ :=
  -(3 / 2 : ℝ) * (α V + |φ|) - √(2 * ε ^ 3) / 2 * |ux0| ^ ((3 : ℝ) / 2)

theorem posFlowQ_def (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    posFlowQ ε α V ux0 φ =
      -(3 / 2 : ℝ) * (α V + |φ|) - √(2 * ε ^ 3) / 2 * |ux0| ^ ((3 : ℝ) / 2) := by rfl

@[simp, grind =] theorem posFlowQ_zero {ε : ℝ} {α : ℝ → ℝ} (hα : α 0 = 0) :
    posFlowQ ε α 0 0 0 = 0 := by
  rw [posFlowQ_def, hα, abs_zero, Real.zero_rpow (by norm_num)]; ring

private lemma sqrt_two_mul_cube_div_two_eq {ε : ℝ} (hε : 0 ≤ ε) :
    √(2 * ε ^ 3) / 2 = (2 * √3 / 9) * (3 * ε / 2) ^ ((3 : ℝ) / 2) := by
  have hL : 0 ≤ √(2 * ε ^ 3) / 2 := by positivity
  have hR : 0 ≤ (2 * √3 / 9) * (3 * ε / 2) ^ ((3 : ℝ) / 2) := by positivity
  have hsqL : (√(2 * ε ^ 3) / 2) ^ 2 = ε ^ 3 / 2 := by
    have h2 : √(2 * ε ^ 3) ^ 2 = 2 * ε ^ 3 := Real.sq_sqrt (by positivity)
    linarith [show (√(2 * ε ^ 3) / 2) ^ 2 = √(2 * ε ^ 3) ^ 2 / 4 by ring]
  have hsqR : ((2 * √3 / 9) * (3 * ε / 2) ^ ((3 : ℝ) / 2)) ^ 2 = ε ^ 3 / 2 := by
    have h3 := sq_two_mul_sqrt_three_div_nine_rpow (3 * ε / 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ 3 * ε / 2)] at h3
    linarith [show (3 * ε / 2) ^ 3 / 27 * 4 = ε ^ 3 / 2 by ring]
  exact (sq_eq_sq₀ hL hR).mp (hsqL.trans hsqR.symm)

/-- Reformulation of `posFlowQ` in terms of $|\beta|^{3/2}$ for $\varepsilon \ge 0$:
$q = -\frac{3}{2}\bigl(\alpha(V) + |\phi|\bigr) - \frac{2\sqrt{3}}{9}|\beta|^{3/2}$. -/
theorem posFlowQ_eq_q11 {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    posFlowQ ε α V ux0 φ =
      -(3 / 2 : ℝ) * (α V + |φ|) - (2 * √3 / 9) * |posFlowBeta ε ux0| ^ ((3 : ℝ) / 2) := by
  rw [posFlowQ_def, posFlowBeta_def, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * ε / 2),
    Real.mul_rpow (by positivity) (abs_nonneg ux0), sqrt_two_mul_cube_div_two_eq hε, ← mul_assoc]

/-- Exact repaired expansion of the Cardano discriminant radicand `\label{delta1compu}` for
positive flow convection ($\varepsilon \ge 0$):
$$\Delta = \frac{1}{4}\left(\frac{9}{4}(\alpha(V) + |\phi|)^2 +
  \frac{2\sqrt{3}}{3}(\alpha(V) + |\phi|)|\beta|^{3/2} + \frac{4}{27}|\beta|^3\right)
  + \frac{\beta^3}{27},$$
correcting the missing factor of $2$ on the cross term in `ACC-paper-V2.tex` line 358. -/
theorem depressedCubicRadicand_posFlow_eq {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    Real.depressedCubicRadicand (posFlowBeta ε ux0) (posFlowQ ε α V ux0 φ) =
      (1 / 4 : ℝ) * ((9 / 4 : ℝ) * (α V + |φ|) ^ 2 +
        (2 * √3 / 3) * (α V + |φ|) * |posFlowBeta ε ux0| ^ ((3 : ℝ) / 2) +
        (4 / 27 : ℝ) * |posFlowBeta ε ux0| ^ 3) +
      posFlowBeta ε ux0 ^ 3 / 27 := by
  have hneg : posFlowQ ε α V ux0 φ =
      -((3 / 2 : ℝ) * (α V + |φ|) + 2 * √3 / 9 * |posFlowBeta ε ux0| ^ ((3 : ℝ) / 2)) := by
    rw [posFlowQ_eq_q11 hε]; ring
  have hrad : Real.depressedCubicRadicand (posFlowBeta ε ux0) (posFlowQ ε α V ux0 φ) =
      Real.depressedCubicRadicand (posFlowBeta ε ux0)
        ((3 / 2 : ℝ) * (α V + |φ|) + 2 * √3 / 9 * |posFlowBeta ε ux0| ^ ((3 : ℝ) / 2)) := by
    rw [hneg, Real.depressedCubicRadicand_def, Real.depressedCubicRadicand_def, neg_sq]
  rw [hrad, depressedCubicRadicand_eq_of_add]
  ring

/-- Counterexample to the literal equality in `\label{delta1compu}` (`ACC-paper-V2.tex`,
lines 356–359) on a genuine stationary left-Dirichlet classical solution:
with $\varepsilon = 2/3 > 0$, positive flow convection $C(s) = s^2$, continuous reaction
$R(s) = 2s$ ($R(0) = 0$), class-$\mathcal{K}$ gain $\alpha = \mathrm{id}$, and stationary
solution $u(x, t) = 1 - x$ ($v(t) = 1$), the true discriminant radicand exceeds the literal
line-358 expression (with cross-term coefficient $\frac{\sqrt{3}}{3}$) by
$\frac{\sqrt{3}}{72} \ne 0$. -/
theorem delta1compu_literal_counterexample :
    0 < (2 / 3 : ℝ) ∧
    Continuous (fun s : ℝ ↦ (2 : ℝ) * s) ∧
    (fun s : ℝ ↦ (2 : ℝ) * s) 0 = 0 ∧
    ODE.IsClassK (id : ℝ → ℝ) ∧
    IsLeftDirichletCRDSolutionOn (2 / 3) posFlowConvection (fun s : ℝ ↦ 2 * s)
      (fun x _ : ℝ ↦ 1 - x) (fun _ : ℝ ↦ 1) Set.univ ∧
    let u : ℝ → ℝ := fun x ↦ 1 - x
    let V : ℝ := l2Lyapunov u
    let ux0 : ℝ := deriv u 0
    let φ : ℝ := crdDriftFunctional (2 / 3) (fun s : ℝ ↦ 2 * s) u
    let β : ℝ := posFlowBeta (2 / 3) ux0
    let q : ℝ := posFlowQ (2 / 3) id V ux0 φ
    let Δ_lit : ℝ :=
      (1 / 4 : ℝ) * ((9 / 4 : ℝ) * (id V + |φ|) ^ 2 +
        (√3 / 3) * (id V + |φ|) * |β| ^ ((3 : ℝ) / 2) + (4 / 27 : ℝ) * |β| ^ 3) +
      β ^ 3 / 27
    Real.depressedCubicRadicand β q - Δ_lit = √3 / 72 ∧
    Real.depressedCubicRadicand β q ≠ Δ_lit := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := fun x ↦
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hderiv1 : ∀ x : ℝ, deriv (fun y : ℝ ↦ 1 - y) x = -1 := fun x ↦ (hd1 x).deriv
  have hsol : IsLeftDirichletCRDSolutionOn (2 / 3) posFlowConvection (fun s : ℝ ↦ 2 * s)
      (fun x _ : ℝ ↦ 1 - x) (fun _ : ℝ ↦ 1) Set.univ := by
    refine isLeftDirichletCRDSolutionOn_iff.mpr
      ⟨IsRegularCRDSolutionOn.of_stationary (contDiff_const.sub contDiff_id) ?_,
        fun _ _ ↦ by ring, fun _ _ ↦ by ring⟩
    intro t _ x _
    rw [crdResidual_eq_zero_iff, deriv_const]
    have huxx : deriv (deriv (fun y : ℝ ↦ 1 - y)) x = 0 := by
      rw [funext hderiv1, deriv_const]
    have hC : deriv (fun y : ℝ ↦ posFlowConvection (1 - y)) x = -2 * (1 - x) := by
      have hc : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (-2 * (1 - x)) x :=
        ((hd1 x).pow 2).congr_deriv (by ring)
      simpa only [posFlowConvection_apply] using hc.deriv
    rw [huxx, hC]; ring
  have hV : l2Lyapunov (fun x : ℝ ↦ 1 - x) = 1 / 6 := by
    rw [l2Lyapunov_def]
    have hftc : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ -(1 - y) ^ 3 / 3) ((1 - x) ^ 2) x := fun x _ ↦
      ((((hd1 x).pow 3).neg).div_const 3).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ 2) MeasureTheory.volume 0 1 :=
      ((continuous_const.sub continuous_id).pow 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]; norm_num
  have hφ : crdDriftFunctional (2 / 3) (fun s : ℝ ↦ 2 * s) (fun x : ℝ ↦ 1 - x) = 0 := by
    rw [crdDriftFunctional_def]
    have heq : (fun x : ℝ ↦ (1 - x) * (2 * (1 - x)) -
        (2 / 3 : ℝ) * deriv (fun y : ℝ ↦ 1 - y) x ^ 2) =
        fun x ↦ 2 * (1 - x) ^ 2 - 2 / 3 := by
      ext x; rw [hderiv1 x]; ring
    rw [heq]
    have hftc : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ -2 * (1 - y) ^ 3 / 3 - 2 * y / 3)
          (2 * (1 - x) ^ 2 - 2 / 3) x := fun x _ ↦
      (((((hd1 x).pow 3).const_mul (-2)).div_const 3).sub
        (((hasDerivAt_id x).const_mul 2).div_const 3)).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun x : ℝ ↦ 2 * (1 - x) ^ 2 - 2 / 3) MeasureTheory.volume 0 1 :=
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).sub
        continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]; norm_num
  refine ⟨by norm_num, continuous_const.mul continuous_id, by ring, ODE.isClassK_id, hsol, ?_⟩
  dsimp only
  have hβ : posFlowBeta (2 / 3) (deriv (fun x : ℝ ↦ 1 - x) 0) = -1 := by
    rw [hderiv1 0, posFlowBeta_def]; norm_num
  have hdiff : Real.depressedCubicRadicand (posFlowBeta (2 / 3) (deriv (fun x : ℝ ↦ 1 - x) 0))
      (posFlowQ (2 / 3) id (l2Lyapunov (fun x : ℝ ↦ 1 - x)) (deriv (fun x : ℝ ↦ 1 - x) 0)
        (crdDriftFunctional (2 / 3) (fun s : ℝ ↦ 2 * s) (fun x : ℝ ↦ 1 - x))) -
      ((1 / 4 : ℝ) * ((9 / 4 : ℝ) * (id (l2Lyapunov (fun x : ℝ ↦ 1 - x)) +
          |crdDriftFunctional (2 / 3) (fun s : ℝ ↦ 2 * s) (fun x : ℝ ↦ 1 - x)|) ^ 2 +
        (√3 / 3) * (id (l2Lyapunov (fun x : ℝ ↦ 1 - x)) +
          |crdDriftFunctional (2 / 3) (fun s : ℝ ↦ 2 * s) (fun x : ℝ ↦ 1 - x)|) *
          |posFlowBeta (2 / 3) (deriv (fun x : ℝ ↦ 1 - x) 0)| ^ ((3 : ℝ) / 2) +
        (4 / 27 : ℝ) * |posFlowBeta (2 / 3) (deriv (fun x : ℝ ↦ 1 - x) 0)| ^ 3) +
      posFlowBeta (2 / 3) (deriv (fun x : ℝ ↦ 1 - x) 0) ^ 3 / 27) = √3 / 72 := by
    rw [depressedCubicRadicand_posFlow_eq (by norm_num), hV, hφ, hβ]
    simp only [id_eq, abs_zero, add_zero, abs_neg, abs_one, Real.one_rpow]
    ring
  refine ⟨hdiff, ?_⟩
  intro heq
  rw [heq, sub_self] at hdiff
  have hpos : (0 : ℝ) < √3 / 72 := by positivity
  linarith

/-- Cardano discriminant lower bound for positive flow convection:
$\frac{|\beta|^3 + \beta^3}{27} \le \Delta(\beta, q)$. -/
theorem depressedCubicRadicand_posFlow_ge {ε : ℝ} (hε : 0 ≤ ε) {α : ℝ → ℝ} {V : ℝ}
    (hαV : 0 ≤ α V) (ux0 φ : ℝ) :
    (|posFlowBeta ε ux0| ^ 3 + posFlowBeta ε ux0 ^ 3) / 27 ≤
      Real.depressedCubicRadicand (posFlowBeta ε ux0) (posFlowQ ε α V ux0 φ) := by
  rw [depressedCubicRadicand_posFlow_eq hε]
  have h1 : 0 ≤ (9 / 4 : ℝ) * (α V + |φ|) ^ 2 := by positivity
  have h2 : 0 ≤ (2 * √3 / 3) * (α V + |φ|) * |posFlowBeta ε ux0| ^ ((3 : ℝ) / 2) := by positivity
  linarith

/-- Nonnegativity of the Cardano discriminant radicand for positive flow convection whenever
$\varepsilon \ge 0$ and $\alpha(V) \ge 0$. -/
theorem depressedCubicRadicand_posFlow_nonneg {ε : ℝ} (hε : 0 ≤ ε) {α : ℝ → ℝ} {V : ℝ}
    (hαV : 0 ≤ α V) (ux0 φ : ℝ) :
    0 ≤ Real.depressedCubicRadicand (posFlowBeta ε ux0) (posFlowQ ε α V ux0 φ) :=
  (div_nonneg (abs_pow_three_add_pow_three_nonneg _) (by norm_num)).trans
    (depressedCubicRadicand_posFlow_ge hε hαV ux0 φ)

/-- Universal Cardano-Lyapunov boundary feedback controller for positive flow convection
$C(u) = u^2$, built on `Real.cardanoRoot`. -/
def posFlowFeedback (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) : ℝ :=
  Real.cardanoRoot (posFlowBeta ε ux0) (posFlowQ ε α V ux0 φ)

theorem posFlowFeedback_def (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    posFlowFeedback ε α V ux0 φ =
      Real.cardanoRoot (posFlowBeta ε ux0) (posFlowQ ε α V ux0 φ) := by rfl

@[simp, grind =] theorem posFlowFeedback_zero {ε : ℝ} {α : ℝ → ℝ} (hα : α 0 = 0) :
    posFlowFeedback ε α 0 0 0 = 0 := by
  rw [posFlowFeedback_def, posFlowBeta_zero_right, posFlowQ_zero hα,
    Real.cardanoRoot_eq_zero_of_q_eq_zero le_rfl]

private lemma continuous_abs_rpow_three_half : Continuous fun x : ℝ ↦ |x| ^ ((3 : ℝ) / 2) :=
  continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)

/-- Global continuity of `posFlowFeedback` on $\mathbb{R}^3$ when $\alpha$ is continuous. -/
theorem continuous_posFlowFeedback {ε : ℝ} {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun p : ℝ × ℝ × ℝ ↦ posFlowFeedback ε α p.1 p.2.1 p.2.2 := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ posFlowFeedback ε α p.1 p.2.1 p.2.2) =
      fun p ↦ Real.cardanoRoot ((3 * ε / 2) * p.2.1)
        (-(3 / 2 : ℝ) * (α p.1 + |p.2.2|) - √(2 * ε ^ 3) / 2 * |p.2.1| ^ ((3 : ℝ) / 2)) :=
    funext fun p ↦ by rw [posFlowFeedback_def, posFlowBeta_def, posFlowQ_def]
  rw [heq]
  exact Real.continuous_cardanoRoot.comp ((continuous_const.mul continuous_snd.fst).prodMk
    ((continuous_const.mul ((hα.comp continuous_fst).add
      (continuous_abs.comp continuous_snd.snd))).sub
      (continuous_const.mul (continuous_abs_rpow_three_half.comp continuous_snd.fst))))

/-- Continuity of `posFlowFeedback` on $[0, \infty) \times \mathbb{R} \times \mathbb{R}$ when
$\alpha$ is continuous on $[0, \infty)$. -/
theorem continuousOn_posFlowFeedback {ε : ℝ} {α : ℝ → ℝ} (hα : ContinuousOn α (Set.Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ posFlowFeedback ε α p.1 p.2.1 p.2.2)
      (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ posFlowFeedback ε α p.1 p.2.1 p.2.2) =
      fun p ↦ Real.cardanoRoot ((3 * ε / 2) * p.2.1)
        (-(3 / 2 : ℝ) * (α p.1 + |p.2.2|) - √(2 * ε ^ 3) / 2 * |p.2.1| ^ ((3 : ℝ) / 2)) :=
    funext fun p ↦ by rw [posFlowFeedback_def, posFlowBeta_def, posFlowQ_def]
  rw [heq]
  exact Real.continuous_cardanoRoot.comp_continuousOn
    ((continuous_const.mul continuous_snd.fst).continuousOn.prodMk
      ((continuousOn_const.mul ((hα.comp continuousOn_fst mapsTo_fst_prod).add
        (continuous_abs.comp continuous_snd.snd).continuousOn)).sub
        (continuous_const.mul
          (continuous_abs_rpow_three_half.comp continuous_snd.fst)).continuousOn))

/-- Exact depressed-cubic equation satisfied by `posFlowFeedback`:
$v^3 + \frac{3\varepsilon}{2} u_x(0) v - \frac{3}{2}\bigl(\alpha(V)
  + \frac{\sqrt{2\varepsilon^3}}{3}|u_x(0)|^{3/2} + |\phi|\bigr) = 0$. -/
theorem posFlowFeedback_cubic_eq_I10 {ε : ℝ} (hε : 0 ≤ ε) {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (ux0 φ : ℝ) :
    posFlowFeedback ε α V ux0 φ ^ 3 +
      (3 * ε / 2) * ux0 * posFlowFeedback ε α V ux0 φ -
      (3 / 2 : ℝ) * (α V + √(2 * ε ^ 3) / 3 * |ux0| ^ ((3 : ℝ) / 2) + |φ|) = 0 := by
  have hΔ : Real.depressedCubicDiscriminant (posFlowBeta ε ux0) (posFlowQ ε α V ux0 φ) ≤ 0 :=
    (Real.depressedCubicRadicand_nonneg_iff_discriminant_nonpos _ _).mp
      (depressedCubicRadicand_posFlow_nonneg hε hαV ux0 φ)
  have hroot := Real.depressedCubic_cardanoRoot hΔ
  rw [Real.depressedCubic_def, ← posFlowFeedback_def, posFlowBeta_def, posFlowQ_def] at hroot
  linarith

/-- Closed-loop Lyapunov derivative upper bound under `posFlowFeedback`:
$\dot{V}(t) \le -\alpha(V(t)) - \frac{\sqrt{2\varepsilon^3}}{3}|u_x(0, t)|^{3/2}
  + \phi(u(\cdot, t)) - |\phi(u(\cdot, t))|$. -/
theorem posFlowFeedback_l2Lyapunov_deriv_le_I11
    {ε : ℝ} (hε : 0 ≤ ε) {R α : ℝ → ℝ} (hR : Continuous R) {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε posFlowConvection R u v S) {t : ℝ} (ht : t ∈ S)
    (hαV : 0 ≤ α (l2Lyapunov (fun x ↦ u x t)))
    (hv : v t = posFlowFeedback ε α (l2Lyapunov (fun x ↦ u x t)) (deriv (fun x ↦ u x t) 0)
      (crdDriftFunctional ε R (fun x ↦ u x t))) :
    ∃ V' : ℝ,
      HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s)) V' t ∧
      V' ≤ -α (l2Lyapunov (fun x ↦ u x t)) -
        √(2 * ε ^ 3) / 3 * |deriv (fun x ↦ u x t) 0| ^ ((3 : ℝ) / 2) +
        crdDriftFunctional ε R (fun x ↦ u x t) -
        |crdDriftFunctional ε R (fun x ↦ u x t)| := by
  refine ⟨_, hasDerivAt_l2Lyapunov_posFlow_eq_I6 hu hR ht, ?_⟩
  have hcubic := posFlowFeedback_cubic_eq_I10 hε hαV (deriv (fun x ↦ u x t) 0)
    (crdDriftFunctional ε R (fun x ↦ u x t))
  rw [← hv] at hcubic; linarith

/-- Closed-loop Lyapunov dissipation $\dot{V}(t) \le -\alpha(V(t))$ for positive flow convection
under `posFlowFeedback`. -/
theorem posFlowFeedback_l2Lyapunov_deriv_le_I3
    {ε : ℝ} (hε : 0 ≤ ε) {R α : ℝ → ℝ} (hR : Continuous R) {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε posFlowConvection R u v S) {t : ℝ} (ht : t ∈ S)
    (hαV : 0 ≤ α (l2Lyapunov (fun x ↦ u x t)))
    (hv : v t = posFlowFeedback ε α (l2Lyapunov (fun x ↦ u x t)) (deriv (fun x ↦ u x t) 0)
      (crdDriftFunctional ε R (fun x ↦ u x t))) :
    ∃ V' : ℝ,
      HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s)) V' t ∧
      V' ≤ -α (l2Lyapunov (fun x ↦ u x t)) := by
  obtain ⟨V', hV', hle⟩ := posFlowFeedback_l2Lyapunov_deriv_le_I11 hε hR hu ht hαV hv
  have h1 : 0 ≤ √(2 * ε ^ 3) / 3 * |deriv (fun x ↦ u x t) 0| ^ ((3 : ℝ) / 2) := by positivity
  have h2 : crdDriftFunctional ε R (fun x ↦ u x t) ≤ |crdDriftFunctional ε R (fun x ↦ u x t)| :=
    le_abs_self _
  exact ⟨V', hV', by linarith⟩

/-- Exact depressed-cubic representation of $\dot{V}(t)$ along a left-Dirichlet classical CRD
solution with negative flow convection $C(s) = -s^2$:
$\dot{V}(t) = \phi(u(\cdot, t)) + \frac{2}{3} v(t)^3 - \varepsilon v(t) u_x(0, t)$. -/
theorem hasDerivAt_l2Lyapunov_negFlow_eq_Inew
    {ε : ℝ} {R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε negFlowConvection R u v S) (hR : Continuous R)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      (crdDriftFunctional ε R (fun x ↦ u x t) + (2 / 3 : ℝ) * v t ^ 3 -
        ε * v t * deriv (fun y ↦ u y t) 0) t := by
  have h := hasDerivAt_l2Lyapunov_leftDirichlet_eq_crdDriftFunctional hu hR
    contDiff_negFlowConvection ht
  refine h.congr_deriv ?_
  rw [convectiveBoundaryIntegral_negFlowConvection]

/-- Linear depressed-cubic coefficient $\beta = -\frac{3\varepsilon}{2} u_x(0)$ for negative flow
convection $C(u) = -u^2$. -/
def negFlowBeta (ε ux0 : ℝ) : ℝ := -(3 * ε / 2) * ux0

theorem negFlowBeta_def (ε ux0 : ℝ) : negFlowBeta ε ux0 = -(3 * ε / 2) * ux0 := by rfl

@[simp, grind =] theorem negFlowBeta_zero_right (ε : ℝ) : negFlowBeta ε 0 = 0 := by
  simp [negFlowBeta_def]

theorem negFlowBeta_eq_neg_posFlowBeta (ε ux0 : ℝ) : negFlowBeta ε ux0 = -posFlowBeta ε ux0 := by
  rw [negFlowBeta_def, posFlowBeta_def]; ring

/-- Constant depressed-cubic coefficient
$q = \frac{3}{2}\bigl(\alpha(V) + |\phi|\bigr) + \frac{\sqrt{2\varepsilon^3}}{2}|u_x(0)|^{3/2}$
for negative flow convection $C(u) = -u^2$. -/
def negFlowQ (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (α V + |φ|) + √(2 * ε ^ 3) / 2 * |ux0| ^ ((3 : ℝ) / 2)

theorem negFlowQ_def (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    negFlowQ ε α V ux0 φ =
      (3 / 2 : ℝ) * (α V + |φ|) + √(2 * ε ^ 3) / 2 * |ux0| ^ ((3 : ℝ) / 2) := by rfl

@[simp, grind =] theorem negFlowQ_zero {ε : ℝ} {α : ℝ → ℝ} (hα : α 0 = 0) :
    negFlowQ ε α 0 0 0 = 0 := by
  rw [negFlowQ_def, hα, abs_zero, Real.zero_rpow (by norm_num)]; ring

theorem negFlowQ_eq_neg_posFlowQ (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    negFlowQ ε α V ux0 φ = -posFlowQ ε α V ux0 φ := by
  rw [negFlowQ_def, posFlowQ_def]; ring

/-- Reformulation of `negFlowQ` in terms of $|\beta|^{3/2}$ for $\varepsilon \ge 0$:
$q = \frac{3}{2}\bigl(\alpha(V) + |\phi|\bigr) + \frac{2\sqrt{3}}{9}|\beta|^{3/2}$. -/
theorem negFlowQ_eq {ε : ℝ} (hε : 0 ≤ ε) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    negFlowQ ε α V ux0 φ =
      (3 / 2 : ℝ) * (α V + |φ|) + (2 * √3 / 9) * |negFlowBeta ε ux0| ^ ((3 : ℝ) / 2) := by
  rw [negFlowQ_eq_neg_posFlowQ, posFlowQ_eq_q11 hε, negFlowBeta_eq_neg_posFlowBeta, abs_neg]; ring

/-- Cardano discriminant lower bound for negative flow convection:
$\frac{|\beta|^3 + \beta^3}{27} \le \Delta(\beta, q)$. -/
theorem depressedCubicRadicand_negFlow_ge {ε : ℝ} (hε : 0 ≤ ε) {α : ℝ → ℝ} {V : ℝ}
    (hαV : 0 ≤ α V) (ux0 φ : ℝ) :
    (|negFlowBeta ε ux0| ^ 3 + negFlowBeta ε ux0 ^ 3) / 27 ≤
      Real.depressedCubicRadicand (negFlowBeta ε ux0) (negFlowQ ε α V ux0 φ) := by
  rw [negFlowQ_eq hε, depressedCubicRadicand_eq_of_add]
  have h1 : 0 ≤ ((3 / 2 : ℝ) * (α V + |φ|)) ^ 2 / 4 := by positivity
  have h2 : 0 ≤ √3 / 9 * ((3 / 2 : ℝ) * (α V + |φ|)) * |negFlowBeta ε ux0| ^ ((3 : ℝ) / 2) := by
    positivity
  linarith

/-- Nonnegativity of the Cardano discriminant radicand for negative flow convection whenever
$\varepsilon \ge 0$ and $\alpha(V) \ge 0$. -/
theorem depressedCubicRadicand_negFlow_nonneg {ε : ℝ} (hε : 0 ≤ ε) {α : ℝ → ℝ} {V : ℝ}
    (hαV : 0 ≤ α V) (ux0 φ : ℝ) :
    0 ≤ Real.depressedCubicRadicand (negFlowBeta ε ux0) (negFlowQ ε α V ux0 φ) :=
  (div_nonneg (abs_pow_three_add_pow_three_nonneg _) (by norm_num)).trans
    (depressedCubicRadicand_negFlow_ge hε hαV ux0 φ)

/-- Universal Cardano-Lyapunov boundary feedback controller for negative flow convection
$C(u) = -u^2$, built on `Real.cardanoRoot`. -/
def negFlowFeedback (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) : ℝ :=
  Real.cardanoRoot (negFlowBeta ε ux0) (negFlowQ ε α V ux0 φ)

theorem negFlowFeedback_def (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    negFlowFeedback ε α V ux0 φ =
      Real.cardanoRoot (negFlowBeta ε ux0) (negFlowQ ε α V ux0 φ) := by rfl

@[simp, grind =] theorem negFlowFeedback_zero {ε : ℝ} {α : ℝ → ℝ} (hα : α 0 = 0) :
    negFlowFeedback ε α 0 0 0 = 0 := by
  rw [negFlowFeedback_def, negFlowBeta_zero_right, negFlowQ_zero hα,
    Real.cardanoRoot_eq_zero_of_q_eq_zero le_rfl]

/-- Global continuity of `negFlowFeedback` on $\mathbb{R}^3$ when $\alpha$ is continuous. -/
theorem continuous_negFlowFeedback {ε : ℝ} {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun p : ℝ × ℝ × ℝ ↦ negFlowFeedback ε α p.1 p.2.1 p.2.2 := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ negFlowFeedback ε α p.1 p.2.1 p.2.2) =
      fun p ↦ Real.cardanoRoot (-(3 * ε / 2) * p.2.1)
        ((3 / 2 : ℝ) * (α p.1 + |p.2.2|) + √(2 * ε ^ 3) / 2 * |p.2.1| ^ ((3 : ℝ) / 2)) :=
    funext fun p ↦ by rw [negFlowFeedback_def, negFlowBeta_def, negFlowQ_def]
  rw [heq]
  exact Real.continuous_cardanoRoot.comp ((continuous_const.mul continuous_snd.fst).prodMk
    ((continuous_const.mul ((hα.comp continuous_fst).add
      (continuous_abs.comp continuous_snd.snd))).add
      (continuous_const.mul (continuous_abs_rpow_three_half.comp continuous_snd.fst))))

/-- Continuity of `negFlowFeedback` on $[0, \infty) \times \mathbb{R} \times \mathbb{R}$ when
$\alpha$ is continuous on $[0, \infty)$. -/
theorem continuousOn_negFlowFeedback {ε : ℝ} {α : ℝ → ℝ} (hα : ContinuousOn α (Set.Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ negFlowFeedback ε α p.1 p.2.1 p.2.2)
      (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ negFlowFeedback ε α p.1 p.2.1 p.2.2) =
      fun p ↦ Real.cardanoRoot (-(3 * ε / 2) * p.2.1)
        ((3 / 2 : ℝ) * (α p.1 + |p.2.2|) + √(2 * ε ^ 3) / 2 * |p.2.1| ^ ((3 : ℝ) / 2)) :=
    funext fun p ↦ by rw [negFlowFeedback_def, negFlowBeta_def, negFlowQ_def]
  rw [heq]
  exact Real.continuous_cardanoRoot.comp_continuousOn
    ((continuous_const.mul continuous_snd.fst).continuousOn.prodMk
      ((continuousOn_const.mul ((hα.comp continuousOn_fst mapsTo_fst_prod).add
        (continuous_abs.comp continuous_snd.snd).continuousOn)).add
        (continuous_const.mul
          (continuous_abs_rpow_three_half.comp continuous_snd.fst)).continuousOn))

/-- Exact depressed-cubic equation satisfied by `negFlowFeedback`:
$v^3 - \frac{3}{2}\varepsilon u_x(0) v + \frac{3}{2}\bigl(\alpha(V)
  + \frac{\sqrt{2\varepsilon^3}}{3}|u_x(0)|^{3/2} + |\phi|\bigr) = 0$. -/
theorem negFlowFeedback_cubic_eq_I10new {ε : ℝ} (hε : 0 ≤ ε) {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (ux0 φ : ℝ) :
    negFlowFeedback ε α V ux0 φ ^ 3 -
      (3 / 2 : ℝ) * ε * ux0 * negFlowFeedback ε α V ux0 φ +
      (3 / 2 : ℝ) * (α V + √(2 * ε ^ 3) / 3 * |ux0| ^ ((3 : ℝ) / 2) + |φ|) = 0 := by
  have hΔ : Real.depressedCubicDiscriminant (negFlowBeta ε ux0) (negFlowQ ε α V ux0 φ) ≤ 0 :=
    (Real.depressedCubicRadicand_nonneg_iff_discriminant_nonpos _ _).mp
      (depressedCubicRadicand_negFlow_nonneg hε hαV ux0 φ)
  have hroot := Real.depressedCubic_cardanoRoot hΔ
  rw [Real.depressedCubic_def, ← negFlowFeedback_def, negFlowBeta_def, negFlowQ_def] at hroot
  linarith

/-- Closed-loop Lyapunov dissipation $\dot{V}(t) \le -\alpha(V(t))$ for negative flow convection
under `negFlowFeedback`. -/
theorem negFlowFeedback_l2Lyapunov_deriv_le_I3
    {ε : ℝ} (hε : 0 ≤ ε) {R α : ℝ → ℝ} (hR : Continuous R) {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε negFlowConvection R u v S) {t : ℝ} (ht : t ∈ S)
    (hαV : 0 ≤ α (l2Lyapunov (fun x ↦ u x t)))
    (hv : v t = negFlowFeedback ε α (l2Lyapunov (fun x ↦ u x t)) (deriv (fun x ↦ u x t) 0)
      (crdDriftFunctional ε R (fun x ↦ u x t))) :
    ∃ V' : ℝ,
      HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s)) V' t ∧
      V' ≤ -α (l2Lyapunov (fun x ↦ u x t)) := by
  refine ⟨_, hasDerivAt_l2Lyapunov_negFlow_eq_Inew hu hR ht, ?_⟩
  have hcubic := negFlowFeedback_cubic_eq_I10new hε hαV (deriv (fun x ↦ u x t) 0)
    (crdDriftFunctional ε R (fun x ↦ u x t))
  rw [← hv] at hcubic
  have h1 : 0 ≤ √(2 * ε ^ 3) / 3 * |deriv (fun x ↦ u x t) 0| ^ ((3 : ℝ) / 2) := by positivity
  have h2 : crdDriftFunctional ε R (fun x ↦ u x t) ≤ |crdDriftFunctional ε R (fun x ↦ u x t)| :=
    le_abs_self _
  linarith

/-! ### Section II-C: Counter-Convection $C(u) = u$ -/

/-- Exact quadratic representation of $\dot{V}(t)$ along a left-Dirichlet classical CRD solution
with counter-convection $C(s) = s$:
$\dot{V}(t) = \phi(u(\cdot, t)) - \frac{1}{2} v(t)^2 - \varepsilon v(t) u_x(0, t)$. -/
theorem hasDerivAt_l2Lyapunov_counter_eq_I6new
    {ε : ℝ} {R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε counterConvection R u v S) (hR : Continuous R)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      (crdDriftFunctional ε R (fun x ↦ u x t) - (1 / 2 : ℝ) * v t ^ 2 -
        ε * v t * deriv (fun y ↦ u y t) 0) t := by
  have h := hasDerivAt_l2Lyapunov_leftDirichlet_eq_crdDriftFunctional hu hR
    contDiff_counterConvection ht
  refine h.congr_deriv ?_
  rw [convectiveBoundaryIntegral_counterConvection]; ring

/-- Linear quadratic coefficient $b = -\varepsilon u_x(0)$ for counter-convection $C(u) = u$. -/
def counterB (ε ux0 : ℝ) : ℝ := -ε * ux0

theorem counterB_def (ε ux0 : ℝ) : counterB ε ux0 = -ε * ux0 := by rfl

@[simp, grind =] theorem counterB_zero_right (ε : ℝ) : counterB ε 0 = 0 := by simp [counterB_def]

/-- Constant quadratic coefficient $c = \alpha(V) + |\phi|$ for counter-convection $C(u) = u$. -/
def counterC (α : ℝ → ℝ) (V φ : ℝ) : ℝ := α V + |φ|

theorem counterC_def (α : ℝ → ℝ) (V φ : ℝ) : counterC α V φ = α V + |φ| := by rfl

@[simp, grind =] theorem counterC_zero {α : ℝ → ℝ} (hα : α 0 = 0) : counterC α 0 0 = 0 := by
  simp [counterC_def, hα]

/-- Positive-branch universal boundary feedback controller for counter-convection $C(u) = u$:
$v_+(V, u_x(0), \phi) = b + \sqrt{b^2 + 2c}$. -/
def counterFeedbackPos (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) : ℝ :=
  counterB ε ux0 + √(counterB ε ux0 ^ 2 + 2 * counterC α V φ)

theorem counterFeedbackPos_def (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    counterFeedbackPos ε α V ux0 φ =
      counterB ε ux0 + √(counterB ε ux0 ^ 2 + 2 * counterC α V φ) := by rfl

/-- Negative-branch universal boundary feedback controller for counter-convection $C(u) = u$:
$v_-(V, u_x(0), \phi) = b - \sqrt{b^2 + 2c}$. -/
def counterFeedbackNeg (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) : ℝ :=
  counterB ε ux0 - √(counterB ε ux0 ^ 2 + 2 * counterC α V φ)

theorem counterFeedbackNeg_def (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    counterFeedbackNeg ε α V ux0 φ =
      counterB ε ux0 - √(counterB ε ux0 ^ 2 + 2 * counterC α V φ) := by rfl

@[simp, grind =] theorem counterFeedbackPos_zero {ε : ℝ} {α : ℝ → ℝ} (hα : α 0 = 0) :
    counterFeedbackPos ε α 0 0 0 = 0 := by simp [counterFeedbackPos_def, hα]

@[simp, grind =] theorem counterFeedbackNeg_zero {ε : ℝ} {α : ℝ → ℝ} (hα : α 0 = 0) :
    counterFeedbackNeg ε α 0 0 0 = 0 := by simp [counterFeedbackNeg_def, hα]

/-- Global continuity of `counterFeedbackPos` on $\mathbb{R}^3$ when $\alpha$ is continuous. -/
theorem continuous_counterFeedbackPos {ε : ℝ} {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun p : ℝ × ℝ × ℝ ↦ counterFeedbackPos ε α p.1 p.2.1 p.2.2 := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ counterFeedbackPos ε α p.1 p.2.1 p.2.2) =
      fun p ↦ counterB ε p.2.1 + √(counterB ε p.2.1 ^ 2 + 2 * counterC α p.1 p.2.2) :=
    funext fun p ↦ counterFeedbackPos_def ε α p.1 p.2.1 p.2.2
  rw [heq]
  have hb : Continuous fun p : ℝ × ℝ × ℝ ↦ counterB ε p.2.1 := by
    have : (fun p : ℝ × ℝ × ℝ ↦ counterB ε p.2.1) = fun p ↦ -ε * p.2.1 :=
      funext fun p ↦ counterB_def ε p.2.1
    rw [this]; exact continuous_const.mul continuous_snd.fst
  have hc : Continuous fun p : ℝ × ℝ × ℝ ↦ counterC α p.1 p.2.2 := by
    have : (fun p : ℝ × ℝ × ℝ ↦ counterC α p.1 p.2.2) = fun p ↦ α p.1 + |p.2.2| :=
      funext fun p ↦ counterC_def α p.1 p.2.2
    rw [this]; exact (hα.comp continuous_fst).add (continuous_abs.comp continuous_snd.snd)
  exact hb.add (Real.continuous_sqrt.comp ((hb.pow 2).add (continuous_const.mul hc)))

/-- Global continuity of `counterFeedbackNeg` on $\mathbb{R}^3$ when $\alpha$ is continuous. -/
theorem continuous_counterFeedbackNeg {ε : ℝ} {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun p : ℝ × ℝ × ℝ ↦ counterFeedbackNeg ε α p.1 p.2.1 p.2.2 := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ counterFeedbackNeg ε α p.1 p.2.1 p.2.2) =
      fun p ↦ counterB ε p.2.1 - √(counterB ε p.2.1 ^ 2 + 2 * counterC α p.1 p.2.2) :=
    funext fun p ↦ counterFeedbackNeg_def ε α p.1 p.2.1 p.2.2
  rw [heq]
  have hb : Continuous fun p : ℝ × ℝ × ℝ ↦ counterB ε p.2.1 := by
    have : (fun p : ℝ × ℝ × ℝ ↦ counterB ε p.2.1) = fun p ↦ -ε * p.2.1 :=
      funext fun p ↦ counterB_def ε p.2.1
    rw [this]; exact continuous_const.mul continuous_snd.fst
  have hc : Continuous fun p : ℝ × ℝ × ℝ ↦ counterC α p.1 p.2.2 := by
    have : (fun p : ℝ × ℝ × ℝ ↦ counterC α p.1 p.2.2) = fun p ↦ α p.1 + |p.2.2| :=
      funext fun p ↦ counterC_def α p.1 p.2.2
    rw [this]; exact (hα.comp continuous_fst).add (continuous_abs.comp continuous_snd.snd)
  exact hb.sub (Real.continuous_sqrt.comp ((hb.pow 2).add (continuous_const.mul hc)))

/-- Continuity of `counterFeedbackPos` on $[0, \infty) \times \mathbb{R} \times \mathbb{R}$ when
$\alpha$ is continuous on $[0, \infty)$. -/
theorem continuousOn_counterFeedbackPos {ε : ℝ} {α : ℝ → ℝ} (hα : ContinuousOn α (Set.Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ counterFeedbackPos ε α p.1 p.2.1 p.2.2)
      (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ counterFeedbackPos ε α p.1 p.2.1 p.2.2) =
      fun p ↦ (-ε * p.2.1) + √((-ε * p.2.1) ^ 2 + 2 * (α p.1 + |p.2.2|)) :=
    funext fun p ↦ by rw [counterFeedbackPos_def, counterB_def, counterC_def]
  rw [heq]
  have hb : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ -ε * p.2.1) (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) :=
    (continuous_const.mul continuous_snd.fst).continuousOn
  exact hb.add (Real.continuous_sqrt.comp_continuousOn ((hb.pow 2).add (continuousOn_const.mul
    ((hα.comp continuousOn_fst mapsTo_fst_prod).add
      (continuous_abs.comp continuous_snd.snd).continuousOn))))

/-- Continuity of `counterFeedbackNeg` on $[0, \infty) \times \mathbb{R} \times \mathbb{R}$ when
$\alpha$ is continuous on $[0, \infty)$. -/
theorem continuousOn_counterFeedbackNeg {ε : ℝ} {α : ℝ → ℝ} (hα : ContinuousOn α (Set.Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ counterFeedbackNeg ε α p.1 p.2.1 p.2.2)
      (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ counterFeedbackNeg ε α p.1 p.2.1 p.2.2) =
      fun p ↦ (-ε * p.2.1) - √((-ε * p.2.1) ^ 2 + 2 * (α p.1 + |p.2.2|)) :=
    funext fun p ↦ by rw [counterFeedbackNeg_def, counterB_def, counterC_def]
  rw [heq]
  have hb : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ -ε * p.2.1) (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) :=
    (continuous_const.mul continuous_snd.fst).continuousOn
  exact hb.sub (Real.continuous_sqrt.comp_continuousOn ((hb.pow 2).add (continuousOn_const.mul
    ((hα.comp continuousOn_fst mapsTo_fst_prod).add
      (continuous_abs.comp continuous_snd.snd).continuousOn))))

/-- Exact quadratic equation satisfied by `counterFeedbackPos` whenever $\alpha(V) \ge 0$:
$|\phi| - \frac{1}{2} v_+^2 - \varepsilon u_x(0) v_+ + \alpha(V) = 0$. -/
theorem counterFeedbackPos_quadratic_eq_40 {ε : ℝ} {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (ux0 φ : ℝ) :
    |φ| - (1 / 2 : ℝ) * counterFeedbackPos ε α V ux0 φ ^ 2 -
      ε * ux0 * counterFeedbackPos ε α V ux0 φ + α V = 0 := by
  have hc : 0 ≤ counterC α V φ := by rw [counterC_def]; positivity
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ counterB ε ux0 ^ 2 + 2 * counterC α V φ)
  rw [counterFeedbackPos_def]
  linarith [show |φ| - (1 / 2 : ℝ) *
      (counterB ε ux0 + √(counterB ε ux0 ^ 2 + 2 * counterC α V φ)) ^ 2 -
      ε * ux0 * (counterB ε ux0 + √(counterB ε ux0 ^ 2 + 2 * counterC α V φ)) + α V =
      counterC α V φ - (1 / 2 : ℝ) *
        (√(counterB ε ux0 ^ 2 + 2 * counterC α V φ) ^ 2 - counterB ε ux0 ^ 2) by
    rw [counterB_def, counterC_def]; ring]

/-- Exact quadratic equation satisfied by `counterFeedbackNeg` whenever $\alpha(V) \ge 0$:
$|\phi| - \frac{1}{2} v_-^2 - \varepsilon u_x(0) v_- + \alpha(V) = 0$. -/
theorem counterFeedbackNeg_quadratic_eq_40 {ε : ℝ} {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (ux0 φ : ℝ) :
    |φ| - (1 / 2 : ℝ) * counterFeedbackNeg ε α V ux0 φ ^ 2 -
      ε * ux0 * counterFeedbackNeg ε α V ux0 φ + α V = 0 := by
  have hc : 0 ≤ counterC α V φ := by rw [counterC_def]; positivity
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ counterB ε ux0 ^ 2 + 2 * counterC α V φ)
  rw [counterFeedbackNeg_def]
  linarith [show |φ| - (1 / 2 : ℝ) *
      (counterB ε ux0 - √(counterB ε ux0 ^ 2 + 2 * counterC α V φ)) ^ 2 -
      ε * ux0 * (counterB ε ux0 - √(counterB ε ux0 ^ 2 + 2 * counterC α V φ)) + α V =
      counterC α V φ - (1 / 2 : ℝ) *
        (√(counterB ε ux0 ^ 2 + 2 * counterC α V φ) ^ 2 - counterB ε ux0 ^ 2) by
    rw [counterB_def, counterC_def]; ring]

/-- Closed-loop Lyapunov dissipation $\dot{V}(t) \le -\alpha(V(t))$ for counter-convection under
`counterFeedbackPos`. -/
theorem counterFeedbackPos_l2Lyapunov_deriv_le_I3
    {ε : ℝ} {R α : ℝ → ℝ} (hR : Continuous R) {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε counterConvection R u v S) {t : ℝ} (ht : t ∈ S)
    (hαV : 0 ≤ α (l2Lyapunov (fun x ↦ u x t)))
    (hv : v t = counterFeedbackPos ε α (l2Lyapunov (fun x ↦ u x t)) (deriv (fun x ↦ u x t) 0)
      (crdDriftFunctional ε R (fun x ↦ u x t))) :
    ∃ V' : ℝ,
      HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s)) V' t ∧
      V' ≤ -α (l2Lyapunov (fun x ↦ u x t)) := by
  refine ⟨_, hasDerivAt_l2Lyapunov_counter_eq_I6new hu hR ht, ?_⟩
  have hquad := counterFeedbackPos_quadratic_eq_40 (ε := ε) hαV (deriv (fun x ↦ u x t) 0)
    (crdDriftFunctional ε R (fun x ↦ u x t))
  rw [← hv] at hquad
  linarith [le_abs_self (crdDriftFunctional ε R (fun x ↦ u x t))]

/-- Closed-loop Lyapunov dissipation $\dot{V}(t) \le -\alpha(V(t))$ for counter-convection under
`counterFeedbackNeg`. -/
theorem counterFeedbackNeg_l2Lyapunov_deriv_le_I3
    {ε : ℝ} {R α : ℝ → ℝ} (hR : Continuous R) {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε counterConvection R u v S) {t : ℝ} (ht : t ∈ S)
    (hαV : 0 ≤ α (l2Lyapunov (fun x ↦ u x t)))
    (hv : v t = counterFeedbackNeg ε α (l2Lyapunov (fun x ↦ u x t)) (deriv (fun x ↦ u x t) 0)
      (crdDriftFunctional ε R (fun x ↦ u x t))) :
    ∃ V' : ℝ,
      HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s)) V' t ∧
      V' ≤ -α (l2Lyapunov (fun x ↦ u x t)) := by
  refine ⟨_, hasDerivAt_l2Lyapunov_counter_eq_I6new hu hR ht, ?_⟩
  have hquad := counterFeedbackNeg_quadratic_eq_40 (ε := ε) hαV (deriv (fun x ↦ u x t) 0)
    (crdDriftFunctional ε R (fun x ↦ u x t))
  rw [← hv] at hquad
  linarith [le_abs_self (crdDriftFunctional ε R (fun x ↦ u x t))]

/-! ### Section II-D: Buckmaster Convection $C(u) = u^3$ -/

/-- Exact depressed-quartic representation of $\dot{V}(t)$ along a left-Dirichlet classical CRD
solution with Buckmaster convection $C(s) = s^3$:
$\dot{V}(t) = \phi(u(\cdot, t)) - \frac{3}{4} v(t)^4 - \varepsilon v(t) u_x(0, t)$. -/
theorem hasDerivAt_l2Lyapunov_buckmaster_eq_I6newPlus
    {ε : ℝ} {R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε buckmasterConvection R u v S) (hR : Continuous R)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      (crdDriftFunctional ε R (fun x ↦ u x t) - (3 / 4 : ℝ) * v t ^ 4 -
        ε * v t * deriv (fun y ↦ u y t) 0) t := by
  have h := hasDerivAt_l2Lyapunov_leftDirichlet_eq_crdDriftFunctional hu hR
    contDiff_buckmasterConvection ht
  refine h.congr_deriv ?_
  rw [convectiveBoundaryIntegral_buckmasterConvection]; ring

/-- Young's inequality bound reducing the Buckmaster boundary cross-term $-\varepsilon v u_x(0)$ to
a quadratic expression in $v$:
$-\varepsilon v u_x(0) \le \frac{1}{2}|u_x(0)| v^2 + \frac{\varepsilon^2}{2}|u_x(0)|$. -/
theorem buckmaster_young_bound (ε v ux0 : ℝ) :
    -ε * v * ux0 ≤ (1 / 2 : ℝ) * |ux0| * v ^ 2 + (ε ^ 2 / 2) * |ux0| := by
  rcases le_total 0 ux0 with hux | hux
  · rw [abs_of_nonneg hux]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ux0 * (v + ε) ^ 2 := by positivity
    linarith
  · rw [abs_of_nonpos hux]
    have hneg : 0 ≤ -ux0 := neg_nonneg.mpr hux
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (-ux0) * (v - ε) ^ 2 := by positivity
    linarith

/-- Biquadratic upper bound on $\dot{V}(t)$ along a left-Dirichlet classical CRD solution with
Buckmaster convection $C(s) = s^3$:
$\dot{V}(t) \le \phi(u(\cdot, t)) - \frac{3}{4} v(t)^4 + \frac{1}{2}|u_x(0, t)| v(t)^2
  + \frac{\varepsilon^2}{2}|u_x(0, t)|$. -/
theorem buckmaster_l2Lyapunov_deriv_le_final_new
    {ε : ℝ} {R : ℝ → ℝ} (hR : Continuous R) {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε buckmasterConvection R u v S) {t : ℝ} (ht : t ∈ S) :
    ∃ V' : ℝ,
      HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s)) V' t ∧
      V' ≤ crdDriftFunctional ε R (fun x ↦ u x t) - (3 / 4 : ℝ) * v t ^ 4 +
        (1 / 2 : ℝ) * |deriv (fun y ↦ u y t) 0| * v t ^ 2 +
        (ε ^ 2 / 2) * |deriv (fun y ↦ u y t) 0| := by
  refine ⟨_, hasDerivAt_l2Lyapunov_buckmaster_eq_I6newPlus hu hR ht, ?_⟩
  linarith [buckmaster_young_bound ε (v t) (deriv (fun y ↦ u y t) 0)]

/-- Linear biquadratic coefficient $b = \frac{1}{2}|u_x(0)|$ for Buckmaster convection
$C(u) = u^3$. -/
def buckmasterB (ux0 : ℝ) : ℝ := (1 / 2 : ℝ) * |ux0|

theorem buckmasterB_def (ux0 : ℝ) : buckmasterB ux0 = (1 / 2 : ℝ) * |ux0| := by rfl

@[simp, grind =] theorem buckmasterB_zero : buckmasterB 0 = 0 := by simp [buckmasterB_def]

/-- Constant biquadratic coefficient $c = |\phi| + \alpha(V) + \frac{\varepsilon^2}{2}|u_x(0)|$ for
Buckmaster convection $C(u) = u^3$. -/
def buckmasterC (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) : ℝ := |φ| + α V + (ε ^ 2 / 2) * |ux0|

theorem buckmasterC_def (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    buckmasterC ε α V ux0 φ = |φ| + α V + (ε ^ 2 / 2) * |ux0| := by rfl

@[simp, grind =] theorem buckmasterC_zero {ε : ℝ} {α : ℝ → ℝ} (hα : α 0 = 0) :
    buckmasterC ε α 0 0 0 = 0 := by simp [buckmasterC_def, hα]

/-- Positive-branch universal boundary feedback controller for Buckmaster convection $C(u) = u^3$:
$v_+(V, u_x(0), \phi) = \sqrt{\frac{2}{3}\bigl(b + \sqrt{b^2 + 3c}\bigr)}$. -/
def buckmasterFeedbackPos (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) : ℝ :=
  √((2 / 3 : ℝ) * (buckmasterB ux0 + √(buckmasterB ux0 ^ 2 + 3 * buckmasterC ε α V ux0 φ)))

theorem buckmasterFeedbackPos_def (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    buckmasterFeedbackPos ε α V ux0 φ =
      √((2 / 3 : ℝ) *
        (buckmasterB ux0 + √(buckmasterB ux0 ^ 2 + 3 * buckmasterC ε α V ux0 φ))) := by rfl

/-- Negative-branch universal boundary feedback controller for Buckmaster convection $C(u) = u^3$:
$v_-(V, u_x(0), \phi) = -\sqrt{\frac{2}{3}\bigl(b + \sqrt{b^2 + 3c}\bigr)}$. -/
def buckmasterFeedbackNeg (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) : ℝ :=
  -√((2 / 3 : ℝ) * (buckmasterB ux0 + √(buckmasterB ux0 ^ 2 + 3 * buckmasterC ε α V ux0 φ)))

theorem buckmasterFeedbackNeg_def (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    buckmasterFeedbackNeg ε α V ux0 φ =
      -√((2 / 3 : ℝ) *
        (buckmasterB ux0 + √(buckmasterB ux0 ^ 2 + 3 * buckmasterC ε α V ux0 φ))) := by rfl

@[grind =] theorem buckmasterFeedbackNeg_eq_neg_pos (ε : ℝ) (α : ℝ → ℝ) (V ux0 φ : ℝ) :
    buckmasterFeedbackNeg ε α V ux0 φ = -buckmasterFeedbackPos ε α V ux0 φ := by rfl

@[simp, grind =] theorem buckmasterFeedbackPos_zero {ε : ℝ} {α : ℝ → ℝ} (hα : α 0 = 0) :
    buckmasterFeedbackPos ε α 0 0 0 = 0 := by simp [buckmasterFeedbackPos_def, hα]

@[simp, grind =] theorem buckmasterFeedbackNeg_zero {ε : ℝ} {α : ℝ → ℝ} (hα : α 0 = 0) :
    buckmasterFeedbackNeg ε α 0 0 0 = 0 := by simp [buckmasterFeedbackNeg_def, hα]

/-- Global continuity of `buckmasterFeedbackPos` on $\mathbb{R}^3$ when $\alpha$ is continuous. -/
theorem continuous_buckmasterFeedbackPos {ε : ℝ} {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun p : ℝ × ℝ × ℝ ↦ buckmasterFeedbackPos ε α p.1 p.2.1 p.2.2 := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ buckmasterFeedbackPos ε α p.1 p.2.1 p.2.2) =
      fun p ↦ √((2 / 3 : ℝ) * (((1 / 2 : ℝ) * |p.2.1|) +
        √(((1 / 2 : ℝ) * |p.2.1|) ^ 2 + 3 * (|p.2.2| + α p.1 + (ε ^ 2 / 2) * |p.2.1|)))) :=
    funext fun p ↦ by rw [buckmasterFeedbackPos_def, buckmasterB_def, buckmasterC_def]
  rw [heq]
  have hb : Continuous fun p : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * |p.2.1| :=
    continuous_const.mul (continuous_abs.comp continuous_snd.fst)
  have hc : Continuous fun p : ℝ × ℝ × ℝ ↦ |p.2.2| + α p.1 + (ε ^ 2 / 2) * |p.2.1| :=
    ((continuous_abs.comp continuous_snd.snd).add (hα.comp continuous_fst)).add
      (continuous_const.mul (continuous_abs.comp continuous_snd.fst))
  exact Real.continuous_sqrt.comp (continuous_const.mul
    (hb.add (Real.continuous_sqrt.comp ((hb.pow 2).add (continuous_const.mul hc)))))

/-- Global continuity of `buckmasterFeedbackNeg` on $\mathbb{R}^3$ when $\alpha$ is continuous. -/
theorem continuous_buckmasterFeedbackNeg {ε : ℝ} {α : ℝ → ℝ} (hα : Continuous α) :
    Continuous fun p : ℝ × ℝ × ℝ ↦ buckmasterFeedbackNeg ε α p.1 p.2.1 p.2.2 := by
  exact (continuous_buckmasterFeedbackPos hα).neg

/-- Continuity of `buckmasterFeedbackPos` on $[0, \infty) \times \mathbb{R} \times \mathbb{R}$ when
$\alpha$ is continuous on $[0, \infty)$. -/
theorem continuousOn_buckmasterFeedbackPos {ε : ℝ} {α : ℝ → ℝ} (hα : ContinuousOn α (Set.Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ buckmasterFeedbackPos ε α p.1 p.2.1 p.2.2)
      (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) := by
  have heq : (fun p : ℝ × ℝ × ℝ ↦ buckmasterFeedbackPos ε α p.1 p.2.1 p.2.2) =
      fun p ↦ √((2 / 3 : ℝ) * (((1 / 2 : ℝ) * |p.2.1|) +
        √(((1 / 2 : ℝ) * |p.2.1|) ^ 2 + 3 * (|p.2.2| + α p.1 + (ε ^ 2 / 2) * |p.2.1|)))) :=
    funext fun p ↦ by rw [buckmasterFeedbackPos_def, buckmasterB_def, buckmasterC_def]
  rw [heq]
  have hb : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ (1 / 2 : ℝ) * |p.2.1|)
      (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) :=
    (continuous_const.mul (continuous_abs.comp continuous_snd.fst)).continuousOn
  exact Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul
    (hb.add (Real.continuous_sqrt.comp_continuousOn ((hb.pow 2).add (continuousOn_const.mul
      ((((continuous_abs.comp continuous_snd.snd).continuousOn).add
        (hα.comp continuousOn_fst mapsTo_fst_prod)).add
        (continuous_const.mul (continuous_abs.comp continuous_snd.fst)).continuousOn))))))

/-- Continuity of `buckmasterFeedbackNeg` on $[0, \infty) \times \mathbb{R} \times \mathbb{R}$ when
$\alpha$ is continuous on $[0, \infty)$. -/
theorem continuousOn_buckmasterFeedbackNeg {ε : ℝ} {α : ℝ → ℝ} (hα : ContinuousOn α (Set.Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ buckmasterFeedbackNeg ε α p.1 p.2.1 p.2.2)
      (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) := by
  exact (continuousOn_buckmasterFeedbackPos hα).neg

/-- Exact biquadratic equation satisfied by `buckmasterFeedbackPos` whenever $\alpha(V) \ge 0$:
$|\phi| - \frac{3}{4} v_+^4 + \frac{1}{2}|u_x(0)| v_+^2 + \alpha(V)
  + \frac{\varepsilon^2}{2}|u_x(0)| = 0$. -/
theorem buckmasterFeedbackPos_biquadratic_eq_400 {ε : ℝ} {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (ux0 φ : ℝ) :
    |φ| - (3 / 4 : ℝ) * buckmasterFeedbackPos ε α V ux0 φ ^ 4 +
      (1 / 2 : ℝ) * |ux0| * buckmasterFeedbackPos ε α V ux0 φ ^ 2 + α V +
      (ε ^ 2 / 2) * |ux0| = 0 := by
  have hb : 0 ≤ buckmasterB ux0 := by rw [buckmasterB_def]; positivity
  have hc : 0 ≤ buckmasterC ε α V ux0 φ := by rw [buckmasterC_def]; positivity
  let Δ := buckmasterB ux0 ^ 2 + 3 * buckmasterC ε α V ux0 φ
  have hΔ : 0 ≤ Δ := by positivity
  let w := (2 / 3 : ℝ) * (buckmasterB ux0 + √Δ)
  have hw : 0 ≤ w := by positivity
  have hv2 : buckmasterFeedbackPos ε α V ux0 φ ^ 2 = w := by
    rw [buckmasterFeedbackPos_def]; exact Real.sq_sqrt hw
  have hv4 : buckmasterFeedbackPos ε α V ux0 φ ^ 4 = w ^ 2 := by
    rw [show buckmasterFeedbackPos ε α V ux0 φ ^ 4 =
      (buckmasterFeedbackPos ε α V ux0 φ ^ 2) ^ 2 by ring, hv2]
  have hsqΔ : √Δ ^ 2 = Δ := Real.sq_sqrt hΔ
  rw [hv4, hv2]
  have hid : |φ| - (3 / 4 : ℝ) * w ^ 2 + (1 / 2 : ℝ) * |ux0| * w + α V + (ε ^ 2 / 2) * |ux0| =
      buckmasterC ε α V ux0 φ - (1 / 3 : ℝ) * (√Δ ^ 2 - buckmasterB ux0 ^ 2) := by
    dsimp only [w]; rw [buckmasterB_def, buckmasterC_def]; ring
  rw [hid, hsqΔ]; dsimp only [Δ]; ring

/-- Exact biquadratic equation satisfied by `buckmasterFeedbackNeg` whenever $\alpha(V) \ge 0$:
$|\phi| - \frac{3}{4} v_-^4 + \frac{1}{2}|u_x(0)| v_-^2 + \alpha(V)
  + \frac{\varepsilon^2}{2}|u_x(0)| = 0$. -/
theorem buckmasterFeedbackNeg_biquadratic_eq_400 {ε : ℝ} {α : ℝ → ℝ} {V : ℝ} (hαV : 0 ≤ α V)
    (ux0 φ : ℝ) :
    |φ| - (3 / 4 : ℝ) * buckmasterFeedbackNeg ε α V ux0 φ ^ 4 +
      (1 / 2 : ℝ) * |ux0| * buckmasterFeedbackNeg ε α V ux0 φ ^ 2 + α V +
      (ε ^ 2 / 2) * |ux0| = 0 := by
  rw [buckmasterFeedbackNeg_eq_neg_pos, Even.neg_pow (by decide : Even 4), neg_sq]
  exact buckmasterFeedbackPos_biquadratic_eq_400 hαV ux0 φ

/-- Closed-loop Lyapunov dissipation $\dot{V}(t) \le -\alpha(V(t))$ for Buckmaster convection under
`buckmasterFeedbackPos`. -/
theorem buckmasterFeedbackPos_l2Lyapunov_deriv_le_I3
    {ε : ℝ} {R α : ℝ → ℝ} (hR : Continuous R) {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε buckmasterConvection R u v S) {t : ℝ} (ht : t ∈ S)
    (hαV : 0 ≤ α (l2Lyapunov (fun x ↦ u x t)))
    (hv : v t = buckmasterFeedbackPos ε α (l2Lyapunov (fun x ↦ u x t)) (deriv (fun x ↦ u x t) 0)
      (crdDriftFunctional ε R (fun x ↦ u x t))) :
    ∃ V' : ℝ,
      HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s)) V' t ∧
      V' ≤ -α (l2Lyapunov (fun x ↦ u x t)) := by
  obtain ⟨V', hV', hle⟩ := buckmaster_l2Lyapunov_deriv_le_final_new hR hu ht
  have hbiq := buckmasterFeedbackPos_biquadratic_eq_400 (ε := ε) hαV (deriv (fun x ↦ u x t) 0)
    (crdDriftFunctional ε R (fun x ↦ u x t))
  rw [← hv] at hbiq
  exact ⟨V', hV', by linarith [le_abs_self (crdDriftFunctional ε R (fun x ↦ u x t))]⟩

/-- Closed-loop Lyapunov dissipation $\dot{V}(t) \le -\alpha(V(t))$ for Buckmaster convection under
`buckmasterFeedbackNeg`. -/
theorem buckmasterFeedbackNeg_l2Lyapunov_deriv_le_I3
    {ε : ℝ} {R α : ℝ → ℝ} (hR : Continuous R) {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε buckmasterConvection R u v S) {t : ℝ} (ht : t ∈ S)
    (hαV : 0 ≤ α (l2Lyapunov (fun x ↦ u x t)))
    (hv : v t = buckmasterFeedbackNeg ε α (l2Lyapunov (fun x ↦ u x t)) (deriv (fun x ↦ u x t) 0)
      (crdDriftFunctional ε R (fun x ↦ u x t))) :
    ∃ V' : ℝ,
      HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s)) V' t ∧
      V' ≤ -α (l2Lyapunov (fun x ↦ u x t)) := by
  obtain ⟨V', hV', hle⟩ := buckmaster_l2Lyapunov_deriv_le_final_new hR hu ht
  have hbiq := buckmasterFeedbackNeg_biquadratic_eq_400 (ε := ε) hαV (deriv (fun x ↦ u x t) 0)
    (crdDriftFunctional ε R (fun x ↦ u x t))
  rw [← hv] at hbiq
  exact ⟨V', hV', by linarith [le_abs_self (crdDriftFunctional ε R (fun x ↦ u x t))]⟩

/-! ### Section I-D: Main Result (Universal Convection-Enabled PDE Boundary Stabilization) -/

/-- **Main Result (Theorem 1)**: For the 1D convection-reaction-diffusion PDE
$u_t = \varepsilon u_{xx} + C(u)_x + R(u)$ on $(0, 1)$ with $\varepsilon > 0$, left Dirichlet
actuation $u(0) = v$, $u(1) = 0$, class-$\mathcal{K}$ function $\alpha$, and convection flux
$C \in \{u^2, -u^2, u, u^3\}$, there exists a single reaction-independent continuous universal
feedback law $\kappa\bigl(V(u), u_x(0), \int_0^1 (u(x) R(u(x)) - \varepsilon u_x(x)^2)\,dx\bigr)$
vanishing at $(0, 0, 0)$ (and hence on the equilibrium $u \equiv 0$ for every continuous reaction
$R$ with $R(0) = 0$) and guaranteeing $\dot{V}(t) \le -\alpha(V(t))$ along all classical
closed-loop solutions. -/
theorem exists_universal_crd_feedback_theorem1
    {ε : ℝ} (hε : 0 < ε) {α : ℝ → ℝ} (hα : ODE.IsClassK α) {C : ℝ → ℝ}
    (hC : C = posFlowConvection ∨ C = negFlowConvection ∨
      C = counterConvection ∨ C = buckmasterConvection) :
    ∃ κ : ℝ → ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ κ p.1 p.2.1 p.2.2)
        (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) ∧
      κ 0 0 0 = 0 ∧
      ∀ (R : ℝ → ℝ), Continuous R → R 0 = 0 →
        κ (l2Lyapunov (fun _ ↦ 0)) (deriv (fun _ : ℝ ↦ (0 : ℝ)) 0)
          (crdDriftFunctional ε R (fun _ ↦ 0)) = 0 ∧
        ∀ (u : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (S : Set ℝ),
          IsLeftDirichletCRDSolutionOn ε C R u v S →
          (∀ t ∈ S,
            v t = κ (l2Lyapunov (fun x ↦ u x t)) (deriv (fun x ↦ u x t) 0)
              (crdDriftFunctional ε R (fun x ↦ u x t))) →
          ∀ t ∈ S,
            ∃ V' : ℝ,
              HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s)) V' t ∧
              V' ≤ -α (l2Lyapunov (fun x ↦ u x t)) := by
  rcases hC with rfl | rfl | rfl | rfl
  · refine ⟨posFlowFeedback ε α, continuousOn_posFlowFeedback hα.continuousOn,
      posFlowFeedback_zero hα.map_zero, fun R hR hR0 ↦ ⟨?_, fun u v S hu hv t ht ↦
        posFlowFeedback_l2Lyapunov_deriv_le_I3 hε.le hR hu ht
          (hα.nonneg (l2Lyapunov_nonneg _)) (hv t ht)⟩⟩
    rw [l2Lyapunov_zero, deriv_const, crdDriftFunctional_zero hR0,
      posFlowFeedback_zero hα.map_zero]
  · refine ⟨negFlowFeedback ε α, continuousOn_negFlowFeedback hα.continuousOn,
      negFlowFeedback_zero hα.map_zero, fun R hR hR0 ↦ ⟨?_, fun u v S hu hv t ht ↦
        negFlowFeedback_l2Lyapunov_deriv_le_I3 hε.le hR hu ht
          (hα.nonneg (l2Lyapunov_nonneg _)) (hv t ht)⟩⟩
    rw [l2Lyapunov_zero, deriv_const, crdDriftFunctional_zero hR0,
      negFlowFeedback_zero hα.map_zero]
  · refine ⟨counterFeedbackPos ε α, continuousOn_counterFeedbackPos hα.continuousOn,
      counterFeedbackPos_zero hα.map_zero, fun R hR hR0 ↦ ⟨?_, fun u v S hu hv t ht ↦
        counterFeedbackPos_l2Lyapunov_deriv_le_I3 hR hu ht
          (hα.nonneg (l2Lyapunov_nonneg _)) (hv t ht)⟩⟩
    rw [l2Lyapunov_zero, deriv_const, crdDriftFunctional_zero hR0,
      counterFeedbackPos_zero hα.map_zero]
  · refine ⟨buckmasterFeedbackPos ε α, continuousOn_buckmasterFeedbackPos hα.continuousOn,
      buckmasterFeedbackPos_zero hα.map_zero, fun R hR hR0 ↦ ⟨?_, fun u v S hu hv t ht ↦
        buckmasterFeedbackPos_l2Lyapunov_deriv_le_I3 hR hu ht
          (hα.nonneg (l2Lyapunov_nonneg _)) (hv t ht)⟩⟩
    rw [l2Lyapunov_zero, deriv_const, crdDriftFunctional_zero hR0,
      buckmasterFeedbackPos_zero hα.map_zero]

/-- **Exponential $L^2$ stabilization corollary of Theorem 1**: for linear class-$\mathcal{K}$ gain
$\alpha(V) = c V$ ($c > 0$), the universal feedback law $\kappa$ of Theorem 1 guarantees global
exponential $L^2(0, 1)$ decay $V(u(\cdot, t)) \le V(u(\cdot, 0)) e^{-c t}$ for all $t \ge 0$ along
every classical closed-loop solution on $[0, \infty)$, uniformly across all continuous reactions
$R$ with $R(0) = 0$. -/
theorem exists_universal_crd_feedback_exp_decay
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) {C : ℝ → ℝ}
    (hC : C = posFlowConvection ∨ C = negFlowConvection ∨
      C = counterConvection ∨ C = buckmasterConvection) :
    ∃ κ : ℝ → ℝ → ℝ → ℝ,
      ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ κ p.1 p.2.1 p.2.2)
        (Set.Ici 0 ×ˢ Set.univ ×ˢ Set.univ) ∧
      κ 0 0 0 = 0 ∧
      ∀ (R : ℝ → ℝ), Continuous R → R 0 = 0 →
        ∀ (u : ℝ → ℝ → ℝ) (v : ℝ → ℝ),
          IsLeftDirichletCRDSolutionOn ε C R u v (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            v t = κ (l2Lyapunov (fun x ↦ u x t)) (deriv (fun x ↦ u x t) 0)
              (crdDriftFunctional ε R (fun x ↦ u x t))) →
          ∀ t, 0 ≤ t →
            l2Lyapunov (fun x ↦ u x t) ≤ l2Lyapunov (fun x ↦ u x 0) * Real.exp (-c * t) := by
  obtain ⟨κ, hκ_cont, hκ0, hκ_thm⟩ :=
    exists_universal_crd_feedback_theorem1 hε (ODE.isClassK_mul_left hc) hC
  refine ⟨κ, hκ_cont, hκ0, fun R hR hR0 u v hu hv ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ l2Lyapunov (fun x ↦ u x s)
  let V' : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, u x t * deriv (fun s ↦ u x s) t
  have hVd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦
    hasDerivAt_l2Lyapunov_of_isRegularCRDSolutionOn (isLeftDirichletCRDSolutionOn_iff.mp hu).1 ht
  have hle : ∀ t ∈ Set.Ici (0 : ℝ), V' t ≤ -((fun r ↦ c * r) (V t)) := by
    intro t ht
    obtain ⟨W', hW', hW'_le⟩ := (hκ_thm R hR hR0).2 u v (Set.Ici 0) hu hv t ht
    rwa [(hVd t ht).unique hW']
  exact (le_mul_exp_of_hasDerivAt_le_neg_linear hc
    (fun t ht ↦ (hVd t ht).continuousAt.continuousWithinAt) hVd hle).2

end Papers.arxiv_2403_18071
