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

public import Papers.arxiv_2403_18071.BoundaryStabilization

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Remark 1 (Right-Dirichlet Duality) and Section III (Blow-Up Example & Closed-Loop Witness)

This module formalizes Remark 1 and Section III of Belhadjoudja, Krstic, Maghenem, and Witrant,
*"From Sontag's to Cardano-Lyapunov Formula for Systems Not Affine in the Control:
Convection-Enabled PDE Stabilization"* (`arXiv:2403.18071v1`) under standard Lean axioms:

1. **Remark 1 (left-Dirichlet CLF obstructions and right-Dirichlet duality)**:
   exact $\dot{V}$ identities for negative counter-convection $C(u) = -u$ and negative Buckmaster
   convection $C(u) = -u^3$ under left and right Dirichlet actuation, algebraic and concrete
   regular-profile CLF obstruction witnesses under left Dirichlet actuation, right-Dirichlet
   closed-loop stabilization theorems, and the stationary counterexample $u(x, t) = e^x - 1$
   disproving the literal $+\varepsilon v u_x(0)$ boundary term on line 489 of `ACC-paper-V2.tex`.
2. **Section III (superlinear blow-up reaction PDE)**:
   formalization of $u_t = \varepsilon u_{xx} - (u^2)_x + \lambda u^3$, its
   parameters $\varepsilon = 0.0002$, $\lambda = 0.01$, its $C^2$ initial profile
   $u_0(x) = -300(\cos(10\pi x) - 1)$, and global exponential $L^2$ decay $V(t) \le V(0) e^{-t}$
   for all classical closed-loop solutions under `negFlowFeedback ε id`.
3. **Global-in-time non-degenerate closed-loop witness**:
   an explicit classical solution $u(x, t) = e^{-t/4} e^{-x} \sin(\frac{3\pi}{4}(1 - x))$ on all
   of $[0, \infty)$ (and $\mathbb{R}$) solving the unstable-reaction counter-convection PDE
   $u_t = \frac{1}{2} u_{xx} + u_x + (\frac{1}{4} + \frac{9\pi^2}{32}) u$ under the exact active
   universal feedback `counterFeedbackPos (1/2) (fun V ↦ (1/2) * V)`, with strictly positive energy
   $V(t) > 0$, strictly positive control $v(t) = \frac{\sqrt{2}}{2} e^{-t/4} > 0$, and exact
   exponential decay $V(t) \le V(0) e^{-t/2}$ for all $t \ge 0$.

## Main declarations

* `Papers.arxiv_2403_18071.hasDerivAt_l2Lyapunov_negCounter_leftDirichlet_eq`,
  `Papers.arxiv_2403_18071.negCounter_leftDirichlet_deriv_pos_for_all_control`,
  `Papers.arxiv_2403_18071.hasDerivAt_l2Lyapunov_negBuckmaster_leftDirichlet_eq`,
  `Papers.arxiv_2403_18071.negBuckmaster_leftDirichlet_deriv_pos_for_all_control`,
  `Papers.arxiv_2403_18071.leftDirichlet_clf_obstruction_profile_witness`
* `Papers.arxiv_2403_18071.hasDerivAt_l2Lyapunov_negCounter_rightDirichlet_eq`,
  `Papers.arxiv_2403_18071.rightDirichlet_negCounterFeedbackPos_l2Lyapunov_deriv_le_I3`,
  `Papers.arxiv_2403_18071.hasDerivAt_l2Lyapunov_negBuckmaster_rightDirichlet_eq`,
  `Papers.arxiv_2403_18071.rightDirichlet_negBuckmasterFeedbackPos_l2Lyapunov_deriv_le_I3`
* `Papers.arxiv_2403_18071.rightDirichletCounterexampleSol`,
  `Papers.arxiv_2403_18071.isRightDirichletCRDSolutionOn_rightDirichletCounterexampleSol`,
  `Papers.arxiv_2403_18071.rightDirichletCounterexample_disproves_ux0_formula`
* `Papers.arxiv_2403_18071.blowUpReaction`, `Papers.arxiv_2403_18071.blowUpEpsilon`,
  `Papers.arxiv_2403_18071.blowUpLambda`, `Papers.arxiv_2403_18071.blowUpInitialProfile`,
  `Papers.arxiv_2403_18071.blowUp_closedLoop_l2Lyapunov_exp_decay`
* `Papers.arxiv_2403_18071.active_closedLoop_counterConvection_witness`

## Source correspondence

* Source: `arXiv:2403.18071v1` (`ACC-paper-V2.tex`), Remark 1
  (lines 461–497) and Section III (lines 269–274, 650–672).
* `\label{negative_convection}`,
  `\label{right_dirichlet2}`: Remark 1 obstruction, right-Dirichlet stabilization, and
  counterexample declarations.
* `\label{blow_up}`: Section III blow-up reaction, initial profile, and
  `blowUp_closedLoop_l2Lyapunov_exp_decay`.

## Formalization Notes

In Remark 1 (`ACC-paper-V2.tex`, line 489), the displayed right-Dirichlet $\dot{V}$ identity for
$u_t = \varepsilon u_{xx} - u_x + R(u)$ under $u(0) = 0$, $u(1) = v$ writes $+\varepsilon v u_x(0)$
in place of $+\varepsilon v u_x(1)$. The stationary classical solution $u(x, t) = e^x - 1$ with
$v(t) = e - 1$ (`rightDirichletCounterexampleSol`) disproves the literal $u_x(0)$ formula
(`rightDirichletCounterexample_disproves_ux0_formula`) and confirms the repaired
$+\varepsilon v u_x(1)$ identity (`hasDerivAt_l2Lyapunov_negCounter_rightDirichlet_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_18071

open Filter Set Topology

/-! ### Remark 1: Negative Counter-Convection, Negative Buckmaster Convection, and Right-Dirichlet
Actuation -/

/-- Exact representation of $\dot{V}(t)$ along a left-Dirichlet classical CRD solution with
negative counter-convection $C(s) = -s$:
$\dot{V}(t) = \phi(u(\cdot, t)) + \frac{1}{2} v(t)^2 - \varepsilon v(t) u_x(0, t)$. -/
theorem hasDerivAt_l2Lyapunov_negCounter_leftDirichlet_eq
    {ε : ℝ} {R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε negCounterConvection R u v S) (hR : Continuous R)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      (crdDriftFunctional ε R (fun x ↦ u x t) + (1 / 2 : ℝ) * v t ^ 2 -
        ε * v t * deriv (fun y ↦ u y t) 0) t := by
  refine (hasDerivAt_l2Lyapunov_leftDirichlet_eq_crdDriftFunctional hu hR
    contDiff_negCounterConvection ht).congr_deriv ?_
  rw [convectiveBoundaryIntegral_negCounterConvection]

/-- Obstruction to left-Dirichlet CLF stabilization for negative counter-convection $C(u) = -u$:
whenever $u_x(0) = 0$ and $\phi(u) > 0$, $\dot{V} = \phi(u) + \frac{1}{2}v^2 - \varepsilon v u_x(0)$
is strictly positive for every real control input $v \in \mathbb{R}$. -/
theorem negCounter_leftDirichlet_deriv_pos_for_all_control
    {ε φ ux0 : ℝ} (hφ : 0 < φ) (hux0 : ux0 = 0) (v : ℝ) :
    0 < φ + (1 / 2 : ℝ) * v ^ 2 - ε * v * ux0 := by
  rw [hux0, mul_zero, sub_zero]; linarith [show 0 ≤ (1 / 2 : ℝ) * v ^ 2 by positivity]

/-- Exact representation of $\dot{V}(t)$ along a left-Dirichlet classical CRD solution with
negative Buckmaster convection $C(s) = -s^3$:
$\dot{V}(t) = \phi(u(\cdot, t)) + \frac{3}{4} v(t)^4 - \varepsilon v(t) u_x(0, t)$. -/
theorem hasDerivAt_l2Lyapunov_negBuckmaster_leftDirichlet_eq
    {ε : ℝ} {R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε negBuckmasterConvection R u v S) (hR : Continuous R)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      (crdDriftFunctional ε R (fun x ↦ u x t) + (3 / 4 : ℝ) * v t ^ 4 -
        ε * v t * deriv (fun y ↦ u y t) 0) t := by
  refine (hasDerivAt_l2Lyapunov_leftDirichlet_eq_crdDriftFunctional hu hR
    contDiff_negBuckmasterConvection ht).congr_deriv ?_
  rw [convectiveBoundaryIntegral_negBuckmasterConvection]

/-- Obstruction to left-Dirichlet CLF stabilization for negative Buckmaster convection
$C(u) = -u^3$: whenever $u_x(0) = 0$ and $\phi(u) > 0$,
$\dot{V} = \phi(u) + \frac{3}{4}v^4 - \varepsilon v u_x(0)$ is strictly positive for every real
control input $v \in \mathbb{R}$. -/
theorem negBuckmaster_leftDirichlet_deriv_pos_for_all_control
    {ε φ ux0 : ℝ} (hφ : 0 < φ) (hux0 : ux0 = 0) (v : ℝ) :
    0 < φ + (3 / 4 : ℝ) * v ^ 4 - ε * v * ux0 := by
  rw [hux0, mul_zero, sub_zero]; linarith [show 0 ≤ (3 / 4 : ℝ) * v ^ 4 by positivity]

/-- Concrete regular spatial profile witness for the Remark 1 left-Dirichlet CLF obstruction:
with $\varepsilon = 1 > 0$, continuous destabilizing reaction $R(s) = 100 s$ ($R(0) = 0$), and
$C^2$ spatial profile $g(x) = x^2 (1 - x)$, we have $g(0) = g(1) = 0$, $g_x(0) = 0$, and
$\phi(g) = \frac{86}{105} > 0$, so both left-Dirichlet $\dot{V}$ expressions
$\phi(g) + \frac{1}{2} v^2 - \varepsilon v g_x(0)$ and
$\phi(g) + \frac{3}{4} v^4 - \varepsilon v g_x(0)$ are strictly positive for all $v \in \mathbb{R}$.
-/
theorem leftDirichlet_clf_obstruction_profile_witness :
    let g : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x)
    let R : ℝ → ℝ := fun s ↦ 100 * s
    IsRegularSpatialProfile g ∧
    g 0 = 0 ∧ g 1 = 0 ∧ deriv g 0 = 0 ∧
    crdDriftFunctional 1 R g = 86 / 105 ∧
    (∀ v : ℝ, 0 < crdDriftFunctional 1 R g + (1 / 2 : ℝ) * v ^ 2 - 1 * v * deriv g 0) ∧
    (∀ v : ℝ, 0 < crdDriftFunctional 1 R g + (3 / 4 : ℝ) * v ^ 4 - 1 * v * deriv g 0) := by
  dsimp only
  have hg_cd : ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2 * (1 - x)) :=
    (contDiff_id.pow 2).mul (contDiff_const.sub contDiff_id)
  have hgd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 2 * (1 - y)) (2 * x - 3 * x ^ 2) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x :=
      (hasDerivAt_pow 2 x).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hgderiv : ∀ x : ℝ, deriv (fun y : ℝ ↦ y ^ 2 * (1 - y)) x = 2 * x - 3 * x ^ 2 :=
    fun x ↦ (hgd x).deriv
  have hgx0 : deriv (fun y : ℝ ↦ y ^ 2 * (1 - y)) 0 = 0 := by rw [hgderiv 0]; ring
  have hφ : crdDriftFunctional 1 (fun s ↦ 100 * s) (fun x ↦ x ^ 2 * (1 - x)) = 86 / 105 := by
    rw [crdDriftFunctional_def]
    have heq : (fun x : ℝ ↦ (x ^ 2 * (1 - x)) * (100 * (x ^ 2 * (1 - x))) -
        1 * deriv (fun y : ℝ ↦ y ^ 2 * (1 - y)) x ^ 2) =
        fun x ↦ 100 * x ^ 6 - 200 * x ^ 5 + 91 * x ^ 4 + 12 * x ^ 3 - 4 * x ^ 2 := by
      ext x; rw [hgderiv x]; ring
    rw [heq]
    let F : ℝ → ℝ := fun y ↦
      100 / 7 * y ^ 7 - 200 / 6 * y ^ 6 + 91 / 5 * y ^ 5 + 3 * y ^ 4 - 4 / 3 * y ^ 3
    have hftc : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (100 * x ^ 6 - 200 * x ^ 5 + 91 * x ^ 4 + 12 * x ^ 3 - 4 * x ^ 2) x := by
      intro x _
      have h7 := (hasDerivAt_pow 7 x).const_mul (100 / 7 : ℝ)
      have h6 := (hasDerivAt_pow 6 x).const_mul (200 / 6 : ℝ)
      have h5 := (hasDerivAt_pow 5 x).const_mul (91 / 5 : ℝ)
      have h4 := (hasDerivAt_pow 4 x).const_mul (3 : ℝ)
      have h3 := (hasDerivAt_pow 3 x).const_mul (4 / 3 : ℝ)
      exact ((((h7.sub h6).add h5).add h4).sub h3).congr_deriv (by ring)
    have hint : IntervalIntegrable
        (fun x : ℝ ↦ 100 * x ^ 6 - 200 * x ^ 5 + 91 * x ^ 4 + 12 * x ^ 3 - 4 * x ^ 2)
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦
        100 * x ^ 6 - 200 * x ^ 5 + 91 * x ^ 4 + 12 * x ^ 3 - 4 * x ^ 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hint]
    dsimp only [F]; norm_num
  have hφ_pos : 0 < crdDriftFunctional 1 (fun s ↦ 100 * s) (fun x ↦ x ^ 2 * (1 - x)) := by
    rw [hφ]; norm_num
  exact ⟨IsRegularSpatialProfile.of_contDiff hg_cd, by ring, by ring, hgx0, hφ,
    fun v ↦ negCounter_leftDirichlet_deriv_pos_for_all_control hφ_pos hgx0 v,
    fun v ↦ negBuckmaster_leftDirichlet_deriv_pos_for_all_control hφ_pos hgx0 v⟩

/-- Repaired right-Dirichlet $\dot{V}(t)$ identity for negative counter-convection $C(s) = -s$ under
$u(0, t) = 0$ and $u(1, t) = v(t)$:
$\dot{V}(t) = \phi(u(\cdot, t)) - \frac{1}{2} v(t)^2 + \varepsilon v(t) u_x(1, t)$. -/
theorem hasDerivAt_l2Lyapunov_negCounter_rightDirichlet_eq
    {ε : ℝ} {R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsRightDirichletCRDSolutionOn ε negCounterConvection R u v S) (hR : Continuous R)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      (crdDriftFunctional ε R (fun x ↦ u x t) - (1 / 2 : ℝ) * v t ^ 2 +
        ε * v t * deriv (fun y ↦ u y t) 1) t := by
  refine (hasDerivAt_l2Lyapunov_rightDirichlet_eq hu hR
    contDiff_negCounterConvection ht).congr_deriv ?_
  rw [convectiveBoundaryIntegral_negCounterConvection]

/-- Right-Dirichlet closed-loop stabilization for negative counter-convection $C(u) = -u$:
actuating at $x = 1$ with `counterFeedbackPos ε α V (-u_x(1)) φ` enforces
$\dot{V}(t) \le -\alpha(V(t))$. -/
theorem rightDirichlet_negCounterFeedbackPos_l2Lyapunov_deriv_le_I3
    {ε : ℝ} {R α : ℝ → ℝ} (hR : Continuous R) {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsRightDirichletCRDSolutionOn ε negCounterConvection R u v S) {t : ℝ} (ht : t ∈ S)
    (hαV : 0 ≤ α (l2Lyapunov (fun x ↦ u x t)))
    (hv : v t = counterFeedbackPos ε α (l2Lyapunov (fun x ↦ u x t))
      (-deriv (fun x ↦ u x t) 1) (crdDriftFunctional ε R (fun x ↦ u x t))) :
    ∃ V' : ℝ,
      HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s)) V' t ∧
      V' ≤ -α (l2Lyapunov (fun x ↦ u x t)) := by
  refine ⟨_, hasDerivAt_l2Lyapunov_negCounter_rightDirichlet_eq hu hR ht, ?_⟩
  have hquad := counterFeedbackPos_quadratic_eq_40 (ε := ε) hαV (-deriv (fun x ↦ u x t) 1)
    (crdDriftFunctional ε R (fun x ↦ u x t))
  rw [← hv] at hquad
  linarith [le_abs_self (crdDriftFunctional ε R (fun x ↦ u x t))]

/-- Repaired right-Dirichlet $\dot{V}(t)$ identity for negative Buckmaster convection
$C(s) = -s^3$ under $u(0, t) = 0$ and $u(1, t) = v(t)$:
$\dot{V}(t) = \phi(u(\cdot, t)) - \frac{3}{4} v(t)^4 + \varepsilon v(t) u_x(1, t)$. -/
theorem hasDerivAt_l2Lyapunov_negBuckmaster_rightDirichlet_eq
    {ε : ℝ} {R : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsRightDirichletCRDSolutionOn ε negBuckmasterConvection R u v S) (hR : Continuous R)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
      (crdDriftFunctional ε R (fun x ↦ u x t) - (3 / 4 : ℝ) * v t ^ 4 +
        ε * v t * deriv (fun y ↦ u y t) 1) t := by
  refine (hasDerivAt_l2Lyapunov_rightDirichlet_eq hu hR
    contDiff_negBuckmasterConvection ht).congr_deriv ?_
  rw [convectiveBoundaryIntegral_negBuckmasterConvection]

/-- Right-Dirichlet closed-loop stabilization for negative Buckmaster convection $C(u) = -u^3$:
actuating at $x = 1$ with `buckmasterFeedbackPos ε α V (u_x(1)) φ` enforces
$\dot{V}(t) \le -\alpha(V(t))$. -/
theorem rightDirichlet_negBuckmasterFeedbackPos_l2Lyapunov_deriv_le_I3
    {ε : ℝ} {R α : ℝ → ℝ} (hR : Continuous R) {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {S : Set ℝ}
    (hu : IsRightDirichletCRDSolutionOn ε negBuckmasterConvection R u v S) {t : ℝ} (ht : t ∈ S)
    (hαV : 0 ≤ α (l2Lyapunov (fun x ↦ u x t)))
    (hv : v t = buckmasterFeedbackPos ε α (l2Lyapunov (fun x ↦ u x t))
      (deriv (fun x ↦ u x t) 1) (crdDriftFunctional ε R (fun x ↦ u x t))) :
    ∃ V' : ℝ,
      HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s)) V' t ∧
      V' ≤ -α (l2Lyapunov (fun x ↦ u x t)) := by
  refine ⟨_, hasDerivAt_l2Lyapunov_negBuckmaster_rightDirichlet_eq hu hR ht, ?_⟩
  have hyoung := buckmaster_young_bound (-ε) (v t) (deriv (fun x ↦ u x t) 1)
  have hbiq := buckmasterFeedbackPos_biquadratic_eq_400 (ε := ε) hαV (deriv (fun x ↦ u x t) 1)
    (crdDriftFunctional ε R (fun x ↦ u x t))
  rw [← hv] at hbiq
  linarith [le_abs_self (crdDriftFunctional ε R (fun x ↦ u x t)), show (-ε) ^ 2 = ε ^ 2 by ring]

/-- Stationary classical solution $u(x, t) = e^x - 1$ of the negative counter-convection equation
$u_t = u_{xx} - u_x$ on $[0, 1] \times \mathbb{R}$ under right Dirichlet actuation $u(0, t) = 0$,
$u(1, t) = e - 1$. -/
def rightDirichletCounterexampleSol (x _t : ℝ) : ℝ := Real.exp x - 1

theorem rightDirichletCounterexampleSol_def (x t : ℝ) :
    rightDirichletCounterexampleSol x t = Real.exp x - 1 := by rfl

/-- Constant right-Dirichlet boundary control $v(t) = e - 1$ corresponding to
`rightDirichletCounterexampleSol`. -/
def rightDirichletCounterexampleControl (_t : ℝ) : ℝ := Real.exp 1 - 1

theorem rightDirichletCounterexampleControl_def (t : ℝ) :
    rightDirichletCounterexampleControl t = Real.exp 1 - 1 := by rfl

private lemma hasDerivAt_rightDirichletCounterexampleSol_space (x t : ℝ) :
    HasDerivAt (fun y ↦ rightDirichletCounterexampleSol y t) (Real.exp x) x := by
  simpa [rightDirichletCounterexampleSol_def] using (Real.hasDerivAt_exp x).sub_const 1

private lemma deriv_rightDirichletCounterexampleSol_space (x t : ℝ) :
    deriv (fun y ↦ rightDirichletCounterexampleSol y t) x = Real.exp x :=
  (hasDerivAt_rightDirichletCounterexampleSol_space x t).deriv

private lemma deriv_deriv_rightDirichletCounterexampleSol_space (x t : ℝ) :
    deriv (deriv (fun y ↦ rightDirichletCounterexampleSol y t)) x = Real.exp x := by
  rw [funext fun y ↦ deriv_rightDirichletCounterexampleSol_space y t, Real.deriv_exp]

/-- `rightDirichletCounterexampleSol` is a regular right-Dirichlet classical solution of
$u_t = u_{xx} - u_x$ ($\varepsilon = 1$, $C = \mathrm{negCounterConvection}$, $R \equiv 0$) on
$\mathbb{R}$. -/
theorem isRightDirichletCRDSolutionOn_rightDirichletCounterexampleSol :
    IsRightDirichletCRDSolutionOn 1 negCounterConvection (fun _ ↦ 0)
      rightDirichletCounterexampleSol rightDirichletCounterexampleControl Set.univ := by
  have hC : ∀ x t : ℝ,
      deriv (fun y ↦ negCounterConvection (rightDirichletCounterexampleSol y t)) x = -Real.exp x :=
    fun x t ↦ by
      simpa only [negCounterConvection_apply] using
        ((hasDerivAt_rightDirichletCounterexampleSol_space x t).fun_neg).deriv
  have hreg : IsRegularCRDSolutionOn 1 negCounterConvection (fun _ ↦ 0)
      rightDirichletCounterexampleSol Set.univ := by
    refine IsRegularCRDSolutionOn.of_stationary (g := fun x ↦ Real.exp x - 1)
      (Real.contDiff_exp.sub contDiff_const) ?_
    intro t _ x _
    rw [crdResidual_eq_zero_iff, deriv_const]
    have h1 : deriv (deriv (fun y : ℝ ↦ Real.exp y - 1)) x = Real.exp x :=
      deriv_deriv_rightDirichletCounterexampleSol_space x t
    have h2 : deriv (fun y : ℝ ↦ negCounterConvection (Real.exp y - 1)) x = -Real.exp x :=
      hC x t
    rw [h1, h2]; ring
  exact isRightDirichletCRDSolutionOn_iff.mpr
    ⟨hreg, fun _ _ ↦ by simp [rightDirichletCounterexampleSol_def],
      fun _ _ ↦ by
        rw [rightDirichletCounterexampleSol_def, rightDirichletCounterexampleControl_def]⟩

/-- Counterexample theorem for the literal $+\varepsilon v u_x(0)$ right-Dirichlet boundary term in
Remark 1 (`ACC-paper-V2.tex`, line 489): along `rightDirichletCounterexampleSol`, the true Lyapunov
derivative is $\dot{V}(t) = 0$ and the repaired $+\varepsilon v u_x(1)$ formula equals $0$, whereas
the literal $+\varepsilon v u_x(0)$ formula equals $-(e - 1)^2 \ne 0$. -/
theorem rightDirichletCounterexample_disproves_ux0_formula (t : ℝ) :
    HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ rightDirichletCounterexampleSol x s)) 0 t ∧
    crdDriftFunctional 1 (fun _ ↦ 0) (fun x ↦ rightDirichletCounterexampleSol x t) -
      (1 / 2 : ℝ) * rightDirichletCounterexampleControl t ^ 2 +
      1 * rightDirichletCounterexampleControl t *
        deriv (fun y ↦ rightDirichletCounterexampleSol y t) 1 = 0 ∧
    crdDriftFunctional 1 (fun _ ↦ 0) (fun x ↦ rightDirichletCounterexampleSol x t) -
      (1 / 2 : ℝ) * rightDirichletCounterexampleControl t ^ 2 +
      1 * rightDirichletCounterexampleControl t *
        deriv (fun y ↦ rightDirichletCounterexampleSol y t) 0 = -(Real.exp 1 - 1) ^ 2 ∧
    crdDriftFunctional 1 (fun _ ↦ 0) (fun x ↦ rightDirichletCounterexampleSol x t) -
      (1 / 2 : ℝ) * rightDirichletCounterexampleControl t ^ 2 +
      1 * rightDirichletCounterexampleControl t *
        deriv (fun y ↦ rightDirichletCounterexampleSol y t) 0 ≠ 0 := by
  have hconst : HasDerivAt
      (fun s ↦ l2Lyapunov (fun x ↦ rightDirichletCounterexampleSol x s)) 0 t := by
    have : (fun s : ℝ ↦ l2Lyapunov (fun x ↦ rightDirichletCounterexampleSol x s)) =
        fun _ ↦ l2Lyapunov (fun x ↦ Real.exp x - 1) := by
      ext s; congr 1
    rw [this]; exact hasDerivAt_const t _
  have hrep_eq := (hasDerivAt_l2Lyapunov_negCounter_rightDirichlet_eq
    isRightDirichletCRDSolutionOn_rightDirichletCounterexampleSol continuous_const
    (Set.mem_univ t)).unique hconst
  have hlit_eq :
      crdDriftFunctional 1 (fun _ ↦ 0) (fun x ↦ rightDirichletCounterexampleSol x t) -
        (1 / 2 : ℝ) * rightDirichletCounterexampleControl t ^ 2 +
        1 * rightDirichletCounterexampleControl t *
          deriv (fun y ↦ rightDirichletCounterexampleSol y t) 0 = -(Real.exp 1 - 1) ^ 2 := by
    have h0 : deriv (fun y ↦ rightDirichletCounterexampleSol y t) 0 = 1 := by
      rw [deriv_rightDirichletCounterexampleSol_space, Real.exp_zero]
    have h1 := deriv_rightDirichletCounterexampleSol_space 1 t
    rw [h0]; rw [h1] at hrep_eq; rw [rightDirichletCounterexampleControl_def] at hrep_eq ⊢
    linarith
  have hne : -(Real.exp 1 - 1) ^ 2 ≠ 0 := by
    linarith [sq_pos_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))]
  exact ⟨hconst, hrep_eq, hlit_eq, hlit_eq.symm ▸ hne⟩

/-! ### Section III: Superlinear Blow-Up Reaction Example and Global-in-Time Closed-Loop Witness -/

/-- Superlinear cubic reaction $R(s) = \lambda s^3$ from the blow-up PDE
$u_t = \varepsilon u_{xx} - (u^2)_x + \lambda u^3$. -/
def blowUpReaction (lam s : ℝ) : ℝ := lam * s ^ 3

theorem blowUpReaction_def (lam s : ℝ) : blowUpReaction lam s = lam * s ^ 3 := by rfl

/-- Continuity of `blowUpReaction lam`. -/
theorem continuous_blowUpReaction (lam : ℝ) : Continuous (blowUpReaction lam) := by
  have : blowUpReaction lam = fun s ↦ lam * s ^ 3 := funext (blowUpReaction_def lam)
  rw [this]; exact continuous_const.mul (continuous_id.pow 3)

@[simp, grind =] theorem blowUpReaction_zero (lam : ℝ) : blowUpReaction lam 0 = 0 := by
  simp [blowUpReaction_def]

/-- Diffusion coefficient $\varepsilon = 0.0002 = 2 / 10000$ used in Section III. -/
def blowUpEpsilon : ℝ := 2 / 10000

theorem blowUpEpsilon_def : blowUpEpsilon = 2 / 10000 := by rfl

/-- Positivity of `blowUpEpsilon`. -/
theorem blowUpEpsilon_pos : 0 < blowUpEpsilon := by rw [blowUpEpsilon_def]; norm_num

/-- Superlinear reaction parameter $\lambda = 0.01 = 1 / 100$ used in Section III. -/
def blowUpLambda : ℝ := 1 / 100

theorem blowUpLambda_def : blowUpLambda = 1 / 100 := by rfl

/-- Positivity of `blowUpLambda`. -/
theorem blowUpLambda_pos : 0 < blowUpLambda := by rw [blowUpLambda_def]; norm_num

/-- Initial spatial profile $u_0(x) = -300\bigl(\cos(10\pi x) - 1\bigr)$ from Section III. -/
def blowUpInitialProfile (x : ℝ) : ℝ := -300 * (Real.cos (10 * Real.pi * x) - 1)

theorem blowUpInitialProfile_def (x : ℝ) :
    blowUpInitialProfile x = -300 * (Real.cos (10 * Real.pi * x) - 1) := by rfl

@[simp, grind =] theorem blowUpInitialProfile_zero : blowUpInitialProfile 0 = 0 := by
  simp [blowUpInitialProfile_def]

@[simp, grind =] theorem blowUpInitialProfile_one : blowUpInitialProfile 1 = 0 := by
  rw [blowUpInitialProfile_def, mul_one,
    show (10 : ℝ) * Real.pi = ((10 : ℕ) : ℝ) * Real.pi by norm_num, Real.cos_nat_mul_pi]; norm_num

/-- Peak interior value $u_0(1/10) = 600$ of `blowUpInitialProfile`. -/
theorem blowUpInitialProfile_one_tenth : blowUpInitialProfile (1 / 10) = 600 := by
  rw [blowUpInitialProfile_def, show 10 * Real.pi * (1 / 10 : ℝ) = Real.pi by ring, Real.cos_pi]
  norm_num

/-- `blowUpInitialProfile` is a $C^2$-regular spatial profile on $[0, 1]$. -/
theorem isRegularSpatialProfile_blowUpInitialProfile :
    IsRegularSpatialProfile blowUpInitialProfile := by
  have heq : blowUpInitialProfile = fun x ↦ -300 * (Real.cos (10 * Real.pi * x) - 1) :=
    funext blowUpInitialProfile_def
  rw [heq]
  exact IsRegularSpatialProfile.of_contDiff
    (contDiff_const.mul
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).sub contDiff_const))

/-- Exponential $L^2(0, 1)$ stabilization $V(t) \le V(0) e^{-t}$ for every classical closed-loop
solution of the superlinear blow-up PDE $u_t = \varepsilon u_{xx} - (u^2)_x + \lambda u^3$ on
$[0, \infty)$ under the Cardano-Lyapunov boundary controller `negFlowFeedback ε id`. -/
theorem blowUp_closedLoop_l2Lyapunov_exp_decay
    {ε lam : ℝ} (hε : 0 ≤ ε) {u : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
    (hu : IsLeftDirichletCRDSolutionOn ε negFlowConvection (blowUpReaction lam) u v (Set.Ici 0))
    (hv : ∀ t ∈ Set.Ici (0 : ℝ),
      v t = negFlowFeedback ε id (l2Lyapunov (fun x ↦ u x t)) (deriv (fun x ↦ u x t) 0)
        (crdDriftFunctional ε (blowUpReaction lam) (fun x ↦ u x t))) :
    ∀ t, 0 ≤ t → l2Lyapunov (fun x ↦ u x t) ≤ l2Lyapunov (fun x ↦ u x 0) * Real.exp (-t) := by
  let V : ℝ → ℝ := fun s ↦ l2Lyapunov (fun x ↦ u x s)
  let V' : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..1, u x t * deriv (fun s ↦ u x s) t
  have hVd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt V (V' t) t := fun t ht ↦
    hasDerivAt_l2Lyapunov_of_isRegularCRDSolutionOn (isLeftDirichletCRDSolutionOn_iff.mp hu).1 ht
  have hle : ∀ t ∈ Set.Ici (0 : ℝ), V' t ≤ -(id (V t)) := by
    intro t ht
    obtain ⟨W', hW', hW'_le⟩ := negFlowFeedback_l2Lyapunov_deriv_le_I3 hε
      (continuous_blowUpReaction lam) hu ht (l2Lyapunov_nonneg _) (hv t ht)
    rwa [(hVd t ht).unique hW']
  exact (le_mul_exp_of_hasDerivAt_le_neg_id
    (fun t ht ↦ (hVd t ht).continuousAt.continuousWithinAt) hVd hle).2

private def witnessMode (x : ℝ) : ℝ :=
  Real.exp (-x) * Real.sin (3 * Real.pi / 4 * (1 - x))

private lemma hasDerivAt_witnessMode (x : ℝ) :
    HasDerivAt witnessMode
      (-Real.exp (-x) * Real.sin (3 * Real.pi / 4 * (1 - x)) -
        (3 * Real.pi / 4) * Real.exp (-x) * Real.cos (3 * Real.pi / 4 * (1 - x))) x := by
  have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
    ((hasDerivAt_id x).fun_neg.exp).congr_deriv (by simp)
  have harg : HasDerivAt (fun y : ℝ ↦ 3 * Real.pi / 4 * (1 - y)) (-(3 * Real.pi / 4)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    exact (h1.const_mul (3 * Real.pi / 4)).congr_deriv (by ring)
  have hs : HasDerivAt (fun y : ℝ ↦ Real.sin (3 * Real.pi / 4 * (1 - y)))
      (-(3 * Real.pi / 4) * Real.cos (3 * Real.pi / 4 * (1 - x))) x :=
    (harg.sin).congr_deriv (by ring)
  exact (he.mul hs).congr_deriv (by ring)

private lemma hasDerivAt_deriv_witnessMode (x : ℝ) :
    HasDerivAt (deriv witnessMode)
      (Real.exp (-x) * ((1 - (3 * Real.pi / 4) ^ 2) * Real.sin (3 * Real.pi / 4 * (1 - x)) +
        2 * (3 * Real.pi / 4) * Real.cos (3 * Real.pi / 4 * (1 - x)))) x := by
  have heq : deriv witnessMode = fun y : ℝ ↦
      -Real.exp (-y) * Real.sin (3 * Real.pi / 4 * (1 - y)) -
        (3 * Real.pi / 4) * Real.exp (-y) * Real.cos (3 * Real.pi / 4 * (1 - y)) :=
    funext fun y ↦ (hasDerivAt_witnessMode y).deriv
  rw [heq]
  have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
    ((hasDerivAt_id x).fun_neg.exp).congr_deriv (by simp)
  have harg : HasDerivAt (fun y : ℝ ↦ 3 * Real.pi / 4 * (1 - y)) (-(3 * Real.pi / 4)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
    exact (h1.const_mul (3 * Real.pi / 4)).congr_deriv (by ring)
  have hs : HasDerivAt (fun y : ℝ ↦ Real.sin (3 * Real.pi / 4 * (1 - y)))
      (-(3 * Real.pi / 4) * Real.cos (3 * Real.pi / 4 * (1 - x))) x :=
    (harg.sin).congr_deriv (by ring)
  have hc : HasDerivAt (fun y : ℝ ↦ Real.cos (3 * Real.pi / 4 * (1 - y)))
      ((3 * Real.pi / 4) * Real.sin (3 * Real.pi / 4 * (1 - x))) x :=
    (harg.cos).congr_deriv (by ring)
  have ht1 := (he.fun_neg).mul hs
  have ht2 := (he.const_mul (3 * Real.pi / 4)).mul hc
  exact (ht1.sub ht2).congr_deriv (by ring)

private lemma sin_three_pi_div_four : Real.sin (3 * Real.pi / 4) = √2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]

private lemma cos_three_pi_div_four : Real.cos (3 * Real.pi / 4) = -(√2 / 2) := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]

private lemma witnessMode_zero : witnessMode 0 = √2 / 2 := by
  simp [witnessMode, sin_three_pi_div_four]

private lemma witnessMode_one : witnessMode 1 = 0 := by
  simp [witnessMode]

private lemma deriv_witnessMode_zero : deriv witnessMode 0 = √2 / 2 * (3 * Real.pi / 4 - 1) := by
  rw [(hasDerivAt_witnessMode 0).deriv]
  simp only [neg_zero, Real.exp_zero, sub_zero, mul_one,
    sin_three_pi_div_four, cos_three_pi_div_four]
  ring

private lemma l2Lyapunov_witnessMode_pos : 0 < l2Lyapunov witnessMode := by
  rw [l2Lyapunov_def]
  have hcont : Continuous fun x : ℝ ↦ witnessMode x ^ 2 := by
    unfold witnessMode; fun_prop
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1, witnessMode x ^ 2 :=
    intervalIntegral.integral_pos zero_lt_one hcont.continuousOn
      (fun x _ ↦ sq_nonneg _)
      ⟨0, ⟨le_rfl, zero_le_one⟩, by
        rw [witnessMode_zero]; positivity⟩
  positivity

private lemma l2Lyapunov_witnessMode_le : l2Lyapunov witnessMode ≤ 1 / 2 := by
  rw [l2Lyapunov_def]
  have hcont : Continuous fun x : ℝ ↦ witnessMode x ^ 2 := by
    unfold witnessMode; fun_prop
  have hle : ∫ x in (0 : ℝ)..1, witnessMode x ^ 2 ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
      intervalIntegrable_const fun x hx ↦ ?_
    have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    have hexp0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
    have hsin : |Real.sin (3 * Real.pi / 4 * (1 - x))| ≤ 1 := Real.abs_sin_le_one _
    have habs : |witnessMode x| ≤ 1 := by
      rw [witnessMode, abs_mul, abs_of_nonneg hexp0]
      nlinarith [abs_nonneg (Real.sin (3 * Real.pi / 4 * (1 - x)))]
    nlinarith [sq_abs (witnessMode x), abs_nonneg (witnessMode x)]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

/-- **Global-in-time non-degenerate closed-loop classical solution witness for Theorem 1**:
with $\varepsilon = 1/2 > 0$, counter-convection $C(s) = s$, strictly destabilizing linear reaction
$R(s) = (\frac{1}{4} + \frac{9\pi^2}{32}) s$ ($R(0) = 0$), class-$\mathcal{K}$ gain
$\alpha(V) = \frac{1}{2} V$, global classical solution
$u(x, t) = e^{-t/4} e^{-x} \sin\bigl(\frac{3\pi}{4}(1 - x)\bigr)$, and active boundary input
$v(t) = \frac{\sqrt{2}}{2} e^{-t/4} > 0$:
1. all standing hypotheses of Theorem 1 hold,
2. $u$ is a classical left-Dirichlet CRD solution on all of $[0, \infty)$ (in fact on $\mathbb{R}$),
3. the exact universal feedback law $v(t) = \mathrm{counterFeedbackPos}(V(t), u_x(0, t), \phi(t))$
   holds at every time $t \ge 0$,
4. both the energy $V(u(\cdot, t))$ and the control $v(t)$ are strictly positive for all $t \ge 0$,
   and
5. global exponential $L^2$ stabilization $V(u(\cdot, t)) \le V(u(\cdot, 0)) e^{-t/2}$ holds for
   all $t \ge 0$. -/
theorem active_closedLoop_counterConvection_witness :
    let ε : ℝ := 1 / 2
    let R : ℝ → ℝ := fun s ↦ (1 / 4 + 9 * Real.pi ^ 2 / 32) * s
    let α : ℝ → ℝ := fun V ↦ (1 / 2 : ℝ) * V
    let u : ℝ → ℝ → ℝ :=
      fun x t ↦ Real.exp (-(t / 4)) * (Real.exp (-x) * Real.sin (3 * Real.pi / 4 * (1 - x)))
    let v : ℝ → ℝ := fun t ↦ Real.exp (-(t / 4)) * (√2 / 2)
    0 < ε ∧
    Continuous R ∧
    R 0 = 0 ∧
    ODE.IsClassK α ∧
    IsLeftDirichletCRDSolutionOn ε counterConvection R u v (Set.Ici 0) ∧
    (∀ t ∈ Set.Ici (0 : ℝ),
      v t = counterFeedbackPos ε α (l2Lyapunov (fun x ↦ u x t)) (deriv (fun x ↦ u x t) 0)
        (crdDriftFunctional ε R (fun x ↦ u x t))) ∧
    (∀ t ∈ Set.Ici (0 : ℝ), 0 < l2Lyapunov (fun x ↦ u x t) ∧ 0 < v t) ∧
    (∀ t, 0 ≤ t →
      l2Lyapunov (fun x ↦ u x t) ≤ l2Lyapunov (fun x ↦ u x 0) * Real.exp (-(1 / 2) * t)) := by
  dsimp only
  let R : ℝ → ℝ := fun s ↦ (1 / 4 + 9 * Real.pi ^ 2 / 32) * s
  let α : ℝ → ℝ := fun V ↦ (1 / 2 : ℝ) * V
  let f : ℝ → ℝ := fun t ↦ Real.exp (-(t / 4))
  let u : ℝ → ℝ → ℝ := fun x t ↦ f t * witnessMode x
  let v : ℝ → ℝ := fun t ↦ f t * (√2 / 2)
  have hf_cd : ContDiff ℝ 1 f := Real.contDiff_exp.comp (contDiff_id.div_const 4).neg
  have hg_cd : ContDiff ℝ 2 witnessMode := by
    unfold witnessMode
    exact (Real.contDiff_exp.comp contDiff_neg).mul
      (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hfd : ∀ t : ℝ, HasDerivAt f (-(1 / 4 : ℝ) * f t) t := fun t ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ -(s / 4)) (-(1 / 4 : ℝ)) t :=
      ((hasDerivAt_id t).div_const 4).neg.congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp _).comp t harg).congr_deriv (by ring)
  have hux : ∀ x t : ℝ, deriv (fun y ↦ u y t) x = f t * deriv witnessMode x := fun x t ↦ by
    have hd := (hasDerivAt_witnessMode x).const_mul (f t)
    rw [hd.deriv, (hasDerivAt_witnessMode x).deriv]
  have huxx : ∀ x t : ℝ, deriv (deriv (fun y ↦ u y t)) x = f t * deriv (deriv witnessMode) x := by
    intro x t
    rw [funext fun y ↦ hux y t]
    have hd := (hasDerivAt_deriv_witnessMode x).const_mul (f t)
    rw [hd.deriv, (hasDerivAt_deriv_witnessMode x).deriv]
  have hsol : IsLeftDirichletCRDSolutionOn (1 / 2) counterConvection R u v (Set.Ici 0) := by
    refine isLeftDirichletCRDSolutionOn_iff.mpr
      ⟨IsRegularCRDSolutionOn.of_separable hf_cd hg_cd ?_,
        fun t _ ↦ by simp [u, v, witnessMode_zero],
        fun t _ ↦ by simp [u, witnessMode_one]⟩
    intro t _ x _
    rw [crdResidual_eq_zero_iff]
    have hut : deriv (fun s ↦ u x s) t = -(1 / 4 : ℝ) * f t * witnessMode x := by
      exact ((hfd t).mul_const (witnessMode x)).deriv
    have hC : deriv (fun y ↦ counterConvection (u y t)) x = f t * deriv witnessMode x := by
      simpa only [counterConvection_apply] using hux x t
    rw [hut, huxx x t, hC, (hasDerivAt_witnessMode x).deriv,
      (hasDerivAt_deriv_witnessMode x).deriv]
    dsimp only [R, u, witnessMode]
    ring
  have hfb : ∀ t ∈ Set.Ici (0 : ℝ),
      v t = counterFeedbackPos (1 / 2) α (l2Lyapunov (fun x ↦ u x t)) (deriv (fun x ↦ u x t) 0)
        (crdDriftFunctional (1 / 2) R (fun x ↦ u x t)) := by
    intro t ht
    have hVeq : (fun s : ℝ ↦ l2Lyapunov (fun x ↦ u x s)) =
        fun s ↦ f s ^ 2 * l2Lyapunov witnessMode := by
      ext s; exact l2Lyapunov_const_mul (f s) witnessMode
    have hVd1 : HasDerivAt (fun s ↦ l2Lyapunov (fun x ↦ u x s))
        (-(1 / 2 : ℝ) * l2Lyapunov (fun x ↦ u x t)) t := by
      rw [hVeq]
      exact (((hfd t).pow 2).mul_const (l2Lyapunov witnessMode)).congr_deriv (by
        rw [show l2Lyapunov (fun x ↦ u x t) = f t ^ 2 * l2Lyapunov witnessMode from
          l2Lyapunov_const_mul (f t) witnessMode]; ring)
    have hVd2 := hasDerivAt_l2Lyapunov_counter_eq_I6new hsol (continuous_const.mul continuous_id) ht
    have huniq := hVd2.unique hVd1
    have hφ_add : crdDriftFunctional (1 / 2) R (fun x ↦ u x t) +
        (1 / 2 : ℝ) * l2Lyapunov (fun x ↦ u x t) =
        (3 * Real.pi / 16) * f t ^ 2 := by
      have h0 : deriv (fun y ↦ u y t) 0 = f t * (√2 / 2 * (3 * Real.pi / 4 - 1)) := by
        rw [hux 0 t, deriv_witnessMode_zero]
      rw [h0] at huniq
      have hsq2 : (√2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have halg : (1 / 2 : ℝ) * (f t * (√2 / 2)) ^ 2 +
          (1 / 2 : ℝ) * (f t * (√2 / 2)) * (f t * (√2 / 2 * (3 * Real.pi / 4 - 1))) =
          (3 * Real.pi / 16) * f t ^ 2 := by
        have h1 : (1 / 2 : ℝ) * (f t * (√2 / 2)) ^ 2 +
            (1 / 2 : ℝ) * (f t * (√2 / 2)) * (f t * (√2 / 2 * (3 * Real.pi / 4 - 1))) =
            (3 * Real.pi / 8) * f t ^ 2 * (√2 / 2) ^ 2 := by ring
        rw [h1, hsq2]; ring
      dsimp only [v] at huniq
      linarith
    have hft_pos : 0 < f t := Real.exp_pos _
    have hV_le : l2Lyapunov (fun x ↦ u x t) ≤ (1 / 2 : ℝ) * f t ^ 2 := by
      rw [show l2Lyapunov (fun x ↦ u x t) = f t ^ 2 * l2Lyapunov witnessMode from
        l2Lyapunov_const_mul (f t) witnessMode]
      nlinarith [l2Lyapunov_witnessMode_le, sq_nonneg (f t)]
    have hφ_nonneg : 0 ≤ crdDriftFunctional (1 / 2) R (fun x ↦ u x t) := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith [sq_pos_of_pos hft_pos]
    rw [counterFeedbackPos_def, counterB_def, counterC_def, abs_of_nonneg hφ_nonneg]
    have hdisc : (-(1 / 2 : ℝ) * deriv (fun x ↦ u x t) 0) ^ 2 +
        2 * (α (l2Lyapunov (fun x ↦ u x t)) + crdDriftFunctional (1 / 2) R (fun x ↦ u x t)) =
        (v t + (1 / 2 : ℝ) * deriv (fun x ↦ u x t) 0) ^ 2 := by
      dsimp only [α]
      nlinarith [huniq]
    have hpos_sum : 0 ≤ v t + (1 / 2 : ℝ) * deriv (fun x ↦ u x t) 0 := by
      rw [hux 0 t, deriv_witnessMode_zero]
      dsimp only [v]
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have h2 : (0 : ℝ) < √2 := by positivity
      nlinarith [mul_pos hft_pos h2]
    rw [hdisc, Real.sqrt_sq hpos_sum]
    ring
  refine ⟨by norm_num, continuous_const.mul continuous_id, by ring,
    ODE.isClassK_mul_left (by norm_num), hsol, hfb, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · change 0 < l2Lyapunov (fun x ↦ u x t) ∧ 0 < v t
    refine ⟨?_, mul_pos (Real.exp_pos _) (by positivity)⟩
    rw [show l2Lyapunov (fun x ↦ u x t) = f t ^ 2 * l2Lyapunov witnessMode from
      l2Lyapunov_const_mul (f t) witnessMode]
    exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) l2Lyapunov_witnessMode_pos
  · change l2Lyapunov (fun x ↦ u x t) ≤ l2Lyapunov (fun x ↦ u x 0) * Real.exp (-(1 / 2) * t)
    rw [show l2Lyapunov (fun x ↦ u x t) = f t ^ 2 * l2Lyapunov witnessMode from
      l2Lyapunov_const_mul (f t) witnessMode,
      show l2Lyapunov (fun x ↦ u x 0) = f 0 ^ 2 * l2Lyapunov witnessMode from
      l2Lyapunov_const_mul (f 0) witnessMode]
    have hexp_eq : f t ^ 2 = Real.exp (-(1 / 2) * t) := by
      dsimp only [f]
      rw [sq, ← Real.exp_add]
      congr 1; ring
    have hf0 : f 0 = 1 := by simp [f]
    rw [hexp_eq, hf0]
    linarith

end Papers.arxiv_2403_18071
