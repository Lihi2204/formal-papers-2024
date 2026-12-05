module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutthikiat Sungkeetanon, Joseph S.
   Gaglione, Robert L. Chapman, Tyler M. Kelly, Howard A. Cushman, Blakeley H. Odom, Bryan
   MacGavin, Gafar A. Elamin, Nathan J. Washuta, Jonathan E. Crosmer, Adam C. DeVoria, John W.
   Sanders, "Unconditionally stable symplectic integrators for the Navier-Stokes equations and
   other dissipative systems", arXiv:2411.13569, https://arxiv.org/abs/2411.13569v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Linear Drag Test Problem and Unconditional Stability of MacKay Dissipative Integrators

Formalization of the one-dimensional linear drag stability analysis for MacKay-type discrete
variational integrators applied to the second-order least-squares Lagrangian, proved under
standard Lean axioms.

## Main declarations
- Linear drag problem: `linearDragExact`, `hasDerivAt_linearDragExact`, `linearDragLagrangian`,
  `linearDragDiscreteLagrangian`, `linearDrag_scalarDiscreteMomentumMinus`,
  `linearDrag_scalarDiscreteMomentumPlus`, `linearDrag_momentum_both_zero_imp_step_zero`.
- Conventional MacKay symplectic map instability: `linearDragConventionalMatrix`,
  `linearDragConventionalMatrix_symplectic`, `linearDragConventionalMatrix_trace`,
  `linearDragConventionalMatrix_exists_unstable_eigenvector`.
- Explicit quadratic-corrected Euler, Method I ($p_{n+1} = 0$), Method II ($p_{n+1} - p_n = 0$),
  comparison with implicit Euler and RK4, and general momentum constraints:
  `linearDragExplicitFactor`, `linearDragMethod1Factor`, `linearDragMethod1Step`,
  `linearDragMethod1Factor_pos_and_lt_one`, `tendsto_linearDragMethod1_err`,
  `tendsto_linearDragMethod1Step_atTop`, `linearDragMethod1Factor_sub_exact_bound`,
  `linearDragMethod2Factor`, `linearDragMethod2Step`, `abs_linearDragMethod2Factor_lt_one`,
  `tendsto_linearDragMethod2_err`, `tendsto_linearDragMethod2Step_atTop`,
  `linearDragMethod2Factor_sub_exact_bound`, `linearDragImplicitEulerFactor`,
  `linearDragRK4Factor`, `linearDragRK4Factor_unstable_of_three_le`,
  `linearDragLinearConstraintFactor`, `abs_linearDragLinearConstraintFactor_lt_one`,
  `IsHomogeneousConstraint`, `linearDrag_homogeneousConstraint_scale`.

## Source correspondence
- `Sandersetal2024arXiv.tex` (`\label{sec:stability}`, eqs. 16–29):
  `\label{eq:test}`,
  `\label{eq:pnewMacKaytest}`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2411_13569

@[expose] noncomputable section

open Filter Topology

/-! ### 1. Linear Drag Problem and MacKay Discrete Momenta -/

/-- Exact solution $v(t) = e^{-t}$ to the normalized linear drag initial-value problem
$\dot{v} = -v$, $v(0) = 1$. -/
def linearDragExact (t : ℝ) : ℝ := Real.exp (-t)

lemma linearDragExact_def (t : ℝ) : linearDragExact t = Real.exp (-t) := rfl

@[simp, grind =]
lemma linearDragExact_zero : linearDragExact 0 = 1 := by
  simp [linearDragExact_def]

/-- `linearDragExact` satisfies $\dot{v}(t) = -v(t)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_linearDragExact (t : ℝ) :
    HasDerivAt linearDragExact (-linearDragExact t) t := by
  change HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-t)) t
  simpa using (hasDerivAt_id t).neg.exp

/-- Pointwise derivative `deriv linearDragExact t = -linearDragExact t`. -/
theorem deriv_linearDragExact (t : ℝ) :
    deriv linearDragExact t = -linearDragExact t :=
  (hasDerivAt_linearDragExact t).deriv

/-- Second-order least-squares Lagrangian $L(v, w) = \frac{1}{2} w^2 + v w + \frac{1}{2} v^2$
associated with the linear drag residual $\mathcal{R} = \dot{v} + v$. -/
def linearDragLagrangian (v w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * w ^ 2 + v * w + (1 / 2 : ℝ) * v ^ 2

lemma linearDragLagrangian_def (v w : ℝ) :
    linearDragLagrangian v w = (1 / 2 : ℝ) * w ^ 2 + v * w + (1 / 2 : ℝ) * v ^ 2 := rfl

/-- The linear drag least-squares Lagrangian equals half the squared residual
$\frac{1}{2}(w + v)^2$. -/
theorem linearDragLagrangian_eq_half_sq (v w : ℝ) :
    linearDragLagrangian v w = (1 / 2 : ℝ) * (w + v) ^ 2 := by
  rw [linearDragLagrangian_def]
  ring

/-- MacKay trapezoidal-forward-difference discrete Lagrangian $L_h(v_0, v_1)$ with constant step
size $h$ for the linear drag second-order Lagrangian. -/
def linearDragDiscreteLagrangian (h v₀ v₁ : ℝ) : ℝ :=
  (h / 2) * linearDragLagrangian v₀ ((v₁ - v₀) / h) +
    (h / 2) * linearDragLagrangian v₁ ((v₁ - v₀) / h)

lemma linearDragDiscreteLagrangian_def (h v₀ v₁ : ℝ) :
    linearDragDiscreteLagrangian h v₀ v₁ =
      (h / 2) * linearDragLagrangian v₀ ((v₁ - v₀) / h) +
        (h / 2) * linearDragLagrangian v₁ ((v₁ - v₀) / h) := rfl

private lemma hasDerivAt_linearDragDiscreteLagrangian_left {h : ℝ} (hh : h ≠ 0) (v₀ v₁ : ℝ) :
    HasDerivAt (fun x ↦ linearDragDiscreteLagrangian h x v₁)
      (-((1 / h) * v₁ - (1 / h - 1 + h / 2) * v₀)) v₀ := by
  have hd : HasDerivAt (fun x ↦ (v₁ - x) / h) (-1 / h) v₀ := by
    simpa [neg_div] using ((hasDerivAt_id v₀).const_sub v₁).div_const h
  have h1 : HasDerivAt (fun x ↦ linearDragLagrangian x ((v₁ - x) / h))
      ((1 / 2 : ℝ) * (2 * ((v₁ - v₀) / h) * (-1 / h)) +
        ((1 * ((v₁ - v₀) / h) + v₀ * (-1 / h)) +
        (1 / 2 : ℝ) * (2 * v₀))) v₀ := by
    simpa [linearDragLagrangian_def, add_assoc] using
      ((hd.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add
        (((hasDerivAt_id v₀).fun_mul hd).fun_add
          (((hasDerivAt_id v₀).fun_pow 2).const_mul (1 / 2 : ℝ)))
  have h2 : HasDerivAt (fun x ↦ linearDragLagrangian v₁ ((v₁ - x) / h))
      ((1 / 2 : ℝ) * (2 * ((v₁ - v₀) / h) * (-1 / h)) + (v₁ * (-1 / h) + 0)) v₀ := by
    simpa [linearDragLagrangian_def, add_assoc] using
      ((hd.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add
        ((hd.const_mul v₁).fun_add (hasDerivAt_const v₀ ((1 / 2 : ℝ) * v₁ ^ 2)))
  refine HasDerivAt.congr_deriv ((h1.const_mul (h / 2)).fun_add (h2.const_mul (h / 2))) ?_
  field_simp [hh]
  ring

private lemma hasDerivAt_linearDragDiscreteLagrangian_right {h : ℝ} (hh : h ≠ 0) (v₀ v₁ : ℝ) :
    HasDerivAt (fun y ↦ linearDragDiscreteLagrangian h v₀ y)
      ((1 / h + 1 + h / 2) * v₁ - (1 / h) * v₀) v₁ := by
  have hd : HasDerivAt (fun y ↦ (y - v₀) / h) (1 / h) v₁ := by
    simpa using ((hasDerivAt_id v₁).sub_const v₀).div_const h
  have h1 : HasDerivAt (fun y ↦ linearDragLagrangian v₀ ((y - v₀) / h))
      ((1 / 2 : ℝ) * (2 * ((v₁ - v₀) / h) * (1 / h)) + (v₀ * (1 / h) + 0)) v₁ := by
    simpa [linearDragLagrangian_def, add_assoc] using
      ((hd.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add
        ((hd.const_mul v₀).fun_add (hasDerivAt_const v₁ ((1 / 2 : ℝ) * v₀ ^ 2)))
  have h2 : HasDerivAt (fun y ↦ linearDragLagrangian y ((y - v₀) / h))
      ((1 / 2 : ℝ) * (2 * ((v₁ - v₀) / h) * (1 / h)) +
        ((1 * ((v₁ - v₀) / h) + v₁ * (1 / h)) +
        (1 / 2 : ℝ) * (2 * v₁))) v₁ := by
    simpa [linearDragLagrangian_def, add_assoc] using
      ((hd.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add
        (((hasDerivAt_id v₁).fun_mul hd).fun_add
          (((hasDerivAt_id v₁).fun_pow 2).const_mul (1 / 2 : ℝ)))
  refine HasDerivAt.congr_deriv ((h1.const_mul (h / 2)).fun_add (h2.const_mul (h / 2))) ?_
  field_simp [hh]
  ring

/-- Closed-form left discrete momentum $p_n = -\partial_{v_n} L_h(v_n, v_{n+1})$ for linear drag
with step size $h \neq 0$. -/
theorem linearDrag_scalarDiscreteMomentumMinus {h : ℝ} (hh : h ≠ 0) (v₀ v₁ : ℝ) :
    VariationalIntegrator.scalarDiscreteMomentumMinus (linearDragDiscreteLagrangian h) v₀ v₁ =
      (1 / h) * v₁ - (1 / h - 1 + h / 2) * v₀ := by
  rw [VariationalIntegrator.scalarDiscreteMomentumMinus_def,
    (hasDerivAt_linearDragDiscreteLagrangian_left hh v₀ v₁).deriv, neg_neg]

/-- Closed-form right discrete momentum $p_{n+1} = +\partial_{v_{n+1}} L_h(v_n, v_{n+1})$ for
linear drag with step size $h \neq 0$. -/
theorem linearDrag_scalarDiscreteMomentumPlus {h : ℝ} (hh : h ≠ 0) (v₀ v₁ : ℝ) :
    VariationalIntegrator.scalarDiscreteMomentumPlus (linearDragDiscreteLagrangian h) v₀ v₁ =
      (1 / h + 1 + h / 2) * v₁ - (1 / h) * v₀ := by
  rw [VariationalIntegrator.scalarDiscreteMomentumPlus_def,
    (hasDerivAt_linearDragDiscreteLagrangian_right hh v₀ v₁).deriv]

/-- For nonzero initial velocity $v_0 \neq 0$, simultaneous vanishing of both discrete momenta
$p_n = 0$ and $p_{n+1} = 0$ forces $h = 0$. -/
theorem linearDrag_momentum_both_zero_imp_step_zero {h v₀ v₁ : ℝ} (hv₀ : v₀ ≠ 0)
    (hm : VariationalIntegrator.scalarDiscreteMomentumMinus
      (linearDragDiscreteLagrangian h) v₀ v₁ = 0)
    (hp : VariationalIntegrator.scalarDiscreteMomentumPlus
      (linearDragDiscreteLagrangian h) v₀ v₁ = 0) : h = 0 := by
  by_contra hh
  rw [linearDrag_scalarDiscreteMomentumMinus hh] at hm
  rw [linearDrag_scalarDiscreteMomentumPlus hh] at hp
  have hm' : v₁ = (1 - h + h ^ 2 / 2) * v₀ := by
    have := congrArg (· * h) hm
    field_simp [hh] at this
    linarith
  have hp' : (1 + h + h ^ 2 / 2) * v₁ = v₀ := by
    have := congrArg (· * h) hp
    field_simp [hh] at this
    linarith
  rw [hm'] at hp'
  have hquartic : (h ^ 4 / 4) * v₀ = 0 := by linarith [show
    (1 + h + h ^ 2 / 2) * ((1 - h + h ^ 2 / 2) * v₀) - v₀ = (h ^ 4 / 4) * v₀ by ring]
  rcases mul_eq_zero.mp hquartic with h4 | hv
  · exact hh (eq_zero_of_pow_eq_zero (by linarith : h ^ 4 = 0))
  · exact hv₀ hv

/-! ### 2. Instability of the Conventional MacKay Symplectic Map -/

/-- Phase-space transition matrix of the conventional MacKay symplectic map
$(v_n, p_n) \mapsto (v_{n+1}, p_{n+1})$ for the linear drag Lagrangian. -/
def linearDragConventionalMatrix (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1 - h + h ^ 2 / 2
    | ⟨0, _⟩, ⟨1, _⟩ => h
    | ⟨1, _⟩, ⟨0, _⟩ => h ^ 3 / 4
    | ⟨1, _⟩, ⟨1, _⟩ => 1 + h + h ^ 2 / 2

@[simp, grind =]
lemma linearDragConventionalMatrix_apply_00 (h : ℝ) :
    linearDragConventionalMatrix h 0 0 = 1 - h + h ^ 2 / 2 := rfl

@[simp, grind =]
lemma linearDragConventionalMatrix_apply_01 (h : ℝ) :
    linearDragConventionalMatrix h 0 1 = h := rfl

@[simp, grind =]
lemma linearDragConventionalMatrix_apply_10 (h : ℝ) :
    linearDragConventionalMatrix h 1 0 = h ^ 3 / 4 := rfl

@[simp, grind =]
lemma linearDragConventionalMatrix_apply_11 (h : ℝ) :
    linearDragConventionalMatrix h 1 1 = 1 + h + h ^ 2 / 2 := rfl

/-- Solving $p_0 = p^-(v_0, v_1)$ for $v_1$ and evaluating $p_1 = p^+(v_0, v_1)$ reproduces the
linear action of `linearDragConventionalMatrix h` on $(v_0, p_0)$. -/
theorem linearDragConventionalMatrix_step {h : ℝ} (hh : h ≠ 0) (v₀ v₁ p₀ p₁ : ℝ)
    (hp₀ : p₀ = VariationalIntegrator.scalarDiscreteMomentumMinus
      (linearDragDiscreteLagrangian h) v₀ v₁)
    (hp₁ : p₁ = VariationalIntegrator.scalarDiscreteMomentumPlus
      (linearDragDiscreteLagrangian h) v₀ v₁) :
    (v₁, p₁) = VariationalIntegrator.matrixToProdCLM (linearDragConventionalMatrix h) (v₀, p₀) := by
  rw [linearDrag_scalarDiscreteMomentumMinus hh] at hp₀
  rw [linearDrag_scalarDiscreteMomentumPlus hh] at hp₁
  have hv₁ : v₁ = (1 - h + h ^ 2 / 2) * v₀ + h * p₀ := by
    have := congrArg (· * h) hp₀
    field_simp [hh] at this
    linarith
  have hp₁' : p₁ = (h ^ 3 / 4) * v₀ + (1 + h + h ^ 2 / 2) * p₀ := by
    have hmul := congrArg (· * h) hp₁
    field_simp [hh] at hmul
    rw [hv₁] at hmul
    linarith [show (1 + h + h ^ 2 / 2) * ((1 - h + h ^ 2 / 2) * v₀ + h * p₀) - v₀ =
      h * ((h ^ 3 / 4) * v₀ + (1 + h + h ^ 2 / 2) * p₀) by ring,
      show p₁ * h * 2 - ((1 + h) * 2 + h ^ 2) * ((1 - h + h ^ 2 / 2) * v₀ + h * p₀) + 2 * v₀ =
        2 * (p₁ * h - ((1 + h + h ^ 2 / 2) * ((1 - h + h ^ 2 / 2) * v₀ + h * p₀) - v₀)) by ring,
      mul_right_cancel₀ hh (show p₁ * h = ((h ^ 3 / 4) * v₀ + (1 + h + h ^ 2 / 2) * p₀) * h by
        linarith)]
  exact Prod.ext hv₁ hp₁'

/-- The conventional MacKay transition matrix has unit determinant and is symplectic for every
step size $h \in \mathbb{R}$. -/
theorem linearDragConventionalMatrix_symplectic (h : ℝ) :
    (linearDragConventionalMatrix h).det = 1 ∧
      SeparableSplitting.IsSymplecticLinear
        (VariationalIntegrator.matrixToProdCLM (linearDragConventionalMatrix h)) := by
  have hdet : (linearDragConventionalMatrix h).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [linearDragConventionalMatrix_apply_00, linearDragConventionalMatrix_apply_01,
      linearDragConventionalMatrix_apply_10, linearDragConventionalMatrix_apply_11]
    ring
  exact ⟨hdet, (VariationalIntegrator.isSymplecticLinear_matrixToProdCLM_iff _).mpr hdet⟩

/-- The trace of `linearDragConventionalMatrix h` equals $2 + h^2$, which strictly exceeds $2$
whenever $h \neq 0$. -/
theorem linearDragConventionalMatrix_trace (h : ℝ) :
    (linearDragConventionalMatrix h).trace = 2 + h ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two,
    linearDragConventionalMatrix_apply_00, linearDragConventionalMatrix_apply_11]
  ring

/-- For every nonzero step size $h \neq 0$, the conventional MacKay transition map admits a
nonzero real eigenvector $w$ with eigenvalue $\lambda > 1$, so iterating $(v_0, p_0) = w$ diverges
exponentially as $\lambda^n \|w\| \to \infty$. -/
theorem linearDragConventionalMatrix_exists_unstable_eigenvector {h : ℝ} (hh : h ≠ 0) :
    ∃ (lam : ℝ) (w : ℝ × ℝ), 1 < lam ∧ w ≠ 0 ∧
      (∀ n : ℕ,
        ((VariationalIntegrator.matrixToProdCLM (linearDragConventionalMatrix h))^[n]) w =
          lam ^ n • w) ∧
      Tendsto (fun n : ℕ ↦
        ‖((VariationalIntegrator.matrixToProdCLM (linearDragConventionalMatrix h))^[n]) w‖)
        atTop atTop := by
  let disc : ℝ := h ^ 2 * (4 + h ^ 2)
  have hdisc_pos : 0 < disc := mul_pos (sq_pos_of_ne_zero hh) (by positivity)
  let lam : ℝ := (2 + h ^ 2 + Real.sqrt disc) / 2
  have hlam_gt : 1 < lam := by
    have hsq : 0 < Real.sqrt disc := Real.sqrt_pos.mpr hdisc_pos
    have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
    dsimp [lam]
    linarith
  have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc_pos.le
  have hlam_quad : lam ^ 2 = (2 + h ^ 2) * lam - 1 := by
    dsimp [lam]
    nlinarith [show disc = h ^ 2 * (4 + h ^ 2) by rfl]
  let w : ℝ × ℝ := (h, lam - (1 - h + h ^ 2 / 2))
  have hw_ne : w ≠ 0 := fun h0 ↦ hh (congrArg Prod.fst h0)
  have heig : VariationalIntegrator.matrixToProdCLM (linearDragConventionalMatrix h) w =
      lam • w := by
    refine Prod.ext ?_ ?_
    · simp only [VariationalIntegrator.matrixToProdCLM_apply_fst,
        linearDragConventionalMatrix_apply_00, linearDragConventionalMatrix_apply_01,
        Prod.smul_fst, smul_eq_mul, w]
      ring
    · simp only [VariationalIntegrator.matrixToProdCLM_apply_snd,
        linearDragConventionalMatrix_apply_10, linearDragConventionalMatrix_apply_11,
        Prod.smul_snd, smul_eq_mul, w]
      linear_combination (1 : ℝ) * hlam_quad + (-1 / 2 : ℝ) * hsq
  have hiter : ∀ n : ℕ,
      ((VariationalIntegrator.matrixToProdCLM (linearDragConventionalMatrix h))^[n]) w =
        lam ^ n • w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, heig, smul_smul, pow_succ', mul_comm]
  refine ⟨lam, w, hlam_gt, hw_ne, hiter, ?_⟩
  have hnorm : (fun n : ℕ ↦
      ‖((VariationalIntegrator.matrixToProdCLM (linearDragConventionalMatrix h))^[n]) w‖) =
      fun n : ℕ ↦ lam ^ n * ‖w‖ := by
    funext n
    rw [hiter n, norm_smul, Real.norm_of_nonneg (pow_nonneg (by linarith) n)]
  rw [hnorm]
  exact (tendsto_pow_atTop_atTop_of_one_lt hlam_gt).atTop_mul_const (norm_pos_iff.mpr hw_ne)

/-! ### 3. Explicit Quadratic-Corrected Euler, Method I, Method II, and Baselines -/

/-- Amplification factor $1 - h + \frac{1}{2} h^2$ obtained by setting $p_n = 0$ (explicit Euler
with quadratic correction). -/
def linearDragExplicitFactor (h : ℝ) : ℝ :=
  1 - h + (1 / 2 : ℝ) * h ^ 2

lemma linearDragExplicitFactor_def (h : ℝ) :
    linearDragExplicitFactor h = 1 - h + (1 / 2 : ℝ) * h ^ 2 := rfl

/-- Setting $p_n = 0$ yields $v_{n+1} = (1 - h + \frac{1}{2} h^2) v_n$ for $h \neq 0$. -/
theorem linearDrag_momentumMinus_eq_zero_iff {h v₀ v₁ : ℝ} (hh : h ≠ 0) :
    VariationalIntegrator.scalarDiscreteMomentumMinus (linearDragDiscreteLagrangian h) v₀ v₁ = 0 ↔
      v₁ = linearDragExplicitFactor h * v₀ := by
  rw [linearDrag_scalarDiscreteMomentumMinus hh, linearDragExplicitFactor_def]
  constructor
  · intro hm
    have := congrArg (· * h) hm
    field_simp [hh] at this
    linarith
  · intro hv
    rw [hv]
    field_simp [hh]
    ring

/-- Conditional stability of the $p_n = 0$ update: stable for $0 < h < 2$ and unstable for
$h > 2$. -/
theorem linearDragExplicitFactor_stability :
    (∀ {h : ℝ}, 0 < h → h < 2 →
      0 < linearDragExplicitFactor h ∧ linearDragExplicitFactor h < 1) ∧
    (∀ {h : ℝ}, 2 < h → 1 < linearDragExplicitFactor h) := by
  refine ⟨fun {h} hh0 hh2 ↦ ⟨?_, ?_⟩, fun {h} hh2 ↦ ?_⟩
  · rw [linearDragExplicitFactor_def]
    nlinarith [sq_nonneg (h - 1)]
  · rw [linearDragExplicitFactor_def]
    nlinarith
  · rw [linearDragExplicitFactor_def]
    nlinarith

/-- Amplification factor $(1 + h + \frac{1}{2} h^2)^{-1}$ for Method I ($p_{n+1} = 0$). -/
def linearDragMethod1Factor (h : ℝ) : ℝ :=
  1 / (1 + h + (1 / 2 : ℝ) * h ^ 2)

lemma linearDragMethod1Factor_def (h : ℝ) :
    linearDragMethod1Factor h = 1 / (1 + h + (1 / 2 : ℝ) * h ^ 2) := rfl

/-- Single time step of Method I ($p_{n+1} = 0$) for linear drag. -/
def linearDragMethod1Step (h v : ℝ) : ℝ :=
  linearDragMethod1Factor h * v

lemma linearDragMethod1Step_def (h v : ℝ) :
    linearDragMethod1Step h v = linearDragMethod1Factor h * v := rfl

private lemma one_add_h_add_half_sq_pos {h : ℝ} (hh : 0 ≤ h) :
    0 < 1 + h + (1 / 2 : ℝ) * h ^ 2 := by
  nlinarith [sq_nonneg h]

/-- Setting $p_{n+1} = 0$ is equivalent to the Method I update
$v_{n+1} = (1 + h + \frac{1}{2} h^2)^{-1} v_n$ for every $h > 0$. -/
theorem linearDrag_momentumPlus_eq_zero_iff {h v₀ v₁ : ℝ} (hh : 0 < h) :
    VariationalIntegrator.scalarDiscreteMomentumPlus (linearDragDiscreteLagrangian h) v₀ v₁ = 0 ↔
      v₁ = linearDragMethod1Step h v₀ := by
  have hden : 0 < 1 + h + (1 / 2 : ℝ) * h ^ 2 := one_add_h_add_half_sq_pos hh.le
  rw [linearDrag_scalarDiscreteMomentumPlus hh.ne', linearDragMethod1Step_def,
    linearDragMethod1Factor_def]
  constructor
  · intro hp
    have := congrArg (· * h) hp
    field_simp [hh.ne'] at this
    rw [one_div_mul_eq_div, eq_div_iff hden.ne']
    linarith
  · intro hv
    rw [hv, one_div_mul_eq_div]
    field_simp [hh.ne', hden.ne']
    ring

/-- Unconditional stability of Method I: $0 < (1 + h + \frac{1}{2} h^2)^{-1} < 1$ for all
$h > 0$. -/
theorem linearDragMethod1Factor_pos_and_lt_one {h : ℝ} (hh : 0 < h) :
    0 < linearDragMethod1Factor h ∧ linearDragMethod1Factor h < 1 := by
  have hden : 0 < 1 + h + (1 / 2 : ℝ) * h ^ 2 := one_add_h_add_half_sq_pos hh.le
  rw [linearDragMethod1Factor_def]
  refine ⟨one_div_pos.mpr hden, (div_lt_one hden).mpr ?_⟩
  nlinarith [sq_nonneg h]

/-- Strict single-step contraction of Method I for all $h > 0$ and $v \neq 0$. -/
theorem abs_linearDragMethod1Step_lt {h v : ℝ} (hh : 0 < h) (hv : v ≠ 0) :
    |linearDragMethod1Step h v| < |v| := by
  obtain ⟨hpos, hlt⟩ := linearDragMethod1Factor_pos_and_lt_one hh
  rw [linearDragMethod1Step_def, abs_mul, abs_of_pos hpos]
  exact mul_lt_of_lt_one_left (abs_pos.mpr hv) hlt

/-- Exact $n$-step iterate of Method I on linear drag. -/
theorem linearDragMethod1Step_iterate (h v : ℝ) (n : ℕ) :
    (linearDragMethod1Step h)^[n] v = (linearDragMethod1Factor h) ^ n * v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, linearDragMethod1Step_def, pow_succ', mul_assoc]

private lemma tendsto_linearDragExact_mul_atTop {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ linearDragExact ((n : ℝ) * h)) atTop (nhds 0) := by
  have hrew : (fun n : ℕ ↦ linearDragExact ((n : ℝ) * h)) = fun n : ℕ ↦ (Real.exp (-h)) ^ n := by
    funext n
    rw [linearDragExact_def, ← Real.exp_nat_mul]
    ring_nf
  rw [hrew]
  refine tendsto_pow_atTop_nhds_zero_of_abs_lt_one ?_
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- Asymptotic error decay: for every $h > 0$, the error $|v_n - e^{-nh}|$ of Method I converges
to $0$ as $n \to \infty$. -/
theorem tendsto_linearDragMethod1_err {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ |(linearDragMethod1Factor h) ^ n - linearDragExact ((n : ℝ) * h)|)
      atTop (nhds 0) := by
  obtain ⟨hpos, hlt⟩ := linearDragMethod1Factor_pos_and_lt_one hh
  have hr : Tendsto (fun n : ℕ ↦ (linearDragMethod1Factor h) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hpos])
  simpa using (hr.sub (tendsto_linearDragExact_mul_atTop hh)).abs

/-- Large-step steady-state limit: as $h \to \infty$, Method I sends every state $v$ to the exact
steady-state limit $0$. -/
theorem tendsto_linearDragMethod1Step_atTop (v : ℝ) :
    Tendsto (fun h : ℝ ↦ linearDragMethod1Step h v) atTop (nhds 0) := by
  have hf : Tendsto linearDragMethod1Factor atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero (𝕜 := ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
      exact (linearDragMethod1Factor_pos_and_lt_one (by linarith)).1.le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
      rw [linearDragMethod1Factor_def, one_div]
      exact inv_anti₀ (by linarith) (by nlinarith [sq_nonneg h])
  simpa [linearDragMethod1Step_def] using hf.mul_const v

private lemma exp_pos_bounds {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    1 + h + (1 / 2 : ℝ) * h ^ 2 ≤ Real.exp h ∧
      Real.exp h ≤ 1 + h + (1 / 2 : ℝ) * h ^ 2 + h ^ 3 := by
  refine ⟨?_, ?_⟩
  · have hsum := Real.sum_le_exp_of_nonneg hh0 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    nlinarith [pow_nonneg hh0 3]
  · have hb := Real.exp_bound (x := h) (n := 3) (by rwa [abs_of_nonneg hh0])
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    rw [abs_of_nonneg hh0, abs_le] at hb
    nlinarith [pow_nonneg hh0 3]

/-- Second-order local truncation accuracy of Method I: for $0 \le h \le 1$,
$|(1 + h + \frac{1}{2} h^2)^{-1} - e^{-h}| \le h^3$. -/
theorem linearDragMethod1Factor_sub_exact_bound {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    |linearDragMethod1Factor h - linearDragExact h| ≤ h ^ 3 := by
  obtain ⟨hlo, hhi⟩ := exp_pos_bounds hh0 hh1
  have hden1 : 0 < 1 + h + (1 / 2 : ℝ) * h ^ 2 := one_add_h_add_half_sq_pos hh0
  have hden2 : 0 < 1 + h + (1 / 2 : ℝ) * h ^ 2 + h ^ 3 := by positivity
  rw [linearDragMethod1Factor_def, linearDragExact_def, Real.exp_neg, abs_le]
  have hupper : 1 / (1 + h + (1 / 2 : ℝ) * h ^ 2) - (Real.exp h)⁻¹ ≤ h ^ 3 := by
    have hinv : (1 + h + (1 / 2 : ℝ) * h ^ 2 + h ^ 3)⁻¹ ≤ (Real.exp h)⁻¹ :=
      inv_anti₀ (by linarith) hhi
    have hdiff : 1 / (1 + h + (1 / 2 : ℝ) * h ^ 2) -
        (1 + h + (1 / 2 : ℝ) * h ^ 2 + h ^ 3)⁻¹ ≤ h ^ 3 := by
      rw [one_div, inv_sub_inv hden1.ne' hden2.ne', div_le_iff₀ (mul_pos hden1 hden2)]
      have hprod1 :
          1 ≤ (1 + h + (1 / 2 : ℝ) * h ^ 2) * (1 + h + (1 / 2 : ℝ) * h ^ 2 + h ^ 3) := by
        nlinarith [pow_nonneg hh0 3]
      nlinarith [pow_nonneg hh0 3]
    linarith
  have hlower : -h ^ 3 ≤ 1 / (1 + h + (1 / 2 : ℝ) * h ^ 2) - (Real.exp h)⁻¹ := by
    have hinv : (Real.exp h)⁻¹ ≤ (1 + h + (1 / 2 : ℝ) * h ^ 2)⁻¹ := inv_anti₀ hden1 hlo
    rw [one_div]
    nlinarith [pow_nonneg hh0 3]
  exact ⟨hlower, hupper⟩

/-- Amplification factor $(1 - \frac{h}{2}) / (1 + \frac{h}{2})$ for Method II
($p_{n+1} - p_n = 0$). -/
def linearDragMethod2Factor (h : ℝ) : ℝ :=
  (1 - h / 2) / (1 + h / 2)

lemma linearDragMethod2Factor_def (h : ℝ) :
    linearDragMethod2Factor h = (1 - h / 2) / (1 + h / 2) := rfl

/-- Single time step of Method II ($p_{n+1} - p_n = 0$) for linear drag. -/
def linearDragMethod2Step (h v : ℝ) : ℝ :=
  linearDragMethod2Factor h * v

lemma linearDragMethod2Step_def (h v : ℝ) :
    linearDragMethod2Step h v = linearDragMethod2Factor h * v := rfl

/-- Exact discrete momentum increment $p_{n+1} - p_n = (1 + \frac{h}{2}) v_{n+1} -
(1 - \frac{h}{2}) v_n$ for linear drag with $h \neq 0$. -/
theorem linearDrag_momentum_diff {h v₀ v₁ : ℝ} (hh : h ≠ 0) :
    VariationalIntegrator.scalarDiscreteMomentumPlus (linearDragDiscreteLagrangian h) v₀ v₁ -
      VariationalIntegrator.scalarDiscreteMomentumMinus (linearDragDiscreteLagrangian h) v₀ v₁ =
      (1 + h / 2) * v₁ - (1 - h / 2) * v₀ := by
  rw [linearDrag_scalarDiscreteMomentumPlus hh, linearDrag_scalarDiscreteMomentumMinus hh]
  ring

/-- Momentum conservation $p_{n+1} - p_n = 0$ is equivalent to the Method II update
$v_{n+1} = \frac{1 - h/2}{1 + h/2} v_n$ for every $h > 0$. -/
theorem linearDrag_momentum_diff_eq_zero_iff {h v₀ v₁ : ℝ} (hh : 0 < h) :
    VariationalIntegrator.scalarDiscreteMomentumPlus (linearDragDiscreteLagrangian h) v₀ v₁ -
      VariationalIntegrator.scalarDiscreteMomentumMinus (linearDragDiscreteLagrangian h) v₀ v₁ =
        0 ↔ v₁ = linearDragMethod2Step h v₀ := by
  have hden : 0 < 1 + h / 2 := by linarith
  rw [linearDrag_momentum_diff hh.ne', linearDragMethod2Step_def, linearDragMethod2Factor_def]
  constructor
  · intro hd
    rw [div_mul_eq_mul_div, eq_div_iff hden.ne']
    linarith
  · intro hv
    rw [hv, div_mul_eq_mul_div]
    field_simp [hden.ne']
    linarith

/-- Unconditional stability of Method II: $|(1 - h/2) / (1 + h/2)| < 1$ for all $h > 0$. -/
theorem abs_linearDragMethod2Factor_lt_one {h : ℝ} (hh : 0 < h) :
    |linearDragMethod2Factor h| < 1 := by
  have hden : 0 < 1 + h / 2 := by linarith
  rw [linearDragMethod2Factor_def, abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  constructor <;> linarith

/-- Strict single-step contraction of Method II for all $h > 0$ and $v \neq 0$. -/
theorem abs_linearDragMethod2Step_lt {h v : ℝ} (hh : 0 < h) (hv : v ≠ 0) :
    |linearDragMethod2Step h v| < |v| := by
  rw [linearDragMethod2Step_def, abs_mul]
  exact mul_lt_of_lt_one_left (abs_pos.mpr hv) (abs_linearDragMethod2Factor_lt_one hh)

/-- Exact $n$-step iterate of Method II on linear drag. -/
theorem linearDragMethod2Step_iterate (h v : ℝ) (n : ℕ) :
    (linearDragMethod2Step h)^[n] v = (linearDragMethod2Factor h) ^ n * v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, linearDragMethod2Step_def, pow_succ', mul_assoc]

/-- Asymptotic error decay: for every $h > 0$, the error $|v_n - e^{-nh}|$ of Method II converges
to $0$ as $n \to \infty$. -/
theorem tendsto_linearDragMethod2_err {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ |(linearDragMethod2Factor h) ^ n - linearDragExact ((n : ℝ) * h)|)
      atTop (nhds 0) := by
  have hr : Tendsto (fun n : ℕ ↦ (linearDragMethod2Factor h) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_linearDragMethod2Factor_lt_one hh)
  simpa using (hr.sub (tendsto_linearDragExact_mul_atTop hh)).abs

/-- Large-step oscillation limit: as $h \to \infty$, Method II approaches $v_{n+1} = -v_n$,
exhibiting period-2 oscillation about $0$. -/
theorem tendsto_linearDragMethod2Step_atTop (v : ℝ) :
    Tendsto (fun h : ℝ ↦ linearDragMethod2Step h v) atTop (nhds (-v)) := by
  have hf : Tendsto linearDragMethod2Factor atTop (nhds (-1)) := by
    have hdiff : Tendsto (fun h : ℝ ↦ linearDragMethod2Factor h + 1) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (4 : ℝ)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
        have hden : 0 < 1 + h / 2 := by linarith
        rw [linearDragMethod2Factor_def]
        have heq : (1 - h / 2) / (1 + h / 2) + 1 = 2 / (1 + h / 2) := by
          field_simp [hden.ne']
          ring
        rw [heq]
        positivity
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
        have hden : 0 < 1 + h / 2 := by linarith
        rw [linearDragMethod2Factor_def]
        have heq : (1 - h / 2) / (1 + h / 2) + 1 = 4 * (h + 2)⁻¹ := by
          field_simp [hden.ne']
          ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by linarith)) (by norm_num)
    simpa using hdiff.sub_const (1 : ℝ)
  simpa [linearDragMethod2Step_def] using hf.mul_const v

/-- Second-order local truncation accuracy of Method II: for $0 \le h \le 1$,
$|(1 - h/2) / (1 + h/2) - e^{-h}| \le h^3$. -/
theorem linearDragMethod2Factor_sub_exact_bound {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    |linearDragMethod2Factor h - linearDragExact h| ≤ h ^ 3 := by
  obtain ⟨hlo, hhi⟩ := exp_pos_bounds hh0 hh1
  have hden : 0 < 1 + h / 2 := by linarith
  have hexp : 1 ≤ Real.exp h := Real.one_le_exp hh0
  have hprod : 1 ≤ (1 + h / 2) * Real.exp h := by nlinarith
  rw [linearDragMethod2Factor_def, linearDragExact_def, Real.exp_neg, abs_le]
  have hrewrite : (1 - h / 2) / (1 + h / 2) - (Real.exp h)⁻¹ =
      ((1 - h / 2) * Real.exp h - (1 + h / 2)) / ((1 + h / 2) * Real.exp h) := by
    field_simp [hden.ne', (Real.exp_pos h).ne']
  rw [hrewrite, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
  have h1m : 0 ≤ 1 - h / 2 := by linarith
  have hnum_hi : (1 - h / 2) * Real.exp h - (1 + h / 2) ≤ h ^ 3 := by
    nlinarith [pow_nonneg hh0 3, pow_nonneg hh0 4]
  have hnum_lo : -h ^ 3 ≤ (1 - h / 2) * Real.exp h - (1 + h / 2) := by
    nlinarith [pow_nonneg hh0 3]
  refine ⟨?_, ?_⟩
  · nlinarith [pow_nonneg hh0 3]
  · nlinarith [pow_nonneg hh0 3]

/-- Implicit Euler amplification factor $(1 + h)^{-1}$ for the linear drag test problem
$\dot{v} = -v$. -/
def linearDragImplicitEulerFactor (h : ℝ) : ℝ :=
  1 / (1 + h)

lemma linearDragImplicitEulerFactor_def (h : ℝ) :
    linearDragImplicitEulerFactor h = 1 / (1 + h) := rfl

/-- Explicit fourth-order Runge–Kutta (RK4) amplification factor
$1 - h + \frac{1}{2} h^2 - \frac{1}{6} h^3 + \frac{1}{24} h^4$ for $\dot{v} = -v$. -/
def linearDragRK4Factor (h : ℝ) : ℝ :=
  1 - h + (1 / 2 : ℝ) * h ^ 2 - (1 / 6 : ℝ) * h ^ 3 + (1 / 24 : ℝ) * h ^ 4

lemma linearDragRK4Factor_def (h : ℝ) :
    linearDragRK4Factor h =
      1 - h + (1 / 2 : ℝ) * h ^ 2 - (1 / 6 : ℝ) * h ^ 3 + (1 / 24 : ℝ) * h ^ 4 := rfl

/-- For large step sizes $h \ge 3$, RK4 becomes unstable ($R_{\mathrm{RK4}}(h) > 1$), whereas
Method I and Method II remain strictly contractive for every $h > 0$. -/
theorem linearDragRK4Factor_unstable_of_three_le {h : ℝ} (hh : 3 ≤ h) :
    1 < linearDragRK4Factor h := by
  rw [linearDragRK4Factor_def]
  have hpoly : (1 / 24 : ℝ) * h ^ 4 - (1 / 6 : ℝ) * h ^ 3 + (1 / 2 : ℝ) * h ^ 2 - h =
      h * ((h - 3) * (h ^ 2 - h + 9) + 3) / 24 := by ring
  have hterm : 0 < h * ((h - 3) * (h ^ 2 - h + 9) + 3) := by
    have hq : 15 ≤ h ^ 2 - h + 9 := by nlinarith
    have hp : 0 ≤ (h - 3) * (h ^ 2 - h + 9) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  linarith

/-! ### 4. General Linear and Homogeneous Momentum Constraints -/

/-- Closed-form amplification factor for the general linear momentum constraint
$\alpha p_n + \beta p_{n+1} = 0$. -/
def linearDragLinearConstraintFactor (α β h : ℝ) : ℝ :=
  (α + β - α * h + (1 / 2 : ℝ) * α * h ^ 2) /
    (α + β + β * h + (1 / 2 : ℝ) * β * h ^ 2)

lemma linearDragLinearConstraintFactor_def (α β h : ℝ) :
    linearDragLinearConstraintFactor α β h =
      (α + β - α * h + (1 / 2 : ℝ) * α * h ^ 2) /
        (α + β + β * h + (1 / 2 : ℝ) * β * h ^ 2) := rfl

/-- Specialization of `linearDragLinearConstraintFactor` to Method I $(\alpha, \beta) = (0, 1)$
and Method II $(\alpha, \beta) = (-1, 1)$. -/
theorem linearDragLinearConstraintFactor_specializations {h : ℝ} (hh : h ≠ 0) :
    linearDragLinearConstraintFactor 0 1 h = linearDragMethod1Factor h ∧
      linearDragLinearConstraintFactor (-1) 1 h = linearDragMethod2Factor h := by
  refine ⟨?_, ?_⟩
  · simp [linearDragLinearConstraintFactor_def, linearDragMethod1Factor_def]
  · rw [linearDragLinearConstraintFactor_def, linearDragMethod2Factor_def]
    have hfac : (-1 : ℝ) + 1 + 1 * h + (1 / 2 : ℝ) * 1 * h ^ 2 = h * (2 + h) / 2 := by ring
    have hnum : (-1 : ℝ) + 1 - (-1) * h + (1 / 2 : ℝ) * (-1) * h ^ 2 = h * (2 - h) / 2 := by ring
    rw [hnum, hfac]
    by_cases hden2 : 2 + h = 0
    · have hh2 : h = -2 := by linarith
      rw [hh2]
      norm_num
    · field_simp [hh, hden2]

/-- The linear momentum constraint $\alpha p_n + \beta p_{n+1} = 0$ is equivalent to
$v_{n+1} = R(\alpha, \beta, h) v_n$ whenever $h \neq 0$ and the denominator is nonzero. -/
theorem linearDrag_linearConstraint_iff {α β h v₀ v₁ : ℝ} (hh : h ≠ 0)
    (hden : α + β + β * h + (1 / 2 : ℝ) * β * h ^ 2 ≠ 0) :
    α * VariationalIntegrator.scalarDiscreteMomentumMinus
        (linearDragDiscreteLagrangian h) v₀ v₁ +
      β * VariationalIntegrator.scalarDiscreteMomentumPlus
        (linearDragDiscreteLagrangian h) v₀ v₁ = 0 ↔
      v₁ = linearDragLinearConstraintFactor α β h * v₀ := by
  rw [linearDrag_scalarDiscreteMomentumMinus hh, linearDrag_scalarDiscreteMomentumPlus hh,
    linearDragLinearConstraintFactor_def]
  have hclear :
      α * ((1 / h) * v₁ - (1 / h - 1 + h / 2) * v₀) +
        β * ((1 / h + 1 + h / 2) * v₁ - (1 / h) * v₀) =
      ((α + β + β * h + (1 / 2 : ℝ) * β * h ^ 2) * v₁ -
        (α + β - α * h + (1 / 2 : ℝ) * α * h ^ 2) * v₀) / h := by
    field_simp [hh]
    ring
  rw [hclear, div_eq_zero_iff, or_iff_left hh, sub_eq_zero]
  constructor
  · intro h1
    rw [div_mul_eq_mul_div, eq_div_iff hden]
    linarith
  · intro h2
    rw [h2, ← mul_assoc, mul_div_cancel₀ _ hden]

/-- Sufficient condition for unconditional stability of $\alpha p_n + \beta p_{n+1} = 0$:
whenever $0 < \beta$ and $\alpha^2 < \beta^2$, the amplification factor has magnitude strictly
less than $1$ for all $h > 0$. -/
theorem abs_linearDragLinearConstraintFactor_lt_one {α β h : ℝ} (hβ : 0 < β)
    (hαβ : α ^ 2 < β ^ 2) (hh : 0 < h) :
    |linearDragLinearConstraintFactor α β h| < 1 := by
  have habs : |α| < β := by
    nlinarith [abs_nonneg α, sq_abs α]
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hsum : 0 < α + β := by linarith
  have hdiff : 0 < β - α := by linarith
  have hden : 0 < α + β + β * h + (1 / 2 : ℝ) * β * h ^ 2 := by
    nlinarith [sq_pos_of_ne_zero hh.ne']
  rw [linearDragLinearConstraintFactor_def, abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  refine ⟨?_, ?_⟩
  · nlinarith [sq_pos_of_ne_zero hh.ne']
  · nlinarith [sq_pos_of_ne_zero hh.ne']

/-- Degree-$k$ positive/scalar homogeneity predicate $\mathscr{F}(c p_n, c p_{n+1}) =
c^k \mathscr{F}(p_n, p_{n+1})$ for general momentum constraints. -/
def IsHomogeneousConstraint (k : ℕ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ c p₀ p₁ : ℝ, F (c * p₀) (c * p₁) = c ^ k * F p₀ p₁

lemma isHomogeneousConstraint_def (k : ℕ) (F : ℝ → ℝ → ℝ) :
    IsHomogeneousConstraint k F = ∀ c p₀ p₁ : ℝ, F (c * p₀) (c * p₁) = c ^ k * F p₀ p₁ := rfl

/-- Scale invariance of degree-$k$ homogeneous momentum constraints: because discrete momenta
for linear drag are linear in $(v_0, v_1)$, any normalized step ratio $v_1 = r v_0$ solving
$\mathscr{F}(p^-(1, r), p^+(1, r)) = 0$ solves $\mathscr{F}(p^-(v_0, r v_0), p^+(v_0, r v_0)) = 0$
for every initial state $v_0 \in \mathbb{R}$. -/
theorem linearDrag_homogeneousConstraint_scale {k : ℕ} {F : ℝ → ℝ → ℝ}
    (hF : IsHomogeneousConstraint k F) {h : ℝ} (hh : h ≠ 0) (c v₀ v₁ : ℝ) :
    F (VariationalIntegrator.scalarDiscreteMomentumMinus
        (linearDragDiscreteLagrangian h) (c * v₀) (c * v₁))
      (VariationalIntegrator.scalarDiscreteMomentumPlus
        (linearDragDiscreteLagrangian h) (c * v₀) (c * v₁)) =
      c ^ k * F
        (VariationalIntegrator.scalarDiscreteMomentumMinus
          (linearDragDiscreteLagrangian h) v₀ v₁)
        (VariationalIntegrator.scalarDiscreteMomentumPlus
          (linearDragDiscreteLagrangian h) v₀ v₁) := by
  rw [linearDrag_scalarDiscreteMomentumMinus hh, linearDrag_scalarDiscreteMomentumPlus hh,
    linearDrag_scalarDiscreteMomentumMinus hh, linearDrag_scalarDiscreteMomentumPlus hh]
  have hm : (1 / h) * (c * v₁) - (1 / h - 1 + h / 2) * (c * v₀) =
      c * ((1 / h) * v₁ - (1 / h - 1 + h / 2) * v₀) := by ring
  have hp : (1 / h + 1 + h / 2) * (c * v₁) - (1 / h) * (c * v₀) =
      c * ((1 / h + 1 + h / 2) * v₁ - (1 / h) * v₀) := by ring
  rw [hm, hp, hF]

end

end Papers.arxiv_2411_13569
