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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear Quadratic Drag Dissipative Symplectic Integrators

Formalization of the one-dimensional nonlinear quadratic drag problem $\dot{v} = -v^2$,
$v(0) = 1$, its second-order least-squares Lagrangian $L(v, \dot{v}) = \frac{1}{2}\dot{v}^2 +
\dot{v}v^2 + \frac{1}{2}v^4$, and the existence, uniqueness, monotone decay, and asymptotic
convergence of Methods I ($p_{n+1} = 0$) and II ($p_{n+1} - p_n = 0$), proved under standard
Lean axioms.

## Main declarations
- Exact solution and Lagrangian: `quadDragExact`, `hasDerivAt_quadDragExact`,
  `deriv_quadDragExact`, `quadDragLagrangian`, `quadDragLagrangian_eq_half_sq`,
  `quadDragDiscreteLagrangian`.
- Discrete momenta and algebraic characterizations: `quadDrag_scalarDiscreteMomentumMinus`,
  `quadDrag_scalarDiscreteMomentumPlus`, `quadDragMethod1Poly`,
  `quadDrag_momentumPlus_eq_zero_iff`, `quadDrag_momentum_diff_factorization`.
- Stability and asymptotic error convergence: `quadDragMethod1_exists_unique_step`,
  `quadDragMethod1_trajectory_tendsto_zero`, `tendsto_quadDragMethod1_err`,
  `quadDragMethod2ExplicitStep`, `quadDragMethod2_exists_step`,
  `quadDragMethod2_trajectory_tendsto_zero`, `tendsto_quadDragMethod2_err`.

## Source correspondence
- `Sandersetal2024arXiv.tex` (`\label{sec:quadraticdrag}`,
  eqs. 30–32): `\label{eq:quadraticdrag}`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2411_13569

@[expose] noncomputable section

open Filter Topology

/-! ### 1. Quadratic Drag IVP, Least-Squares Lagrangian, and Discrete Momenta -/

/-- Exact solution $v(t) = (1 + t)^{-1}$ to the normalized quadratic drag initial-value problem
$\dot{v} = -v^2$, $v(0) = 1$. -/
def quadDragExact (t : ℝ) : ℝ := (1 + t)⁻¹

lemma quadDragExact_def (t : ℝ) : quadDragExact t = (1 + t)⁻¹ := rfl

@[simp, grind =]
lemma quadDragExact_zero : quadDragExact 0 = 1 := by
  simp [quadDragExact_def]

/-- `quadDragExact` satisfies $\dot{v}(t) = -v(t)^2$ whenever $1 + t \neq 0$. -/
theorem hasDerivAt_quadDragExact {t : ℝ} (ht : 1 + t ≠ 0) :
    HasDerivAt quadDragExact (-(quadDragExact t) ^ 2) t := by
  refine HasDerivAt.congr_deriv (((hasDerivAt_id t).const_add (1 : ℝ)).inv ht) ?_
  rw [quadDragExact_def]
  simp only [id_eq]
  field_simp [ht]

/-- Pointwise derivative `deriv quadDragExact t = -(quadDragExact t) ^ 2` for $1 + t \neq 0$. -/
theorem deriv_quadDragExact {t : ℝ} (ht : 1 + t ≠ 0) :
    deriv quadDragExact t = -(quadDragExact t) ^ 2 :=
  (hasDerivAt_quadDragExact ht).deriv

/-- Second-order least-squares Lagrangian $L(v, w) = \frac{1}{2} w^2 + w v^2 + \frac{1}{2} v^4$
associated with the quadratic drag residual $\mathcal{R} = \dot{v} + v^2$. -/
def quadDragLagrangian (v w : ℝ) : ℝ :=
  (1 / 2 : ℝ) * w ^ 2 + w * v ^ 2 + (1 / 2 : ℝ) * v ^ 4

lemma quadDragLagrangian_def (v w : ℝ) :
    quadDragLagrangian v w = (1 / 2 : ℝ) * w ^ 2 + w * v ^ 2 + (1 / 2 : ℝ) * v ^ 4 := rfl

/-- The quadratic drag least-squares Lagrangian equals half the squared residual
$\frac{1}{2}(w + v^2)^2$. -/
theorem quadDragLagrangian_eq_half_sq (v w : ℝ) :
    quadDragLagrangian v w = (1 / 2 : ℝ) * (w + v ^ 2) ^ 2 := by
  rw [quadDragLagrangian_def]
  ring

/-- MacKay trapezoidal-forward-difference discrete Lagrangian $L_h(v_0, v_1)$ with constant step
size $h$ for the quadratic drag second-order Lagrangian. -/
def quadDragDiscreteLagrangian (h v₀ v₁ : ℝ) : ℝ :=
  (h / 2) * quadDragLagrangian v₀ ((v₁ - v₀) / h) +
    (h / 2) * quadDragLagrangian v₁ ((v₁ - v₀) / h)

lemma quadDragDiscreteLagrangian_def (h v₀ v₁ : ℝ) :
    quadDragDiscreteLagrangian h v₀ v₁ =
      (h / 2) * quadDragLagrangian v₀ ((v₁ - v₀) / h) +
        (h / 2) * quadDragLagrangian v₁ ((v₁ - v₀) / h) := rfl

private lemma hasDerivAt_quadDragDiscreteLagrangian_left {h : ℝ} (hh : h ≠ 0) (v₀ v₁ : ℝ) :
    HasDerivAt (fun x ↦ quadDragDiscreteLagrangian h x v₁)
      (-((v₁ - v₀) / h + (3 / 2 : ℝ) * v₀ ^ 2 - v₀ * v₁ +
        (1 / 2 : ℝ) * v₁ ^ 2 - h * v₀ ^ 3)) v₀ := by
  have hd : HasDerivAt (fun x ↦ (v₁ - x) / h) (-1 / h) v₀ := by
    simpa [neg_div] using ((hasDerivAt_id v₀).const_sub v₁).div_const h
  have h1 : HasDerivAt (fun x ↦ quadDragLagrangian x ((v₁ - x) / h))
      ((1 / 2 : ℝ) * (2 * ((v₁ - v₀) / h) * (-1 / h)) +
        (((-1 / h) * v₀ ^ 2 + ((v₁ - v₀) / h) * (2 * v₀)) +
        (1 / 2 : ℝ) * (4 * v₀ ^ 3))) v₀ := by
    simpa [quadDragLagrangian_def, add_assoc] using
      ((hd.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add
        ((hd.fun_mul ((hasDerivAt_id v₀).fun_pow 2)).fun_add
          (((hasDerivAt_id v₀).fun_pow 4).const_mul (1 / 2 : ℝ)))
  have h2 : HasDerivAt (fun x ↦ quadDragLagrangian v₁ ((v₁ - x) / h))
      ((1 / 2 : ℝ) * (2 * ((v₁ - v₀) / h) * (-1 / h)) + ((-1 / h) * v₁ ^ 2 + 0)) v₀ := by
    simpa [quadDragLagrangian_def, add_assoc] using
      ((hd.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add
        ((hd.mul_const (v₁ ^ 2)).fun_add (hasDerivAt_const v₀ ((1 / 2 : ℝ) * v₁ ^ 4)))
  refine HasDerivAt.congr_deriv ((h1.const_mul (h / 2)).fun_add (h2.const_mul (h / 2))) ?_
  field_simp [hh]
  ring

private lemma hasDerivAt_quadDragDiscreteLagrangian_right {h : ℝ} (hh : h ≠ 0) (v₀ v₁ : ℝ) :
    HasDerivAt (fun y ↦ quadDragDiscreteLagrangian h v₀ y)
      ((v₁ - v₀) / h + (1 / 2 : ℝ) * v₀ ^ 2 - v₀ * v₁ +
        (3 / 2 : ℝ) * v₁ ^ 2 + h * v₁ ^ 3) v₁ := by
  have hd : HasDerivAt (fun y ↦ (y - v₀) / h) (1 / h) v₁ := by
    simpa using ((hasDerivAt_id v₁).sub_const v₀).div_const h
  have h1 : HasDerivAt (fun y ↦ quadDragLagrangian v₀ ((y - v₀) / h))
      ((1 / 2 : ℝ) * (2 * ((v₁ - v₀) / h) * (1 / h)) + ((1 / h) * v₀ ^ 2 + 0)) v₁ := by
    simpa [quadDragLagrangian_def, add_assoc] using
      ((hd.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add
        ((hd.mul_const (v₀ ^ 2)).fun_add (hasDerivAt_const v₁ ((1 / 2 : ℝ) * v₀ ^ 4)))
  have h2 : HasDerivAt (fun y ↦ quadDragLagrangian y ((y - v₀) / h))
      ((1 / 2 : ℝ) * (2 * ((v₁ - v₀) / h) * (1 / h)) +
        (((1 / h) * v₁ ^ 2 + ((v₁ - v₀) / h) * (2 * v₁)) +
        (1 / 2 : ℝ) * (4 * v₁ ^ 3))) v₁ := by
    simpa [quadDragLagrangian_def, add_assoc] using
      ((hd.fun_pow 2).const_mul (1 / 2 : ℝ)).fun_add
        ((hd.fun_mul ((hasDerivAt_id v₁).fun_pow 2)).fun_add
          (((hasDerivAt_id v₁).fun_pow 4).const_mul (1 / 2 : ℝ)))
  refine HasDerivAt.congr_deriv ((h1.const_mul (h / 2)).fun_add (h2.const_mul (h / 2))) ?_
  field_simp [hh]
  ring

/-- Closed-form left discrete momentum $p_n = -\partial_{v_n} L_h(v_n, v_{n+1})$ for quadratic
drag with step size $h \neq 0$. -/
theorem quadDrag_scalarDiscreteMomentumMinus {h : ℝ} (hh : h ≠ 0) (v₀ v₁ : ℝ) :
    VariationalIntegrator.scalarDiscreteMomentumMinus (quadDragDiscreteLagrangian h) v₀ v₁ =
      (v₁ - v₀) / h + (3 / 2 : ℝ) * v₀ ^ 2 - v₀ * v₁ + (1 / 2 : ℝ) * v₁ ^ 2 - h * v₀ ^ 3 := by
  rw [VariationalIntegrator.scalarDiscreteMomentumMinus_def,
    (hasDerivAt_quadDragDiscreteLagrangian_left hh v₀ v₁).deriv, neg_neg]

/-- Closed-form right discrete momentum $p_{n+1} = +\partial_{v_{n+1}} L_h(v_n, v_{n+1})$ for
quadratic drag with step size $h \neq 0$. -/
theorem quadDrag_scalarDiscreteMomentumPlus {h : ℝ} (hh : h ≠ 0) (v₀ v₁ : ℝ) :
    VariationalIntegrator.scalarDiscreteMomentumPlus (quadDragDiscreteLagrangian h) v₀ v₁ =
      (v₁ - v₀) / h + (1 / 2 : ℝ) * v₀ ^ 2 - v₀ * v₁ + (3 / 2 : ℝ) * v₁ ^ 2 + h * v₁ ^ 3 := by
  rw [VariationalIntegrator.scalarDiscreteMomentumPlus_def,
    (hasDerivAt_quadDragDiscreteLagrangian_right hh v₀ v₁).deriv]

/-! ### 2. Method I ($p_{n+1} = 0$) and Method II ($p_{n+1} - p_n = 0$) for Quadratic Drag -/

/-- Cubic polynomial governing Method I ($p_{n+1} = 0$) for quadratic drag after clearing $h$. -/
def quadDragMethod1Poly (h v₀ v₁ : ℝ) : ℝ :=
  h ^ 2 * v₁ ^ 3 + (3 / 2 : ℝ) * h * v₁ ^ 2 + (1 - h * v₀) * v₁ -
    v₀ + (1 / 2 : ℝ) * h * v₀ ^ 2

lemma quadDragMethod1Poly_def (h v₀ v₁ : ℝ) :
    quadDragMethod1Poly h v₀ v₁ =
      h ^ 2 * v₁ ^ 3 + (3 / 2 : ℝ) * h * v₁ ^ 2 + (1 - h * v₀) * v₁ -
        v₀ + (1 / 2 : ℝ) * h * v₀ ^ 2 := rfl

/-- Method I ($p_{n+1} = 0$) for quadratic drag is equivalent to vanishing of the cubic
`quadDragMethod1Poly h v₀ v₁` for every $h \neq 0$. -/
theorem quadDrag_momentumPlus_eq_zero_iff {h v₀ v₁ : ℝ} (hh : h ≠ 0) :
    VariationalIntegrator.scalarDiscreteMomentumPlus (quadDragDiscreteLagrangian h) v₀ v₁ = 0 ↔
      quadDragMethod1Poly h v₀ v₁ = 0 := by
  rw [quadDrag_scalarDiscreteMomentumPlus hh, quadDragMethod1Poly_def]
  have hclear :
      (v₁ - v₀) / h + (1 / 2 : ℝ) * v₀ ^ 2 - v₀ * v₁ + (3 / 2 : ℝ) * v₁ ^ 2 + h * v₁ ^ 3 =
        (h ^ 2 * v₁ ^ 3 + (3 / 2 : ℝ) * h * v₁ ^ 2 + (1 - h * v₀) * v₁ -
          v₀ + (1 / 2 : ℝ) * h * v₀ ^ 2) / h := by
    field_simp [hh]
    ring
  rw [hclear, div_eq_zero_iff, or_iff_left hh]

/-- Exact algebraic factorization of $p_{n+1} - p_n$ for quadratic drag with $h \neq 0$. -/
theorem quadDrag_momentum_diff_factorization {h v₀ v₁ : ℝ} (hh : h ≠ 0) :
    VariationalIntegrator.scalarDiscreteMomentumPlus (quadDragDiscreteLagrangian h) v₀ v₁ -
      VariationalIntegrator.scalarDiscreteMomentumMinus (quadDragDiscreteLagrangian h) v₀ v₁ =
      (v₁ + v₀) * ((v₁ - v₀) + h * (v₁ ^ 2 - v₁ * v₀ + v₀ ^ 2)) := by
  rw [quadDrag_scalarDiscreteMomentumPlus hh, quadDrag_scalarDiscreteMomentumMinus hh]
  ring

/-- Existence and uniqueness of a strictly positive decaying step $0 < v_1 < v_0$ solving
Method I ($p_{n+1} = 0$) for quadratic drag whenever $h > 0$, $v_0 > 0$, and $h v_0 < 2$. -/
theorem quadDragMethod1_exists_unique_step {h v₀ : ℝ} (hh : 0 < h) (hv₀ : 0 < v₀)
    (hhv : h * v₀ < 2) :
    ∃! v₁ : ℝ, 0 < v₁ ∧
      VariationalIntegrator.scalarDiscreteMomentumPlus (quadDragDiscreteLagrangian h) v₀ v₁ = 0 ∧
      v₁ < v₀ := by
  have hP0 : quadDragMethod1Poly h v₀ 0 < 0 := by
    rw [quadDragMethod1Poly_def]
    nlinarith
  have hPv₀ : 0 < quadDragMethod1Poly h v₀ v₀ := by
    rw [quadDragMethod1Poly_def]
    have heq : h ^ 2 * v₀ ^ 3 + (3 / 2 : ℝ) * h * v₀ ^ 2 + (1 - h * v₀) * v₀ -
        v₀ + (1 / 2 : ℝ) * h * v₀ ^ 2 = h * v₀ ^ 2 * (1 + h * v₀) := by ring
    rw [heq]
    positivity
  have hcont : ContinuousOn (quadDragMethod1Poly h v₀) (Set.Icc 0 v₀) := by
    unfold quadDragMethod1Poly
    fun_prop
  obtain ⟨v₁, hv₁_mem, hv₁_root⟩ :=
    intermediate_value_Icc hv₀.le hcont ⟨hP0.le, hPv₀.le⟩
  have hv₁_pos : 0 < v₁ := by
    rcases eq_or_lt_of_le hv₁_mem.1 with h0 | hlt
    · exfalso; rw [← h0] at hv₁_root; linarith
    · exact hlt
  have hv₁_lt : v₁ < v₀ := by
    rcases eq_or_lt_of_le hv₁_mem.2 with hv | hlt
    · exfalso; rw [hv] at hv₁_root; linarith
    · exact hlt
  refine ⟨v₁, ⟨hv₁_pos, (quadDrag_momentumPlus_eq_zero_iff hh.ne').mpr hv₁_root, hv₁_lt⟩, ?_⟩
  rintro v₂ ⟨hv₂_pos, hp₂, _⟩
  have hv₂_root : quadDragMethod1Poly h v₀ v₂ = 0 :=
    (quadDrag_momentumPlus_eq_zero_iff hh.ne').mp hp₂
  have hpos_coeff : 0 < h ^ 2 * v₁ ^ 2 + (3 / 2 : ℝ) * h * v₁ + (1 - h * v₀) := by
    have hmul : v₁ * (h ^ 2 * v₁ ^ 2 + (3 / 2 : ℝ) * h * v₁ + (1 - h * v₀)) =
        v₀ * (2 - h * v₀) / 2 := by
      rw [quadDragMethod1Poly_def] at hv₁_root
      linarith
    exact pos_of_mul_pos_right (hmul ▸ by positivity) hv₁_pos.le
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff : quadDragMethod1Poly h v₀ v₁ - quadDragMethod1Poly h v₀ v₂ =
        (v₁ - v₂) * (h ^ 2 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) +
          (3 / 2 : ℝ) * h * (v₁ + v₂) + (1 - h * v₀)) := by
      simp only [quadDragMethod1Poly_def]
      ring
    have hfac : 0 < h ^ 2 * (v₁ ^ 2 + v₁ * v₂ + v₂ ^ 2) +
        (3 / 2 : ℝ) * h * (v₁ + v₂) + (1 - h * v₀) := by
      nlinarith [sq_pos_of_ne_zero hh.ne', mul_pos hv₁_pos hv₂_pos, sq_pos_of_ne_zero hv₂_pos.ne']
    linarith [mul_pos (sub_pos.mpr hlt) hfac]
  · have hdiff : quadDragMethod1Poly h v₀ v₂ - quadDragMethod1Poly h v₀ v₁ =
        (v₂ - v₁) * (h ^ 2 * (v₂ ^ 2 + v₂ * v₁ + v₁ ^ 2) +
          (3 / 2 : ℝ) * h * (v₂ + v₁) + (1 - h * v₀)) := by
      simp only [quadDragMethod1Poly_def]
      ring
    have hfac : 0 < h ^ 2 * (v₂ ^ 2 + v₂ * v₁ + v₁ ^ 2) +
        (3 / 2 : ℝ) * h * (v₂ + v₁) + (1 - h * v₀) := by
      nlinarith [sq_pos_of_ne_zero hh.ne', mul_pos hv₂_pos hv₁_pos, sq_pos_of_ne_zero hv₂_pos.ne']
    linarith [mul_pos (sub_pos.mpr hgt) hfac]

/-- Any positive Method I trajectory for quadratic drag with $h > 0$ and $h v_0 < 2$ decays
strictly monotonically and converges to $0$ as $n \to \infty$. -/
theorem quadDragMethod1_trajectory_tendsto_zero {h : ℝ} (hh : 0 < h) {v : ℕ → ℝ}
    (hv0 : 0 < v 0) (hhv0 : h * v 0 < 2) (hpos : ∀ n : ℕ, 0 < v n)
    (hstep : ∀ n : ℕ,
      VariationalIntegrator.scalarDiscreteMomentumPlus
        (quadDragDiscreteLagrangian h) (v n) (v (n + 1)) = 0) :
    StrictAnti v ∧ Tendsto v atTop (nhds 0) := by
  have hdec : ∀ n : ℕ, v (n + 1) < v n ∧ h * v n < 2 := by
    intro n
    induction n with
    | zero =>
      have hroot := (quadDrag_momentumPlus_eq_zero_iff hh.ne').mp (hstep 0)
      rw [quadDragMethod1Poly_def] at hroot
      have h0 := hpos 0
      have h1 := hpos 1
      refine ⟨?_, hhv0⟩
      by_contra hge
      push Not at hge
      have hcub : 0 < h ^ 2 * v 1 ^ 3 := mul_pos (sq_pos_of_ne_zero hh.ne') (pow_pos h1 3)
      have hquad : 0 < (3 / 2 : ℝ) * h * v 1 ^ 2 := by positivity
      have hquad0 : 0 < (1 / 2 : ℝ) * h * v 0 ^ 2 := by positivity
      nlinarith
    | succ n ih =>
      have hhvn : h * v (n + 1) < 2 := by nlinarith [ih.1, ih.2]
      have hroot := (quadDrag_momentumPlus_eq_zero_iff hh.ne').mp (hstep (n + 1))
      rw [quadDragMethod1Poly_def] at hroot
      have h1 := hpos (n + 1)
      have h2 := hpos (n + 2)
      have hlt : v (n + 2) < v (n + 1) := by
        by_contra hge
        push Not at hge
        have hcub : 0 < h ^ 2 * v (n + 2) ^ 3 :=
          mul_pos (sq_pos_of_ne_zero hh.ne') (pow_pos h2 3)
        have hquad : 0 < (3 / 2 : ℝ) * h * v (n + 2) ^ 2 := by positivity
        have hquad1 : 0 < (1 / 2 : ℝ) * h * v (n + 1) ^ 2 := by positivity
        nlinarith
      exact ⟨hlt, hhvn⟩
  have hanti : StrictAnti v := strictAnti_nat_of_succ_lt fun n ↦ (hdec n).1
  have hbdd : BddBelow (Set.range v) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hpos n).le⟩
  let L : ℝ := ⨅ n, v n
  have hL : Tendsto v atTop (nhds L) := tendsto_atTop_ciInf hanti.antitone hbdd
  have hL_nonneg : 0 ≤ L := ge_of_tendsto' hL fun n ↦ (hpos n).le
  have hpoly : Tendsto (fun n : ℕ ↦ quadDragMethod1Poly h (v n) (v (n + 1))) atTop
      (nhds (quadDragMethod1Poly h L L)) := by
    have hL1 : Tendsto (fun n : ℕ ↦ v (n + 1)) atTop (nhds L) := hL.comp (tendsto_add_atTop_nat 1)
    simp only [quadDragMethod1Poly_def]
    simpa [add_assoc] using (((hL1.pow 3).const_mul (h ^ 2)).add
      (((hL1.pow 2).const_mul ((3 / 2 : ℝ) * h)).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub (hL.const_mul h)).mul hL1))).sub hL
      |>.add ((hL.pow 2).const_mul ((1 / 2 : ℝ) * h))
  have hzero : Tendsto (fun n : ℕ ↦ quadDragMethod1Poly h (v n) (v (n + 1))) atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦ quadDragMethod1Poly h (v n) (v (n + 1))) = fun _ ↦ 0 :=
      funext fun n ↦ (quadDrag_momentumPlus_eq_zero_iff hh.ne').mp (hstep n)
    rw [heq]
    exact tendsto_const_nhds
  have hL_eq : quadDragMethod1Poly h L L = 0 := tendsto_nhds_unique hpoly hzero
  rw [quadDragMethod1Poly_def] at hL_eq
  have hL0 : L = 0 := by
    have hfac : h * L ^ 2 * (1 + h * L) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with hh0 | hL2
      · exact absurd hh0 hh.ne'
      · exact eq_zero_of_pow_eq_zero hL2
    · exfalso; nlinarith
  exact ⟨hanti, hL0 ▸ hL⟩

private lemma tendsto_quadDragExact_mul_atTop {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ quadDragExact ((n : ℝ) * h)) atTop (nhds 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ) * h) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (tendsto_natCast_atTop_atTop.atTop_mul_const hh)
  exact tendsto_inv_atTop_zero.comp hlim

/-- Asymptotic error decay for Method I on quadratic drag: $|v_n - (1 + nh)^{-1}| \to 0$ as
$n \to \infty$ (eq. 32). -/
theorem tendsto_quadDragMethod1_err {h : ℝ} (hh : 0 < h) {v : ℕ → ℝ}
    (hv0 : 0 < v 0) (hhv0 : h * v 0 < 2) (hpos : ∀ n : ℕ, 0 < v n)
    (hstep : ∀ n : ℕ,
      VariationalIntegrator.scalarDiscreteMomentumPlus
        (quadDragDiscreteLagrangian h) (v n) (v (n + 1)) = 0) :
    Tendsto (fun n : ℕ ↦ |v n - quadDragExact ((n : ℝ) * h)|) atTop (nhds 0) := by
  have hv := (quadDragMethod1_trajectory_tendsto_zero hh hv0 hhv0 hpos hstep).2
  simpa using (hv.sub (tendsto_quadDragExact_mul_atTop hh)).abs

/-- Explicit positive-branch step formula of Method II ($p_{n+1} - p_n = 0$) for quadratic drag. -/
def quadDragMethod2ExplicitStep (h v₀ : ℝ) : ℝ :=
  (Real.sqrt ((1 - h * v₀) * (1 + 3 * h * v₀)) - (1 - h * v₀)) / (2 * h)

lemma quadDragMethod2ExplicitStep_def (h v₀ : ℝ) :
    quadDragMethod2ExplicitStep h v₀ =
      (Real.sqrt ((1 - h * v₀) * (1 + 3 * h * v₀)) - (1 - h * v₀)) / (2 * h) := rfl

/-- For $h > 0$, $v_0 > 0$, and $h v_0 \le 1$, Method II ($p_{n+1} - p_n = 0$) admits the
explicit decaying step $v_1 = \text{quadDragMethod2ExplicitStep}\ h\ v_0$ with $0 \le v_1 < v_0$
(and $0 < v_1 < v_0$ whenever $h v_0 < 1$). -/
theorem quadDragMethod2_exists_step {h v₀ : ℝ} (hh : 0 < h) (hv₀ : 0 < v₀) (hhv : h * v₀ ≤ 1) :
    let v₁ := quadDragMethod2ExplicitStep h v₀
    0 ≤ v₁ ∧ (h * v₀ < 1 → 0 < v₁) ∧ v₁ < v₀ ∧
      VariationalIntegrator.scalarDiscreteMomentumPlus (quadDragDiscreteLagrangian h) v₀ v₁ -
        VariationalIntegrator.scalarDiscreteMomentumMinus (quadDragDiscreteLagrangian h) v₀ v₁ =
          0 := by
  intro v₁
  have hdisc : 0 ≤ (1 - h * v₀) * (1 + 3 * h * v₀) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hsq : Real.sqrt ((1 - h * v₀) * (1 + 3 * h * v₀)) ^ 2 =
      (1 - h * v₀) * (1 + 3 * h * v₀) := Real.sq_sqrt hdisc
  have hv₁_nonneg : 0 ≤ v₁ := by
    rw [show v₁ = quadDragMethod2ExplicitStep h v₀ from rfl, quadDragMethod2ExplicitStep_def]
    refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
    calc 1 - h * v₀ = Real.sqrt ((1 - h * v₀) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt ((1 - h * v₀) * (1 + 3 * h * v₀)) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_pos hh hv₀])
  have hv₁_pos : h * v₀ < 1 → 0 < v₁ := by
    intro hlt
    rw [show v₁ = quadDragMethod2ExplicitStep h v₀ from rfl, quadDragMethod2ExplicitStep_def]
    refine div_pos (sub_pos.mpr ?_) (by positivity)
    calc 1 - h * v₀ = Real.sqrt ((1 - h * v₀) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt ((1 - h * v₀) * (1 + 3 * h * v₀)) :=
        Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [mul_pos hh hv₀])
  have hv₁_lt : v₁ < v₀ := by
    rw [show v₁ = quadDragMethod2ExplicitStep h v₀ from rfl, quadDragMethod2ExplicitStep_def,
      div_lt_iff₀ (by positivity)]
    have hlt_sqrt : Real.sqrt ((1 - h * v₀) * (1 + 3 * h * v₀)) < 1 + h * v₀ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + h * v₀)]
      exact Real.sqrt_lt_sqrt hdisc (by nlinarith [sq_pos_of_ne_zero (mul_pos hh hv₀).ne'])
    linarith
  have hquad : (v₁ - v₀) + h * (v₁ ^ 2 - v₁ * v₀ + v₀ ^ 2) = 0 := by
    have hmul : 2 * h * v₁ + (1 - h * v₀) =
        Real.sqrt ((1 - h * v₀) * (1 + 3 * h * v₀)) := by
      rw [show v₁ = quadDragMethod2ExplicitStep h v₀ from rfl, quadDragMethod2ExplicitStep_def]
      field_simp [hh.ne']
      ring
    have hsq' : (2 * h * v₁ + (1 - h * v₀)) ^ 2 = (1 - h * v₀) * (1 + 3 * h * v₀) := by
      rw [hmul, hsq]
    have hcancel : 4 * h * ((v₁ - v₀) + h * (v₁ ^ 2 - v₁ * v₀ + v₀ ^ 2)) = 0 := by
      linarith [show (2 * h * v₁ + (1 - h * v₀)) ^ 2 - (1 - h * v₀) * (1 + 3 * h * v₀) =
        4 * h * ((v₁ - v₀) + h * (v₁ ^ 2 - v₁ * v₀ + v₀ ^ 2)) by ring]
    exact (mul_eq_zero.mp hcancel).resolve_left (by positivity)
  rw [quadDrag_momentum_diff_factorization hh.ne', hquad, mul_zero]
  exact ⟨hv₁_nonneg, hv₁_pos, hv₁_lt, rfl⟩

/-- Any non-negative Method II trajectory for quadratic drag with $h > 0$ is monotone non-increasing
(strictly decreasing while $v_n > 0$) and converges to $0$ as $n \to \infty$. -/
theorem quadDragMethod2_trajectory_tendsto_zero {h : ℝ} (hh : 0 < h) {v : ℕ → ℝ}
    (hnonneg : ∀ n : ℕ, 0 ≤ v n)
    (hstep : ∀ n : ℕ,
      VariationalIntegrator.scalarDiscreteMomentumPlus
        (quadDragDiscreteLagrangian h) (v n) (v (n + 1)) -
      VariationalIntegrator.scalarDiscreteMomentumMinus
        (quadDragDiscreteLagrangian h) (v n) (v (n + 1)) = 0) :
    Antitone v ∧ (∀ n : ℕ, 0 < v n → v (n + 1) < v n) ∧ Tendsto v atTop (nhds 0) := by
  have hsucc : ∀ n : ℕ, v (n + 1) ≤ v n ∧ (0 < v n → v (n + 1) < v n) := by
    intro n
    have hd := hstep n
    rw [quadDrag_momentum_diff_factorization hh.ne'] at hd
    rcases mul_eq_zero.mp hd with hsum | hquad
    · have h0 : v n = 0 := by linarith [hnonneg n, hnonneg (n + 1)]
      have h1 : v (n + 1) = 0 := by linarith [hnonneg n, hnonneg (n + 1)]
      exact ⟨by linarith, fun hpos ↦ absurd h0 hpos.ne'⟩
    · have hsos : 0 ≤ v (n + 1) ^ 2 - v (n + 1) * v n + v n ^ 2 := by
        nlinarith [sq_nonneg (v (n + 1) - v n / 2), sq_nonneg (v n)]
      refine ⟨by nlinarith, fun hpos ↦ ?_⟩
      have hsos_pos : 0 < v (n + 1) ^ 2 - v (n + 1) * v n + v n ^ 2 := by
        nlinarith [sq_nonneg (v (n + 1) - v n / 2), sq_pos_of_ne_zero hpos.ne']
      nlinarith
  have hanti : Antitone v := antitone_nat_of_succ_le fun n ↦ (hsucc n).1
  have hbdd : BddBelow (Set.range v) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n⟩
  let L : ℝ := ⨅ n, v n
  have hL : Tendsto v atTop (nhds L) := tendsto_atTop_ciInf hanti hbdd
  have hL_nonneg : 0 ≤ L := ge_of_tendsto' hL fun n ↦ hnonneg n
  have hlim_fac : Tendsto (fun n : ℕ ↦
      (v (n + 1) + v n) * ((v (n + 1) - v n) + h * (v (n + 1) ^ 2 - v (n + 1) * v n + v n ^ 2)))
      atTop (nhds ((L + L) * ((L - L) + h * (L ^ 2 - L * L + L ^ 2)))) := by
    have hL1 : Tendsto (fun n : ℕ ↦ v (n + 1)) atTop (nhds L) := hL.comp (tendsto_add_atTop_nat 1)
    exact (hL1.add hL).mul ((hL1.sub hL).add
      (((hL1.pow 2).sub (hL1.mul hL) |>.add (hL.pow 2)).const_mul h))
  have hzero : Tendsto (fun n : ℕ ↦
      (v (n + 1) + v n) * ((v (n + 1) - v n) + h * (v (n + 1) ^ 2 - v (n + 1) * v n + v n ^ 2)))
      atTop (nhds 0) := by
    have heq : (fun n : ℕ ↦
        (v (n + 1) + v n) *
          ((v (n + 1) - v n) + h * (v (n + 1) ^ 2 - v (n + 1) * v n + v n ^ 2))) = fun _ ↦ 0 :=
      funext fun n ↦ by rw [← quadDrag_momentum_diff_factorization hh.ne']; exact hstep n
    rw [heq]
    exact tendsto_const_nhds
  have hL_eq : (L + L) * ((L - L) + h * (L ^ 2 - L * L + L ^ 2)) = 0 :=
    tendsto_nhds_unique hlim_fac hzero
  have hL0 : L = 0 := by
    have hcube : 2 * h * L ^ 3 = 0 := by linarith [show
      (L + L) * ((L - L) + h * (L ^ 2 - L * L + L ^ 2)) = 2 * h * L ^ 3 by ring]
    rcases mul_eq_zero.mp hcube with h2h | hL3
    · exfalso; linarith
    · exact eq_zero_of_pow_eq_zero hL3
  exact ⟨hanti, fun n ↦ (hsucc n).2, hL0 ▸ hL⟩

/-- Asymptotic error decay for Method II on quadratic drag: $|v_n - (1 + nh)^{-1}| \to 0$ as
$n \to \infty$ (eq. 32). -/
theorem tendsto_quadDragMethod2_err {h : ℝ} (hh : 0 < h) {v : ℕ → ℝ}
    (hnonneg : ∀ n : ℕ, 0 ≤ v n)
    (hstep : ∀ n : ℕ,
      VariationalIntegrator.scalarDiscreteMomentumPlus
        (quadDragDiscreteLagrangian h) (v n) (v (n + 1)) -
      VariationalIntegrator.scalarDiscreteMomentumMinus
        (quadDragDiscreteLagrangian h) (v n) (v (n + 1)) = 0) :
    Tendsto (fun n : ℕ ↦ |v n - quadDragExact ((n : ℝ) * h)|) atTop (nhds 0) := by
  have hv := (quadDragMethod2_trajectory_tendsto_zero hh hnonneg hstep).2.2
  simpa using (hv.sub (tendsto_quadDragExact_mul_atTop hh)).abs

end

end Papers.arxiv_2411_13569
