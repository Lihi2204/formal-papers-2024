module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, J. A. Alvarez-Garcia,
   "Integration of first-order ODEs by Jacobi fields", arXiv:2404.14352,
   https://arxiv.org/abs/2404.14352. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ConstCoeffODE.Operator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Constant-Curvature and Schrödinger-Type Second-Order ODEs

This module formalizes the second-order linear ODE results from Sections 3.1, 3.2, and 4 of
A. J. Pan-Collantes and J. A. Alvarez-Garcia, *Integration of first-order ODEs by Jacobi fields*
(`arXiv:2404.14352`):

* Complete solution characterization (`\eqref{eq:deltaKcte}`) of the constant-curvature equation
  $\ddot{\delta}(x) + k\,\delta(x) = 0$ on preconnected open sets $s \subseteq \mathbb{R}$ for
  $k > 0$, $k = 0$, and $k < 0$ (`constCurvODE_eq_iff_pos`, `constCurvODE_eq_iff_zero`,
  `constCurvODE_eq_iff_neg`, `constCurvODE_eq_iff`), together with the bridge to
  `ODE.IsConstCoeffSolOn 2 ![k, 0, 1] s δ` (`isConstCoeffSolOn_constCurv_iff`).
* Complete solution characterization of the Schrödinger equation `\eqref{SchrodingerEj}`,
  $\ddot{\delta}(x) - (q'(x) + q(x)^2)\,\delta(x) = 0$, associated to the linear first-order ODE
  $u'(x) = q(x) u + p(x)$, proving that the general solution is
  $\delta(x) = (A_1 H(x) + A_2) e^{Q(x)}$ where $Q' = q$ and $H' = e^{-2Q}$
  (`schrodingerLinearODE_iff`, `schrodingerLinearODE_iff_contDiffOn`).
* Counterexamples documenting the missing $A_2 e^{Q(x)}$ solution family in the paper's formula
  $C_1 (H(x) + C_2) e^{Q(x)}$ (`schrodingerLinearODE_paper_formula_incomplete_general`,
  `schrodingerLinearODE_paper_formula_incomplete_zero`).

## Source correspondence

* `01_original.tex`, lines 373–391: general solution of
  $\ddot{\delta}(x) + k\,\delta(x) = 0$ on constant-curvature surfaces.
* `01_original.tex`, lines 502–538: Schrödinger equation for
  $u'(x) = q(x) u + p(x)$ and its general solution.

## Formalization Notes

* `01_original.tex`, lines 533–537: the formula $\delta(x) = C_1 (H(x) + C_2) e^{Q(x)}$ omits the
  one-parameter family $\delta(x) = A_2 e^{Q(x)}$ ($A_1 = 0$, $A_2 \neq 0$ in the true general
  solution $(A_1 H(x) + A_2) e^{Q(x)}$).
-/

public section

namespace Papers.arxiv_2404_14352

open PaperLib Set
open scoped Topology

/-! ### Regularity and elementary derivative helpers on open sets -/

private theorem differentiableOn_of_contDiffOn_two {s : Set ℝ} (hs : IsOpen s) {δ : ℝ → ℝ}
    (hδ : ContDiffOn ℝ 2 δ s) :
    DifferentiableOn ℝ δ s ∧ DifferentiableOn ℝ (deriv δ) s := by
  refine ⟨hδ.differentiableOn (by simp), ?_⟩
  have h1 : DifferentiableOn ℝ (iteratedDerivWithin 1 δ s) s :=
    hδ.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hs.uniqueDiffOn
  exact h1.congr fun x hx ↦ by rw [iteratedDerivWithin_of_isOpen hs hx, iteratedDeriv_one]

private theorem hasDerivAt_of_differentiableOn {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt f (deriv f x) x :=
  ((hf x hx).differentiableAt (hs.mem_nhds hx)).hasDerivAt

private theorem contDiffOn_two_and_iteratedDeriv_of_eqOn {s : Set ℝ} (hs : IsOpen s)
    {δ f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hEq : s.EqOn δ f) :
    ContDiffOn ℝ 2 δ s ∧ ∀ x ∈ s, iteratedDeriv 2 δ x = iteratedDeriv 2 f x := by
  refine ⟨hf.contDiffOn.congr hEq, fun x hx ↦ ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  exact (hEq.deriv hs).deriv hs hx

private theorem hasDerivAt_cos_mul (ω x : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (ω * t)) (-ω * Real.sin (ω * x)) x :=
  ((Real.hasDerivAt_cos (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring)

private theorem hasDerivAt_sin_mul (ω x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (ω * t)) (ω * Real.cos (ω * x)) x :=
  ((Real.hasDerivAt_sin (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring)

private theorem hasDerivAt_cosh_mul (ω x : ℝ) :
    HasDerivAt (fun t ↦ Real.cosh (ω * t)) (ω * Real.sinh (ω * x)) x :=
  ((Real.hasDerivAt_cosh (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring)

private theorem hasDerivAt_sinh_mul (ω x : ℝ) :
    HasDerivAt (fun t ↦ Real.sinh (ω * t)) (ω * Real.cosh (ω * x)) x :=
  ((Real.hasDerivAt_sinh (ω * x)).comp x ((hasDerivAt_id x).const_mul ω)).congr_deriv (by ring)

/-! ### Constant-curvature second-order ODE (`\eqref{eq:deltaKcte}`) -/

private theorem constCurvODE_pos_forward {k : ℝ} (hk : 0 < k) {s : Set ℝ} (hs : IsOpen s)
    (hconn : IsPreconnected s) {δ : ℝ → ℝ} (hδ₁ : DifferentiableOn ℝ δ s)
    (hδ₂ : ∀ x ∈ s, HasDerivAt (deriv δ) (-k * δ x) x) :
    ∃ A B : ℝ, ∀ x ∈ s,
      δ x = A * Real.cos (Real.sqrt k * x) + B * Real.sin (Real.sqrt k * x) := by
  set ω := Real.sqrt k
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr hk
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hω_sq : ω ^ 2 = k := Real.sq_sqrt hk.le
  let u₁ : ℝ → ℝ := fun x ↦ δ x * Real.cos (ω * x) - (deriv δ x / ω) * Real.sin (ω * x)
  let u₂ : ℝ → ℝ := fun x ↦ δ x * Real.sin (ω * x) + (deriv δ x / ω) * Real.cos (ω * x)
  have hu₁ : ∀ x ∈ s, HasDerivAt u₁ 0 x := by
    intro x hx
    have hx₁ := hasDerivAt_of_differentiableOn hs hδ₁ hx
    have hx₂ := hδ₂ x hx
    refine ((hx₁.mul (hasDerivAt_cos_mul ω x)).sub
      ((hx₂.div_const ω).mul (hasDerivAt_sin_mul ω x))).congr_deriv ?_
    field_simp
    rw [← hω_sq]
    ring
  have hu₂ : ∀ x ∈ s, HasDerivAt u₂ 0 x := by
    intro x hx
    have hx₁ := hasDerivAt_of_differentiableOn hs hδ₁ hx
    have hx₂ := hδ₂ x hx
    refine ((hx₁.mul (hasDerivAt_sin_mul ω x)).add
      ((hx₂.div_const ω).mul (hasDerivAt_cos_mul ω x))).congr_deriv ?_
    field_simp
    rw [← hω_sq]
    ring
  obtain ⟨A, hA⟩ := hs.exists_is_const_of_deriv_eq_zero hconn
    (fun x hx ↦ (hu₁ x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hu₁ x hx).deriv)
  obtain ⟨B, hB⟩ := hs.exists_is_const_of_deriv_eq_zero hconn
    (fun x hx ↦ (hu₂ x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hu₂ x hx).deriv)
  refine ⟨A, B, fun x hx ↦ ?_⟩
  rw [← hA x hx, ← hB x hx]
  have htrig := Real.cos_sq_add_sin_sq (ω * x)
  calc
    δ x = δ x * (Real.cos (ω * x) ^ 2 + Real.sin (ω * x) ^ 2) := by rw [htrig, mul_one]
    _ = u₁ x * Real.cos (ω * x) + u₂ x * Real.sin (ω * x) := by dsimp [u₁, u₂]; ring

private theorem constCurvODE_zero_forward {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    {δ : ℝ → ℝ} (hδ₁ : DifferentiableOn ℝ δ s)
    (hδ₂ : ∀ x ∈ s, HasDerivAt (deriv δ) 0 x) :
    ∃ A B : ℝ, ∀ x ∈ s, δ x = A + B * x := by
  obtain ⟨B, hB⟩ := hs.exists_is_const_of_deriv_eq_zero hconn
    (fun x hx ↦ (hδ₂ x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hδ₂ x hx).deriv)
  have hu : ∀ x ∈ s, HasDerivAt (fun t ↦ δ t - B * t) 0 x := by
    intro x hx
    have hx₁ := hasDerivAt_of_differentiableOn hs hδ₁ hx
    refine (hx₁.sub ((hasDerivAt_id x).const_mul B)).congr_deriv ?_
    simp [hB x hx]
  obtain ⟨A, hA⟩ := hs.exists_is_const_of_deriv_eq_zero hconn
    (fun x hx ↦ (hu x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hu x hx).deriv)
  exact ⟨A, B, fun x hx ↦ by linarith [hA x hx]⟩

private theorem constCurvODE_neg_forward {k : ℝ} (hk : k < 0) {s : Set ℝ} (hs : IsOpen s)
    (hconn : IsPreconnected s) {δ : ℝ → ℝ} (hδ₁ : DifferentiableOn ℝ δ s)
    (hδ₂ : ∀ x ∈ s, HasDerivAt (deriv δ) (-k * δ x) x) :
    ∃ A B : ℝ, ∀ x ∈ s,
      δ x = A * Real.cosh (Real.sqrt (-k) * x) + B * Real.sinh (Real.sqrt (-k) * x) := by
  set ω := Real.sqrt (-k)
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (neg_pos.mpr hk)
  have hω_ne : ω ≠ 0 := hω_pos.ne'
  have hω_sq : ω ^ 2 = -k := Real.sq_sqrt (neg_pos.mpr hk).le
  let u₁ : ℝ → ℝ := fun x ↦ Real.exp (-ω * x) * (deriv δ x + ω * δ x)
  let u₂ : ℝ → ℝ := fun x ↦ Real.exp (ω * x) * (ω * δ x - deriv δ x)
  have hu₁ : ∀ x ∈ s, HasDerivAt u₁ 0 x := by
    intro x hx
    have hexp : HasDerivAt (fun t ↦ Real.exp (-ω * t)) (Real.exp (-ω * x) * (-ω)) x :=
      ((hasDerivAt_id x).const_mul (-ω)).exp.congr_deriv (by dsimp only [id_eq]; ring)
    refine (hexp.mul ((hδ₂ x hx).add
      ((hasDerivAt_of_differentiableOn hs hδ₁ hx).const_mul ω))).congr_deriv ?_
    dsimp only [Pi.add_apply]; rw [show k = -(ω ^ 2) by linarith [hω_sq]]; ring
  have hu₂ : ∀ x ∈ s, HasDerivAt u₂ 0 x := by
    intro x hx
    have hexp : HasDerivAt (fun t ↦ Real.exp (ω * t)) (Real.exp (ω * x) * ω) x :=
      ((hasDerivAt_id x).const_mul ω).exp.congr_deriv (by dsimp only [id_eq]; ring)
    refine (hexp.mul (((hasDerivAt_of_differentiableOn hs hδ₁ hx).const_mul ω).sub
      (hδ₂ x hx))).congr_deriv ?_
    dsimp only [Pi.sub_apply]; rw [show k = -(ω ^ 2) by linarith [hω_sq]]; ring
  obtain ⟨C₁, hC₁⟩ := hs.exists_is_const_of_deriv_eq_zero hconn
    (fun x hx ↦ (hu₁ x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hu₁ x hx).deriv)
  obtain ⟨C₂, hC₂⟩ := hs.exists_is_const_of_deriv_eq_zero hconn
    (fun x hx ↦ (hu₂ x hx).differentiableAt.differentiableWithinAt) (fun x hx ↦ (hu₂ x hx).deriv)
  refine ⟨(C₁ + C₂) / (2 * ω), (C₁ - C₂) / (2 * ω), fun x hx ↦ ?_⟩
  have h1 : deriv δ x + ω * δ x = C₁ * Real.exp (ω * x) := by
    have h := congrArg (Real.exp (ω * x) * ·) (hC₁ x hx)
    dsimp [u₁] at h
    rw [← mul_assoc, ← Real.exp_add, show ω * x + -ω * x = 0 by ring, Real.exp_zero, one_mul] at h
    rwa [mul_comm (Real.exp (ω * x)) C₁] at h
  have h2 : ω * δ x - deriv δ x = C₂ * Real.exp (-(ω * x)) := by
    have h := congrArg (Real.exp (-ω * x) * ·) (hC₂ x hx)
    dsimp [u₂] at h
    rw [← mul_assoc, ← Real.exp_add, show -ω * x + ω * x = 0 by ring, Real.exp_zero, one_mul] at h
    rwa [mul_comm (Real.exp (-ω * x)) C₂, neg_mul] at h
  rw [Real.cosh_eq, Real.sinh_eq]
  have hsum : 2 * ω * δ x = C₁ * Real.exp (ω * x) + C₂ * Real.exp (-(ω * x)) := by linarith
  have hdiv : δ x = (C₁ * Real.exp (ω * x) + C₂ * Real.exp (-(ω * x))) / (2 * ω) := by
    field_simp; linarith
  rw [hdiv]; field_simp; ring

/-- `HasDerivAt` version of the general solution formula `\eqref{eq:deltaKcte}` for the
constant-curvature equation $\ddot{\delta}(x) + k\,\delta(x) = 0$ on a preconnected open set
$s \subseteq \mathbb{R}$. -/
theorem constCurvODE_of_hasDerivAt {k : ℝ} {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    {δ : ℝ → ℝ} (hδ₁ : DifferentiableOn ℝ δ s)
    (hδ₂ : ∀ x ∈ s, HasDerivAt (deriv δ) (-k * δ x) x) :
    ∃ A B : ℝ, ∀ x ∈ s,
      δ x =
        if 0 < k then A * Real.cos (Real.sqrt k * x) + B * Real.sin (Real.sqrt k * x)
        else if k = 0 then A + B * x
        else A * Real.cosh (Real.sqrt (-k) * x) + B * Real.sinh (Real.sqrt (-k) * x) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · obtain ⟨A, B, hAB⟩ := constCurvODE_neg_forward hk hs hconn hδ₁ hδ₂
    exact ⟨A, B, fun x hx ↦ by simp [not_lt.mpr hk.le, hk.ne, hAB x hx]⟩
  · simp only [neg_zero, zero_mul] at hδ₂
    obtain ⟨A, B, hAB⟩ := constCurvODE_zero_forward hs hconn hδ₁ hδ₂
    exact ⟨A, B, fun x hx ↦ by simp [hAB x hx]⟩
  · obtain ⟨A, B, hAB⟩ := constCurvODE_pos_forward hk hs hconn hδ₁ hδ₂
    exact ⟨A, B, fun x hx ↦ by simp [hk, hAB x hx]⟩

/-- General solution characterization for $\ddot{\delta}(x) + k\,\delta(x) = 0$ on a preconnected
open set $s \subseteq \mathbb{R}$ in the positive-curvature case $k > 0$
(Equation `\eqref{eq:deltaKcte}`). -/
theorem constCurvODE_eq_iff_pos {k : ℝ} (hk : 0 < k) {s : Set ℝ} (hs : IsOpen s)
    (hconn : IsPreconnected s) {δ : ℝ → ℝ} :
    (ContDiffOn ℝ 2 δ s ∧ ∀ x ∈ s, iteratedDeriv 2 δ x + k * δ x = 0) ↔
      ∃ A B : ℝ, ∀ x ∈ s,
        δ x = A * Real.cos (Real.sqrt k * x) + B * Real.sin (Real.sqrt k * x) := by
  constructor
  · rintro ⟨hδ, hode⟩
    obtain ⟨hδ₁, hδ₂⟩ := differentiableOn_of_contDiffOn_two hs hδ
    refine constCurvODE_pos_forward hk hs hconn hδ₁ fun x hx ↦ ?_
    have h2 := hasDerivAt_of_differentiableOn hs hδ₂ hx
    have heq : deriv (deriv δ) x = -k * δ x := by
      have h := hode x hx
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h
      linarith
    rwa [heq] at h2
  · rintro ⟨A, B, hAB⟩
    set ω := Real.sqrt k
    let f : ℝ → ℝ := fun x ↦ A * Real.cos (ω * x) + B * Real.sin (ω * x)
    have hf : ContDiff ℝ 2 f :=
      ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).const_smul A).add
        ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).const_smul B)
    obtain ⟨hC2, hderiv⟩ := contDiffOn_two_and_iteratedDeriv_of_eqOn hs hf hAB
    refine ⟨hC2, fun x hx ↦ ?_⟩
    rw [hderiv x hx, hAB x hx]
    have hf₁ : ∀ t, HasDerivAt f (-A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t)) t :=
      fun t ↦ (((hasDerivAt_cos_mul ω t).const_mul A).add
        ((hasDerivAt_sin_mul ω t).const_mul B)).congr_deriv (by ring)
    have hderiv_f : deriv f = fun t ↦ -A * ω * Real.sin (ω * t) + B * ω * Real.cos (ω * t) :=
      funext fun t ↦ (hf₁ t).deriv
    have hf₂ : HasDerivAt (deriv f) (-k * f x) x := by
      rw [hderiv_f]
      refine (((hasDerivAt_sin_mul ω x).const_mul (-A * ω)).add
        ((hasDerivAt_cos_mul ω x).const_mul (B * ω))).congr_deriv ?_
      dsimp [f]
      rw [← Real.sq_sqrt hk.le]
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, hf₂.deriv]
    ring

/-- General solution characterization for $\ddot{\delta}(x) = 0$ on a preconnected open set
$s \subseteq \mathbb{R}$ in the zero-curvature case $k = 0$ (Equation `\eqref{eq:deltaKcte}`). -/
theorem constCurvODE_eq_iff_zero {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    {δ : ℝ → ℝ} :
    (ContDiffOn ℝ 2 δ s ∧ ∀ x ∈ s, iteratedDeriv 2 δ x = 0) ↔
      ∃ A B : ℝ, ∀ x ∈ s, δ x = A + B * x := by
  constructor
  · rintro ⟨hδ, hode⟩
    obtain ⟨hδ₁, hδ₂⟩ := differentiableOn_of_contDiffOn_two hs hδ
    refine constCurvODE_zero_forward hs hconn hδ₁ fun x hx ↦ ?_
    have h2 := hasDerivAt_of_differentiableOn hs hδ₂ hx
    have heq : deriv (deriv δ) x = 0 := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using hode x hx
    rwa [heq] at h2
  · rintro ⟨A, B, hAB⟩
    let f : ℝ → ℝ := fun x ↦ A + B * x
    have hf : ContDiff ℝ 2 f := contDiff_const.add (contDiff_const.mul contDiff_id)
    obtain ⟨hC2, hderiv⟩ := contDiffOn_two_and_iteratedDeriv_of_eqOn hs hf hAB
    refine ⟨hC2, fun x hx ↦ ?_⟩
    rw [hderiv x hx, iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv_f : deriv f = fun _ ↦ B := by
      ext t
      exact ((hasDerivAt_id t).const_mul B |>.const_add A).congr_deriv (by ring) |>.deriv
    rw [hderiv_f, deriv_const]

/-- General solution characterization for $\ddot{\delta}(x) + k\,\delta(x) = 0$ on a preconnected
open set $s \subseteq \mathbb{R}$ in the negative-curvature case $k < 0$
(Equation `\eqref{eq:deltaKcte}`). -/
theorem constCurvODE_eq_iff_neg {k : ℝ} (hk : k < 0) {s : Set ℝ} (hs : IsOpen s)
    (hconn : IsPreconnected s) {δ : ℝ → ℝ} :
    (ContDiffOn ℝ 2 δ s ∧ ∀ x ∈ s, iteratedDeriv 2 δ x + k * δ x = 0) ↔
      ∃ A B : ℝ, ∀ x ∈ s,
        δ x = A * Real.cosh (Real.sqrt (-k) * x) + B * Real.sinh (Real.sqrt (-k) * x) := by
  constructor
  · rintro ⟨hδ, hode⟩
    obtain ⟨hδ₁, hδ₂⟩ := differentiableOn_of_contDiffOn_two hs hδ
    refine constCurvODE_neg_forward hk hs hconn hδ₁ fun x hx ↦ ?_
    have h2 := hasDerivAt_of_differentiableOn hs hδ₂ hx
    have heq : deriv (deriv δ) x = -k * δ x := by
      have h := hode x hx
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h
      linarith
    rwa [heq] at h2
  · rintro ⟨A, B, hAB⟩
    set ω := Real.sqrt (-k)
    let f : ℝ → ℝ := fun x ↦ A * Real.cosh (ω * x) + B * Real.sinh (ω * x)
    have hf : ContDiff ℝ 2 f :=
      ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).const_smul A).add
        ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).const_smul B)
    obtain ⟨hC2, hderiv⟩ := contDiffOn_two_and_iteratedDeriv_of_eqOn hs hf hAB
    refine ⟨hC2, fun x hx ↦ ?_⟩
    rw [hderiv x hx, hAB x hx]
    have hf₁ : ∀ t, HasDerivAt f (A * ω * Real.sinh (ω * t) + B * ω * Real.cosh (ω * t)) t :=
      fun t ↦ (((hasDerivAt_cosh_mul ω t).const_mul A).add
        ((hasDerivAt_sinh_mul ω t).const_mul B)).congr_deriv (by ring)
    have hderiv_f : deriv f = fun t ↦ A * ω * Real.sinh (ω * t) + B * ω * Real.cosh (ω * t) :=
      funext fun t ↦ (hf₁ t).deriv
    have hf₂ : HasDerivAt (deriv f) (-k * f x) x := by
      rw [hderiv_f]
      refine (((hasDerivAt_sinh_mul ω x).const_mul (A * ω)).add
        ((hasDerivAt_cosh_mul ω x).const_mul (B * ω))).congr_deriv ?_
      dsimp [f]
      have hk_eq : k = -(ω ^ 2) := by linarith [Real.sq_sqrt (neg_pos.mpr hk).le]
      rw [hk_eq]
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, hf₂.deriv]
    ring

/-- Unified piecewise characterization of all solutions of $\ddot{\delta}(x) + k\,\delta(x) = 0$
on a preconnected open set $s \subseteq \mathbb{R}$ (Equation `\eqref{eq:deltaKcte}`). -/
theorem constCurvODE_eq_iff {k : ℝ} {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    {δ : ℝ → ℝ} :
    (ContDiffOn ℝ 2 δ s ∧ ∀ x ∈ s, iteratedDeriv 2 δ x + k * δ x = 0) ↔
      ∃ A B : ℝ, ∀ x ∈ s,
        δ x =
          if 0 < k then A * Real.cos (Real.sqrt k * x) + B * Real.sin (Real.sqrt k * x)
          else if k = 0 then A + B * x
          else A * Real.cosh (Real.sqrt (-k) * x) + B * Real.sinh (Real.sqrt (-k) * x) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp only [not_lt.mpr hk.le, ↓reduceIte, hk.ne]
    exact constCurvODE_eq_iff_neg hk hs hconn
  · simp only [lt_irrefl, ↓reduceIte, zero_mul, add_zero]
    exact constCurvODE_eq_iff_zero hs hconn
  · simp only [hk, ↓reduceIte]
    exact constCurvODE_eq_iff_pos hk hs hconn

/-- Bridge between the constant-curvature equation $\ddot{\delta}(x) + k\,\delta(x) = 0$ and
the canonical constant-coefficient solution predicate `ODE.IsConstCoeffSolOn 2 ![k, 0, 1]`. -/
theorem isConstCoeffSolOn_constCurv_iff {k : ℝ} {s : Set ℝ} (hs : IsOpen s) {δ : ℝ → ℝ} :
    ODE.IsConstCoeffSolOn 2 ![k, 0, 1] s δ ↔
      ContDiffOn ℝ 2 δ s ∧ ∀ x ∈ s, iteratedDeriv 2 δ x + k * δ x = 0 := by
  rw [ODE.isConstCoeffSolOn_iff_contDiffOn hs]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [ODE.constCoeffDiffOp_apply, Fin.sum_univ_three]
  simp [iteratedDeriv_zero, add_comm]

/-- Complete characterization of `ODE.IsConstCoeffSolOn 2 ![k, 0, 1] s δ` on a preconnected open
set $s \subseteq \mathbb{R}$ via `\eqref{eq:deltaKcte}`. -/
theorem isConstCoeffSolOn_constCurv_eq_iff {k : ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hconn : IsPreconnected s) {δ : ℝ → ℝ} :
    ODE.IsConstCoeffSolOn 2 ![k, 0, 1] s δ ↔
      ∃ A B : ℝ, ∀ x ∈ s,
        δ x =
          if 0 < k then A * Real.cos (Real.sqrt k * x) + B * Real.sin (Real.sqrt k * x)
          else if k = 0 then A + B * x
          else A * Real.cosh (Real.sqrt (-k) * x) + B * Real.sinh (Real.sqrt (-k) * x) :=
  (isConstCoeffSolOn_constCurv_iff hs).trans (constCurvODE_eq_iff hs hconn)

/-! ### Schrödinger ODE for first-order linear ODEs (`\eqref{SchrodingerEj}`) -/

/-- Pointwise first derivative of the Schrödinger solution family
$\delta(x) = (A_1 H(x) + A_2) e^{Q(x)}$ when $Q'(x) = q(x)$ and $H'(x) = e^{-2Q(x)}$. -/
theorem hasDerivAt_schrodingerSol {q Q H : ℝ → ℝ} {x : ℝ}
    (hQx : HasDerivAt Q (q x) x) (hHx : HasDerivAt H (Real.exp (-2 * Q x)) x) (A₁ A₂ : ℝ) :
    HasDerivAt (fun t ↦ (A₁ * H t + A₂) * Real.exp (Q t))
      (A₁ * Real.exp (-Q x) + (A₁ * H x + A₂) * Real.exp (Q x) * q x) x := by
  refine (((hHx.const_mul A₁).add_const A₂).mul hQx.exp).congr_deriv ?_
  have hexp : Real.exp (-2 * Q x) * Real.exp (Q x) = Real.exp (-Q x) := by
    rw [← Real.exp_add]
    ring_nf
  linear_combination A₁ * hexp

/-- For any parameters $A_1, A_2 \in \mathbb{R}$, $\delta(x) = (A_1 H(x) + A_2) e^{Q(x)}$ solves
$\ddot{\delta}(x) - (q'(x) + q(x)^2)\,\delta(x) = 0$ on $s$ (Equation `\eqref{SchrodingerEj}`). -/
theorem schrodingerLinearODE_sol_of_params {s : Set ℝ} (hs : IsOpen s)
    {q q' Q H : ℝ → ℝ} (hq : ∀ x ∈ s, HasDerivAt q (q' x) x)
    (hQ : ∀ x ∈ s, HasDerivAt Q (q x) x)
    (hH : ∀ x ∈ s, HasDerivAt H (Real.exp (-2 * Q x)) x) (A₁ A₂ : ℝ) :
    let δ : ℝ → ℝ := fun x ↦ (A₁ * H x + A₂) * Real.exp (Q x)
    DifferentiableOn ℝ δ s ∧ DifferentiableOn ℝ (deriv δ) s ∧
      ∀ x ∈ s, deriv (deriv δ) x - (q' x + q x ^ 2) * δ x = 0 := by
  dsimp only
  let δ : ℝ → ℝ := fun x ↦ (A₁ * H x + A₂) * Real.exp (Q x)
  let δ' : ℝ → ℝ := fun x ↦ A₁ * Real.exp (-Q x) + δ x * q x
  have hδ₁ : ∀ x ∈ s, HasDerivAt δ (δ' x) x :=
    fun x hx ↦ hasDerivAt_schrodingerSol (hQ x hx) (hH x hx) A₁ A₂
  have hδ₂ : ∀ x ∈ s, HasDerivAt (deriv δ) ((q' x + q x ^ 2) * δ x) x := by
    intro x hx
    have h_ev : deriv δ =ᶠ[𝓝 x] δ' :=
      Filter.eventuallyEq_of_mem (hs.mem_nhds hx) fun t ht ↦ (hδ₁ t ht).deriv
    have h_exp_neg : HasDerivAt (fun t ↦ Real.exp (-Q t)) (Real.exp (-Q x) * (-q x)) x :=
      (hQ x hx).neg.exp
    have hδ' : HasDerivAt δ' ((q' x + q x ^ 2) * δ x) x := by
      refine ((h_exp_neg.const_mul A₁).add ((hδ₁ x hx).mul (hq x hx))).congr_deriv ?_
      dsimp [δ']
      ring
    exact hδ'.congr_of_eventuallyEq h_ev
  refine ⟨fun x hx ↦ (hδ₁ x hx).differentiableAt.differentiableWithinAt,
    fun x hx ↦ (hδ₂ x hx).differentiableAt.differentiableWithinAt, fun x hx ↦ ?_⟩
  rw [(hδ₂ x hx).deriv, sub_self]

/-- Complete characterization of twice-differentiable solutions of `\eqref{SchrodingerEj}`
on a preconnected open set $s \subseteq \mathbb{R}$ as the two-parameter family
$\delta(x) = (A_1 H(x) + A_2) e^{Q(x)}$. -/
theorem schrodingerLinearODE_iff {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    {q q' Q H δ : ℝ → ℝ} (hq : ∀ x ∈ s, HasDerivAt q (q' x) x)
    (hQ : ∀ x ∈ s, HasDerivAt Q (q x) x)
    (hH : ∀ x ∈ s, HasDerivAt H (Real.exp (-2 * Q x)) x) :
    (DifferentiableOn ℝ δ s ∧ DifferentiableOn ℝ (deriv δ) s ∧
        ∀ x ∈ s, deriv (deriv δ) x - (q' x + q x ^ 2) * δ x = 0) ↔
      ∃ A₁ A₂ : ℝ, ∀ x ∈ s, δ x = (A₁ * H x + A₂) * Real.exp (Q x) := by
  constructor
  · rintro ⟨hδ₁, hδ₂, hode⟩
    let f₁ : ℝ → ℝ := fun x ↦ Real.exp (Q x) * (deriv δ x - q x * δ x)
    have hf₁ : ∀ x ∈ s, HasDerivAt f₁ 0 x := by
      intro x hx
      have hx₁ := hasDerivAt_of_differentiableOn hs hδ₁ hx
      have hx₂ := hasDerivAt_of_differentiableOn hs hδ₂ hx
      have heq : deriv (deriv δ) x = (q' x + q x ^ 2) * δ x := sub_eq_zero.mp (hode x hx)
      refine (((hQ x hx).exp).mul (hx₂.sub ((hq x hx).mul hx₁))).congr_deriv ?_
      dsimp only [Pi.sub_apply, Pi.mul_apply]
      rw [heq]
      ring
    obtain ⟨A₁, hA₁⟩ := hs.exists_is_const_of_deriv_eq_zero hconn
      (fun x hx ↦ (hf₁ x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hf₁ x hx).deriv)
    let f₂ : ℝ → ℝ := fun x ↦ Real.exp (-Q x) * δ x - A₁ * H x
    have hf₂ : ∀ x ∈ s, HasDerivAt f₂ 0 x := by
      intro x hx
      have hx₁ := hasDerivAt_of_differentiableOn hs hδ₁ hx
      refine (((hQ x hx).neg.exp.mul hx₁).sub ((hH x hx).const_mul A₁)).congr_deriv ?_
      have hrel' : Real.exp (-Q x) * (Real.exp (Q x) * (deriv δ x - q x * δ x)) =
          Real.exp (-Q x) * A₁ := congrArg (Real.exp (-Q x) * ·) (hA₁ x hx)
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hrel'
      have hexp2 : Real.exp (-Q x) * Real.exp (-Q x) = Real.exp (-2 * Q x) := by
        rw [← Real.exp_add]
        ring_nf
      calc
        Real.exp (-Q x) * -q x * δ x + Real.exp (-Q x) * deriv δ x - A₁ * Real.exp (-2 * Q x)
          = Real.exp (-Q x) * (deriv δ x - q x * δ x) - A₁ * Real.exp (-2 * Q x) := by ring
        _ = Real.exp (-Q x) * (Real.exp (-Q x) * A₁) - A₁ * Real.exp (-2 * Q x) := by rw [hrel']
        _ = A₁ * (Real.exp (-Q x) * Real.exp (-Q x)) - A₁ * Real.exp (-2 * Q x) := by ring
        _ = 0 := by rw [hexp2, sub_self]
    obtain ⟨A₂, hA₂⟩ := hs.exists_is_const_of_deriv_eq_zero hconn
      (fun x hx ↦ (hf₂ x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hf₂ x hx).deriv)
    refine ⟨A₁, A₂, fun x hx ↦ ?_⟩
    have hmul : Real.exp (Q x) * (Real.exp (-Q x) * δ x - A₁ * H x) = Real.exp (Q x) * A₂ :=
      congrArg (Real.exp (Q x) * ·) (hA₂ x hx)
    have hsimp : Real.exp (Q x) * (Real.exp (-Q x) * δ x) = δ x := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    linear_combination hmul - hsimp
  · rintro ⟨A₁, A₂, hEq⟩
    let g : ℝ → ℝ := fun x ↦ (A₁ * H x + A₂) * Real.exp (Q x)
    obtain ⟨hg₁, hg₂, hg_ode⟩ := schrodingerLinearODE_sol_of_params hs hq hQ hH A₁ A₂
    have hEq' : s.EqOn δ g := hEq
    have hderiv_eq : s.EqOn (deriv δ) (deriv g) := hEq'.deriv hs
    have hderiv2_eq : s.EqOn (deriv (deriv δ)) (deriv (deriv g)) := hderiv_eq.deriv hs
    refine ⟨hg₁.congr hEq', hg₂.congr hderiv_eq, fun x hx ↦ ?_⟩
    rw [hderiv2_eq hx, hEq' hx]
    exact hg_ode x hx

/-- `ContDiffOn ℝ 2` formulation of the general solution characterization for
`\eqref{SchrodingerEj}` when $q$ is $C^1$ on a preconnected open set $s \subseteq \mathbb{R}$. -/
theorem schrodingerLinearODE_iff_contDiffOn {s : Set ℝ} (hs : IsOpen s)
    (hconn : IsPreconnected s) {q Q H δ : ℝ → ℝ} (hq : ContDiffOn ℝ 1 q s)
    (hQ : ∀ x ∈ s, HasDerivAt Q (q x) x)
    (hH : ∀ x ∈ s, HasDerivAt H (Real.exp (-2 * Q x)) x) :
    (ContDiffOn ℝ 2 δ s ∧
        ∀ x ∈ s, iteratedDeriv 2 δ x - (deriv q x + q x ^ 2) * δ x = 0) ↔
      ∃ A₁ A₂ : ℝ, ∀ x ∈ s, δ x = (A₁ * H x + A₂) * Real.exp (Q x) := by
  have hq' : ∀ x ∈ s, HasDerivAt q (deriv q x) x :=
    fun x hx ↦ hasDerivAt_of_differentiableOn hs (hq.differentiableOn (by simp)) hx
  have h_iff := schrodingerLinearODE_iff hs hconn (δ := δ) hq' hQ hH
  constructor
  · rintro ⟨hδ, hode⟩
    obtain ⟨hδ₁, hδ₂⟩ := differentiableOn_of_contDiffOn_two hs hδ
    refine h_iff.mp ⟨hδ₁, hδ₂, fun x hx ↦ ?_⟩
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hode x hx
  · intro hsol
    obtain ⟨hδ₁, hδ₂, hode⟩ := h_iff.mpr hsol
    have hq_cont : ContinuousOn q s := hq.continuousOn
    have hq'_cont : ContinuousOn (deriv q) s :=
      (hq.continuousOn_iteratedDerivWithin le_rfl hs.uniqueDiffOn).congr fun x hx ↦ by
        rw [iteratedDerivWithin_of_isOpen hs hx, iteratedDeriv_one]
    have hC2 : ContDiffOn ℝ 2 δ s := by
      rw [show (2 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) from rfl,
        contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs.uniqueDiffOn]
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · rcases m with _ | _ | _ | m
        · exact hδ₁.continuousOn.congr fun x hx ↦ by
            simp [iteratedDerivWithin_of_isOpen hs (n := 0) (f := δ) hx]
        · exact hδ₂.continuousOn.congr fun x hx ↦ by
            rw [iteratedDerivWithin_of_isOpen hs hx, iteratedDeriv_one]
        · refine ((hq'_cont.add (hq_cont.pow 2)).mul hδ₁.continuousOn).congr fun x hx ↦ ?_
          rw [iteratedDerivWithin_of_isOpen hs hx, iteratedDeriv_succ, iteratedDeriv_one]
          exact sub_eq_zero.mp (hode x hx)
        · omega
      · rcases m with _ | _ | m
        · exact hδ₁.congr fun x hx ↦ by
            simp [iteratedDerivWithin_of_isOpen hs (n := 0) (f := δ) hx]
        · exact hδ₂.congr fun x hx ↦ by
            rw [iteratedDerivWithin_of_isOpen hs hx, iteratedDeriv_one]
        · omega
    refine ⟨hC2, fun x hx ↦ ?_⟩
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hode x hx

/-! ### Erratum counterexamples (`01_original.tex:533-537`) -/

/-- General erratum counterexample (`01_original.tex:533-537`): on any nonempty open set
$s \subseteq \mathbb{R}$, $\delta(x) = e^{Q(x)}$ solves `\eqref{SchrodingerEj}` on $s$, yet
cannot be written in the form $C_1 (H(x) + C_2) e^{Q(x)}$ on $s$ because $H' = e^{-2Q} > 0$
prevents $H$ from being constant on $s$. -/
theorem schrodingerLinearODE_paper_formula_incomplete_general {s : Set ℝ} (hs : IsOpen s)
    (hne : s.Nonempty) {q q' Q H : ℝ → ℝ} (hq : ∀ x ∈ s, HasDerivAt q (q' x) x)
    (hQ : ∀ x ∈ s, HasDerivAt Q (q x) x)
    (hH : ∀ x ∈ s, HasDerivAt H (Real.exp (-2 * Q x)) x) :
    let δ : ℝ → ℝ := fun x ↦ Real.exp (Q x)
    (DifferentiableOn ℝ δ s ∧ DifferentiableOn ℝ (deriv δ) s ∧
        ∀ x ∈ s, deriv (deriv δ) x - (q' x + q x ^ 2) * δ x = 0) ∧
      ¬ ∃ C₁ C₂ : ℝ, ∀ x ∈ s, δ x = C₁ * (H x + C₂) * Real.exp (Q x) := by
  dsimp only
  have hsol := schrodingerLinearODE_sol_of_params hs hq hQ hH 0 1
  simp only [zero_mul, zero_add, one_mul] at hsol
  refine ⟨hsol, ?_⟩
  rintro ⟨C₁, C₂, hC⟩
  have hconst : ∀ x ∈ s, C₁ * (H x + C₂) = 1 := by
    intro x hx
    exact mul_right_cancel₀ (Real.exp_ne_zero (Q x)) (by simpa [one_mul] using (hC x hx).symm)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hs x₀ hx₀
  let a : ℝ := x₀
  let b : ℝ := x₀ + ε / 2
  have hab : a < b := by dsimp [a, b]; linarith
  have hIcc_sub : Icc a b ⊆ s := by
    intro x hx
    apply hball
    have hxa : x₀ ≤ x := hx.1
    have hxb : x ≤ x₀ + ε / 2 := hx.2
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have hHa_eq : H a = H b := by
    have ha := hconst a (hIcc_sub ⟨le_rfl, hab.le⟩)
    have hb := hconst b (hIcc_sub ⟨hab.le, le_rfl⟩)
    have hC₁_ne : C₁ ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at ha
      norm_num at ha
    have hsum : H a + C₂ = H b + C₂ := mul_left_cancel₀ hC₁_ne (ha.trans hb.symm)
    linarith
  have hcont : ContinuousOn H (Icc a b) :=
    fun x hx ↦ (hH x (hIcc_sub hx)).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt H (Real.exp (-2 * Q x)) x :=
    fun x hx ↦ hH x (hIcc_sub (Ioo_subset_Icc_self hx))
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope H (fun x ↦ Real.exp (-2 * Q x)) hab hcont hderiv
  rw [hHa_eq, sub_self, zero_div] at hc
  exact (Real.exp_pos (-2 * Q c)).ne' hc

/-- Concrete counterexample (`01_original.tex:533-537`) with $q = 0$, $Q = 0$, $H = \mathrm{id}$,
and $s = \mathbb{R}$: $\delta(x) = 1$ solves $\ddot{\delta}(x) = 0$, yet cannot be represented
as $C_1 (x + C_2) e^0$. -/
theorem schrodingerLinearODE_paper_formula_incomplete_zero :
    (ContDiffOn ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) univ ∧
        ∀ x ∈ (univ : Set ℝ),
          iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) x - ((0 : ℝ) + (0 : ℝ) ^ 2) * (1 : ℝ) = 0) ∧
      ¬ ∃ C₁ C₂ : ℝ, ∀ x : ℝ, (1 : ℝ) = C₁ * (x + C₂) * Real.exp 0 := by
  refine ⟨⟨contDiff_const.contDiffOn, fun x _ ↦ ?_⟩, ?_⟩
  · simp [iteratedDeriv_const]
  · rintro ⟨C₁, C₂, hC⟩
    have h0 := hC 0
    have h1 := hC 1
    simp only [Real.exp_zero, mul_one, zero_add] at h0 h1
    have hC₁ : C₁ = 0 := by linarith
    rw [hC₁, zero_mul] at h0
    norm_num at h0

end Papers.arxiv_2404_14352
