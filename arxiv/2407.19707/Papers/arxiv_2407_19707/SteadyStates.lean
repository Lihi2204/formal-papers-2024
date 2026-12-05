module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Luthfi Shahab, Hadi Susanto,
   "Neural networks for bifurcation and linear stability analysis of steady states in partial
   differential equations", arXiv:2407.19707, https://arxiv.org/abs/2407.19707. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.RectangleSpectrum
public import PaperLib.Analysis.PDE.ViscousBurgers
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Bratu Steady States, Bifurcations, and Linear Stability Equations (Section 2.1–2.2)

This module formalizes Subsections 2.1 and 2.2 of Shahab and Susanto (2025),
*Neural networks for bifurcation and linear stability analysis of steady states in partial
differential equations* (`arXiv:2407.19707`), under standard Lean axioms. Subsections 2.3 and
2.4 (viscous Burgers steady states, bifurcation, and linear stability) live in
`Papers/arxiv_2407_19707/Burgers.lean`.

## Main declarations

* **Bratu PDE and 1D analytic branch**: `unitBoxDomain`, `bratuSpatialResidual1D`,
  `bratuResidual1D`, `bratuSpatialResidual`, `bratuResidual`, `bratuAnalyticSol1D`,
  `bratuParamCurve`, `bratuAnalyticSol1D_boundary`, `bratuAnalyticSol1D_smooth`,
  `bratuParamCurve_eq_iff_cosh`, and `bratuSpatialResidual1D_bratuAnalyticSol1D`.
* **Bratu 1D turning point and multiplicity**: `hasDerivAt_bratuParamCurve`,
  `existsUnique_bratuTurningOmega`, `bratuCriticalOmega`, `bratuCriticalC`,
  `strictMonoOn_bratuParamCurve_lower`, `strictAntiOn_bratuParamCurve_upper`,
  `isMaxOn_bratuParamCurve_iff`, `bratu_multiplicity_theorem`, and rational enclosure bounds
  for `bratuCriticalOmega` and `bratuCriticalC`.
* **Bratu eigenvalue problem and Rayleigh quotient**: `bratuEigenResidual1D`,
  `bratuEigenResidual`, `bratuRayleighQuotient1D`, `bratuRayleighQuotient`,
  `bratuRayleighQuotient1D_eq_of_eigenfunction`, `bratuRayleighQuotient_eq_of_eigenfunction`,
  `hasDerivAt_bratuResidual_linearization`, and `bratuLinearizedResidual_exp_ansatz`.

## Source correspondence

- `main.tex`, Subsections 2.1–2.2:
  - `\label{bratu}`: `unitBoxDomain`, `bratuSpatialResidual1D`, `bratuResidual1D`,
    `bratuSpatialResidual`, `bratuResidual`, `bratuResidual_eq_zero_of_timeIndependent`.
  - `\label{analyticalbratu}`, `\label{coshtheta}`: `bratuAnalyticSol1D`, `bratuParamCurve`,
    `bratuAnalyticSol1D_boundary`, `bratuAnalyticSol1D_smooth`, `bratuParamCurve_eq_iff_cosh`,
    `bratuSpatialResidual1D_bratuAnalyticSol1D`, `bratu_multiplicity_theorem`.
  - `\label{eigenvalueproblem}`, `\label{Rayleighquotient}`: `bratuEigenResidual1D`,
    `bratuEigenResidual`, `bratuRayleighQuotient1D`, `bratuRayleighQuotient`,
    `bratuRayleighQuotient_eq_of_eigenfunction`, `hasDerivAt_bratuResidual_linearization`,
    `bratuLinearizedResidual_exp_ansatz`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_19707

open Filter MeasureTheory Set Topology
open scoped Laplacian Real

section HyperbolicHelpers

private lemma hasDerivAt_log_cosh_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ Real.log (Real.cosh (f y))) (Real.tanh (f x) * f') x :=
  (Real.hasDerivAt_log_cosh (f x)).comp x hf

private lemma hasDerivAt_tanh_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ Real.tanh (f y)) ((1 / Real.cosh (f x) ^ 2) * f') x :=
  (Real.hasDerivAt_tanh (f x)).comp x hf

private lemma hasDerivAt_const_mul_one_sub_two (ω x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ω * (1 - 2 * y)) (-2 * ω) x :=
  (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).const_mul ω).congr_deriv
    (by ring)

end HyperbolicHelpers

/-! ### 1. Bratu PDE and 1D Analytic Steady-State Family -/

section BratuPDE

/-- The $d$-dimensional open unit box $(0, 1)^d \subset \mathbb{R}^d$. -/
def unitBoxDomain (d : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1)

/-- Definitional expansion of `unitBoxDomain`. -/
theorem unitBoxDomain_def (d : ℕ) :
    unitBoxDomain d = TauCeti.PDE.openBox (fun _ : Fin d ↦ (0 : ℝ)) (fun _ ↦ 1) := rfl

/-- Membership characterization for `unitBoxDomain`. -/
@[simp, grind =]
theorem mem_unitBoxDomain_iff {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ unitBoxDomain d ↔ ∀ i, 0 < x i ∧ x i < 1 :=
  TauCeti.PDE.mem_openBox_iff _ _ x

/-- For $d = 2$, `unitBoxDomain 2` coincides with `TauCeti.PDE.unitSquareDomain`. -/
theorem unitBoxDomain_two_eq_unitSquareDomain :
    unitBoxDomain 2 = TauCeti.PDE.unitSquareDomain := by
  rw [unitBoxDomain_def, TauCeti.PDE.unitSquareDomain_def]

/-- Boundedness of `unitBoxDomain d`. -/
theorem isBounded_unitBoxDomain (d : ℕ) :
    Bornology.IsBounded (unitBoxDomain d : Set (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.PDE.isBounded_openBox _ _

/-- Nonemptiness of `unitBoxDomain d` in every dimension $d$. -/
theorem nonempty_unitBoxDomain (d : ℕ) :
    (unitBoxDomain d : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  (TauCeti.PDE.nonempty_openBox_iff _ _).2 fun _ ↦ zero_lt_one

/-- Pointwise spatial residual $u''(x) + C e^{u(x)}$ of the 1D Bratu steady-state equation. -/
def bratuSpatialResidual1D (C : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv u) x + C * Real.exp (u x)

/-- Definitional expansion of `bratuSpatialResidual1D`. -/
theorem bratuSpatialResidual1D_def (C : ℝ) (u : ℝ → ℝ) :
    bratuSpatialResidual1D C u = fun x ↦ deriv (deriv u) x + C * Real.exp (u x) := rfl

/-- Pointwise evaluation of `bratuSpatialResidual1D`. -/
@[simp, grind =]
theorem bratuSpatialResidual1D_apply (C : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    bratuSpatialResidual1D C u x = deriv (deriv u) x + C * Real.exp (u x) := rfl

/-- Pointwise space-time residual $\partial_{xx} u(x, t) + C e^{u(x, t)} - \partial_t u(x, t)$
of the 1D Bratu equation. -/
def bratuResidual1D (C : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + C * Real.exp (u x t) - deriv (fun s ↦ u x s) t

/-- Definitional expansion of `bratuResidual1D`. -/
theorem bratuResidual1D_def (C : ℝ) (u : ℝ → ℝ → ℝ) :
    bratuResidual1D C u = fun x t ↦
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + C * Real.exp (u x t) -
        deriv (fun s ↦ u x s) t := rfl

/-- Pointwise evaluation of `bratuResidual1D`. -/
@[simp, grind =]
theorem bratuResidual1D_apply (C : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    bratuResidual1D C u x t =
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + C * Real.exp (u x t) -
        deriv (fun s ↦ u x s) t := rfl

/-- Pointwise spatial residual $\Delta u(\mathbf{x}) + C e^{u(\mathbf{x})}$ of the
$d$-dimensional Bratu steady-state equation. -/
def bratuSpatialResidual {d : ℕ} (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ u x + C * Real.exp (u x)

/-- Definitional expansion of `bratuSpatialResidual`. -/
theorem bratuSpatialResidual_def {d : ℕ} (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    bratuSpatialResidual C u = fun x ↦ Δ u x + C * Real.exp (u x) := rfl

/-- Pointwise evaluation of `bratuSpatialResidual`. -/
@[simp, grind =]
theorem bratuSpatialResidual_apply {d : ℕ} (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    bratuSpatialResidual C u x = Δ u x + C * Real.exp (u x) := rfl

/-- Pointwise space-time residual $\Delta u(\mathbf{x}, t) + C e^{u(\mathbf{x}, t)} -
\partial_t u(\mathbf{x}, t)$ of the $d$-dimensional Bratu equation. -/
def bratuResidual {d : ℕ} (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  Δ (fun y ↦ u y t) x + C * Real.exp (u x t) - deriv (fun s ↦ u x s) t

/-- Definitional expansion of `bratuResidual`. -/
theorem bratuResidual_def {d : ℕ} (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    bratuResidual C u = fun x t ↦
      Δ (fun y ↦ u y t) x + C * Real.exp (u x t) - deriv (fun s ↦ u x s) t := rfl

/-- Pointwise evaluation of `bratuResidual`. -/
@[simp, grind =]
theorem bratuResidual_apply {d : ℕ} (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    bratuResidual C u x t =
      Δ (fun y ↦ u y t) x + C * Real.exp (u x t) - deriv (fun s ↦ u x s) t := rfl

/-- For a time-independent profile $(x, t) \mapsto u(x)$, `bratuResidual1D` reduces to
`bratuSpatialResidual1D`. -/
theorem bratuResidual1D_timeIndependent (C : ℝ) (u : ℝ → ℝ) (x t : ℝ) :
    bratuResidual1D C (fun y _ ↦ u y) x t = bratuSpatialResidual1D C u x := by simp

/-- A 1D steady-state solution $u'' + C e^u = 0$ solves the 1D time-dependent Bratu equation. -/
theorem bratuResidual1D_eq_zero_of_timeIndependent {C : ℝ} {u : ℝ → ℝ} {x : ℝ} (t : ℝ)
    (hu : bratuSpatialResidual1D C u x = 0) :
    bratuResidual1D C (fun y _ ↦ u y) x t = 0 := by
  simpa [bratuResidual1D_timeIndependent] using hu

/-- For a time-independent profile $(\mathbf{x}, t) \mapsto u(\mathbf{x})$, `bratuResidual`
reduces to `bratuSpatialResidual`. -/
theorem bratuResidual_timeIndependent {d : ℕ} (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    bratuResidual C (fun y _ ↦ u y) x t = bratuSpatialResidual C u x := by simp

/-- A $d$-dimensional steady-state solution $\Delta u + C e^u = 0$ solves the $d$-dimensional
time-dependent Bratu equation. -/
theorem bratuResidual_eq_zero_of_timeIndependent {d : ℕ} {C : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (t : ℝ)
    (hu : bratuSpatialResidual C u x = 0) :
    bratuResidual C (fun y _ ↦ u y) x t = 0 := by
  simpa [bratuResidual_timeIndependent] using hu

/-- Analytic 1D Bratu steady-state family
$u_\omega(x) = 2 \ln(\cosh \omega / \cosh(\omega(1 - 2x)))$. -/
def bratuAnalyticSol1D (ω x : ℝ) : ℝ :=
  2 * Real.log (Real.cosh ω / Real.cosh (ω * (1 - 2 * x)))

/-- Definitional expansion of `bratuAnalyticSol1D`. -/
theorem bratuAnalyticSol1D_def (ω : ℝ) :
    bratuAnalyticSol1D ω = fun x ↦
      2 * Real.log (Real.cosh ω / Real.cosh (ω * (1 - 2 * x))) := rfl

/-- Pointwise evaluation of `bratuAnalyticSol1D`. -/
@[simp, grind =]
theorem bratuAnalyticSol1D_apply (ω x : ℝ) :
    bratuAnalyticSol1D ω x = 2 * Real.log (Real.cosh ω / Real.cosh (ω * (1 - 2 * x))) := rfl

/-- Parameter curve $C(\omega) = 8 \omega^2 / \cosh^2 \omega$ for 1D Bratu steady states. -/
def bratuParamCurve (ω : ℝ) : ℝ :=
  8 * ω ^ 2 / Real.cosh ω ^ 2

/-- Definitional expansion of `bratuParamCurve`. -/
theorem bratuParamCurve_def :
    bratuParamCurve = fun ω ↦ 8 * ω ^ 2 / Real.cosh ω ^ 2 := rfl

/-- Pointwise evaluation of `bratuParamCurve`. -/
@[simp, grind =]
theorem bratuParamCurve_apply (ω : ℝ) :
    bratuParamCurve ω = 8 * ω ^ 2 / Real.cosh ω ^ 2 := rfl

/-- Evenness of `bratuAnalyticSol1D` in $\omega$. -/
theorem bratuAnalyticSol1D_neg (ω x : ℝ) :
    bratuAnalyticSol1D (-ω) x = bratuAnalyticSol1D ω x := by
  simp [bratuAnalyticSol1D_apply, Real.cosh_neg]

/-- Midpoint reflection symmetry $u_\omega(1 - x) = u_\omega(x)$ of `bratuAnalyticSol1D`. -/
theorem bratuAnalyticSol1D_symm (ω x : ℝ) :
    bratuAnalyticSol1D ω (1 - x) = bratuAnalyticSol1D ω x := by
  rw [bratuAnalyticSol1D_apply, bratuAnalyticSol1D_apply,
    show ω * (1 - 2 * (1 - x)) = -(ω * (1 - 2 * x)) by ring, Real.cosh_neg]

/-- Midpoint value $u_\omega(1/2) = 2 \ln(\cosh \omega)$ of `bratuAnalyticSol1D`. -/
theorem bratuAnalyticSol1D_half (ω : ℝ) :
    bratuAnalyticSol1D ω (1 / 2) = 2 * Real.log (Real.cosh ω) := by
  rw [bratuAnalyticSol1D_apply, show ω * (1 - 2 * (1 / 2 : ℝ)) = 0 by ring,
    Real.cosh_zero, div_one]

/-- Homogeneous Dirichlet boundary values $u_\omega(0) = 0$ and $u_\omega(1) = 0$ for
`bratuAnalyticSol1D`. -/
theorem bratuAnalyticSol1D_boundary (ω : ℝ) :
    bratuAnalyticSol1D ω 0 = 0 ∧ bratuAnalyticSol1D ω 1 = 0 := by
  constructor
  · rw [bratuAnalyticSol1D_apply, show ω * (1 - 2 * (0 : ℝ)) = ω by ring,
      div_self (Real.cosh_pos ω).ne', Real.log_one, mul_zero]
  · rw [bratuAnalyticSol1D_apply, show ω * (1 - 2 * (1 : ℝ)) = -ω by ring,
      Real.cosh_neg, div_self (Real.cosh_pos ω).ne', Real.log_one, mul_zero]

/-- Global $C^\infty$ smoothness of `bratuAnalyticSol1D ω` on $\mathbb{R}$. -/
theorem bratuAnalyticSol1D_smooth (ω : ℝ) : ContDiff ℝ ⊤ (bratuAnalyticSol1D ω) := by
  have hden : ∀ x : ℝ, Real.cosh (ω * (1 - 2 * x)) ≠ 0 := fun x ↦ (Real.cosh_pos _).ne'
  have harg : ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.cosh ω / Real.cosh (ω * (1 - 2 * x))) :=
    contDiff_const.div
      (Real.contDiff_cosh.comp (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul
        contDiff_id)))) hden
  have hne : ∀ x : ℝ, Real.cosh ω / Real.cosh (ω * (1 - 2 * x)) ≠ 0 :=
    fun x ↦ div_ne_zero (Real.cosh_pos ω).ne' (hden x)
  simpa only [bratuAnalyticSol1D_def] using contDiff_const.mul (harg.log hne)

/-- Equivalence between $\cosh \omega = 4 \omega / \sqrt{2 C}$ and
$C = \mathrm{bratuParamCurve}(\omega)$ for $C > 0$ and $\omega > 0$. -/
theorem bratuParamCurve_eq_iff_cosh {C ω : ℝ} (hC : 0 < C) (hω : 0 < ω) :
    Real.cosh ω = 4 * ω / Real.sqrt (2 * C) ↔ C = bratuParamCurve ω := by
  have hc_pos : 0 < Real.cosh ω := Real.cosh_pos ω
  have hr_pos : 0 < 4 * ω / Real.sqrt (2 * C) := by positivity
  have hsq : Real.cosh ω = 4 * ω / Real.sqrt (2 * C) ↔
      Real.cosh ω ^ 2 = (4 * ω / Real.sqrt (2 * C)) ^ 2 := by
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    have h1 : |Real.cosh ω| = |4 * ω / Real.sqrt (2 * C)| := by
      rw [← Real.sqrt_sq hc_pos.le, ← Real.sqrt_sq hr_pos.le, h]
    rwa [abs_of_pos hc_pos, abs_of_pos hr_pos] at h1
  rw [hsq, div_pow, Real.sq_sqrt (by positivity), bratuParamCurve_apply]
  have hc_ne : Real.cosh ω ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
  constructor <;> intro h
  · rw [eq_div_iff hc_ne]; field_simp [hC.ne'] at h; linarith
  · rw [h]; field_simp [hc_ne]; ring

private lemma bratuAnalyticSol1D_eq_sub (ω x : ℝ) :
    bratuAnalyticSol1D ω x =
      2 * Real.log (Real.cosh ω) - 2 * Real.log (Real.cosh (ω * (1 - 2 * x))) := by
  rw [bratuAnalyticSol1D_apply, Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']
  ring

private lemma hasDerivAt_bratuAnalyticSol1D (ω x : ℝ) :
    HasDerivAt (bratuAnalyticSol1D ω) (4 * ω * Real.tanh (ω * (1 - 2 * x))) x := by
  rw [show bratuAnalyticSol1D ω = fun y ↦
      2 * Real.log (Real.cosh ω) - 2 * Real.log (Real.cosh (ω * (1 - 2 * y))) from
    funext (bratuAnalyticSol1D_eq_sub ω)]
  have hlog := hasDerivAt_log_cosh_comp (hasDerivAt_const_mul_one_sub_two ω x)
  exact ((hasDerivAt_const x _).sub (hlog.const_mul 2)).congr_deriv (by ring)

private lemma hasDerivAt_deriv_bratuAnalyticSol1D (ω x : ℝ) :
    HasDerivAt (deriv (bratuAnalyticSol1D ω))
      (-(8 * ω ^ 2 / Real.cosh (ω * (1 - 2 * x)) ^ 2)) x := by
  have hderiv : deriv (bratuAnalyticSol1D ω) =
      fun y ↦ 4 * ω * Real.tanh (ω * (1 - 2 * y)) :=
    funext fun y ↦ (hasDerivAt_bratuAnalyticSol1D ω y).deriv
  rw [hderiv]
  exact ((hasDerivAt_tanh_comp (hasDerivAt_const_mul_one_sub_two ω x)).const_mul
    (4 * ω)).congr_deriv (by ring)

/-- `bratuAnalyticSol1D ω` solves $u'' + C(\omega) e^u = 0$ everywhere on $\mathbb{R}$. -/
theorem bratuSpatialResidual1D_bratuAnalyticSol1D (ω x : ℝ) :
    bratuSpatialResidual1D (bratuParamCurve ω) (bratuAnalyticSol1D ω) x = 0 := by
  rw [bratuSpatialResidual1D_apply, (hasDerivAt_deriv_bratuAnalyticSol1D ω x).deriv,
    bratuParamCurve_apply, bratuAnalyticSol1D_apply]
  have hpos : 0 < Real.cosh ω / Real.cosh (ω * (1 - 2 * x)) :=
    div_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hexp : Real.exp (2 * Real.log (Real.cosh ω / Real.cosh (ω * (1 - 2 * x)))) =
      (Real.cosh ω / Real.cosh (ω * (1 - 2 * x))) ^ 2 := by
    rw [show (2 : ℝ) * Real.log (Real.cosh ω / Real.cosh (ω * (1 - 2 * x))) =
        Real.log (Real.cosh ω / Real.cosh (ω * (1 - 2 * x))) +
          Real.log (Real.cosh ω / Real.cosh (ω * (1 - 2 * x))) by ring,
      Real.exp_add, Real.exp_log hpos, ← sq]
  rw [hexp]
  have hc1 : Real.cosh ω ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos ω).ne'
  have hc2 : Real.cosh (ω * (1 - 2 * x)) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.cosh_pos _).ne'
  field_simp [hc1, hc2]
  ring

/-- Whenever $C = \mathrm{bratuParamCurve}(\omega)$, `bratuAnalyticSol1D ω` solves $u'' + C e^u = 0$
on $\mathbb{R}$ and satisfies $u(0) = u(1) = 0$. -/
theorem bratuAnalyticSol1D_solves_steady_dirichlet {C ω : ℝ} (hC : C = bratuParamCurve ω) :
    (∀ x : ℝ, bratuSpatialResidual1D C (bratuAnalyticSol1D ω) x = 0) ∧
      bratuAnalyticSol1D ω 0 = 0 ∧ bratuAnalyticSol1D ω 1 = 0 :=
  ⟨fun x ↦ hC ▸ bratuSpatialResidual1D_bratuAnalyticSol1D ω x, bratuAnalyticSol1D_boundary ω⟩

end BratuPDE

/-! ### 2. Bratu 1D Turning Point, Bounds, and Bifurcation Multiplicity -/

section BratuMultiplicity

/-- Evenness of `bratuParamCurve`. -/
theorem bratuParamCurve_neg (ω : ℝ) : bratuParamCurve (-ω) = bratuParamCurve ω := by
  simp [bratuParamCurve_apply, Real.cosh_neg]

/-- Evaluation at zero: `bratuParamCurve 0 = 0`. -/
theorem bratuParamCurve_zero : bratuParamCurve 0 = 0 := by simp [bratuParamCurve_apply]

/-- Strict positivity `0 < bratuParamCurve ω` for $\omega \neq 0$. -/
theorem bratuParamCurve_pos {ω : ℝ} (hω : ω ≠ 0) : 0 < bratuParamCurve ω := by
  rw [bratuParamCurve_apply]
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hω)) (pow_pos (Real.cosh_pos ω) 2)

/-- Nonnegativity `0 ≤ bratuParamCurve ω` on $\mathbb{R}$. -/
theorem bratuParamCurve_nonneg (ω : ℝ) : 0 ≤ bratuParamCurve ω := by
  rw [bratuParamCurve_apply]; positivity

/-- Continuity of `bratuParamCurve` on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_bratuParamCurve : Continuous bratuParamCurve := by
  rw [bratuParamCurve_def]
  exact (continuous_const.mul (continuous_pow 2)).div
    (Real.continuous_cosh.pow 2) fun ω ↦ pow_ne_zero 2 (Real.cosh_pos ω).ne'

/-- Explicit derivative $C'(\omega) = 16 \omega (1 - \omega \tanh \omega) / \cosh^2 \omega$. -/
theorem hasDerivAt_bratuParamCurve (ω : ℝ) :
    HasDerivAt bratuParamCurve
      (16 * ω * (1 - ω * Real.tanh ω) / Real.cosh ω ^ 2) ω := by
  have hnum : HasDerivAt (fun y : ℝ ↦ 8 * y ^ 2) (16 * ω) ω := by
    convert (hasDerivAt_pow 2 ω).const_mul 8 using 1; ring
  have hden : HasDerivAt (fun y : ℝ ↦ Real.cosh y ^ 2) (2 * Real.cosh ω * Real.sinh ω) ω := by
    convert (Real.hasDerivAt_cosh ω).pow 2 using 1; ring
  have hquot := hnum.div hden (pow_ne_zero 2 (Real.cosh_pos ω).ne')
  change HasDerivAt bratuParamCurve _ ω at hquot
  refine hquot.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos ω).ne']
  ring

/-- Closed-form derivative `deriv bratuParamCurve`. -/
theorem deriv_bratuParamCurve (ω : ℝ) :
    deriv bratuParamCurve ω = 16 * ω * (1 - ω * Real.tanh ω) / Real.cosh ω ^ 2 :=
  (hasDerivAt_bratuParamCurve ω).deriv

private lemma strictMonoOn_mul_tanh :
    StrictMonoOn (fun ω : ℝ ↦ ω * Real.tanh ω) (Set.Ici 0) := by
  intro a ha b _ hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_mul]
    exact mul_pos hab (by simpa using Real.tanh_strictMono hab)
  · have hta : 0 < Real.tanh a := by simpa using Real.tanh_strictMono ha_pos
    have htb : Real.tanh a < Real.tanh b := Real.tanh_strictMono hab
    nlinarith

private lemma tanh_eq_exp_two_mul (ω : ℝ) :
    Real.tanh ω = (Real.exp (2 * ω) - 1) / (Real.exp (2 * ω) + 1) := by
  rw [Real.tanh_eq, Real.exp_neg, show Real.exp (2 * ω) = Real.exp ω * Real.exp ω by
    rw [← Real.exp_add]; ring_nf]
  field_simp [(Real.exp_pos ω).ne']

private lemma exp_nat_add_bounds (k : ℕ) {r : ℝ} (hr : |r| ≤ 1) (n : ℕ) (hn : 0 < n) :
    let tail : ℝ := |r| ^ n * ((n : ℝ) + 1) / (n.factorial * n)
    let psum : ℝ := ∑ m ∈ Finset.range n, r ^ m / m.factorial
    (2.7182818283 : ℝ) ^ k * (psum - tail) ≤ Real.exp ((k : ℝ) + r) ∧
      Real.exp ((k : ℝ) + r) ≤ (2.7182818286 : ℝ) ^ k * (psum + tail) := by
  have hb := Real.exp_bound hr hn
  rw [abs_sub_le_iff] at hb
  have hexpk : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have hk_lo : (2.7182818283 : ℝ) ^ k ≤ Real.exp k :=
    hexpk ▸ pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
  have hk_hi : Real.exp k ≤ (2.7182818286 : ℝ) ^ k :=
    hexpk ▸ pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le k
  have hr_lo : (∑ m ∈ Finset.range n, r ^ m / m.factorial) -
      |r| ^ n * ((n : ℝ) + 1) / (n.factorial * n) ≤ Real.exp r := by
    have h2 := hb.2; push_cast at h2
    linarith [show |r| ^ n * ((n : ℝ) + 1) / (n.factorial * n) =
        |r| ^ n * (((n : ℝ) + 1) / (n.factorial * n)) by ring]
  have hr_hi : Real.exp r ≤ (∑ m ∈ Finset.range n, r ^ m / m.factorial) +
      |r| ^ n * ((n : ℝ) + 1) / (n.factorial * n) := by
    have h1 := hb.1; push_cast at h1
    linarith [show |r| ^ n * ((n : ℝ) + 1) / (n.factorial * n) =
        |r| ^ n * (((n : ℝ) + 1) / (n.factorial * n)) by ring]
  rw [Real.exp_add]
  refine ⟨?_, mul_le_mul hk_hi hr_hi (Real.exp_pos r).le (by positivity)⟩
  by_cases hnonneg : 0 ≤ (∑ m ∈ Finset.range n, r ^ m / m.factorial) -
      |r| ^ n * ((n : ℝ) + 1) / (n.factorial * n)
  · exact mul_le_mul hk_lo hr_lo hnonneg (by positivity)
  · linarith [mul_pos (Real.exp_pos (k : ℝ)) (Real.exp_pos r),
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2.7182818283) k)
        (le_of_not_ge hnonneg)]

private lemma mul_tanh_at_lo : (119967 / 100000 : ℝ) * Real.tanh (119967 / 100000) < 1 := by
  have hden : 0 < Real.exp (2 * (119967 / 100000 : ℝ)) + 1 := by positivity
  rw [tanh_eq_exp_two_mul, ← mul_div_assoc, div_lt_one hden]
  have hb := (exp_nat_add_bounds 2 (r := 39934 / 100000) (by norm_num) 8 (by norm_num)).2
  rw [show ((2 : ℕ) : ℝ) + 39934 / 100000 = 2 * (119967 / 100000) by norm_num] at hb
  have hnum : Real.exp (2 * (119967 / 100000 : ℝ)) < (219967 / 19967 : ℝ) :=
    hb.trans_lt (by norm_num [Finset.sum_range_succ, Nat.factorial])
  linarith

private lemma mul_tanh_at_hi : 1 < (119968 / 100000 : ℝ) * Real.tanh (119968 / 100000) := by
  have hden : 0 < Real.exp (2 * (119968 / 100000 : ℝ)) + 1 := by positivity
  rw [tanh_eq_exp_two_mul, ← mul_div_assoc, one_lt_div hden]
  have hb := (exp_nat_add_bounds 2 (r := 39936 / 100000) (by norm_num) 8 (by norm_num)).1
  rw [show ((2 : ℕ) : ℝ) + 39936 / 100000 = 2 * (119968 / 100000) by norm_num] at hb
  have hnum : (219968 / 19968 : ℝ) < Real.exp (2 * (119968 / 100000 : ℝ)) :=
    lt_of_lt_of_le (by norm_num [Finset.sum_range_succ, Nat.factorial]) hb
  linarith

/-- Existence and uniqueness of the positive turning-point parameter $\omega^* > 0$ satisfying
$\omega^* \tanh \omega^* = 1$. -/
theorem existsUnique_bratuTurningOmega :
    ∃! ω : ℝ, 0 < ω ∧ ω * Real.tanh ω = 1 := by
  let a : ℝ := 119967 / 100000
  let b : ℝ := 119968 / 100000
  have hcont : ContinuousOn (fun ω : ℝ ↦ ω * Real.tanh ω) (Set.Icc a b) :=
    (continuous_id.mul Real.continuous_tanh).continuousOn
  obtain ⟨ω, hω_mem, hω_eq⟩ := intermediate_value_Icc (by norm_num [a, b]) hcont
    ⟨mul_tanh_at_lo.le, mul_tanh_at_hi.le⟩
  have hω_pos : 0 < ω := lt_of_lt_of_le (by norm_num [a]) hω_mem.1
  refine ⟨ω, ⟨hω_pos, hω_eq⟩, fun ω' ⟨hω'_pos, hω'_eq⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [strictMonoOn_mul_tanh hω'_pos.le hω_pos.le hlt]
  · linarith [strictMonoOn_mul_tanh hω_pos.le hω'_pos.le hgt]

/-- The unique positive turning-point parameter $\omega^* > 0$ solving
$\omega^* \tanh \omega^* = 1$. -/
def bratuCriticalOmega : ℝ :=
  Classical.choose existsUnique_bratuTurningOmega.exists

/-- Positivity of `bratuCriticalOmega`. -/
theorem bratuCriticalOmega_pos : 0 < bratuCriticalOmega :=
  (Classical.choose_spec existsUnique_bratuTurningOmega.exists).1

/-- Defining equation $\omega^* \tanh \omega^* = 1$ for `bratuCriticalOmega`. -/
@[simp]
theorem bratuCriticalOmega_mul_tanh : bratuCriticalOmega * Real.tanh bratuCriticalOmega = 1 :=
  (Classical.choose_spec existsUnique_bratuTurningOmega.exists).2

/-- Any $\omega > 0$ with $\omega \tanh \omega = 1$ equals `bratuCriticalOmega`. -/
theorem eq_bratuCriticalOmega_of_mul_tanh_eq_one {ω : ℝ} (hω : 0 < ω)
    (heq : ω * Real.tanh ω = 1) : ω = bratuCriticalOmega :=
  existsUnique_bratuTurningOmega.unique ⟨hω, heq⟩
    ⟨bratuCriticalOmega_pos, bratuCriticalOmega_mul_tanh⟩

/-- Critical 1D Bratu turning-point parameter $C^* = \mathrm{bratuParamCurve}(\omega^*)$. -/
def bratuCriticalC : ℝ :=
  bratuParamCurve bratuCriticalOmega

/-- Definitional expansion of `bratuCriticalC`. -/
theorem bratuCriticalC_def : bratuCriticalC = bratuParamCurve bratuCriticalOmega := rfl

/-- Exact algebraic relation $C^* = 8((\omega^*)^2 - 1)$. -/
theorem bratuCriticalC_eq : bratuCriticalC = 8 * (bratuCriticalOmega ^ 2 - 1) := by
  rw [bratuCriticalC_def, bratuParamCurve_apply, div_eq_mul_inv, ← inv_pow,
    show (Real.cosh bratuCriticalOmega)⁻¹ ^ 2 = 1 / Real.cosh bratuCriticalOmega ^ 2 by ring,
    ← Real.one_sub_tanh_sq]
  have hsq : bratuCriticalOmega ^ 2 * (1 - Real.tanh bratuCriticalOmega ^ 2) =
      bratuCriticalOmega ^ 2 - (bratuCriticalOmega * Real.tanh bratuCriticalOmega) ^ 2 := by ring
  calc
    8 * bratuCriticalOmega ^ 2 * (1 - Real.tanh bratuCriticalOmega ^ 2)
      = 8 * (bratuCriticalOmega ^ 2 - (bratuCriticalOmega * Real.tanh bratuCriticalOmega) ^ 2) :=
        by linear_combination 8 * hsq
    _ = 8 * (bratuCriticalOmega ^ 2 - 1) := by rw [bratuCriticalOmega_mul_tanh]; ring

/-- Positivity of `bratuCriticalC`. -/
theorem bratuCriticalC_pos : 0 < bratuCriticalC :=
  bratuParamCurve_pos bratuCriticalOmega_pos.ne'

/-- Sharp rational enclosure `119967 / 100000 < bratuCriticalOmega < 119968 / 100000`. -/
theorem bratuCriticalOmega_bounds :
    (119967 / 100000 : ℝ) < bratuCriticalOmega ∧ bratuCriticalOmega < (119968 / 100000 : ℝ) := by
  constructor
  · by_contra hle; rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h := mul_tanh_at_lo; rw [← heq, bratuCriticalOmega_mul_tanh] at h; norm_num at h
    · have h := strictMonoOn_mul_tanh bratuCriticalOmega_pos.le (by norm_num) hlt
      change bratuCriticalOmega * Real.tanh bratuCriticalOmega <
        (119967 / 100000 : ℝ) * Real.tanh (119967 / 100000) at h
      rw [bratuCriticalOmega_mul_tanh] at h; linarith [mul_tanh_at_lo]
  · by_contra hle; rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h := mul_tanh_at_hi; rw [heq, bratuCriticalOmega_mul_tanh] at h; norm_num at h
    · have h := strictMonoOn_mul_tanh (by norm_num) bratuCriticalOmega_pos.le hlt
      change (119968 / 100000 : ℝ) * Real.tanh (119968 / 100000) <
        bratuCriticalOmega * Real.tanh bratuCriticalOmega at h
      rw [bratuCriticalOmega_mul_tanh] at h; linarith [mul_tanh_at_hi]

/-- Coarse enclosure `1 < bratuCriticalOmega < 3 / 2`. -/
theorem bratuCriticalOmega_coarse_bounds :
    1 < bratuCriticalOmega ∧ bratuCriticalOmega < 3 / 2 :=
  ⟨by linarith [bratuCriticalOmega_bounds.1], by linarith [bratuCriticalOmega_bounds.2]⟩

/-- Strict monotonicity of `bratuParamCurve` on $[0, \omega^*]$. -/
theorem strictMonoOn_bratuParamCurve_lower :
    StrictMonoOn bratuParamCurve (Set.Ici 0 ∩ Set.Iic bratuCriticalOmega) := by
  rw [Set.Ici_inter_Iic]
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 bratuCriticalOmega)
    continuous_bratuParamCurve.continuousOn fun ω hω ↦ ?_
  rw [interior_Icc] at hω; rw [deriv_bratuParamCurve]
  have hlt : ω * Real.tanh ω < 1 := by
    simpa [bratuCriticalOmega_mul_tanh] using
      strictMonoOn_mul_tanh hω.1.le bratuCriticalOmega_pos.le hω.2
  exact div_pos (mul_pos (mul_pos (by norm_num) hω.1) (sub_pos.mpr hlt))
    (pow_pos (Real.cosh_pos ω) 2)

/-- Strict antitonicity of `bratuParamCurve` on $[\omega^*, \infty)$. -/
theorem strictAntiOn_bratuParamCurve_upper :
    StrictAntiOn bratuParamCurve (Set.Ici bratuCriticalOmega) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici bratuCriticalOmega)
    continuous_bratuParamCurve.continuousOn fun ω hω ↦ ?_
  rw [interior_Ici] at hω; rw [deriv_bratuParamCurve]
  have hgt : 1 < ω * Real.tanh ω := by
    simpa [bratuCriticalOmega_mul_tanh] using
      strictMonoOn_mul_tanh bratuCriticalOmega_pos.le (bratuCriticalOmega_pos.le.trans hω.le) hω
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (bratuCriticalOmega_pos.trans hω))
      (sub_neg.mpr hgt)) (pow_pos (Real.cosh_pos ω) 2)

/-- Global upper bound `bratuParamCurve ω ≤ bratuCriticalC` for all $\omega \in \mathbb{R}$. -/
theorem bratuParamCurve_le_bratuCriticalC (ω : ℝ) :
    bratuParamCurve ω ≤ bratuCriticalC := by
  wlog hω : 0 ≤ ω
  · rw [← bratuParamCurve_neg]; exact this (-ω) (by linarith)
  rw [bratuCriticalC_def]
  rcases le_total ω bratuCriticalOmega with hle | hle
  · exact strictMonoOn_bratuParamCurve_lower.monotoneOn ⟨hω, hle⟩
      ⟨bratuCriticalOmega_pos.le, le_rfl⟩ hle
  · exact strictAntiOn_bratuParamCurve_upper.antitoneOn le_rfl hle hle

/-- Rational enclosure `35138 / 10000 < bratuCriticalC < 35139 / 10000`
matching $C^* \approx 3.513830719$. -/
theorem bratuCriticalC_bounds :
    (35138 / 10000 : ℝ) < bratuCriticalC ∧ bratuCriticalC < (35139 / 10000 : ℝ) := by
  constructor
  · have hb := exp_nat_add_bounds 1 (r := 1 / 5) (by norm_num) 7 (by norm_num)
    rw [show ((1 : ℕ) : ℝ) + 1 / 5 = 6 / 5 by norm_num] at hb
    have hinv : (Real.exp (6 / 5 : ℝ))⁻¹ ≤
        ((2.7182818283 : ℝ) ^ 1 * ((∑ m ∈ Finset.range 7, (1 / 5 : ℝ) ^ m / m.factorial) -
          |(1 / 5 : ℝ)| ^ 7 * (7 + 1) / (Nat.factorial 7 * 7)))⁻¹ :=
      inv_anti₀ (by norm_num [Finset.sum_range_succ, Nat.factorial]) hb.1
    have hcosh : Real.cosh (6 / 5 : ℝ) < (181066 / 100000 : ℝ) := by
      rw [Real.cosh_eq, Real.exp_neg]
      have hsum := div_le_div_of_nonneg_right (add_le_add hb.2 hinv) (by norm_num : (0 : ℝ) ≤ 2)
      exact hsum.trans_lt (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have hval : (35138 / 10000 : ℝ) < bratuParamCurve (6 / 5 : ℝ) := by
      rw [bratuParamCurve_apply, lt_div_iff₀ (pow_pos (Real.cosh_pos _) 2)]
      have hsq := pow_lt_pow_left₀ hcosh (Real.cosh_pos _).le (by norm_num : 2 ≠ 0)
      nlinarith
    exact hval.trans_le (bratuParamCurve_le_bratuCriticalC (6 / 5 : ℝ))
  · rw [bratuCriticalC_eq]
    have hω_sq := pow_lt_pow_left₀ bratuCriticalOmega_bounds.2 bratuCriticalOmega_pos.le
      (by norm_num : 2 ≠ 0)
    linarith

/-- Characterization of the global maximum of `bratuParamCurve` on $[0, \infty)$. -/
theorem isMaxOn_bratuParamCurve_iff {ω : ℝ} (hω : 0 ≤ ω) :
    IsMaxOn bratuParamCurve (Set.Ici 0) ω ↔ ω = bratuCriticalOmega := by
  refine ⟨fun hmax ↦ ?_, fun heq ↦ heq ▸ fun x _ ↦ bratuParamCurve_le_bratuCriticalC x⟩
  have heq : bratuParamCurve ω = bratuParamCurve bratuCriticalOmega :=
    le_antisymm (bratuParamCurve_le_bratuCriticalC ω) (hmax bratuCriticalOmega_pos.le)
  rcases lt_trichotomy ω bratuCriticalOmega with hlt | rfl | hgt
  · exact absurd heq (strictMonoOn_bratuParamCurve_lower ⟨hω, hlt.le⟩
      ⟨bratuCriticalOmega_pos.le, le_rfl⟩ hlt).ne
  · rfl
  · exact absurd heq (strictAntiOn_bratuParamCurve_upper le_rfl hgt.le hgt).ne

private lemma tendsto_bratuParamCurve_atTop : Tendsto bratuParamCurve atTop (𝓝 0) := by
  have hle : ∀ᶠ ω : ℝ in atTop, ‖bratuParamCurve ω‖ ≤ 32 * (ω ^ 2 * Real.exp (-(2 * ω))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with ω hω
    have hcosh : Real.exp ω / 2 ≤ Real.cosh ω := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-ω)]
    have hcosh_sq : Real.exp (2 * ω) / 4 ≤ Real.cosh ω ^ 2 := by
      rw [show Real.exp (2 * ω) / 4 = (Real.exp ω / 2) ^ 2 by
        rw [div_pow, ← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ (by positivity) hcosh 2
    rw [Real.norm_of_nonneg (bratuParamCurve_nonneg ω), bratuParamCurve_apply,
      div_le_iff₀ (pow_pos (Real.cosh_pos ω) 2)]
    calc 8 * ω ^ 2 = 32 * (ω ^ 2 * Real.exp (-(2 * ω))) * (Real.exp (2 * ω) / 4) := by
          rw [Real.exp_neg]; field_simp [(Real.exp_pos (2 * ω)).ne']; ring
      _ ≤ 32 * (ω ^ 2 * Real.exp (-(2 * ω))) * Real.cosh ω ^ 2 := by gcongr
  have hlim : Tendsto (fun ω : ℝ ↦ 32 * (ω ^ 2 * Real.exp (-(2 * ω)))) atTop (𝓝 0) := by
    have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have hscaled : Tendsto (fun ω : ℝ ↦ 8 * ((2 * ω) ^ 2 * Real.exp (-(2 * ω)))) atTop (𝓝 0) := by
      simpa using hcomp.const_mul (8 : ℝ)
    exact hscaled.congr fun ω ↦ by ring
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle hlim

private lemma bratuAnalyticSol1D_strictMono_omega {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun ω ↦ bratuAnalyticSol1D ω x) (Set.Ici 0) := by
  let s : ℝ := |1 - 2 * x|
  have hs_nonneg : 0 ≤ s := abs_nonneg _
  have hs_lt : s < 1 := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
  have hfun : ∀ ω ∈ Set.Ici (0 : ℝ),
      2 * (Real.log (Real.cosh ω) - Real.log (Real.cosh (s * ω))) = bratuAnalyticSol1D ω x := by
    intro ω _
    rw [bratuAnalyticSol1D_eq_sub]
    have hcosh : Real.cosh (ω * (1 - 2 * x)) = Real.cosh (s * ω) := by
      rcases abs_cases (1 - 2 * x) with ⟨habs, _⟩ | ⟨habs, _⟩
      · rw [show s = 1 - 2 * x from habs, mul_comm]
      · rw [show s = -(1 - 2 * x) from habs, show -(1 - 2 * x) * ω = -(ω * (1 - 2 * x)) by ring,
          Real.cosh_neg]
    rw [hcosh]; ring
  refine (strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_).congr hfun
  · exact ((Real.continuous_cosh.log (fun ω ↦ (Real.cosh_pos ω).ne')).sub
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).log
        (fun ω ↦ (Real.cosh_pos _).ne'))).const_mul 2 |>.continuousOn
  · intro ω hω
    rw [interior_Ici] at hω
    have hlog1 := Real.hasDerivAt_log_cosh ω
    have hlog2 := hasDerivAt_log_cosh_comp
      (by simpa using (hasDerivAt_id ω).const_mul s : HasDerivAt (fun y ↦ s * y) s ω)
    have hd : HasDerivAt (fun y ↦ 2 * (Real.log (Real.cosh y) - Real.log (Real.cosh (s * y))))
        (2 * (Real.tanh ω - Real.tanh (s * ω) * s)) ω := (hlog1.sub hlog2).const_mul 2
    rw [hd.deriv]
    rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
    · rw [← hs0, mul_zero, sub_zero]
      exact mul_pos two_pos (by simpa using Real.tanh_strictMono hω)
    · have hlt_arg : s * ω < ω := mul_lt_of_lt_one_left hω hs_lt
      have hta : Real.tanh (s * ω) < Real.tanh ω := Real.tanh_strictMono hlt_arg
      have htb : 0 < Real.tanh (s * ω) := by
        simpa using Real.tanh_strictMono (mul_pos hs_pos hω)
      nlinarith

/-- Lower-branch existence and uniqueness for $0 < C < C^*$. -/
theorem bratu_existsUnique_lower {C : ℝ} (hC_pos : 0 < C) (hC_lt : C < bratuCriticalC) :
    ∃! ω₁ : ℝ, 0 < ω₁ ∧ ω₁ < bratuCriticalOmega ∧ bratuParamCurve ω₁ = C := by
  have hmem : C ∈ Set.Icc (bratuParamCurve 0) (bratuParamCurve bratuCriticalOmega) := by
    rw [bratuParamCurve_zero, ← bratuCriticalC_def]; exact ⟨hC_pos.le, hC_lt.le⟩
  obtain ⟨ω₁, hω₁_mem, hω₁_eq⟩ := intermediate_value_Icc bratuCriticalOmega_pos.le
    continuous_bratuParamCurve.continuousOn hmem
  have hω₁_pos : 0 < ω₁ := lt_of_le_of_ne hω₁_mem.1 fun h0 ↦ by
    rw [← h0, bratuParamCurve_zero] at hω₁_eq; linarith
  have hω₁_lt : ω₁ < bratuCriticalOmega := lt_of_le_of_ne hω₁_mem.2 fun hcr ↦ by
    rw [hcr, ← bratuCriticalC_def] at hω₁_eq; linarith
  refine ⟨ω₁, ⟨hω₁_pos, hω₁_lt, hω₁_eq⟩, fun ω' ⟨hω'_pos, hω'_lt, hω'_eq⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [strictMonoOn_bratuParamCurve_lower ⟨hω'_pos.le, hω'_lt.le⟩
      ⟨hω₁_pos.le, hω₁_lt.le⟩ hlt]
  · linarith [strictMonoOn_bratuParamCurve_lower ⟨hω₁_pos.le, hω₁_lt.le⟩
      ⟨hω'_pos.le, hω'_lt.le⟩ hgt]

/-- Upper-branch existence and uniqueness for $0 < C < C^*$. -/
theorem bratu_existsUnique_upper {C : ℝ} (hC_pos : 0 < C) (hC_lt : C < bratuCriticalC) :
    ∃! ω₂ : ℝ, bratuCriticalOmega < ω₂ ∧ bratuParamCurve ω₂ = C := by
  obtain ⟨M, hM⟩ :=
    (tendsto_bratuParamCurve_atTop.eventually (gt_mem_nhds hC_pos)).exists_forall_of_atTop
  let M' : ℝ := max (bratuCriticalOmega + 1) M
  have hmem : C ∈ Set.Icc (bratuParamCurve M') (bratuParamCurve bratuCriticalOmega) :=
    ⟨(hM M' (le_max_right _ _)).le, by rw [← bratuCriticalC_def]; exact hC_lt.le⟩
  obtain ⟨ω₂, hω₂_mem, hω₂_eq⟩ := intermediate_value_Icc' (le_trans (by linarith) (le_max_left _ _))
    continuous_bratuParamCurve.continuousOn hmem
  have hω₂_gt : bratuCriticalOmega < ω₂ := lt_of_le_of_ne hω₂_mem.1 fun hcr ↦ by
    rw [← hcr, ← bratuCriticalC_def] at hω₂_eq; linarith
  refine ⟨ω₂, ⟨hω₂_gt, hω₂_eq⟩, fun ω' ⟨hω'_gt, hω'_eq⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [strictAntiOn_bratuParamCurve_upper hω'_gt.le hω₂_gt.le hlt]
  · linarith [strictAntiOn_bratuParamCurve_upper hω₂_gt.le hω'_gt.le hgt]

/-- **1D Bratu Bifurcation Multiplicity Theorem**: exact classification of positive parameters
$\omega > 0$ solving $C(\omega) = C$ for $0 < C < C^*$, $C = C^*$, and $C \notin (0, C^*]$,
together with strict ordering $u_{\omega_1}(x) < u_{\omega_2}(x)$ on $(0, 1)$. -/
theorem bratu_multiplicity_theorem (C : ℝ) :
    ((0 < C ∧ C < bratuCriticalC) →
      ∃ ω₁ ω₂ : ℝ, 0 < ω₁ ∧ ω₁ < bratuCriticalOmega ∧ bratuCriticalOmega < ω₂ ∧
        {ω : ℝ | 0 < ω ∧ bratuParamCurve ω = C} = {ω₁, ω₂} ∧
        bratuAnalyticSol1D ω₁ (1 / 2) < bratuAnalyticSol1D ω₂ (1 / 2) ∧
        ∀ x ∈ Set.Ioo (0 : ℝ) 1, bratuAnalyticSol1D ω₁ x < bratuAnalyticSol1D ω₂ x) ∧
    (C = bratuCriticalC →
      {ω : ℝ | 0 < ω ∧ bratuParamCurve ω = C} = {bratuCriticalOmega}) ∧
    ((C ≤ 0 ∨ bratuCriticalC < C) →
      {ω : ℝ | 0 < ω ∧ bratuParamCurve ω = C} = ∅) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hC_pos, hC_lt⟩
    obtain ⟨ω₁, hω₁, hω₁_uniq⟩ := bratu_existsUnique_lower hC_pos hC_lt
    obtain ⟨ω₂, hω₂, hω₂_uniq⟩ := bratu_existsUnique_upper hC_pos hC_lt
    refine ⟨ω₁, ω₂, hω₁.1, hω₁.2.1, hω₂.1, ?_, ?_, ?_⟩
    · ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hω_pos, hω_eq⟩
        rcases lt_trichotomy ω bratuCriticalOmega with hlt | rfl | hgt
        · exact Or.inl (hω₁_uniq ω ⟨hω_pos, hlt, hω_eq⟩)
        · rw [← bratuCriticalC_def] at hω_eq; exact absurd hω_eq hC_lt.ne.symm
        · exact Or.inr (hω₂_uniq ω ⟨hgt, hω_eq⟩)
      · rintro (rfl | rfl)
        · exact ⟨hω₁.1, hω₁.2.2⟩
        · exact ⟨bratuCriticalOmega_pos.trans hω₂.1, hω₂.2⟩
    · exact bratuAnalyticSol1D_strictMono_omega (by norm_num) hω₁.1.le
        (bratuCriticalOmega_pos.trans hω₂.1).le (hω₁.2.1.trans hω₂.1)
    · exact fun x hx ↦ bratuAnalyticSol1D_strictMono_omega hx hω₁.1.le
        (bratuCriticalOmega_pos.trans hω₂.1).le (hω₁.2.1.trans hω₂.1)
  · rintro rfl
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨hω_pos, hω_eq⟩ ↦ (isMaxOn_bratuParamCurve_iff hω_pos.le).mp fun x _ ↦
        hω_eq ▸ bratuParamCurve_le_bratuCriticalC x,
      fun h ↦ h ▸ ⟨bratuCriticalOmega_pos, rfl⟩⟩
  · intro hC
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hω_pos hω_eq
    rcases hC with hle | hgt
    · linarith [bratuParamCurve_pos hω_pos.ne']
    · linarith [bratuParamCurve_le_bratuCriticalC ω]

end BratuMultiplicity

/-! ### 3. Bratu Eigenvalue Problem, Rayleigh Quotient, and Linearization -/

section BratuLinearStability

/-- Pointwise eigenvalue residual $v''(x) + C e^{u(x)} v(x) - \lambda v(x)$ in 1D. -/
def bratuEigenResidual1D (C : ℝ) (u v : ℝ → ℝ) (lam x : ℝ) : ℝ :=
  deriv (deriv v) x + C * Real.exp (u x) * v x - lam * v x

/-- Definitional expansion of `bratuEigenResidual1D`. -/
theorem bratuEigenResidual1D_def (C : ℝ) (u v : ℝ → ℝ) (lam : ℝ) :
    bratuEigenResidual1D C u v lam =
      fun x ↦ deriv (deriv v) x + C * Real.exp (u x) * v x - lam * v x := rfl

/-- Pointwise evaluation of `bratuEigenResidual1D`. -/
@[simp, grind =]
theorem bratuEigenResidual1D_apply (C : ℝ) (u v : ℝ → ℝ) (lam x : ℝ) :
    bratuEigenResidual1D C u v lam x =
      deriv (deriv v) x + C * Real.exp (u x) * v x - lam * v x := rfl

/-- Pointwise eigenvalue residual $\Delta v(\mathbf{x}) + C e^{u(\mathbf{x})} v(\mathbf{x}) -
\lambda v(\mathbf{x})$ in dimension $d$. -/
def bratuEigenResidual {d : ℕ} (C : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Δ v x + C * Real.exp (u x) * v x - lam * v x

/-- Definitional expansion of `bratuEigenResidual`. -/
theorem bratuEigenResidual_def {d : ℕ} (C : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) :
    bratuEigenResidual C u v lam =
      fun x ↦ Δ v x + C * Real.exp (u x) * v x - lam * v x := rfl

/-- Pointwise evaluation of `bratuEigenResidual`. -/
@[simp, grind =]
theorem bratuEigenResidual_apply {d : ℕ} (C : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    bratuEigenResidual C u v lam x = Δ v x + C * Real.exp (u x) * v x - lam * v x := rfl

/-- Rayleigh quotient $\langle v'' + C e^u v, v \rangle / \langle v, v \rangle$ on $[0, 1]$. -/
def bratuRayleighQuotient1D (C : ℝ) (u v : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, (deriv (deriv v) x + C * Real.exp (u x) * v x) * v x) /
    (∫ x in (0 : ℝ)..1, v x ^ 2)

/-- Definitional expansion of `bratuRayleighQuotient1D`. -/
theorem bratuRayleighQuotient1D_def (C : ℝ) (u v : ℝ → ℝ) :
    bratuRayleighQuotient1D C u v =
      (∫ x in (0 : ℝ)..1, (deriv (deriv v) x + C * Real.exp (u x) * v x) * v x) /
        (∫ x in (0 : ℝ)..1, v x ^ 2) := rfl

/-- Rayleigh quotient $\langle \Delta v + C e^u v, v \rangle / \langle v, v \rangle$ on
$(0, 1)^d$. -/
def bratuRayleighQuotient {d : ℕ} (C : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (∫ x in (unitBoxDomain d : Set (EuclideanSpace ℝ (Fin d))),
      (Δ v x + C * Real.exp (u x) * v x) * v x) /
    (∫ x in (unitBoxDomain d : Set (EuclideanSpace ℝ (Fin d))), v x ^ 2)

/-- Definitional expansion of `bratuRayleighQuotient`. -/
theorem bratuRayleighQuotient_def {d : ℕ} (C : ℝ) (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    bratuRayleighQuotient C u v =
      (∫ x in (unitBoxDomain d : Set (EuclideanSpace ℝ (Fin d))),
          (Δ v x + C * Real.exp (u x) * v x) * v x) /
        (∫ x in (unitBoxDomain d : Set (EuclideanSpace ℝ (Fin d))), v x ^ 2) := rfl

/-- Variational compatibility in 1D: any eigenpair $(v, \lambda)$ solving
$v'' + C e^u v = \lambda v$ on $[0, 1]$ with $0 < \int_0^1 v^2\,dx$ satisfies
`bratuRayleighQuotient1D C u v = lam`. -/
theorem bratuRayleighQuotient1D_eq_of_eigenfunction {C : ℝ} {u v : ℝ → ℝ} {lam : ℝ}
    (heig : ∀ x ∈ Set.Icc (0 : ℝ) 1, bratuEigenResidual1D C u v lam x = 0)
    (hnorm : 0 < ∫ x in (0 : ℝ)..1, v x ^ 2) :
    bratuRayleighQuotient1D C u v = lam := by
  rw [bratuRayleighQuotient1D_def]
  have hcongr : (∫ x in (0 : ℝ)..1, (deriv (deriv v) x + C * Real.exp (u x) * v x) * v x) =
      ∫ x in (0 : ℝ)..1, lam * v x ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [sub_eq_zero.mp (heig x hx)]
    ring
  rw [hcongr, intervalIntegral.integral_const_mul, mul_div_cancel_right₀ _ hnorm.ne']

/-- Variational compatibility in dimension $d$: any eigenpair $(v, \lambda)$ solving
$\Delta v + C e^u v = \lambda v$ on $(0, 1)^d$ with $0 < \int_{(0,1)^d} v^2\,d\mathbf{x}$
satisfies `bratuRayleighQuotient C u v = lam`. -/
theorem bratuRayleighQuotient_eq_of_eigenfunction {d : ℕ} {C : ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ}
    (heig : ∀ x ∈ (unitBoxDomain d : Set (EuclideanSpace ℝ (Fin d))),
      bratuEigenResidual C u v lam x = 0)
    (hnorm : 0 < ∫ x in (unitBoxDomain d : Set (EuclideanSpace ℝ (Fin d))), v x ^ 2) :
    bratuRayleighQuotient C u v = lam := by
  rw [bratuRayleighQuotient_def]
  have hcongr :
      (∫ x in (unitBoxDomain d : Set (EuclideanSpace ℝ (Fin d))),
        (Δ v x + C * Real.exp (u x) * v x) * v x) =
        ∫ x in (unitBoxDomain d : Set (EuclideanSpace ℝ (Fin d))), lam * v x ^ 2 := by
    refine MeasureTheory.setIntegral_congr_fun (unitBoxDomain d).isOpen.measurableSet fun x hx ↦ ?_
    rw [sub_eq_zero.mp (heig x hx)]
    ring
  rw [hcongr, MeasureTheory.integral_const_mul, mul_div_cancel_right₀ _ hnorm.ne']

/-- Linearized 1D Bratu residual $w_{xx} + C e^u w - w_t$. -/
def bratuLinearizedResidual1D (C : ℝ) (u : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ deriv (fun z ↦ w z t) y) x + C * Real.exp (u x) * w x t -
    deriv (fun s ↦ w x s) t

/-- Pointwise evaluation of `bratuLinearizedResidual1D`. -/
@[simp, grind =]
theorem bratuLinearizedResidual1D_apply (C : ℝ) (u : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    bratuLinearizedResidual1D C u w x t =
      deriv (fun y ↦ deriv (fun z ↦ w z t) y) x + C * Real.exp (u x) * w x t -
        deriv (fun s ↦ w x s) t := rfl

/-- Linearized $d$-dimensional Bratu residual $\Delta w + C e^u w - w_t$. -/
def bratuLinearizedResidual {d : ℕ} (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  Δ (fun y ↦ w y t) x + C * Real.exp (u x) * w x t - deriv (fun s ↦ w x s) t

/-- Pointwise evaluation of `bratuLinearizedResidual`. -/
@[simp, grind =]
theorem bratuLinearizedResidual_apply {d : ℕ} (C : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    bratuLinearizedResidual C u w x t =
      Δ (fun y ↦ w y t) x + C * Real.exp (u x) * w x t - deriv (fun s ↦ w x s) t := rfl

/-- First variation of the 1D Bratu PDE along $u + \varepsilon w$ at $\varepsilon = 0$. -/
theorem hasDerivAt_bratuResidual1D_linearization {C : ℝ} {u : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {x t : ℝ}
    (hu₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y) (hu₂ : DifferentiableAt ℝ (deriv u) x)
    (hw₁ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ w z t) y)
    (hw₂ : DifferentiableAt ℝ (deriv (fun z ↦ w z t)) x)
    (hwt : DifferentiableAt ℝ (fun s ↦ w x s) t) :
    HasDerivAt (fun ε : ℝ ↦ bratuResidual1D C (fun y s ↦ u y + ε * w y s) x t)
      (bratuLinearizedResidual1D C u w x t) 0 := by
  have hspace : ∀ ε : ℝ,
      deriv (fun y ↦ deriv (fun z ↦ u z + ε * w z t) y) x =
        deriv (deriv u) x + ε * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x := fun ε ↦ by
    have heq : deriv (fun z ↦ u z + ε * w z t) =ᶠ[𝓝 x]
        fun y ↦ deriv u y + ε * deriv (fun z ↦ w z t) y := by
      filter_upwards [hu₁, hw₁] with y hyu hyw
      rw [deriv_fun_add hyu (hyw.const_mul ε), deriv_const_mul ε hyw]
    rw [heq.deriv_eq, deriv_fun_add hu₂ (hw₂.const_mul ε), deriv_const_mul ε hw₂]
  have hfun : (fun ε : ℝ ↦ bratuResidual1D C (fun y s ↦ u y + ε * w y s) x t) =
      fun ε ↦ (deriv (deriv u) x + ε * deriv (fun y ↦ deriv (fun z ↦ w z t) y) x) +
        C * Real.exp (u x + ε * w x t) - ε * deriv (fun s ↦ w x s) t := by
    ext ε; rw [bratuResidual1D_apply, hspace ε, deriv_const_add, deriv_const_mul ε hwt]
  rw [hfun]
  have hd1 := ((hasDerivAt_id (0 : ℝ)).mul_const
    (deriv (fun y ↦ deriv (fun z ↦ w z t) y) x)).const_add (deriv (deriv u) x)
  have hd2 := ((((hasDerivAt_id (0 : ℝ)).mul_const (w x t)).const_add (u x)).exp).const_mul C
  have hd3 := (hasDerivAt_id (0 : ℝ)).mul_const (deriv (fun s ↦ w x s) t)
  exact ((hd1.add hd2).sub hd3).congr_deriv (by simp [mul_assoc])

/-- First variation of the $d$-dimensional Bratu PDE along $u + \varepsilon w$ at
$\varepsilon = 0$. -/
theorem hasDerivAt_bratuResidual_linearization {d : ℕ} {C : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 (fun y ↦ w y t) x)
    (hwt : DifferentiableAt ℝ (fun s ↦ w x s) t) :
    HasDerivAt (fun ε : ℝ ↦ bratuResidual C (fun y s ↦ u y + ε * w y s) x t)
      (bratuLinearizedResidual C u w x t) 0 := by
  have hspace : ∀ ε : ℝ,
      Δ (fun y ↦ u y + ε * w y t) x = Δ u x + ε * Δ (fun y ↦ w y t) x := fun ε ↦ by
    have hadd : (fun y ↦ u y + ε * w y t) = u + ε • (fun y ↦ w y t) := rfl
    have hsm : ContDiffAt ℝ 2 (ε • (fun y ↦ w y t)) x := contDiffAt_const.smul hw
    rw [hadd, hu.laplacian_add hsm, InnerProductSpace.laplacian_smul ε hw, smul_eq_mul]
  have hfun : (fun ε : ℝ ↦ bratuResidual C (fun y s ↦ u y + ε * w y s) x t) =
      fun ε ↦ (Δ u x + ε * Δ (fun y ↦ w y t) x) + C * Real.exp (u x + ε * w x t) -
        ε * deriv (fun s ↦ w x s) t := by
    ext ε; rw [bratuResidual_apply, hspace ε, deriv_const_add, deriv_const_mul ε hwt]
  rw [hfun]
  have hd1 := ((hasDerivAt_id (0 : ℝ)).mul_const (Δ (fun y ↦ w y t) x)).const_add (Δ u x)
  have hd2 := ((((hasDerivAt_id (0 : ℝ)).mul_const (w x t)).const_add (u x)).exp).const_mul C
  have hd3 := (hasDerivAt_id (0 : ℝ)).mul_const (deriv (fun s ↦ w x s) t)
  exact ((hd1.add hd2).sub hd3).congr_deriv (by simp [mul_assoc])

/-- First variation of `bratuSpatialResidual` along $u + \varepsilon v$ at $\varepsilon = 0$. -/
theorem hasDerivAt_bratuSpatialResidual_linearization {d : ℕ} {C : ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    HasDerivAt (fun ε : ℝ ↦ bratuSpatialResidual C (fun y ↦ u y + ε * v y) x)
      (Δ v x + C * Real.exp (u x) * v x) 0 := by
  have h := hasDerivAt_bratuResidual_linearization (C := C) (u := u)
    (w := fun y _ ↦ v y) (x := x) (t := 0) hu hv (differentiableAt_const _)
  simpa [bratuResidual_apply, bratuSpatialResidual_apply, bratuLinearizedResidual_apply] using h

private lemma hasDerivAt_exp_mul_const (lam v x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s) * v) (lam * Real.exp (lam * x) * v) x := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (lam * s)) (Real.exp (lam * x) * lam) x :=
    (Real.hasDerivAt_exp (lam * x)).comp x (by simpa using (hasDerivAt_id x).const_mul lam)
  exact (h1.mul_const v).congr_deriv (by ring)

/-- Exponential-mode separation of variables in 1D for the linearized Bratu residual. -/
theorem bratuLinearizedResidual1D_exp_ansatz (C : ℝ) (u v : ℝ → ℝ) (lam x t : ℝ) :
    bratuLinearizedResidual1D C u (fun y s ↦ Real.exp (lam * s) * v y) x t =
      Real.exp (lam * t) * bratuEigenResidual1D C u v lam x := by
  rw [bratuLinearizedResidual1D_apply, bratuEigenResidual1D_apply]
  have hx1 : deriv (fun z ↦ Real.exp (lam * t) * v z) =
      fun z ↦ Real.exp (lam * t) * deriv v z :=
    funext fun z ↦ deriv_const_mul_field (Real.exp (lam * t))
  have hx2 : deriv (fun y ↦ deriv (fun z ↦ Real.exp (lam * t) * v z) y) x =
      Real.exp (lam * t) * deriv (deriv v) x := by
    rw [hx1, deriv_const_mul_field]
  rw [hx2, (hasDerivAt_exp_mul_const lam (v x) t).deriv]
  ring

/-- Exponential-mode separation of variables in dimension $d$ for the linearized Bratu residual. -/
theorem bratuLinearizedResidual_exp_ansatz {d : ℕ} (C : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hv : ContDiffAt ℝ 2 v x) :
    bratuLinearizedResidual C u (fun y s ↦ Real.exp (lam * s) * v y) x t =
      Real.exp (lam * t) * bratuEigenResidual C u v lam x := by
  rw [bratuLinearizedResidual_apply, bratuEigenResidual_apply]
  have hsmul : (fun y ↦ Real.exp (lam * t) * v y) = Real.exp (lam * t) • v := rfl
  rw [hsmul, InnerProductSpace.laplacian_smul _ hv, smul_eq_mul,
    (hasDerivAt_exp_mul_const lam (v x) t).deriv]
  ring

/-- Vanishing equivalence for the exponential ansatz
$w(\mathbf{x}, t) = e^{\lambda t} v(\mathbf{x})$. -/
theorem bratuLinearizedResidual_exp_ansatz_eq_zero_iff {d : ℕ} (C : ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    (hv : ContDiffAt ℝ 2 v x) :
    bratuLinearizedResidual C u (fun y s ↦ Real.exp (lam * s) * v y) x t = 0 ↔
      bratuEigenResidual C u v lam x = 0 := by
  rw [bratuLinearizedResidual_exp_ansatz C u v lam x t hv, mul_eq_zero]
  simp [(Real.exp_pos (lam * t)).ne']

end BratuLinearStability

end Papers.arxiv_2407_19707
