module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Bolle, Ibrahim Jarra, Jeffery A.
   Secrest, "An Exposition on the Kaniadakis \kappa-Deformed Decay Differential Equation",
   arXiv:2409.16372 (v2), https://arxiv.org/abs/2409.16372. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16372.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized $\kappa$-Deformed Equations and Transport PDEs (`arXiv:2409.16372v2`, §9)

Formalizes Section 9 (Conclusions: $\beta$-deformed $\kappa$-decay ODE, classical and
$\kappa$-deformed logistic ODEs, and coordinate reductions for the $\kappa$-advection,
$\kappa$-wave, $\kappa$-diffusion, and $\kappa$-Fokker–Planck PDEs) of Bolle, Jarra, and
Secrest (`arXiv:2409.16372v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2409.16372».SolvesBetaKappaDecayODE`,
  `Papers.«arxiv-2409.16372».solvesBetaKappaDecayODE_iff_rescale`,
  `Papers.«arxiv-2409.16372».solvesBetaKappaDecayODE_iff_eq_kExp_neg`: $\beta$-deformed
  $\kappa$-decay ODE and global IVP uniqueness.
* `Papers.«arxiv-2409.16372».SolvesLogisticODE`,
  `Papers.«arxiv-2409.16372».SolvesKappaLogisticODE`,
  `Papers.«arxiv-2409.16372».SolvesParamKappaLogisticODE`,
  `Papers.«arxiv-2409.16372».kDualNum_reparam_solvesLogisticODE_iff`,
  `Papers.«arxiv-2409.16372».solvesLogisticODE_iff_eq_inv_one_add_exp_neg`,
  `Papers.«arxiv-2409.16372».solvesKappaLogisticODE_iff_eq_inv_one_add_kExp_neg`,
  `Papers.«arxiv-2409.16372».solvesParamKappaLogisticODE_iff_eq`: classical, unit-parameter, and
  $(r, C)$-parameterized $\kappa$-logistic ODEs with unconditional global IVP uniqueness.
* `Papers.«arxiv-2409.16372».kPullback`,
  `Papers.«arxiv-2409.16372».solvesKAdvectionPDE_kPullback_iff`,
  `Papers.«arxiv-2409.16372».solvesKWavePDE_kPullback_iff`,
  `Papers.«arxiv-2409.16372».solvesKDiffusionPDE_kPullback_iff`,
  `Papers.«arxiv-2409.16372».solvesKFokkerPlanckPDE_kPullback_iff`: exact coordinate equivalences
  and explicit solutions for the four $\kappa$-deformed transport PDEs.

## Source correspondence

`IOPLaTeXGuidelines.tex` (`arXiv:2409.16372v2`):
* Lines 633–643 (§9, `eqn:beta_k_decay`): `SolvesBetaKappaDecayODE`,
  `solvesBetaKappaDecayODE_iff_add_eq_zero`, `solvesBetaKappaDecayODE_one_iff`,
  `solvesBetaKappaDecayODE_iff_rescale`, `solvesBetaKappaDecayODE_iff_eq_kExp_neg`.
* Lines 653–664 (§9, `eqn:kappa_logistic`): `SolvesLogisticODE`, `SolvesKappaLogisticODE`,
  `solvesKappaLogisticODE_iff_mul_sqrt`, `solvesKappaLogisticODE_zero_param_iff`,
  `kDualNum_reparam_solvesLogisticODE_iff`, `solvesLogisticODE_inv_one_add_exp_neg`,
  `solvesKappaLogisticODE_inv_one_add_kExp_neg`, `solvesLogisticODE_iff_eq_inv_one_add_exp_neg`,
  `solvesKappaLogisticODE_iff_eq_inv_one_add_kExp_neg`, `SolvesParamKappaLogisticODE`,
  `solvesParamKappaLogisticODE_one_one_iff`, `solvesParamKappaLogisticODE_iff_eq`.
* Lines 665–688 (§9, transport PDEs): `kPullback`, `SolvesAdvectionPDE`, `SolvesKAdvectionPDE`,
  `solvesKAdvectionPDE_kPullback_iff`, `solvesKAdvectionPDE_iff_reparam`,
  `solvesKAdvectionPDE_travelingWave`, `SolvesWavePDE`, `SolvesKWavePDE`,
  `solvesKWavePDE_kPullback_iff`, `solvesKWavePDE_iff_reparam`, `solvesKWavePDE_dAlembert`,
  `SolvesDiffusionPDE`, `SolvesKDiffusionPDE`, `solvesKDiffusionPDE_kPullback_iff`,
  `solvesKDiffusionPDE_iff_reparam`, `solvesKDiffusionPDE_exp_mode`, `SolvesFokkerPlanckPDE`,
  `SolvesKFokkerPlanckPDE`, `solvesKFokkerPlanckPDE_kPullback_iff`,
  `solvesKFokkerPlanckPDE_iff_reparam`, `solvesKFokkerPlanckPDE_drift_zero_iff`,
  `solvesKFokkerPlanckPDE_exp_mode`.

## Source discrepancies

None in Section 9 (`arXiv:2409.16372v2`, lines 633–691).
-/

public section

open Filter Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2409_16372

private lemma sqrt_one_add_sq_pos (κ x : ℝ) : 0 < √(1 + κ ^ 2 * x ^ 2) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma hasDerivAt_inv_sqrt_one_add_sq (κ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (√(1 + κ ^ 2 * s ^ 2))⁻¹)
      (-(κ ^ 2 * t) / (1 + κ ^ 2 * t ^ 2) / √(1 + κ ^ 2 * t ^ 2)) t := by
  have hpos : 0 < 1 + κ ^ 2 * t ^ 2 := by positivity
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 + κ ^ 2 * s ^ 2) (2 * κ ^ 2 * t) t := by
    simpa using (((hasDerivAt_pow 2 t).const_mul (κ ^ 2)).const_add 1).congr_deriv (by ring)
  have hsqrt : HasDerivAt (fun s : ℝ ↦ √(1 + κ ^ 2 * s ^ 2))
      (κ ^ 2 * t / √(1 + κ ^ 2 * t ^ 2)) t :=
    (HasDerivAt.sqrt hinner hpos.ne').congr_deriv (by ring)
  refine (hsqrt.inv (sqrt_one_add_sq_pos κ t).ne').congr_deriv ?_
  set w : ℝ := √(1 + κ ^ 2 * t ^ 2)
  have hw2 : w ^ 2 = 1 + κ ^ 2 * t ^ 2 := Real.sq_sqrt hpos.le
  have hne : w ≠ 0 := (sqrt_one_add_sq_pos κ t).ne'
  field_simp [hne]; rw [hw2]

/-! ### 1. $\beta$-Deformed $\kappa$-Decay ODE (§9) -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ solves the $\beta$-deformed $\kappa$-decay ODE
$\frac{\mathrm{d}f}{\mathrm{d}x} + \frac{\beta}{\sqrt{1 + \kappa^2 \beta^2 x^2}} f(x) = 0$. -/
def SolvesBetaKappaDecayODE (κ β : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasDerivAt f (-(β * f x) / √(1 + κ ^ 2 * β ^ 2 * x ^ 2)) x

/-- Pointwise characterization of `SolvesBetaKappaDecayODE`. -/
lemma solvesBetaKappaDecayODE_iff (κ β : ℝ) (f : ℝ → ℝ) :
    SolvesBetaKappaDecayODE κ β f ↔
      ∀ x : ℝ, HasDerivAt f (-(β * f x) / √(1 + κ ^ 2 * β ^ 2 * x ^ 2)) x := by
  rfl

/-- Additive form $\frac{\mathrm{d}f}{\mathrm{d}x} +
\frac{\beta}{\sqrt{1 + \kappa^2 \beta^2 x^2}} f(x) = 0$ matching `eqn:beta_k_decay`
(line 636). -/
theorem solvesBetaKappaDecayODE_iff_add_eq_zero (κ β : ℝ) (f : ℝ → ℝ) :
    SolvesBetaKappaDecayODE κ β f ↔
      ∀ x : ℝ, ∃ d : ℝ,
        HasDerivAt f d x ∧ d + β / √(1 + κ ^ 2 * β ^ 2 * x ^ 2) * f x = 0 := by
  rw [solvesBetaKappaDecayODE_iff]
  refine ⟨fun hf x ↦ ⟨_, hf x, by ring⟩, fun hf x ↦ ?_⟩
  obtain ⟨d, hd, heq⟩ := hf x
  rw [show d = -(β * f x) / √(1 + κ ^ 2 * β ^ 2 * x ^ 2) by
    rw [eq_neg_of_add_eq_zero_left heq]; ring] at hd
  exact hd

/-- At $\beta = 1$, `SolvesBetaKappaDecayODE` reduces to `SolvesKappaDecayODE`. -/
theorem solvesBetaKappaDecayODE_one_iff (κ : ℝ) (f : ℝ → ℝ) :
    SolvesBetaKappaDecayODE κ 1 f ↔ SolvesKappaDecayODE κ f := by
  rw [solvesBetaKappaDecayODE_iff, solvesKappaDecayODE_iff]; simp

/-- Rescaling equivalence for $\beta \ne 0$: $f$ solves `SolvesBetaKappaDecayODE κ β` if and
only if $u \mapsto f(u / \beta)$ solves `SolvesKappaDecayODE κ`. -/
theorem solvesBetaKappaDecayODE_iff_rescale {κ β : ℝ} (hβ : β ≠ 0) (f : ℝ → ℝ) :
    SolvesBetaKappaDecayODE κ β f ↔ SolvesKappaDecayODE κ (fun u ↦ f (u / β)) := by
  rw [solvesBetaKappaDecayODE_iff, solvesKappaDecayODE_iff]
  constructor
  · intro hf u
    have hlin : HasDerivAt (fun s : ℝ ↦ s / β) (1 / β) u := by
      simpa using (hasDerivAt_id' u).div_const β
    refine ((hf (u / β)).comp u hlin).congr_deriv ?_
    rw [show κ ^ 2 * β ^ 2 * (u / β) ^ 2 = κ ^ 2 * u ^ 2 by field_simp [hβ]]; field_simp [hβ]
  · intro hg x
    have hlin : HasDerivAt (fun s : ℝ ↦ β * s) β x := by
      simpa using (hasDerivAt_id' x).const_mul β
    have hcomp := (hg (β * x)).comp x hlin
    rw [show (fun u ↦ f (u / β)) ∘ (fun s ↦ β * s) = f by ext s; simp [mul_div_cancel_left₀ _ hβ],
      mul_div_cancel_left₀ _ hβ] at hcomp
    refine hcomp.congr_deriv ?_
    rw [show κ ^ 2 * (β * x) ^ 2 = κ ^ 2 * β ^ 2 * x ^ 2 by ring]; ring

/-- Global uniqueness and existence for the $\beta$-deformed $\kappa$-decay IVP:
`SolvesBetaKappaDecayODE κ β f ∧ f 0 = 1 ↔ ∀ x, f x = Real.kExp κ (-β * x)`. -/
theorem solvesBetaKappaDecayODE_iff_eq_kExp_neg (κ β : ℝ) (f : ℝ → ℝ) :
    (SolvesBetaKappaDecayODE κ β f ∧ f 0 = 1) ↔ ∀ x : ℝ, f x = Real.kExp κ (-β * x) := by
  constructor
  · rintro ⟨hf, hf0⟩ x
    rw [solvesBetaKappaDecayODE_iff] at hf
    have hderiv : ∀ t : ℝ, HasDerivAt (fun u ↦ f u * Real.kExp κ (β * u)) 0 t := fun t ↦ by
      have hlin : HasDerivAt (fun u : ℝ ↦ β * u) β t := by
        simpa using (hasDerivAt_id' t).const_mul β
      have hk : HasDerivAt (fun u ↦ Real.kExp κ (β * u))
          (β * Real.kExp κ (β * t) / √(1 + κ ^ 2 * β ^ 2 * t ^ 2)) t :=
        ((Real.hasDerivAt_kExp κ (β * t)).comp t hlin).congr_deriv
          (by rw [show κ ^ 2 * (β * t) ^ 2 = κ ^ 2 * β ^ 2 * t ^ 2 by ring]; ring)
      exact ((hf t).mul hk).congr_deriv (by ring)
    have hfx := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) x 0
    rw [hf0, mul_zero, Real.kExp_zero, mul_one] at hfx
    rw [eq_div_of_mul_eq (Real.kExp_ne_zero κ (β * x)) hfx, one_div, ← Real.kExp_neg]; ring_nf
  · intro h
    have hf : f = fun x ↦ Real.kExp κ (-β * x) := funext h; subst hf
    refine ⟨(solvesBetaKappaDecayODE_iff _ _ _).mpr fun x ↦ ?_, by simp⟩
    have hlin : HasDerivAt (fun t : ℝ ↦ β * t) β x := by
      simpa using (hasDerivAt_id' x).const_mul β
    have hc := (Real.hasDerivAt_kExp_neg κ (β * x)).comp x hlin
    rw [show (fun t : ℝ ↦ Real.kExp κ (-t)) ∘ (fun t : ℝ ↦ β * t) =
        fun t ↦ Real.kExp κ (-β * t) by ext t; simp] at hc
    refine hc.congr_deriv ?_
    rw [show κ ^ 2 * (β * x) ^ 2 = κ ^ 2 * β ^ 2 * x ^ 2 by ring,
      show -(β * x) = -β * x by ring]; ring

/-! ### 2. Classical and $\kappa$-Deformed Logistic ODEs (§9) -/

/-- A function $f : \mathbb{R} \to \mathbb{R}$ solves the standard logistic ODE
$f'(x) = f(x)(1 - f(x))$. -/
def SolvesLogisticODE (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasDerivAt f (f x * (1 - f x)) x

/-- Pointwise characterization of `SolvesLogisticODE`. -/
lemma solvesLogisticODE_iff (f : ℝ → ℝ) :
    SolvesLogisticODE f ↔ ∀ x : ℝ, HasDerivAt f (f x * (1 - f x)) x := by
  rfl

/-- A function $f : \mathbb{R} \to \mathbb{R}$ solves the $\kappa$-deformed logistic ODE
$\sqrt{1 + \kappa^2 x^2}\,f'(x) = f(x)(1 - f(x))$. -/
def SolvesKappaLogisticODE (κ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasDerivAt f (f x * (1 - f x) / √(1 + κ ^ 2 * x ^ 2)) x

/-- Pointwise characterization of `SolvesKappaLogisticODE`. -/
lemma solvesKappaLogisticODE_iff (κ : ℝ) (f : ℝ → ℝ) :
    SolvesKappaLogisticODE κ f ↔
      ∀ x : ℝ, HasDerivAt f (f x * (1 - f x) / √(1 + κ ^ 2 * x ^ 2)) x := by
  rfl

/-- Equivalent multiplied form $\sqrt{1 + \kappa^2 x^2}\,f'(x) = f(x)(1 - f(x))$ matching line
657 of the paper. -/
theorem solvesKappaLogisticODE_iff_mul_sqrt (κ : ℝ) (f : ℝ → ℝ) :
    SolvesKappaLogisticODE κ f ↔
      ∀ x : ℝ, ∃ d : ℝ, HasDerivAt f d x ∧ √(1 + κ ^ 2 * x ^ 2) * d = f x * (1 - f x) := by
  rw [solvesKappaLogisticODE_iff]
  refine ⟨fun hf x ↦ ⟨_, hf x, by field_simp [(sqrt_one_add_sq_pos κ x).ne']⟩, fun hf x ↦ ?_⟩
  obtain ⟨d, hd, heq⟩ := hf x
  rw [show d = f x * (1 - f x) / √(1 + κ ^ 2 * x ^ 2) by
    field_simp [(sqrt_one_add_sq_pos κ x).ne']; linarith] at hd
  exact hd

/-- At $\kappa = 0$, `SolvesKappaLogisticODE` reduces to `SolvesLogisticODE`. -/
theorem solvesKappaLogisticODE_zero_param_iff (f : ℝ → ℝ) :
    SolvesKappaLogisticODE 0 f ↔ SolvesLogisticODE f := by
  rw [solvesKappaLogisticODE_iff, solvesLogisticODE_iff]; simp

/-- Dual $\kappa$-number reparametrization: $u \mapsto f(u^{\{\kappa\}})$ solves the standard
logistic ODE if and only if $f$ solves the $\kappa$-deformed logistic ODE. -/
theorem kDualNum_reparam_solvesLogisticODE_iff (κ : ℝ) (f : ℝ → ℝ) :
    SolvesLogisticODE (fun u ↦ f (Real.kDualNum κ u)) ↔ SolvesKappaLogisticODE κ f := by
  rw [solvesLogisticODE_iff, solvesKappaLogisticODE_iff]
  constructor
  · intro hg x
    have hcomp := (hg (Real.kNum κ x)).comp x (Real.hasDerivAt_kNum κ x)
    rw [show (fun u ↦ f (Real.kDualNum κ u)) ∘ Real.kNum κ = f by ext t; simp,
      Real.kDualNum_kNum] at hcomp
    exact hcomp.congr_deriv (by ring)
  · intro hf u
    refine ((hf (Real.kDualNum κ u)).comp u (Real.hasDerivAt_kDualNum κ u)).congr_deriv ?_
    rw [Real.sqrt_one_add_sq_kDualNum]; field_simp [(Real.cosh_pos _).ne']

/-- Explicit solution $f(x) = (1 + \exp(-x))^{-1}$ to the standard logistic ODE with
$f(0) = 1/2$. -/
theorem solvesLogisticODE_inv_one_add_exp_neg :
    SolvesLogisticODE (fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹) ∧
      (1 + Real.exp (-(0 : ℝ)))⁻¹ = 1 / 2 := by
  refine ⟨(solvesLogisticODE_iff _).mpr fun x ↦ ?_, by norm_num⟩
  have hne : 1 + Real.exp (-x) ≠ 0 := by positivity
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-x)) x :=
    (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_add 1).congr_deriv (by ring)
  refine (hexp.inv hne).congr_deriv ?_; field_simp [hne]; ring

/-- Explicit solution $f(x) = (1 + \exp_\kappa(-x))^{-1}$ to the $\kappa$-logistic ODE with
$f(0) = 1/2$. -/
theorem solvesKappaLogisticODE_inv_one_add_kExp_neg (κ : ℝ) :
    SolvesKappaLogisticODE κ (fun x : ℝ ↦ (1 + Real.kExp κ (-x))⁻¹) ∧
      (1 + Real.kExp κ (-(0 : ℝ)))⁻¹ = 1 / 2 := by
  refine ⟨(solvesKappaLogisticODE_iff _ _).mpr fun x ↦ ?_, by simp; norm_num⟩
  have hne : 1 + Real.kExp κ (-x) ≠ 0 := by linarith [Real.kExp_pos κ (-x)]
  refine ((Real.hasDerivAt_kExp_neg κ x).const_add 1 |>.inv hne).congr_deriv ?_
  field_simp [hne]; ring

/-- Unconditional global well-posedness of the standard logistic IVP with $f(0) = 1/2$:
`SolvesLogisticODE f ∧ f 0 = 1 / 2 ↔ ∀ x, f x = (1 + Real.exp (-x))⁻¹`. -/
theorem solvesLogisticODE_iff_eq_inv_one_add_exp_neg (f : ℝ → ℝ) :
    (SolvesLogisticODE f ∧ f 0 = 1 / 2) ↔ ∀ x : ℝ, f x = (1 + Real.exp (-x))⁻¹ := by
  constructor
  · rintro ⟨hf, hf0⟩ x
    rw [solvesLogisticODE_iff] at hf
    have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun t ↦ (hf t).continuousAt
    let K : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f s
    have hK_deriv : ∀ t : ℝ, HasDerivAt K (f t) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
        (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
    let H : ℝ → ℝ := fun t ↦ t - K t
    have hH_deriv : ∀ t : ℝ, HasDerivAt H (1 - f t) t := fun t ↦
      (hasDerivAt_id' t).sub (hK_deriv t)
    have h1_deriv : ∀ t : ℝ, HasDerivAt (fun u ↦ f u * Real.exp (-H u)) 0 t := fun t ↦ by
      have hnegH : HasDerivAt (fun u ↦ -H u) (-(1 - f t)) t :=
        ((hasDerivAt_neg (H t)).comp t (hH_deriv t)).congr_deriv (by ring)
      have hexp := (Real.hasDerivAt_exp (-H t)).comp t hnegH
      change HasDerivAt (fun u ↦ Real.exp (-H u)) (Real.exp (-H t) * -(1 - f t)) t at hexp
      exact ((hf t).mul hexp).congr_deriv (by ring)
    have h2_deriv : ∀ t : ℝ, HasDerivAt (fun u ↦ (1 - f u) * Real.exp (K u)) 0 t := fun t ↦ by
      have hexp : HasDerivAt (fun u ↦ Real.exp (K u)) (Real.exp (K t) * f t) t :=
        (Real.hasDerivAt_exp (K t)).comp t (hK_deriv t)
      exact (((hf t).const_sub 1).mul hexp).congr_deriv (by ring)
    have hK0 : K 0 = 0 := by simp [K]
    have hH0 : H 0 = 0 := by simp [H, hK0]
    have h1_const : f x * Real.exp (-H x) = 1 / 2 := by
      simpa [hf0, hH0] using is_const_of_deriv_eq_zero (fun u ↦ (h1_deriv u).differentiableAt)
        (fun u ↦ (h1_deriv u).deriv) x 0
    have h2_const : (1 - f x) * Real.exp (K x) = 1 / 2 := by
      have hc := is_const_of_deriv_eq_zero (fun u ↦ (h2_deriv u).differentiableAt)
        (fun u ↦ (h2_deriv u).deriv) x 0
      rw [hf0, hK0, Real.exp_zero, mul_one] at hc; linarith
    have hexp_eq : Real.exp (-H x) = Real.exp (-x) * Real.exp (K x) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [H]
      ring
    have heq : f x * Real.exp (-x) * Real.exp (K x) = (1 - f x) * Real.exp (K x) := by
      rw [mul_assoc, ← hexp_eq, h1_const, h2_const]
    exact eq_inv_of_mul_eq_one_left (by linarith [mul_right_cancel₀ (Real.exp_pos (K x)).ne' heq])
  · intro h
    have hf : f = fun x ↦ (1 + Real.exp (-x))⁻¹ := funext h
    subst hf
    exact solvesLogisticODE_inv_one_add_exp_neg

/-- Unconditional global well-posedness of the $\kappa$-deformed logistic IVP with $f(0) = 1/2$:
`SolvesKappaLogisticODE κ f ∧ f 0 = 1 / 2 ↔ ∀ x, f x = (1 + Real.kExp κ (-x))⁻¹`. -/
theorem solvesKappaLogisticODE_iff_eq_inv_one_add_kExp_neg (κ : ℝ) (f : ℝ → ℝ) :
    (SolvesKappaLogisticODE κ f ∧ f 0 = 1 / 2) ↔
      ∀ x : ℝ, f x = (1 + Real.kExp κ (-x))⁻¹ := by
  constructor
  · rintro ⟨hf, hf0⟩ x
    have hg : SolvesLogisticODE (fun u ↦ f (Real.kDualNum κ u)) :=
      (kDualNum_reparam_solvesLogisticODE_iff κ f).mpr hf
    have hsol := (solvesLogisticODE_iff_eq_inv_one_add_exp_neg _).mp
      ⟨hg, by simpa using hf0⟩ (Real.kNum κ x)
    rw [Real.kDualNum_kNum] at hsol
    rw [hsol, Real.kExp_def]
    dsimp only
    rw [Real.kNum_neg]
  · intro h
    have hf : f = fun x ↦ (1 + Real.kExp κ (-x))⁻¹ := funext h
    subst hf
    exact solvesKappaLogisticODE_inv_one_add_kExp_neg κ

/-- Parameterized $\kappa$-deformed logistic ODE with growth rate $r$ and carrying capacity $C$
(lines 657–662): $\sqrt{1 + \kappa^2 x^2}\,f'(x) = r\,f(x)(1 - f(x) / C)$. -/
def SolvesParamKappaLogisticODE (κ r C : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, HasDerivAt f (r * f x * (1 - f x / C) / √(1 + κ ^ 2 * x ^ 2)) x

/-- At unit growth rate $r = 1$ and carrying capacity $C = 1$, `SolvesParamKappaLogisticODE`
reduces to `SolvesKappaLogisticODE`. -/
theorem solvesParamKappaLogisticODE_one_one_iff (κ : ℝ) (f : ℝ → ℝ) :
    SolvesParamKappaLogisticODE κ 1 1 f ↔ SolvesKappaLogisticODE κ f := by
  simp [SolvesParamKappaLogisticODE, SolvesKappaLogisticODE]

/-- Global IVP uniqueness for the parameterized $\kappa$-logistic ODE ($C \ne 0$, $r \ne 0$) with
initial value $f(0) = C / 2$:
$f(x) = \frac{C}{1 + \exp(-r x_{\{\kappa\}})}$. -/
theorem solvesParamKappaLogisticODE_iff_eq {κ r C : ℝ} (hr : r ≠ 0) (hC : C ≠ 0) (f : ℝ → ℝ) :
    (SolvesParamKappaLogisticODE κ r C f ∧ f 0 = C / 2) ↔
      ∀ x : ℝ, f x = C / (1 + Real.exp (-r * Real.kNum κ x)) := by
  let g : ℝ → ℝ := fun u ↦ f (Real.kDualNum κ (u / r)) / C
  constructor
  · rintro ⟨hf, hf0⟩ x
    have hg_ode : SolvesLogisticODE g := by
      rw [solvesLogisticODE_iff]
      intro u
      have hlin : HasDerivAt (fun s : ℝ ↦ s / r) (1 / r) u := by
        simpa using (hasDerivAt_id' u).div_const r
      have hk : HasDerivAt (fun s : ℝ ↦ Real.kDualNum κ (s / r))
          (Real.cosh (κ * (u / r)) / r) u := by
        simpa [Function.comp_def, div_eq_mul_inv] using
          (Real.hasDerivAt_kDualNum κ (u / r)).comp u hlin
      have hfu := ((hf (Real.kDualNum κ (u / r))).comp u hk).div_const C
      refine hfu.congr_deriv ?_
      dsimp [g]
      rw [Real.sqrt_one_add_sq_kDualNum]
      field_simp [hr, hC, (Real.cosh_pos _).ne']
    have hg0 : g 0 = 1 / 2 := by
      dsimp [g]
      rw [zero_div, Real.kDualNum_zero, hf0]
      field_simp [hC]
    have hsol := (solvesLogisticODE_iff_eq_inv_one_add_exp_neg g).mp ⟨hg_ode, hg0⟩
      (r * Real.kNum κ x)
    dsimp [g] at hsol
    rw [mul_div_cancel_left₀ _ hr, Real.kDualNum_kNum] at hsol
    have hmul := congrArg (fun z ↦ C * z) hsol
    rw [mul_div_cancel₀ _ hC] at hmul
    rw [hmul, div_eq_mul_inv, neg_mul]
  · intro h
    have hf_eq : f = fun x ↦ C / (1 + Real.exp (-r * Real.kNum κ x)) := funext h
    subst hf_eq
    refine ⟨fun x ↦ ?_, ?_⟩
    · have hne : 1 + Real.exp (-r * Real.kNum κ x) ≠ 0 := by positivity
      have hk : HasDerivAt (fun t ↦ -r * Real.kNum κ t) (-r / √(1 + κ ^ 2 * x ^ 2)) x :=
        ((Real.hasDerivAt_kNum κ x).const_mul (-r)).congr_deriv (by ring)
      have hden : HasDerivAt (fun t ↦ 1 + Real.exp (-r * Real.kNum κ t))
          (Real.exp (-r * Real.kNum κ x) * (-r / √(1 + κ ^ 2 * x ^ 2))) x :=
        hk.exp.const_add 1
      refine (((hden.inv hne).const_mul C).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by
          dsimp
          rw [div_eq_mul_inv])).congr_deriv ?_
      have hsqrt : √(1 + κ ^ 2 * x ^ 2) ≠ 0 := (sqrt_one_add_sq_pos κ x).ne'
      dsimp only
      field_simp [hC, hne, hsqrt]
      ring
    · simp
      ring

/-! ### 3. Transport Phenomena PDE Coordinate Reductions (§9) -/

/-- Coordinate pullback $f(x, t) = U(x_{\{\kappa\}}, t)$ reducing $\kappa$-deformed transport
PDEs in physical space $(x, t)$ to standard constant-coefficient PDEs in the $\kappa$-number
coordinate $(y, t) = (x_{\{\kappa\}}, t)$. -/
noncomputable def kPullback (κ : ℝ) (U : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  U (Real.kNum κ x) t

/-- Function-level unfolding of `kPullback`. -/
lemma kPullback_def (κ : ℝ) (U : ℝ → ℝ → ℝ) :
    kPullback κ U = fun x t ↦ U (Real.kNum κ x) t := by
  rfl

/-- Pointwise evaluation of `kPullback`. -/
@[simp]
theorem kPullback_apply (κ : ℝ) (U : ℝ → ℝ → ℝ) (x t : ℝ) :
    kPullback κ U x t = U (Real.kNum κ x) t := by
  rw [kPullback_def]

/-- Cancelling `kPullback` with the dual $\kappa$-number `Real.kDualNum κ`. -/
theorem kPullback_kDualNum (κ : ℝ) (U : ℝ → ℝ → ℝ) (y t : ℝ) :
    kPullback κ U (Real.kDualNum κ y) t = U y t := by simp [kPullback_apply]

/-- Every bivariate function $f(x, t)$ is the `kPullback` of $U(y, t) = f(y^{\{\kappa\}}, t)$. -/
theorem eq_kPullback_kDualNum (κ : ℝ) (f : ℝ → ℝ → ℝ) (x t : ℝ) :
    f x t = kPullback κ (fun y s ↦ f (Real.kDualNum κ y) s) x t := by simp [kPullback_apply]

private lemma differentiable_kPullback_fst_iff (κ : ℝ) (U : ℝ → ℝ → ℝ) (t : ℝ) :
    Differentiable ℝ (fun x ↦ kPullback κ U x t) ↔ Differentiable ℝ (fun y ↦ U y t) :=
  ⟨fun hf ↦ (show (fun y ↦ U y t) = (fun x ↦ kPullback κ U x t) ∘ Real.kDualNum κ from
      funext fun _ ↦ (kPullback_kDualNum κ U _ t).symm) ▸
    hf.comp ((Real.contDiff_kDualNum κ (n := 1)).differentiable one_ne_zero),
   fun hU ↦ (hU.comp ((Real.contDiff_kNum κ (n := 1)).differentiable one_ne_zero) :
    Differentiable ℝ ((fun y ↦ U y t) ∘ Real.kNum κ))⟩

private lemma differentiable_kPullback_snd_iff (κ : ℝ) (U : ℝ → ℝ → ℝ) :
    (∀ x, Differentiable ℝ (fun t ↦ kPullback κ U x t)) ↔
      ∀ y, Differentiable ℝ (fun t ↦ U y t) :=
  ⟨fun hf y ↦ by simpa using hf (Real.kDualNum κ y), fun hU x ↦ by simpa using hU (Real.kNum κ x)⟩

private lemma contDiff_kPullback_fst_iff (κ : ℝ) (U : ℝ → ℝ → ℝ) (t : ℝ) :
    ContDiff ℝ 2 (fun x ↦ kPullback κ U x t) ↔ ContDiff ℝ 2 (fun y ↦ U y t) :=
  ⟨fun hf ↦ (show (fun y ↦ U y t) = (fun x ↦ kPullback κ U x t) ∘ Real.kDualNum κ from
      funext fun _ ↦ (kPullback_kDualNum κ U _ t).symm) ▸ hf.comp (Real.contDiff_kDualNum κ),
   fun hU ↦ (hU.comp (Real.contDiff_kNum κ) : ContDiff ℝ 2 ((fun y ↦ U y t) ∘ Real.kNum κ))⟩

private lemma contDiff_kPullback_snd_iff (κ : ℝ) (U : ℝ → ℝ → ℝ) :
    (∀ x, ContDiff ℝ 2 (fun t ↦ kPullback κ U x t)) ↔ ∀ y, ContDiff ℝ 2 (fun t ↦ U y t) :=
  ⟨fun hf y ↦ by simpa using hf (Real.kDualNum κ y), fun hU x ↦ by simpa using hU (Real.kNum κ x)⟩

private lemma hasDerivAt_kPullback_fst {κ : ℝ} {U : ℝ → ℝ → ℝ} {t x : ℝ}
    (hU : DifferentiableAt ℝ (fun y ↦ U y t) (Real.kNum κ x)) :
    HasDerivAt (fun ξ ↦ kPullback κ U ξ t)
      (deriv (fun y ↦ U y t) (Real.kNum κ x) / √(1 + κ ^ 2 * x ^ 2)) x :=
  ((hU.hasDerivAt).comp x (Real.hasDerivAt_kNum κ x)).congr_deriv (by ring)

private lemma sqrt_mul_deriv_kPullback_fst {κ : ℝ} {U : ℝ → ℝ → ℝ} {t x : ℝ}
    (hU : DifferentiableAt ℝ (fun y ↦ U y t) (Real.kNum κ x)) :
    √(1 + κ ^ 2 * x ^ 2) * deriv (fun ξ ↦ kPullback κ U ξ t) x =
      deriv (fun y ↦ U y t) (Real.kNum κ x) := by
  rw [(hasDerivAt_kPullback_fst hU).deriv]; field_simp [(sqrt_one_add_sq_pos κ x).ne']

private lemma kPullback_spatial_deriv_identity {κ : ℝ} {U : ℝ → ℝ → ℝ} {t : ℝ}
    (hU : ContDiff ℝ 2 (fun y ↦ U y t)) (x : ℝ) :
    κ ^ 2 * x * deriv (fun ξ ↦ kPullback κ U ξ t) x +
        (1 + κ ^ 2 * x ^ 2) * iteratedDeriv 2 (fun ξ ↦ kPullback κ U ξ t) x =
      iteratedDeriv 2 (fun y ↦ U y t) (Real.kNum κ x) := by
  have hU_diff : Differentiable ℝ (fun z ↦ U z t) := hU.differentiable (by decide)
  have hderiv_fun : deriv (fun ξ ↦ kPullback κ U ξ t) =
      fun ξ ↦ deriv (fun y ↦ U y t) (Real.kNum κ ξ) * (√(1 + κ ^ 2 * ξ ^ 2))⁻¹ := by
    ext ξ; rw [(hasDerivAt_kPullback_fst (hU_diff (Real.kNum κ ξ))).deriv, div_eq_mul_inv]
  have hU'_cd : ContDiff ℝ 1 (deriv (fun y ↦ U y t)) := (contDiff_succ_iff_deriv.mp hU).2.2
  have hU'_diff : DifferentiableAt ℝ (deriv (fun y ↦ U y t)) (Real.kNum κ x) :=
    hU'_cd.differentiable (by decide) _
  have hcomp : HasDerivAt (fun ξ ↦ deriv (fun y ↦ U y t) (Real.kNum κ ξ))
      (iteratedDeriv 2 (fun y ↦ U y t) (Real.kNum κ x) * (1 / √(1 + κ ^ 2 * x ^ 2))) x := by
    have hc := (hU'_diff.hasDerivAt).comp x (Real.hasDerivAt_kNum κ x)
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hc
  have hprod := (hcomp.mul (hasDerivAt_inv_sqrt_one_add_sq κ x)).congr_of_eventuallyEq
    (Eventually.of_forall fun ξ ↦ congrFun hderiv_fun ξ)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hprod.deriv,
    (hasDerivAt_kPullback_fst (hU_diff (Real.kNum κ x))).deriv]
  set w : ℝ := √(1 + κ ^ 2 * x ^ 2)
  have hw2 : w ^ 2 = 1 + κ ^ 2 * x ^ 2 := Real.sq_sqrt (by positivity)
  have hne : w ≠ 0 := (sqrt_one_add_sq_pos κ x).ne'
  have hne2 : 1 + κ ^ 2 * x ^ 2 ≠ 0 := by positivity
  field_simp [hne, hne2]; rw [hw2]; ring

private lemma kPullback_secondOrder_lhs {κ D μ : ℝ} {U : ℝ → ℝ → ℝ} {t : ℝ}
    (hU : ContDiff ℝ 2 (fun y ↦ U y t)) (x : ℝ) :
    κ ^ 2 * x * D * deriv (fun ξ ↦ kPullback κ U ξ t) x +
        (1 + κ ^ 2 * x ^ 2) * D * iteratedDeriv 2 (fun ξ ↦ kPullback κ U ξ t) x -
        μ * √(1 + κ ^ 2 * x ^ 2) * deriv (fun ξ ↦ kPullback κ U ξ t) x =
      D * iteratedDeriv 2 (fun ξ ↦ U ξ t) (Real.kNum κ x) -
        μ * deriv (fun ξ ↦ U ξ t) (Real.kNum κ x) := by
  have hsp := kPullback_spatial_deriv_identity (κ := κ) (U := U) (t := t) hU x
  have hfst := sqrt_mul_deriv_kPullback_fst (κ := κ) (U := U) (t := t) (x := x)
    ((hU.differentiable (by decide)) _)
  rw [← hsp, mul_assoc μ, hfst]; ring

private lemma kPullback_secondOrder_iff (κ D μ : ℝ) (U : ℝ → ℝ → ℝ) {RegT : (ℝ → ℝ) → Prop}
    (hT : (∀ x, RegT (fun t ↦ kPullback κ U x t)) ↔ ∀ y, RegT (fun t ↦ U y t))
    (R : (ℝ → ℝ) → ℝ → ℝ) :
    ((∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ kPullback κ U x t)) ∧
      (∀ x : ℝ, RegT (fun t ↦ kPullback κ U x t)) ∧
      ∀ x t : ℝ,
        κ ^ 2 * x * D * deriv (fun ξ ↦ kPullback κ U ξ t) x +
            (1 + κ ^ 2 * x ^ 2) * D * iteratedDeriv 2 (fun ξ ↦ kPullback κ U ξ t) x -
            μ * √(1 + κ ^ 2 * x ^ 2) * deriv (fun ξ ↦ kPullback κ U ξ t) x =
          R (fun s ↦ kPullback κ U x s) t) ↔
    ((∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ U y t)) ∧ (∀ y : ℝ, RegT (fun t ↦ U y t)) ∧
      ∀ y t : ℝ, D * iteratedDeriv 2 (fun ξ ↦ U ξ t) y - μ * deriv (fun ξ ↦ U ξ t) y =
        R (fun s ↦ U y s) t) := by
  constructor
  · rintro ⟨hx, ht, hpde⟩
    refine ⟨fun t ↦ (contDiff_kPullback_fst_iff κ U t).mp (hx t), hT.mp ht, fun y t ↦ ?_⟩
    have hU := (contDiff_kPullback_fst_iff κ U t).mp (hx t)
    have hlhs := kPullback_secondOrder_lhs (κ := κ) (D := D) (μ := μ) hU (Real.kDualNum κ y)
    rw [Real.kNum_kDualNum] at hlhs
    have hp := hpde (Real.kDualNum κ y) t
    rw [hlhs] at hp; simpa only [kPullback_kDualNum] using hp
  · rintro ⟨hx, ht, hpde⟩
    refine ⟨fun t ↦ (contDiff_kPullback_fst_iff κ U t).mpr (hx t), hT.mpr ht, fun x t ↦ ?_⟩
    rw [kPullback_secondOrder_lhs (κ := κ) (D := D) (μ := μ) (hx t) x]
    simpa only [kPullback_apply] using hpde (Real.kNum κ x) t

/-- Classical advection PDE $u\,\partial_y U = -\partial_t U$ with global partial
differentiability. -/
def SolvesAdvectionPDE (u : ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, Differentiable ℝ (fun y ↦ U y t)) ∧ (∀ y : ℝ, Differentiable ℝ (fun t ↦ U y t)) ∧
  ∀ y t : ℝ, u * deriv (fun ξ ↦ U ξ t) y = -deriv (fun s ↦ U y s) t

/-- Pointwise characterization of `SolvesAdvectionPDE`. -/
lemma solvesAdvectionPDE_iff (u : ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesAdvectionPDE u U ↔
      (∀ t : ℝ, Differentiable ℝ (fun y ↦ U y t)) ∧
      (∀ y : ℝ, Differentiable ℝ (fun t ↦ U y t)) ∧
      ∀ y t : ℝ, u * deriv (fun ξ ↦ U ξ t) y = -deriv (fun s ↦ U y s) t := by
  rfl

/-- $\kappa$-advection PDE (line 669)
$u \sqrt{1 + \kappa^2 x^2}\,\partial_x f = -\partial_t f$. -/
def SolvesKAdvectionPDE (u κ : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, Differentiable ℝ (fun x ↦ f x t)) ∧ (∀ x : ℝ, Differentiable ℝ (fun t ↦ f x t)) ∧
  ∀ x t : ℝ, u * √(1 + κ ^ 2 * x ^ 2) * deriv (fun ξ ↦ f ξ t) x = -deriv (fun s ↦ f x s) t

/-- Pointwise characterization of `SolvesKAdvectionPDE`. -/
lemma solvesKAdvectionPDE_iff (u κ : ℝ) (f : ℝ → ℝ → ℝ) :
    SolvesKAdvectionPDE u κ f ↔
      (∀ t : ℝ, Differentiable ℝ (fun x ↦ f x t)) ∧
      (∀ x : ℝ, Differentiable ℝ (fun t ↦ f x t)) ∧
      ∀ x t : ℝ, u * √(1 + κ ^ 2 * x ^ 2) * deriv (fun ξ ↦ f ξ t) x =
        -deriv (fun s ↦ f x s) t := by
  rfl

/-- Coordinate reduction equivalence for the $\kappa$-advection PDE. -/
theorem solvesKAdvectionPDE_kPullback_iff (u κ : ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesKAdvectionPDE u κ (kPullback κ U) ↔ SolvesAdvectionPDE u U := by
  rw [solvesKAdvectionPDE_iff, solvesAdvectionPDE_iff]
  constructor
  · rintro ⟨hx, ht, hpde⟩
    refine ⟨fun t ↦ (differentiable_kPullback_fst_iff κ U t).mp (hx t),
      (differentiable_kPullback_snd_iff κ U).mp ht, fun y t ↦ ?_⟩
    have hU := (differentiable_kPullback_fst_iff κ U t).mp (hx t)
    have hfx := sqrt_mul_deriv_kPullback_fst (κ := κ) (U := U) (t := t)
      (x := Real.kDualNum κ y) (hU _)
    rw [Real.kNum_kDualNum] at hfx
    have hp := hpde (Real.kDualNum κ y) t
    rw [mul_assoc, hfx] at hp; simpa only [kPullback_kDualNum] using hp
  · rintro ⟨hx, ht, hpde⟩
    refine ⟨fun t ↦ (differentiable_kPullback_fst_iff κ U t).mpr (hx t),
      (differentiable_kPullback_snd_iff κ U).mpr ht, fun x t ↦ ?_⟩
    rw [mul_assoc, sqrt_mul_deriv_kPullback_fst (κ := κ) (U := U) (t := t) (x := x) (hx t _)]
    simpa only [kPullback_apply] using hpde (Real.kNum κ x) t

/-- Direct coordinate reduction for any function $f(x, t)$ solving `SolvesKAdvectionPDE u κ`. -/
theorem solvesKAdvectionPDE_iff_reparam (u κ : ℝ) (f : ℝ → ℝ → ℝ) :
    SolvesKAdvectionPDE u κ f ↔
      SolvesAdvectionPDE u (fun y t ↦ f (Real.kDualNum κ y) t) := by
  conv_lhs => rw [show f = kPullback κ (fun y t ↦ f (Real.kDualNum κ y) t) from
    funext fun x ↦ funext fun t ↦ eq_kPullback_kDualNum κ f x t]
  exact solvesKAdvectionPDE_kPullback_iff u κ _

/-- Explicit traveling-wave solution $f(x, t) = \varphi(x_{\{\kappa\}} - u t)$ to the
$\kappa$-advection PDE for any differentiable profile $\varphi : \mathbb{R} \to \mathbb{R}$. -/
theorem solvesKAdvectionPDE_travelingWave (u κ : ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) :
    SolvesKAdvectionPDE u κ (fun x t ↦ φ (Real.kNum κ x - u * t)) := by
  have hsol : SolvesAdvectionPDE u (fun y t ↦ φ (y - u * t)) := by
    rw [solvesAdvectionPDE_iff]
    refine ⟨fun t ↦ hφ.comp (differentiable_id.sub (differentiable_const _)),
      fun y ↦ hφ.comp
        ((differentiable_const y).sub ((differentiable_const u).mul differentiable_id)),
      fun y t ↦ ?_⟩
    have hx : HasDerivAt (fun ξ ↦ φ (ξ - u * t)) (deriv φ (y - u * t)) y := by
      simpa [Function.comp_def] using
        (hφ.differentiableAt.hasDerivAt.comp y ((hasDerivAt_id' y).sub_const (u * t)))
    have ht : HasDerivAt (fun s ↦ φ (y - u * s)) (-u * deriv φ (y - u * t)) t := by
      have hlin : HasDerivAt (fun s ↦ y - u * s) (-u) t :=
        ((hasDerivAt_const t y).sub (by simpa using (hasDerivAt_id' t).const_mul u)).congr_deriv
          (by ring)
      simpa [Function.comp_def] using
        ((hφ.differentiableAt.hasDerivAt.comp t hlin).congr_deriv (by ring))
    rw [hx.deriv, ht.deriv]; ring
  have hres := (solvesKAdvectionPDE_kPullback_iff u κ _).mpr hsol
  rw [kPullback_def] at hres; exact hres

/-- Classical wave PDE $\partial_y^2 U = \frac{1}{v^2}\partial_t^2 U$ with global $C^2$
regularity. -/
def SolvesWavePDE (v : ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ U y t)) ∧ (∀ y : ℝ, ContDiff ℝ 2 (fun t ↦ U y t)) ∧
  ∀ y t : ℝ, iteratedDeriv 2 (fun ξ ↦ U ξ t) y = (1 / v ^ 2) * iteratedDeriv 2 (fun s ↦ U y s) t

/-- Pointwise characterization of `SolvesWavePDE`. -/
lemma solvesWavePDE_iff (v : ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesWavePDE v U ↔
      (∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ U y t)) ∧ (∀ y : ℝ, ContDiff ℝ 2 (fun t ↦ U y t)) ∧
      ∀ y t : ℝ,
        iteratedDeriv 2 (fun ξ ↦ U ξ t) y = (1 / v ^ 2) * iteratedDeriv 2 (fun s ↦ U y s) t := by
  rfl

/-- $\kappa$-wave PDE (line 674)
$\kappa^2 x\,\partial_x f + (1 + \kappa^2 x^2)\,\partial_x^2 f = \frac{1}{v^2}\,\partial_t^2 f$. -/
def SolvesKWavePDE (v κ : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ f x t)) ∧ (∀ x : ℝ, ContDiff ℝ 2 (fun t ↦ f x t)) ∧
  ∀ x t : ℝ,
    κ ^ 2 * x * deriv (fun ξ ↦ f ξ t) x +
        (1 + κ ^ 2 * x ^ 2) * iteratedDeriv 2 (fun ξ ↦ f ξ t) x =
      (1 / v ^ 2) * iteratedDeriv 2 (fun s ↦ f x s) t

/-- Pointwise characterization of `SolvesKWavePDE`. -/
lemma solvesKWavePDE_iff (v κ : ℝ) (f : ℝ → ℝ → ℝ) :
    SolvesKWavePDE v κ f ↔
      (∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ f x t)) ∧ (∀ x : ℝ, ContDiff ℝ 2 (fun t ↦ f x t)) ∧
      ∀ x t : ℝ,
        κ ^ 2 * x * deriv (fun ξ ↦ f ξ t) x +
            (1 + κ ^ 2 * x ^ 2) * iteratedDeriv 2 (fun ξ ↦ f ξ t) x =
          (1 / v ^ 2) * iteratedDeriv 2 (fun s ↦ f x s) t := by
  rfl

/-- Coordinate reduction equivalence for the $\kappa$-wave PDE. -/
theorem solvesKWavePDE_kPullback_iff (v κ : ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesKWavePDE v κ (kPullback κ U) ↔ SolvesWavePDE v U := by
  rw [solvesKWavePDE_iff, solvesWavePDE_iff]
  simpa only [one_mul, mul_one, zero_mul, sub_zero] using
    kPullback_secondOrder_iff κ 1 0 U (contDiff_kPullback_snd_iff κ U)
      fun ψ t ↦ (1 / v ^ 2) * iteratedDeriv 2 ψ t

/-- Direct coordinate reduction for any function $f(x, t)$ solving `SolvesKWavePDE v κ`. -/
theorem solvesKWavePDE_iff_reparam (v κ : ℝ) (f : ℝ → ℝ → ℝ) :
    SolvesKWavePDE v κ f ↔ SolvesWavePDE v (fun y t ↦ f (Real.kDualNum κ y) t) := by
  conv_lhs => rw [show f = kPullback κ (fun y t ↦ f (Real.kDualNum κ y) t) from
    funext fun x ↦ funext fun t ↦ eq_kPullback_kDualNum κ f x t]
  exact solvesKWavePDE_kPullback_iff v κ _

private lemma contDiff_affine {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (a b : ℝ) :
    ContDiff ℝ 2 (fun s : ℝ ↦ φ (a * s + b)) :=
  hφ.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

private lemma iteratedDeriv_two_comp_affine {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (a b t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ φ (a * s + b)) t = a ^ 2 * iteratedDeriv 2 φ (a * t + b) := by
  have hlin : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ a * r + b) a s := fun s ↦ by
    simpa using ((hasDerivAt_id' s).const_mul a).add_const b
  have h1 : deriv (fun s : ℝ ↦ φ (a * s + b)) = fun s ↦ a * deriv φ (a * s + b) := funext fun s ↦
    by simpa [Function.comp_def, mul_comm a] using
      (((hφ.differentiable (by decide)).differentiableAt.hasDerivAt).comp s (hlin s)).deriv
  have hφ' : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ).2.2
  have hc := (((hφ'.differentiable (by decide)).differentiableAt.hasDerivAt).comp t
    (hlin t)).const_mul a |>.deriv
  simp only [Function.comp_def] at hc
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, hc, iteratedDeriv_succ, iteratedDeriv_one]
  ring

private lemma iteratedDeriv_two_sum_affine {φ₁ φ₂ : ℝ → ℝ} (h₁ : ContDiff ℝ 2 φ₁)
    (h₂ : ContDiff ℝ 2 φ₂) (a₁ b₁ a₂ b₂ t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ φ₁ (a₁ * s + b₁) + φ₂ (a₂ * s + b₂)) t =
      a₁ ^ 2 * iteratedDeriv 2 φ₁ (a₁ * t + b₁) +
        a₂ ^ 2 * iteratedDeriv 2 φ₂ (a₂ * t + b₂) := by
  rw [show (fun s : ℝ ↦ φ₁ (a₁ * s + b₁) + φ₂ (a₂ * s + b₂)) =
        (fun s ↦ φ₁ (a₁ * s + b₁)) + (fun s ↦ φ₂ (a₂ * s + b₂)) by rfl,
    iteratedDeriv_add (contDiff_affine h₁ a₁ b₁).contDiffAt
      (contDiff_affine h₂ a₂ b₂).contDiffAt,
    iteratedDeriv_two_comp_affine h₁, iteratedDeriv_two_comp_affine h₂]

/-- Explicit d'Alembert solution $f(x, t) = \varphi_1(x_{\{\kappa\}} - v t) +
\varphi_2(x_{\{\kappa\}} + v t)$ to the $\kappa$-wave PDE for $v \ne 0$ and $C^2$ profiles
$\varphi_1, \varphi_2$. -/
theorem solvesKWavePDE_dAlembert {v : ℝ} (hv : v ≠ 0) (κ : ℝ) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : ContDiff ℝ 2 φ₁) (hφ₂ : ContDiff ℝ 2 φ₂) :
    SolvesKWavePDE v κ
      (fun x t ↦ φ₁ (Real.kNum κ x - v * t) + φ₂ (Real.kNum κ x + v * t)) := by
  have hsol : SolvesWavePDE v (fun y t ↦ φ₁ (y - v * t) + φ₂ (y + v * t)) := by
    rw [solvesWavePDE_iff]
    refine ⟨fun t ↦ (hφ₁.comp (contDiff_id.sub contDiff_const)).add
        (hφ₂.comp (contDiff_id.add contDiff_const)),
      fun y ↦ (hφ₁.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))).add
        (hφ₂.comp (contDiff_const.add (contDiff_const.mul contDiff_id))),
      fun y t ↦ ?_⟩
    have hx : (fun ξ ↦ φ₁ (ξ - v * t) + φ₂ (ξ + v * t)) =
        fun ξ ↦ φ₁ (1 * ξ + (-v * t)) + φ₂ (1 * ξ + v * t) := by ext ξ; ring_nf
    have ht : (fun s ↦ φ₁ (y - v * s) + φ₂ (y + v * s)) =
        fun s ↦ φ₁ ((-v) * s + y) + φ₂ (v * s + y) := by ext s; ring_nf
    rw [hx, ht, iteratedDeriv_two_sum_affine hφ₁ hφ₂ 1 (-v * t) 1 (v * t) y,
      iteratedDeriv_two_sum_affine hφ₁ hφ₂ (-v) y v y t,
      show 1 * y + -v * t = y - v * t by ring, show 1 * y + v * t = y + v * t by ring,
      show -v * t + y = y - v * t by ring, show v * t + y = y + v * t by ring]
    field_simp [hv]
  have hres := (solvesKWavePDE_kPullback_iff v κ _).mpr hsol
  rw [kPullback_def] at hres
  exact hres

/-- Classical diffusion PDE $\partial_y^2 U = \frac{1}{D}\partial_t U$ with global $C^2$ space
regularity and time differentiability. -/
def SolvesDiffusionPDE (D : ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ U y t)) ∧ (∀ y : ℝ, Differentiable ℝ (fun t ↦ U y t)) ∧
  ∀ y t : ℝ, iteratedDeriv 2 (fun ξ ↦ U ξ t) y = (1 / D) * deriv (fun s ↦ U y s) t

/-- Pointwise characterization of `SolvesDiffusionPDE`. -/
lemma solvesDiffusionPDE_iff (D : ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesDiffusionPDE D U ↔
      (∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ U y t)) ∧
      (∀ y : ℝ, Differentiable ℝ (fun t ↦ U y t)) ∧
      ∀ y t : ℝ, iteratedDeriv 2 (fun ξ ↦ U ξ t) y = (1 / D) * deriv (fun s ↦ U y s) t := by
  rfl

/-- $\kappa$-diffusion PDE (line 679)
$\kappa^2 x\,\partial_x f + (1 + \kappa^2 x^2)\,\partial_x^2 f = \frac{1}{D}\,\partial_t f$. -/
def SolvesKDiffusionPDE (D κ : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ f x t)) ∧ (∀ x : ℝ, Differentiable ℝ (fun t ↦ f x t)) ∧
  ∀ x t : ℝ,
    κ ^ 2 * x * deriv (fun ξ ↦ f ξ t) x +
        (1 + κ ^ 2 * x ^ 2) * iteratedDeriv 2 (fun ξ ↦ f ξ t) x =
      (1 / D) * deriv (fun s ↦ f x s) t

/-- Pointwise characterization of `SolvesKDiffusionPDE`. -/
lemma solvesKDiffusionPDE_iff (D κ : ℝ) (f : ℝ → ℝ → ℝ) :
    SolvesKDiffusionPDE D κ f ↔
      (∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ f x t)) ∧
      (∀ x : ℝ, Differentiable ℝ (fun t ↦ f x t)) ∧
      ∀ x t : ℝ,
        κ ^ 2 * x * deriv (fun ξ ↦ f ξ t) x +
            (1 + κ ^ 2 * x ^ 2) * iteratedDeriv 2 (fun ξ ↦ f ξ t) x =
          (1 / D) * deriv (fun s ↦ f x s) t := by
  rfl

/-- Coordinate reduction equivalence for the $\kappa$-diffusion PDE. -/
theorem solvesKDiffusionPDE_kPullback_iff (D κ : ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesKDiffusionPDE D κ (kPullback κ U) ↔ SolvesDiffusionPDE D U := by
  rw [solvesKDiffusionPDE_iff, solvesDiffusionPDE_iff]
  simpa only [one_mul, mul_one, zero_mul, sub_zero] using
    kPullback_secondOrder_iff κ 1 0 U (differentiable_kPullback_snd_iff κ U)
      fun ψ t ↦ (1 / D) * deriv ψ t

/-- Direct coordinate reduction for any function $f(x, t)$ solving `SolvesKDiffusionPDE D κ`. -/
theorem solvesKDiffusionPDE_iff_reparam (D κ : ℝ) (f : ℝ → ℝ → ℝ) :
    SolvesKDiffusionPDE D κ f ↔
      SolvesDiffusionPDE D (fun y t ↦ f (Real.kDualNum κ y) t) := by
  conv_lhs => rw [show f = kPullback κ (fun y t ↦ f (Real.kDualNum κ y) t) from
    funext fun x ↦ funext fun t ↦ eq_kPullback_kDualNum κ f x t]
  exact solvesKDiffusionPDE_kPullback_iff D κ _

private lemma deriv_exp_affine (a b x : ℝ) :
    deriv (fun ξ : ℝ ↦ Real.exp (a * ξ + b)) x = a * Real.exp (a * x + b) := by
  have hlin : HasDerivAt (fun ξ : ℝ ↦ a * ξ + b) a x := by
    simpa using ((hasDerivAt_id' x).const_mul a).add_const b
  simpa [Function.comp_def, mul_comm] using ((Real.hasDerivAt_exp (a * x + b)).comp x hlin).deriv

private lemma deriv_exp_add_mul (c a t : ℝ) :
    deriv (fun s : ℝ ↦ Real.exp (c + a * s)) t = a * Real.exp (c + a * t) := by
  have hfun : (fun s : ℝ ↦ Real.exp (c + a * s)) = fun s ↦ Real.exp (a * s + c) := by
    ext s
    ring_nf
  rw [hfun, deriv_exp_affine]
  ring_nf

private lemma iteratedDeriv_two_exp_affine (a b x : ℝ) :
    iteratedDeriv 2 (fun ξ : ℝ ↦ Real.exp (a * ξ + b)) x = a ^ 2 * Real.exp (a * x + b) := by
  have h1 : deriv (fun ξ : ℝ ↦ Real.exp (a * ξ + b)) =
      fun ξ ↦ a * Real.exp (a * ξ + b) := funext (deriv_exp_affine a b)
  have hlin : HasDerivAt (fun ξ : ℝ ↦ a * ξ + b) a x := by
    simpa using ((hasDerivAt_id' x).const_mul a).add_const b
  have hc := (((Real.hasDerivAt_exp (a * x + b)).comp x hlin).const_mul a).deriv
  simp only [Function.comp_def] at hc
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1, hc]
  ring

/-- Explicit exponential mode solution $f(x, t) = \exp(a x_{\{\kappa\}} + D a^2 t)$ to the
$\kappa$-diffusion PDE for $D \ne 0$. -/
theorem solvesKDiffusionPDE_exp_mode {D : ℝ} (hD : D ≠ 0) (a κ : ℝ) :
    SolvesKDiffusionPDE D κ (fun x t ↦ Real.exp (a * Real.kNum κ x + D * a ^ 2 * t)) := by
  have hsol : SolvesDiffusionPDE D (fun y t ↦ Real.exp (a * y + D * a ^ 2 * t)) := by
    rw [solvesDiffusionPDE_iff]
    refine ⟨fun t ↦ Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).add contDiff_const),
      fun y ↦ Real.differentiable_exp.comp
        ((differentiable_const _).add ((differentiable_const _).mul differentiable_id)),
      fun y t ↦ ?_⟩
    rw [iteratedDeriv_two_exp_affine, deriv_exp_add_mul]
    field_simp [hD]
  have hres := (solvesKDiffusionPDE_kPullback_iff D κ _).mpr hsol
  rw [kPullback_def] at hres
  exact hres

/-- Classical Fokker–Planck PDE $D\,\partial_y^2 U - \mu\,\partial_y U = \partial_t U$ with
global $C^2$ space regularity and time differentiability. -/
def SolvesFokkerPlanckPDE (D μ : ℝ) (U : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ U y t)) ∧ (∀ y : ℝ, Differentiable ℝ (fun t ↦ U y t)) ∧
  ∀ y t : ℝ,
    D * iteratedDeriv 2 (fun ξ ↦ U ξ t) y - μ * deriv (fun ξ ↦ U ξ t) y =
      deriv (fun s ↦ U y s) t

/-- Pointwise characterization of `SolvesFokkerPlanckPDE`. -/
lemma solvesFokkerPlanckPDE_iff (D μ : ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesFokkerPlanckPDE D μ U ↔
      (∀ t : ℝ, ContDiff ℝ 2 (fun y ↦ U y t)) ∧ (∀ y : ℝ, Differentiable ℝ (fun t ↦ U y t)) ∧
      ∀ y t : ℝ,
        D * iteratedDeriv 2 (fun ξ ↦ U ξ t) y - μ * deriv (fun ξ ↦ U ξ t) y =
          deriv (fun s ↦ U y s) t := by
  rfl

/-- $\kappa$-Fokker–Planck PDE (lines 684–685)
$\kappa^2 x D\,\partial_x f + (1 + \kappa^2 x^2) D\,\partial_x^2 f -
\mu \sqrt{1 + \kappa^2 x^2}\,\partial_x f = \partial_t f$. -/
def SolvesKFokkerPlanckPDE (D μ κ : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ f x t)) ∧ (∀ x : ℝ, Differentiable ℝ (fun t ↦ f x t)) ∧
  ∀ x t : ℝ,
    κ ^ 2 * x * D * deriv (fun ξ ↦ f ξ t) x +
        (1 + κ ^ 2 * x ^ 2) * D * iteratedDeriv 2 (fun ξ ↦ f ξ t) x -
        μ * √(1 + κ ^ 2 * x ^ 2) * deriv (fun ξ ↦ f ξ t) x =
      deriv (fun s ↦ f x s) t

/-- Pointwise characterization of `SolvesKFokkerPlanckPDE`. -/
lemma solvesKFokkerPlanckPDE_iff (D μ κ : ℝ) (f : ℝ → ℝ → ℝ) :
    SolvesKFokkerPlanckPDE D μ κ f ↔
      (∀ t : ℝ, ContDiff ℝ 2 (fun x ↦ f x t)) ∧ (∀ x : ℝ, Differentiable ℝ (fun t ↦ f x t)) ∧
      ∀ x t : ℝ,
        κ ^ 2 * x * D * deriv (fun ξ ↦ f ξ t) x +
            (1 + κ ^ 2 * x ^ 2) * D * iteratedDeriv 2 (fun ξ ↦ f ξ t) x -
            μ * √(1 + κ ^ 2 * x ^ 2) * deriv (fun ξ ↦ f ξ t) x =
          deriv (fun s ↦ f x s) t := by
  rfl

/-- Coordinate reduction equivalence for the $\kappa$-Fokker–Planck PDE. -/
theorem solvesKFokkerPlanckPDE_kPullback_iff (D μ κ : ℝ) (U : ℝ → ℝ → ℝ) :
    SolvesKFokkerPlanckPDE D μ κ (kPullback κ U) ↔ SolvesFokkerPlanckPDE D μ U := by
  rw [solvesKFokkerPlanckPDE_iff, solvesFokkerPlanckPDE_iff]
  exact kPullback_secondOrder_iff κ D μ U (differentiable_kPullback_snd_iff κ U) deriv

/-- Direct coordinate reduction for any function $f(x, t)$ solving `SolvesKFokkerPlanckPDE`. -/
theorem solvesKFokkerPlanckPDE_iff_reparam (D μ κ : ℝ) (f : ℝ → ℝ → ℝ) :
    SolvesKFokkerPlanckPDE D μ κ f ↔
      SolvesFokkerPlanckPDE D μ (fun y t ↦ f (Real.kDualNum κ y) t) := by
  conv_lhs => rw [show f = kPullback κ (fun y t ↦ f (Real.kDualNum κ y) t) from
    funext fun x ↦ funext fun t ↦ eq_kPullback_kDualNum κ f x t]
  exact solvesKFokkerPlanckPDE_kPullback_iff D μ κ _

/-- At zero drift $\mu = 0$ and $D \ne 0$, `SolvesKFokkerPlanckPDE D 0 κ f` is equivalent to
`SolvesKDiffusionPDE D κ f`. -/
theorem solvesKFokkerPlanckPDE_drift_zero_iff {D : ℝ} (hD : D ≠ 0) (κ : ℝ) (f : ℝ → ℝ → ℝ) :
    SolvesKFokkerPlanckPDE D 0 κ f ↔ SolvesKDiffusionPDE D κ f := by
  rw [solvesKFokkerPlanckPDE_iff, solvesKDiffusionPDE_iff]
  constructor
  · rintro ⟨hx, ht, hpde⟩
    refine ⟨hx, ht, fun x t ↦ ?_⟩
    have h := hpde x t
    simp only [zero_mul, sub_zero] at h
    field_simp [hD]
    linarith
  · rintro ⟨hx, ht, hpde⟩
    refine ⟨hx, ht, fun x t ↦ ?_⟩
    have h := hpde x t
    simp only [zero_mul, sub_zero]
    field_simp [hD] at h
    linarith

/-- Explicit exponential mode solution $f(x, t) = \exp(a x_{\{\kappa\}} + (D a^2 - \mu a) t)$ to
the $\kappa$-Fokker–Planck PDE. -/
theorem solvesKFokkerPlanckPDE_exp_mode (D μ a κ : ℝ) :
    SolvesKFokkerPlanckPDE D μ κ
      (fun x t ↦ Real.exp (a * Real.kNum κ x + (D * a ^ 2 - μ * a) * t)) := by
  have hsol :
      SolvesFokkerPlanckPDE D μ (fun y t ↦ Real.exp (a * y + (D * a ^ 2 - μ * a) * t)) := by
    rw [solvesFokkerPlanckPDE_iff]
    refine ⟨fun t ↦ Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).add contDiff_const),
      fun y ↦ Real.differentiable_exp.comp
        ((differentiable_const _).add ((differentiable_const _).mul differentiable_id)),
      fun y t ↦ ?_⟩
    rw [iteratedDeriv_two_exp_affine, deriv_exp_affine, deriv_exp_add_mul]; ring
  have hres := (solvesKFokkerPlanckPDE_kPullback_iff D μ κ _).mpr hsol
  rw [kPullback_def] at hres; exact hres

end Papers.arxiv_2409_16372
