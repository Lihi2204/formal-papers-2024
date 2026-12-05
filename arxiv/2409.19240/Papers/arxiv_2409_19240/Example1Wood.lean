module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwassi Anani, Mensah Folly-Gbetoula, "Exact
   solution to a class of problems for the Burgers' equation on bounded intervals",
   arXiv:2409.19240, https://arxiv.org/abs/2409.19240, DOI:
   https://doi.org/10.1016/j.padiff.2024.100977. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_19240/README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.PDE.ViscousBurgers
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2409_19240.Defs

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Example 1: Wood's Exact Solution and Operational Recovery (§3.1)

Formalizes Section 3.1 (`Anani_Folly_elsarticle-template-num_R1.tex`, L380–449) of Anani and
Folly-Gbetoula (`arXiv:2409.19240`), verifying Wood's exact viscous Burgers solution `(eq29)–(eq31)`
on `[0, 1]`, the Hopf–Cole initial potential $\varphi$, the rescaled heat potential
`woodHeatRescaledPotential` solving `IsHomRobinHeatIBVP`, the corrected Laplace-domain closed forms
`woodLaplaceSol` and `woodLaplaceSolDeriv` (without the source's spurious factor `3` in the
denominator), the $4 \times 4$ boundary system `(eq22)` and operational representation
`(eq19)`/`(eq28)`, and time-domain recovery `(eq27)` via Lerch's uniqueness theorem under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19240.woodInitData`: initial velocity `w₀(x)` in `(eq29)`.
* `Papers.arxiv_2409_19240.woodInitPotential`: Hopf–Cole potential `φ(x)` on `[0, 1]`.
* `Papers.arxiv_2409_19240.woodHeatRescaledPotential`: rescaled Wood heat potential `u(x, t)`.
* `Papers.arxiv_2409_19240.woodLaplaceSol`,
  `Papers.arxiv_2409_19240.woodLaplaceSolDeriv`: corrected Laplace-domain solution `U(x, p)` and
  its spatial derivative `U_x(x, p)`.
* `Papers.arxiv_2409_19240.isDirichletBurgersIBVP_woodBurgersSol`: Wood's solution satisfies
  `IsDirichletBurgersIBVP`.
* `Papers.arxiv_2409_19240.isHomRobinHeatIBVP_woodHeatRescaledPotential`: rescaled Wood heat
  potential satisfies `IsHomRobinHeatIBVP`.
* `Papers.arxiv_2409_19240.realLaplaceTransform_woodHeatRescaledPotential`,
  `Papers.arxiv_2409_19240.isHeatLaplaceTwoPointBVP_woodLaplaceSol`,
  `Papers.arxiv_2409_19240.boundaryMatrix_mulVec_woodLaplaceSol`,
  `Papers.arxiv_2409_19240.operationalSol_woodLaplaceSol`,
  `Papers.arxiv_2409_19240.hopfColeLaplaceRatio_eq_woodBurgersSol_of_realLaplaceTransform_eq`:
  exact Laplace evaluation, BVP verification, operational formula match, and Lerch recovery.
-/

noncomputable section

@[expose] public section

namespace Papers.arxiv_2409_19240

open Filter LaplaceTransform MeasureTheory Set
open scoped Real Topology

/-! ### Initial data, potential, and exact time-domain verification `(eq29)–(eq31)` -/

/-- Initial velocity profile `(eq29)` in Example 1:
`w₀(x) = 2 a^2 π sin(π x) / (σ + cos(π x))`. -/
def woodInitData (a σ x : ℝ) : ℝ :=
  2 * a ^ 2 * Real.pi * Real.sin (Real.pi * x) / (σ + Real.cos (Real.pi * x))

/-- Definitional unfolding of `woodInitData`. -/
theorem woodInitData_def (a σ : ℝ) :
    woodInitData a σ = fun x ↦
      2 * a ^ 2 * Real.pi * Real.sin (Real.pi * x) / (σ + Real.cos (Real.pi * x)) := rfl

/-- Pointwise evaluation of `woodInitData`. -/
@[simp, grind =]
theorem woodInitData_apply (a σ x : ℝ) :
    woodInitData a σ x =
      2 * a ^ 2 * Real.pi * Real.sin (Real.pi * x) / (σ + Real.cos (Real.pi * x)) := rfl

/-- Hopf–Cole initial potential `φ(x) = u₀ * (σ + cos(π x)) / (1 + σ)` for Example 1. -/
def woodInitPotential (_a σ u₀ x : ℝ) : ℝ :=
  u₀ * (σ + Real.cos (Real.pi * x)) / (1 + σ)

/-- Definitional unfolding of `woodInitPotential`. -/
theorem woodInitPotential_def (a σ u₀ : ℝ) :
    woodInitPotential a σ u₀ = fun x ↦ u₀ * (σ + Real.cos (Real.pi * x)) / (1 + σ) := rfl

/-- Pointwise evaluation of `woodInitPotential`. -/
@[simp, grind =]
theorem woodInitPotential_apply (a σ u₀ x : ℝ) :
    woodInitPotential a σ u₀ x = u₀ * (σ + Real.cos (Real.pi * x)) / (1 + σ) := rfl

/-- Note that `woodInitPotential` is independent of the diffusivity parameter `a`. -/
theorem woodInitPotential_independent_a (a₁ a₂ σ u₀ x : ℝ) :
    woodInitPotential a₁ σ u₀ x = woodInitPotential a₂ σ u₀ x := rfl

/-- Rescaled Wood heat potential `u(x, t) = (u₀ / (1 + σ)) * woodHeatPotential σ (a^2) x t`. -/
def woodHeatRescaledPotential (a σ u₀ x t : ℝ) : ℝ :=
  (u₀ / (1 + σ)) * TauCeti.PDE.woodHeatPotential σ (a ^ 2) x t

/-- Definitional unfolding of `woodHeatRescaledPotential`. -/
theorem woodHeatRescaledPotential_def (a σ u₀ : ℝ) :
    woodHeatRescaledPotential a σ u₀ = fun x t ↦
      (u₀ / (1 + σ)) * TauCeti.PDE.woodHeatPotential σ (a ^ 2) x t := rfl

/-- Pointwise evaluation of `woodHeatRescaledPotential`. -/
@[simp, grind =]
theorem woodHeatRescaledPotential_apply (a σ u₀ x t : ℝ) :
    woodHeatRescaledPotential a σ u₀ x t =
      (u₀ / (1 + σ)) * TauCeti.PDE.woodHeatPotential σ (a ^ 2) x t := rfl

private lemma sigma_add_cos_pos {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    0 < σ + Real.cos (Real.pi * y) := by
  linarith [Real.neg_one_le_cos (Real.pi * y)]

private lemma hasDerivAt_cos_pi (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.cos (Real.pi * z)) (-Real.pi * Real.sin (Real.pi * y)) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ Real.pi * z) Real.pi y := by
    simpa using (hasDerivAt_id y).const_mul Real.pi
  exact ((Real.hasDerivAt_cos (Real.pi * y)).comp y h1).congr_deriv (by ring)

private lemma hasDerivAt_sin_pi (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.sin (Real.pi * z)) (Real.pi * Real.cos (Real.pi * y)) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ Real.pi * z) Real.pi y := by
    simpa using (hasDerivAt_id y).const_mul Real.pi
  exact ((Real.hasDerivAt_sin (Real.pi * y)).comp y h1).congr_deriv (by ring)

/-- Verification of the initial potential formula `(eq07)` for Example 1 (`L389–393`):
for `a ≠ 0` and `1 < σ`, `hopfColeInitialPotential a 0 u₀ (woodInitData a σ) x` equals
`u₀ * (σ + cos(π x)) / (1 + σ)`. -/
theorem hopfColeInitialPotential_woodInitData {a σ : ℝ} (ha : a ≠ 0) (hσ : 1 < σ)
    (u₀ x : ℝ) :
    hopfColeInitialPotential a 0 u₀ (woodInitData a σ) x = woodInitPotential a σ u₀ x := by
  have hσ1 : 0 < 1 + σ := by linarith
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun z : ℝ ↦ -2 * a ^ 2 * Real.log ((σ + Real.cos (Real.pi * z)) / (1 + σ)))
        (woodInitData a σ y) y := by
    intro y _
    have hpos : 0 < (σ + Real.cos (Real.pi * y)) / (1 + σ) :=
      div_pos (sigma_add_cos_pos hσ y) hσ1
    have hnum : HasDerivAt (fun z : ℝ ↦ (σ + Real.cos (Real.pi * z)) / (1 + σ))
        ((-Real.pi * Real.sin (Real.pi * y)) / (1 + σ)) y :=
      ((hasDerivAt_cos_pi y).const_add σ).div_const (1 + σ)
    have hlog := (hnum.log hpos.ne').const_mul (-2 * a ^ 2)
    refine hlog.congr_deriv ?_
    have hne : σ + Real.cos (Real.pi * y) ≠ 0 := (sigma_add_cos_pos hσ y).ne'
    rw [woodInitData_apply]
    field_simp [hne, hσ1.ne']
  have hcont : Continuous (woodInitData a σ) := by
    rw [woodInitData_def]
    exact (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).div
      (continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
      fun y ↦ (sigma_add_cos_pos hσ y).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
  have h0 : (σ + Real.cos (Real.pi * 0)) / (1 + σ) = 1 := by
    rw [mul_zero, Real.cos_zero, add_comm σ 1, div_self hσ1.ne']
  rw [h0, Real.log_one, mul_zero, sub_zero] at hftc
  rw [hopfColeInitialPotential_apply, hftc, woodInitPotential_apply]
  have hexp_arg : -(1 / (2 * a ^ 2)) * (-2 * a ^ 2 *
      Real.log ((σ + Real.cos (Real.pi * x)) / (1 + σ))) =
      Real.log ((σ + Real.cos (Real.pi * x)) / (1 + σ)) := by
    field_simp [ha]
  rw [hexp_arg, Real.exp_log (div_pos (sigma_add_cos_pos hσ x) hσ1)]
  ring

/-- `TauCeti.PDE.woodBurgersSol σ (a ^ 2) x t` matches the explicit closed form `(eq31)`. -/
theorem woodBurgersSol_eq_paper (a σ x t : ℝ) :
    TauCeti.PDE.woodBurgersSol σ (a ^ 2) x t =
      2 * a ^ 2 * Real.pi * Real.exp (-Real.pi ^ 2 * a ^ 2 * t) * Real.sin (Real.pi * x) /
        (σ + Real.exp (-Real.pi ^ 2 * a ^ 2 * t) * Real.cos (Real.pi * x)) := by
  rw [TauCeti.PDE.woodBurgersSol_eq, TauCeti.PDE.woodHeatPotential_apply]
  have hexp : -a ^ 2 * Real.pi ^ 2 * t = -Real.pi ^ 2 * a ^ 2 * t := by ring
  rw [hexp]

/-- At `t = 0`, `TauCeti.PDE.woodBurgersSol σ (a ^ 2) x 0` equals `woodInitData a σ x`. -/
theorem woodBurgersSol_at_zero (a σ x : ℝ) :
    TauCeti.PDE.woodBurgersSol σ (a ^ 2) x 0 = woodInitData a σ x := by
  rw [woodBurgersSol_eq_paper, woodInitData_apply]
  simp

/-- Wood's exact solution satisfies `IsDirichletBurgersIBVP` on `[0, 1] × I` for any `a ≠ 0`,
`1 < σ`, and `I ⊆ Ioi 0`. -/
theorem isDirichletBurgersIBVP_woodBurgersSol {a σ : ℝ} (ha : a ≠ 0) (hσ : 1 < σ)
    {I : Set ℝ} (hI : I ⊆ Set.Ioi 0) :
    IsDirichletBurgersIBVP a 0 1 0 0 I (woodInitData a σ)
      (TauCeti.PDE.woodBurgersSol σ (a ^ 2)) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hI_nonneg : {0} ∪ I ⊆ Set.Ici (0 : ℝ) := by
    intro t ht
    rcases ht with rfl | ht
    · exact le_rfl
    · exact (hI ht).le
  have hdb := TauCeti.PDE.isDirichletViscousBurgersOn_woodBurgersSol hσ ha2 hI_nonneg
  refine ⟨ha, zero_lt_one, hdb.1.mono Subset.rfl (fun t ht ↦ Or.inr ht),
    hdb.2.1, fun x _ ↦ woodBurgersSol_at_zero a σ x, hdb.2.2⟩

/-- Rescaled Wood heat potential equals `woodBurgersSol` under the Cole–Hopf transformation
when `u₀ ≠ 0` and `σ ≠ -1`. -/
theorem coleHopfTransform_woodHeatRescaledPotential {a σ u₀ : ℝ}
    (hu₀ : u₀ ≠ 0) (hσ : σ ≠ -1) (x t : ℝ) :
    TauCeti.PDE.coleHopfTransform (a ^ 2) (woodHeatRescaledPotential a σ u₀) x t =
      TauCeti.PDE.woodBurgersSol σ (a ^ 2) x t := by
  have hc : u₀ / (1 + σ) ≠ 0 := div_ne_zero hu₀ (fun h ↦ hσ (by linarith))
  rw [woodHeatRescaledPotential_def, TauCeti.PDE.coleHopfTransform_const_mul hc,
    TauCeti.PDE.woodBurgersSol_apply]

/-- The rescaled Wood heat potential satisfies `IsHomRobinHeatIBVP` on `[0, 1] × (0, ∞)`
whenever `a ≠ 0` and `σ ≠ -1`. -/
theorem isHomRobinHeatIBVP_woodHeatRescaledPotential {a σ : ℝ} (ha : a ≠ 0) (hσ : σ ≠ -1)
    (u₀ : ℝ) :
    IsHomRobinHeatIBVP a 0 1 0 0 (Set.Ioi 0) (woodInitPotential a σ u₀)
      (woodHeatRescaledPotential a σ u₀) := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have h1σ : 1 + σ ≠ 0 := fun h ↦ hσ (by linarith)
  have h_deriv_x : ∀ x t : ℝ, HasDerivAt (fun y ↦ woodHeatRescaledPotential a σ u₀ y t)
      ((u₀ / (1 + σ)) * (-Real.pi * Real.exp (-a ^ 2 * Real.pi ^ 2 * t) *
        Real.sin (Real.pi * x))) x := by
    intro x t
    rw [woodHeatRescaledPotential_def]
    exact (TauCeti.PDE.hasDerivAt_woodHeatPotential_space σ (a ^ 2) x t).const_mul _
  have h_deriv_xx : ∀ x t : ℝ, HasDerivAt (deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y t))
      ((u₀ / (1 + σ)) * (-Real.pi ^ 2 * Real.exp (-a ^ 2 * Real.pi ^ 2 * t) *
        Real.cos (Real.pi * x))) x := by
    intro x t
    have heq : deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y t) =
        fun y ↦ (u₀ / (1 + σ)) * (-Real.pi * Real.exp (-a ^ 2 * Real.pi ^ 2 * t) *
          Real.sin (Real.pi * y)) :=
      funext fun y ↦ (h_deriv_x y t).deriv
    rw [heq]
    exact ((hasDerivAt_sin_pi x).const_mul _).const_mul _ |>.congr_deriv (by ring)
  have h_deriv_t : ∀ x t : ℝ, HasDerivAt (fun s ↦ woodHeatRescaledPotential a σ u₀ x s)
      ((u₀ / (1 + σ)) * (-a ^ 2 * Real.pi ^ 2 * Real.exp (-a ^ 2 * Real.pi ^ 2 * t) *
        Real.cos (Real.pi * x))) t := by
    intro x t
    rw [woodHeatRescaledPotential_def]
    exact (TauCeti.PDE.hasDerivAt_woodHeatPotential_time σ (a ^ 2) x t).const_mul _
  refine ⟨ha, zero_lt_one, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro x _ t _
    refine ⟨(h_deriv_x x t).differentiableAt, (h_deriv_xx x t).differentiableAt,
      (h_deriv_t x t).differentiableAt, ?_⟩
    rw [(h_deriv_t x t).deriv, (h_deriv_xx x t).deriv]
    ring
  · intro t _
    have hcont : Continuous (fun y ↦ woodHeatRescaledPotential a σ u₀ y t) :=
      ((TauCeti.PDE.contDiff_woodHeatPotential σ (a ^ 2)).continuous.comp
        (continuous_id.prodMk continuous_const)).const_mul _
    refine ⟨hcont.continuousOn, (h_deriv_x 0 t).differentiableAt,
      (h_deriv_x 1 t).differentiableAt, ?_, ?_⟩
    · rw [(h_deriv_x 0 t).deriv]
      simp
    · rw [(h_deriv_x 1 t).deriv]
      simp
  · intro x _
    rw [woodHeatRescaledPotential_apply, TauCeti.PDE.woodHeatPotential_apply,
      woodInitPotential_apply]
    simp only [mul_zero, Real.exp_zero, one_mul]
    ring

/-! ### Corrected Laplace-domain closed forms and BVP verification -/

/-- Corrected Laplace-domain closed form of `u(x, t)` in Example 1 (`L432–434`, without the
erroneous factor `3` in the denominator):
`U(x, p) = u₀ * (π^2 a^2 σ + cos(π x) p + p σ) / ((σ + 1) * p * (π^2 a^2 + p))`. -/
def woodLaplaceSol (a σ u₀ x p : ℝ) : ℝ :=
  u₀ * (Real.pi ^ 2 * a ^ 2 * σ + Real.cos (Real.pi * x) * p + p * σ) /
    ((σ + 1) * p * (Real.pi ^ 2 * a ^ 2 + p))

/-- Definitional unfolding of `woodLaplaceSol`. -/
theorem woodLaplaceSol_def (a σ u₀ p : ℝ) :
    (fun x ↦ woodLaplaceSol a σ u₀ x p) = fun x ↦
      u₀ * (Real.pi ^ 2 * a ^ 2 * σ + Real.cos (Real.pi * x) * p + p * σ) /
        ((σ + 1) * p * (Real.pi ^ 2 * a ^ 2 + p)) := rfl

/-- Pointwise evaluation of `woodLaplaceSol`. -/
@[simp, grind =]
theorem woodLaplaceSol_apply (a σ u₀ x p : ℝ) :
    woodLaplaceSol a σ u₀ x p =
      u₀ * (Real.pi ^ 2 * a ^ 2 * σ + Real.cos (Real.pi * x) * p + p * σ) /
        ((σ + 1) * p * (Real.pi ^ 2 * a ^ 2 + p)) := rfl

/-- Corrected left boundary value `U(0, p)` in Example 1 (`L421–423`, without the erroneous
factor `3`). -/
theorem woodLaplaceSol_zero (a σ u₀ p : ℝ) :
    woodLaplaceSol a σ u₀ 0 p =
      (Real.pi ^ 2 * a ^ 2 * σ + p * σ + p) * u₀ /
        ((Real.pi ^ 2 * a ^ 2 + p) * p * (σ + 1)) := by
  rw [woodLaplaceSol_apply, mul_zero, Real.cos_zero, one_mul]
  ring

/-- Corrected right boundary value `U(1, p)` in Example 1 (`L425–427`, without the erroneous
factor `3`). -/
theorem woodLaplaceSol_one (a σ u₀ p : ℝ) :
    woodLaplaceSol a σ u₀ 1 p =
      (Real.pi ^ 2 * a ^ 2 * σ + p * σ - p) * u₀ /
        ((Real.pi ^ 2 * a ^ 2 + p) * p * (σ + 1)) := by
  rw [woodLaplaceSol_apply, mul_one, Real.cos_pi]
  ring

/-- Corrected Laplace-domain spatial derivative `U_x(x, p)` in Example 1 (`L438–439`, without the
erroneous factor `3` in the denominator):
`U_x(x, p) = -u₀ * sin(π x) * π / ((σ + 1) * (π^2 a^2 + p))`. -/
def woodLaplaceSolDeriv (a σ u₀ x p : ℝ) : ℝ :=
  -u₀ * Real.sin (Real.pi * x) * Real.pi / ((σ + 1) * (Real.pi ^ 2 * a ^ 2 + p))

/-- Definitional unfolding of `woodLaplaceSolDeriv`. -/
theorem woodLaplaceSolDeriv_def (a σ u₀ p : ℝ) :
    (fun x ↦ woodLaplaceSolDeriv a σ u₀ x p) = fun x ↦
      -u₀ * Real.sin (Real.pi * x) * Real.pi / ((σ + 1) * (Real.pi ^ 2 * a ^ 2 + p)) := rfl

/-- Pointwise evaluation of `woodLaplaceSolDeriv`. -/
@[simp, grind =]
theorem woodLaplaceSolDeriv_apply (a σ u₀ x p : ℝ) :
    woodLaplaceSolDeriv a σ u₀ x p =
      -u₀ * Real.sin (Real.pi * x) * Real.pi / ((σ + 1) * (Real.pi ^ 2 * a ^ 2 + p)) := rfl

private lemma integral_Ioi_exp_neg_mul_pos {c : ℝ} (hc : 0 < c) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-c * t)) = c⁻¹ := by
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ Real.exp (-u)) 0 hc
  simp only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] at hcomp
  simpa [neg_mul] using hcomp

private lemma integrableOn_exp_neg_mul_pos {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Set.Ioi 0) := by
  exact integrableOn_exp_mul_Ioi (neg_neg_iff_pos.mpr hc) 0

/-- Exact real Laplace transform of `woodHeatRescaledPotential`: for `0 < p` and `σ ≠ -1`,
`realLaplaceTransform (woodHeatRescaledPotential a σ u₀ x) p = woodLaplaceSol a σ u₀ x p`. -/
theorem realLaplaceTransform_woodHeatRescaledPotential {a σ u₀ x p : ℝ} (hp : 0 < p)
    (hσ : σ ≠ -1) :
    realLaplaceTransform (woodHeatRescaledPotential a σ u₀ x) p = woodLaplaceSol a σ u₀ x p := by
  have hσ1 : σ + 1 ≠ 0 := fun h ↦ hσ (by linarith)
  have h1σ : 1 + σ ≠ 0 := fun h ↦ hσ (by linarith)
  have hpa : 0 < Real.pi ^ 2 * a ^ 2 + p := by positivity
  rw [realLaplaceTransform_def]
  have heq : (fun t : ℝ ↦ Real.exp (-p * t) * woodHeatRescaledPotential a σ u₀ x t) =
      fun t ↦ (u₀ / (1 + σ) * σ) * Real.exp (-p * t) +
        (u₀ / (1 + σ) * Real.cos (Real.pi * x)) *
          Real.exp (-(Real.pi ^ 2 * a ^ 2 + p) * t) := by
    ext t
    rw [woodHeatRescaledPotential_apply, TauCeti.PDE.woodHeatPotential_apply,
      show Real.exp (-p * t) *
        ((u₀ / (1 + σ)) * (σ + Real.exp (-a ^ 2 * Real.pi ^ 2 * t) * Real.cos (Real.pi * x))) =
        (u₀ / (1 + σ) * σ) * Real.exp (-p * t) +
        (u₀ / (1 + σ) * Real.cos (Real.pi * x)) *
          (Real.exp (-p * t) * Real.exp (-a ^ 2 * Real.pi ^ 2 * t)) by ring,
      ← Real.exp_add]
    congr 2
    ring_nf
  rw [heq, MeasureTheory.integral_add ((integrableOn_exp_neg_mul_pos hp).const_mul _)
    ((integrableOn_exp_neg_mul_pos hpa).const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_Ioi_exp_neg_mul_pos hp, integral_Ioi_exp_neg_mul_pos hpa, woodLaplaceSol_apply]
  field_simp [hσ1, h1σ, hp.ne', hpa.ne']
  ring

/-- Spatial derivative of `woodHeatRescaledPotential a σ u₀` at `(x, t)`. -/
theorem deriv_woodHeatRescaledPotential_space (a σ u₀ x t : ℝ) :
    deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y t) x =
      -(u₀ / (1 + σ)) * Real.pi * Real.exp (-a ^ 2 * Real.pi ^ 2 * t) * Real.sin (Real.pi * x) := by
  have hd : HasDerivAt (fun y ↦ woodHeatRescaledPotential a σ u₀ y t)
      ((u₀ / (1 + σ)) * (-Real.pi * Real.exp (-a ^ 2 * Real.pi ^ 2 * t) *
        Real.sin (Real.pi * x))) x := by
    rw [woodHeatRescaledPotential_def]
    exact (TauCeti.PDE.hasDerivAt_woodHeatPotential_space σ (a ^ 2) x t).const_mul _
  rw [hd.deriv]
  ring

/-- Exact real Laplace transform of the spatial derivative `∂_x woodHeatRescaledPotential`:
for `0 < p` and `σ ≠ -1`,
`realLaplaceTransform (fun t ↦ ∂_x u(x, t)) p = woodLaplaceSolDeriv a σ u₀ x p`. -/
theorem realLaplaceTransform_deriv_woodHeatRescaledPotential {a σ u₀ x p : ℝ} (hp : 0 < p)
    (hσ : σ ≠ -1) :
    realLaplaceTransform (fun t ↦ deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y t) x) p =
      woodLaplaceSolDeriv a σ u₀ x p := by
  have hσ1 : σ + 1 ≠ 0 := fun h ↦ hσ (by linarith)
  have h1σ : 1 + σ ≠ 0 := fun h ↦ hσ (by linarith)
  have hpa : 0 < Real.pi ^ 2 * a ^ 2 + p := by positivity
  rw [realLaplaceTransform_def]
  have heq : (fun t : ℝ ↦ Real.exp (-p * t) *
        deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y t) x) =
      fun t ↦ (-(u₀ / (1 + σ)) * Real.pi * Real.sin (Real.pi * x)) *
        Real.exp (-(Real.pi ^ 2 * a ^ 2 + p) * t) := by
    ext t
    rw [deriv_woodHeatRescaledPotential_space,
      show Real.exp (-p * t) *
        (-(u₀ / (1 + σ)) * Real.pi * Real.exp (-a ^ 2 * Real.pi ^ 2 * t) * Real.sin (Real.pi * x)) =
        (-(u₀ / (1 + σ)) * Real.pi * Real.sin (Real.pi * x)) *
          (Real.exp (-p * t) * Real.exp (-a ^ 2 * Real.pi ^ 2 * t)) by ring,
      ← Real.exp_add]
    congr 2
    ring_nf
  rw [heq, MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_mul_pos hpa,
    woodLaplaceSolDeriv_apply]
  field_simp [hσ1, h1σ, hpa.ne']
  ring

/-- Pointwise spatial `HasDerivAt` of `woodLaplaceSol` for `p ≠ 0`. -/
theorem hasDerivAt_woodLaplaceSol {a σ u₀ x p : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun y ↦ woodLaplaceSol a σ u₀ y p) (woodLaplaceSolDeriv a σ u₀ x p) x := by
  have heq : (fun y ↦ woodLaplaceSol a σ u₀ y p) = fun y ↦
      (u₀ * (Real.pi ^ 2 * a ^ 2 * σ + p * σ) + u₀ * p * Real.cos (Real.pi * y)) /
        ((σ + 1) * p * (Real.pi ^ 2 * a ^ 2 + p)) := by
    ext y
    rw [woodLaplaceSol_apply]
    ring
  rw [heq]
  have h1 := ((hasDerivAt_cos_pi x).const_mul (u₀ * p)).const_add
    (u₀ * (Real.pi ^ 2 * a ^ 2 * σ + p * σ))
  have h2 := h1.div_const ((σ + 1) * p * (Real.pi ^ 2 * a ^ 2 + p))
  refine h2.congr_deriv ?_
  rw [woodLaplaceSolDeriv_apply]
  field_simp [hp]

/-- Closed-form derivative identity
`deriv (woodLaplaceSol a σ u₀ · p) x = woodLaplaceSolDeriv a σ u₀ x p` for `p ≠ 0`. -/
theorem deriv_woodLaplaceSol {a σ u₀ x p : ℝ} (hp : p ≠ 0) :
    deriv (fun y ↦ woodLaplaceSol a σ u₀ y p) x = woodLaplaceSolDeriv a σ u₀ x p :=
  (hasDerivAt_woodLaplaceSol hp).deriv

private lemma hasDerivAt_woodLaplaceSolDeriv (a σ u₀ x p : ℝ) :
    HasDerivAt (fun y ↦ woodLaplaceSolDeriv a σ u₀ y p)
      (-u₀ * Real.pi ^ 2 * Real.cos (Real.pi * x) /
        ((σ + 1) * (Real.pi ^ 2 * a ^ 2 + p))) x := by
  have heq : (fun y ↦ woodLaplaceSolDeriv a σ u₀ y p) = fun y ↦
      (-u₀ * Real.pi / ((σ + 1) * (Real.pi ^ 2 * a ^ 2 + p))) * Real.sin (Real.pi * y) := by
    ext y
    rw [woodLaplaceSolDeriv_apply]
    ring
  rw [heq]
  exact ((hasDerivAt_sin_pi x).const_mul _).congr_deriv (by ring)

/-- Corrected `woodLaplaceSol` solves `IsHeatLaplaceTwoPointBVP` on `[0, 1]` for `a ≠ 0`, `σ ≠ -1`,
and `0 < p`. -/
theorem isHeatLaplaceTwoPointBVP_woodLaplaceSol {a σ p : ℝ} (ha : a ≠ 0) (hσ : σ ≠ -1)
    (hp : 0 < p) (u₀ : ℝ) :
    IsHeatLaplaceTwoPointBVP a p 0 1 0 0 (woodInitPotential a σ u₀)
      (fun x ↦ woodLaplaceSol a σ u₀ x p) := by
  have ha2 : 2 * a ^ 2 ≠ 0 := by positivity
  have hσ1 : σ + 1 ≠ 0 := fun h ↦ hσ (by linarith)
  have h1σ : 1 + σ ≠ 0 := fun h ↦ hσ (by linarith)
  have hpa : Real.pi ^ 2 * a ^ 2 + p ≠ 0 := by positivity
  have hderiv_eq : deriv (fun y ↦ woodLaplaceSol a σ u₀ y p) =
      fun y ↦ woodLaplaceSolDeriv a σ u₀ y p :=
    funext fun y ↦ deriv_woodLaplaceSol hp.ne'
  have hcontU : Continuous (fun y ↦ woodLaplaceSol a σ u₀ y p) := by
    rw [woodLaplaceSol_def]
    fun_prop
  have hcontUx : Continuous (fun y ↦ woodLaplaceSolDeriv a σ u₀ y p) := by
    rw [woodLaplaceSolDeriv_def]
    fun_prop
  refine ⟨ha, zero_lt_one, by positivity, by positivity, hcontU.continuousOn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hderiv_eq]
    exact hcontUx.continuousOn
  · intro x _
    exact (hasDerivAt_woodLaplaceSol hp.ne').differentiableAt
  · intro x _
    rw [hderiv_eq]
    refine ⟨(hasDerivAt_woodLaplaceSolDeriv a σ u₀ x p).differentiableAt, ?_⟩
    rw [(hasDerivAt_woodLaplaceSolDeriv a σ u₀ x p).deriv]
    dsimp only
    rw [woodLaplaceSol_apply, woodInitPotential_apply]
    field_simp [hσ1, h1σ, hp.ne', hpa]
    ring
  · rw [deriv_woodLaplaceSol hp.ne', woodLaplaceSolDeriv_apply]
    simp
  · rw [deriv_woodLaplaceSol hp.ne', woodLaplaceSolDeriv_apply]
    simp

/-! ### Exact evaluation of `R(x, p)`, boundary system `(eq22)`, and operational formula `(eq19)` -/

private lemma hasDerivAt_cos_mul_exp (c : ℝ) (ξ : ℝ) :
    HasDerivAt
      (fun z : ℝ ↦ Real.exp (c * z) *
        (c * Real.cos (Real.pi * z) + Real.pi * Real.sin (Real.pi * z)) / (c ^ 2 + Real.pi ^ 2))
      (Real.cos (Real.pi * ξ) * Real.exp (c * ξ)) ξ := by
  have hc2 : c ^ 2 + Real.pi ^ 2 ≠ 0 := by positivity
  have he : HasDerivAt (fun z : ℝ ↦ Real.exp (c * z)) (c * Real.exp (c * ξ)) ξ :=
    ((Real.hasDerivAt_exp (c * ξ)).comp ξ
      (by simpa using (hasDerivAt_id ξ).const_mul c)).congr_deriv (by ring)
  have htrig : HasDerivAt
      (fun z : ℝ ↦ c * Real.cos (Real.pi * z) + Real.pi * Real.sin (Real.pi * z))
      (c * (-Real.pi * Real.sin (Real.pi * ξ)) +
        Real.pi * (Real.pi * Real.cos (Real.pi * ξ))) ξ :=
    ((hasDerivAt_cos_pi ξ).const_mul c).add ((hasDerivAt_sin_pi ξ).const_mul Real.pi)
  refine ((he.mul htrig).div_const (c ^ 2 + Real.pi ^ 2)).congr_deriv ?_
  field_simp [hc2]
  ring

private lemma integral_exp_mul_sigma_add_cos {σ c A B : ℝ} (hc : c ≠ 0) :
    ∫ ξ in A..B, σ * Real.exp (c * ξ) + Real.cos (Real.pi * ξ) * Real.exp (c * ξ) =
      (σ / c) * (Real.exp (c * B) - Real.exp (c * A)) +
        (Real.exp (c * B) * (c * Real.cos (Real.pi * B) + Real.pi * Real.sin (Real.pi * B)) -
          Real.exp (c * A) * (c * Real.cos (Real.pi * A) + Real.pi * Real.sin (Real.pi * A))) /
          (c ^ 2 + Real.pi ^ 2) := by
  have hd1 : ∀ ξ ∈ Set.uIcc A B,
      HasDerivAt (fun z : ℝ ↦ (σ / c) * Real.exp (c * z)) (σ * Real.exp (c * ξ)) ξ := by
    intro ξ _
    have he : HasDerivAt (fun z : ℝ ↦ Real.exp (c * z)) (c * Real.exp (c * ξ)) ξ :=
      ((Real.hasDerivAt_exp (c * ξ)).comp ξ
        (by simpa using (hasDerivAt_id ξ).const_mul c)).congr_deriv (by ring)
    exact (he.const_mul (σ / c)).congr_deriv (by field_simp [hc])
  have hi1 : IntervalIntegrable (fun ξ ↦ σ * Real.exp (c * ξ)) volume A B :=
    (Continuous.intervalIntegrable (by fun_prop) A B)
  have hi2 : IntervalIntegrable (fun ξ ↦ Real.cos (Real.pi * ξ) * Real.exp (c * ξ)) volume A B :=
    (Continuous.intervalIntegrable (by fun_prop) A B)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hi1
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ξ _ ↦ hasDerivAt_cos_mul_exp c ξ) hi2
  rw [intervalIntegral.integral_add hi1 hi2, h1, h2]
  ring

/-- Closed-form evaluation of `laplaceSourceKernel` for Example 1 on `[0, 1]` when
`a ≠ 0`, `σ ≠ -1`, and `0 < p`:
`R(x, p) = U(x, p) - 1/2 * exp(-(1-x)√p/a) * U(1, p) - 1/2 * exp(-x √p/a) * U(0, p)`. -/
theorem laplaceSourceKernel_woodInitPotential {a σ u₀ x p : ℝ} (ha : a ≠ 0) (hσ : σ ≠ -1)
    (hp : 0 < p) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    laplaceSourceKernel a 0 p 0 1 (woodInitPotential a σ u₀) x =
      woodLaplaceSol a σ u₀ x p -
        (1 / 2) * Real.exp (-(1 - x) * Real.sqrt p / a) * woodLaplaceSol a σ u₀ 1 p -
        (1 / 2) * Real.exp (-x * Real.sqrt p / a) * woodLaplaceSol a σ u₀ 0 p := by
  have hσ1 : σ + 1 ≠ 0 := fun h ↦ hσ (by linarith)
  have h1σ : 1 + σ ≠ 0 := fun h ↦ hσ (by linarith)
  have hq_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp
  have hq_sq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  set q := Real.sqrt p
  set c := q / a
  have hc_ne : c ≠ 0 := div_ne_zero hq_pos.ne' ha
  have hpa : Real.pi ^ 2 * a ^ 2 + p ≠ 0 := by positivity
  have hc_eq : c ^ 2 + Real.pi ^ 2 = (Real.pi ^ 2 * a ^ 2 + p) / a ^ 2 := by
    dsimp [c]
    field_simp [ha]
    rw [hq_sq]
    ring
  rw [laplaceSourceKernel_apply, zero_add]
  have hint : IntervalIntegrable (fun ξ : ℝ ↦
      woodInitPotential a σ u₀ ξ / (2 * a * q) * Real.exp (-|ξ - x| * q / a)) volume 0 1 :=
    (Continuous.intervalIntegrable (by
      rw [woodInitPotential_def]
      fun_prop) 0 1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint.mono_set (by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_right hx.2))
    (hint.mono_set (by
      rw [Set.uIcc_of_le hx.2, Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc_left hx.1))]
  have hleft : (∫ ξ in (0 : ℝ)..x,
      woodInitPotential a σ u₀ ξ / (2 * a * q) * Real.exp (-|ξ - x| * q / a)) =
      (u₀ / (2 * a * q * (1 + σ)) * Real.exp (-c * x)) *
        ∫ ξ in (0 : ℝ)..x, (σ * Real.exp (c * ξ) + Real.cos (Real.pi * ξ) * Real.exp (c * ξ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le hx.1] at hξ
    have habs : |ξ - x| = -(ξ - x) := abs_of_nonpos (sub_nonpos.mpr hξ.2)
    rw [woodInitPotential_apply, habs]
    have hexp : Real.exp (-(-(ξ - x)) * q / a) = Real.exp (-c * x) * Real.exp (c * ξ) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [c]
      ring
    rw [hexp]
    field_simp [ha, hq_pos.ne', h1σ]
  have hright : (∫ ξ in x..1,
      woodInitPotential a σ u₀ ξ / (2 * a * q) * Real.exp (-|ξ - x| * q / a)) =
      (u₀ / (2 * a * q * (1 + σ)) * Real.exp (c * x)) *
        ∫ ξ in x..1,
          (σ * Real.exp (-c * ξ) + Real.cos (Real.pi * ξ) * Real.exp (-c * ξ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    rw [Set.uIcc_of_le hx.2] at hξ
    have habs : |ξ - x| = ξ - x := abs_of_nonneg (sub_nonneg.mpr hξ.1)
    rw [woodInitPotential_apply, habs]
    have hexp : Real.exp (-(ξ - x) * q / a) = Real.exp (c * x) * Real.exp (-c * ξ) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [c]
      ring
    rw [hexp]
    field_simp [ha, hq_pos.ne', h1σ]
  rw [hleft, hright, integral_exp_mul_sigma_add_cos hc_ne,
    integral_exp_mul_sigma_add_cos (neg_ne_zero.mpr hc_ne)]
  simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one,
    Real.cos_pi, Real.sin_pi, neg_sq]
  have hexp_l : Real.exp (-c * x) * Real.exp (c * x) = 1 := by
    rw [← Real.exp_add, show -c * x + c * x = 0 by ring, Real.exp_zero]
  have hexp_r : Real.exp (c * x) * Real.exp (-c * x) = 1 := by
    rw [← Real.exp_add, show c * x + -c * x = 0 by ring, Real.exp_zero]
  have hexp_1 : Real.exp (c * x) * Real.exp (-c * 1) = Real.exp (-(1 - x) * q / a) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  have hexp_0 : Real.exp (-c * x) = Real.exp (-x * q / a) := by
    congr 1
    dsimp [c]
    ring
  rw [woodLaplaceSol_apply, woodLaplaceSol_apply, woodLaplaceSol_apply, mul_one, Real.cos_pi,
    mul_zero, Real.cos_zero, hc_eq]
  have he1 : Real.exp (-c * x) * (Real.exp (c * x) * (c * Real.cos (Real.pi * x) +
      Real.pi * Real.sin (Real.pi * x)) - 1 * (c * 1 + Real.pi * 0)) =
      (c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x)) -
        c * Real.exp (-x * q / a) := by
    rw [mul_sub, ← mul_assoc, hexp_l, hexp_0]
    ring
  have he2 : Real.exp (c * x) * (Real.exp (-c * 1) * (-c * (-1) + Real.pi * 0) -
      Real.exp (-c * x) * (-c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x))) =
      c * Real.exp (-(1 - x) * q / a) -
        (-c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x)) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hexp_1, hexp_r]
    ring
  have he3 : Real.exp (-c * x) * (Real.exp (c * x) - 1) = 1 - Real.exp (-x * q / a) := by
    rw [mul_sub, hexp_l, mul_one, hexp_0]
  have he4 : Real.exp (c * x) * (Real.exp (-c * 1) - Real.exp (-c * x)) =
      Real.exp (-(1 - x) * q / a) - 1 := by
    rw [mul_sub, hexp_1, hexp_r]
  have hexp_step :
      u₀ / (2 * a * q * (1 + σ)) * Real.exp (-c * x) *
          (σ / c * (Real.exp (c * x) - 1) +
            (Real.exp (c * x) * (c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x)) -
              1 * (c * 1 + Real.pi * 0)) /
              ((Real.pi ^ 2 * a ^ 2 + p) / a ^ 2)) +
        u₀ / (2 * a * q * (1 + σ)) * Real.exp (c * x) *
          (σ / -c * (Real.exp (-c * 1) - Real.exp (-c * x)) +
            (Real.exp (-c * 1) * (-c * (-1) + Real.pi * 0) -
              Real.exp (-c * x) *
                (-c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x))) /
              ((Real.pi ^ 2 * a ^ 2 + p) / a ^ 2)) =
        u₀ / (2 * a * q * (1 + σ)) *
            (σ / c * (1 - Real.exp (-x * q / a)) +
              ((c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x)) -
                c * Real.exp (-x * q / a)) / ((Real.pi ^ 2 * a ^ 2 + p) / a ^ 2)) +
          u₀ / (2 * a * q * (1 + σ)) *
            (σ / -c * (Real.exp (-(1 - x) * q / a) - 1) +
              (c * Real.exp (-(1 - x) * q / a) -
                (-c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x))) /
                ((Real.pi ^ 2 * a ^ 2 + p) / a ^ 2)) := by
    calc
      u₀ / (2 * a * q * (1 + σ)) * Real.exp (-c * x) *
          (σ / c * (Real.exp (c * x) - 1) +
            (Real.exp (c * x) * (c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x)) -
              1 * (c * 1 + Real.pi * 0)) /
              ((Real.pi ^ 2 * a ^ 2 + p) / a ^ 2)) +
        u₀ / (2 * a * q * (1 + σ)) * Real.exp (c * x) *
          (σ / -c * (Real.exp (-c * 1) - Real.exp (-c * x)) +
            (Real.exp (-c * 1) * (-c * (-1) + Real.pi * 0) -
              Real.exp (-c * x) *
                (-c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x))) /
              ((Real.pi ^ 2 * a ^ 2 + p) / a ^ 2))
        = u₀ / (2 * a * q * (1 + σ)) *
            (σ / c * (Real.exp (-c * x) * (Real.exp (c * x) - 1)) +
              (Real.exp (-c * x) * (Real.exp (c * x) *
                (c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x)) -
                1 * (c * 1 + Real.pi * 0))) /
                ((Real.pi ^ 2 * a ^ 2 + p) / a ^ 2)) +
          u₀ / (2 * a * q * (1 + σ)) *
            (σ / -c * (Real.exp (c * x) * (Real.exp (-c * 1) - Real.exp (-c * x))) +
              (Real.exp (c * x) * (Real.exp (-c * 1) * (-c * (-1) + Real.pi * 0) -
                Real.exp (-c * x) *
                  (-c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x)))) /
                ((Real.pi ^ 2 * a ^ 2 + p) / a ^ 2)) := by ring
      _ = u₀ / (2 * a * q * (1 + σ)) *
            (σ / c * (1 - Real.exp (-x * q / a)) +
              ((c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x)) -
                c * Real.exp (-x * q / a)) / ((Real.pi ^ 2 * a ^ 2 + p) / a ^ 2)) +
          u₀ / (2 * a * q * (1 + σ)) *
            (σ / -c * (Real.exp (-(1 - x) * q / a) - 1) +
              (c * Real.exp (-(1 - x) * q / a) -
                (-c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x))) /
                ((Real.pi ^ 2 * a ^ 2 + p) / a ^ 2)) := by
          rw [he1, he2, he3, he4]
  have hrhs :
      u₀ / (2 * a * q * (1 + σ)) *
          (σ / c * (1 - Real.exp (-x * q / a)) +
            ((c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x)) -
              c * Real.exp (-x * q / a)) / ((Real.pi ^ 2 * a ^ 2 + p) / a ^ 2)) +
        u₀ / (2 * a * q * (1 + σ)) *
          (σ / -c * (Real.exp (-(1 - x) * q / a) - 1) +
            (c * Real.exp (-(1 - x) * q / a) -
              (-c * Real.cos (Real.pi * x) + Real.pi * Real.sin (Real.pi * x))) /
              ((Real.pi ^ 2 * a ^ 2 + p) / a ^ 2)) =
        u₀ * (Real.pi ^ 2 * a ^ 2 * σ + Real.cos (Real.pi * x) * p + p * σ) /
            ((σ + 1) * p * (Real.pi ^ 2 * a ^ 2 + p)) -
          1 / 2 * Real.exp (-(1 - x) * q / a) *
            (u₀ * (Real.pi ^ 2 * a ^ 2 * σ + -1 * p + p * σ) /
              ((σ + 1) * p * (Real.pi ^ 2 * a ^ 2 + p))) -
          1 / 2 * Real.exp (-x * q / a) *
            (u₀ * (Real.pi ^ 2 * a ^ 2 * σ + 1 * p + p * σ) /
              ((σ + 1) * p * (Real.pi ^ 2 * a ^ 2 + p))) := by
    set E0 := Real.exp (-x * q / a)
    set E1 := Real.exp (-(1 - x) * q / a)
    dsimp [c]
    field_simp [ha, hσ1, h1σ, hp.ne', hq_pos.ne', hpa]
    ring_nf
    simp_rw [hq_sq]
    ring
  have hgoal_eq := hexp_step.trans hrhs
  simpa only [mul_one, mul_zero, add_zero] using hgoal_eq

/-- Corrected $4 \times 4$ boundary system `(eq22)` for Example 1 (`L414–429`, without the
spurious factor `3`): `boundaryMatrix *ᵥ boundaryVec = boundaryRhs`. -/
theorem boundaryMatrix_mulVec_woodLaplaceSol {a σ p : ℝ} (ha : a ≠ 0) (hσ : σ ≠ -1)
    (hp : 0 < p) (u₀ : ℝ) :
    (boundaryMatrix a 0 p 0 1 0 (2 * a ^ 2) 0 (2 * a ^ 2)).mulVec
        (boundaryVec 0 1 (fun x ↦ woodLaplaceSol a σ u₀ x p)) =
      boundaryRhs 0 0
        (laplaceSourceKernel a 0 p 0 1 (woodInitPotential a σ u₀) 0)
        (laplaceSourceKernel a 0 p 0 1 (woodInitPotential a σ u₀) 1) := by
  have hR0 :=
    laplaceSourceKernel_woodInitPotential (u₀ := u₀) ha hσ hp (x := 0) ⟨le_rfl, zero_le_one⟩
  have hR1 :=
    laplaceSourceKernel_woodInitPotential (u₀ := u₀) ha hσ hp (x := 1) ⟨zero_le_one, le_rfl⟩
  simp only [sub_zero, sub_self] at hR0 hR1
  have hdu0 : deriv (fun x ↦ woodLaplaceSol a σ u₀ x p) 0 = 0 := by
    rw [deriv_woodLaplaceSol hp.ne', woodLaplaceSolDeriv_apply]
    simp
  have hdu1 : deriv (fun x ↦ woodLaplaceSol a σ u₀ x p) 1 = 0 := by
    rw [deriv_woodLaplaceSol hp.ne', woodLaplaceSolDeriv_apply]
    simp
  have hvec : boundaryVec 0 1 (fun x ↦ woodLaplaceSol a σ u₀ x p) =
      ![woodLaplaceSol a σ u₀ 0 p, 0, woodLaplaceSol a σ u₀ 1 p, 0] := by
    rw [boundaryVec_def, hdu0, hdu1]
  set v : Fin 4 → ℝ := ![woodLaplaceSol a σ u₀ 0 p, 0, woodLaplaceSol a σ u₀ 1 p, 0]
  have hv0 : v 0 = woodLaplaceSol a σ u₀ 0 p := rfl
  have hv1 : v 1 = 0 := rfl
  have hv2 : v 2 = woodLaplaceSol a σ u₀ 1 p := rfl
  have hv3 : v 3 = 0 := rfl
  set M := boundaryMatrix a 0 p 0 1 0 (2 * a ^ 2) 0 (2 * a ^ 2)
  set rhs := boundaryRhs 0 0
    (laplaceSourceKernel a 0 p 0 1 (woodInitPotential a σ u₀) 0)
    (laplaceSourceKernel a 0 p 0 1 (woodInitPotential a σ u₀) 1)
  have hrhs0 : rhs 0 = 0 := rfl
  have hrhs1 : rhs 1 = 0 := rfl
  have hrhs2 : rhs 2 = laplaceSourceKernel a 0 p 0 1 (woodInitPotential a σ u₀) 0 := rfl
  have hrhs3 : rhs 3 = laplaceSourceKernel a 0 p 0 1 (woodInitPotential a σ u₀) 1 := rfl
  rw [hvec]
  change M.mulVec v = rhs
  ext i
  rw [Matrix.mulVec_apply]
  simp only [dotProduct, Fin.sum_univ_four, Matrix.row_apply]
  fin_cases i
  · change M 0 0 * v 0 + M 0 1 * v 1 + M 0 2 * v 2 + M 0 3 * v 3 = rhs 0
    have hM00 : M 0 0 = 0 := rfl
    have hM01 : M 0 1 = 2 * a ^ 2 := rfl
    have hM02 : M 0 2 = 0 := rfl
    have hM03 : M 0 3 = 0 := rfl
    rw [hM00, hM01, hM02, hM03, hv0, hv1, hv2, hv3, hrhs0]
    ring
  · change M 1 0 * v 0 + M 1 1 * v 1 + M 1 2 * v 2 + M 1 3 * v 3 = rhs 1
    have hM10 : M 1 0 = 0 := rfl
    have hM11 : M 1 1 = 0 := rfl
    have hM12 : M 1 2 = 0 := rfl
    have hM13 : M 1 3 = 2 * a ^ 2 := rfl
    rw [hM10, hM11, hM12, hM13, hv0, hv1, hv2, hv3, hrhs1]
    ring
  · change M 2 0 * v 0 + M 2 1 * v 1 + M 2 2 * v 2 + M 2 3 * v 3 = rhs 2
    have hM20 : M 2 0 = 1 / 2 := rfl
    have hM21 : M 2 1 = a / (2 * Real.sqrt (0 + p)) := rfl
    have hM22 : M 2 2 = -boundaryChi a 0 p (1 - 0) / 2 := rfl
    have hM23 : M 2 3 = -a * boundaryChi a 0 p (1 - 0) / (2 * Real.sqrt (0 + p)) := rfl
    rw [hM20, hM21, hM22, hM23, hv0, hv1, hv2, hv3, hrhs2, hR0, boundaryChi_apply, sub_zero,
      zero_add]
    have hsub : -(1 : ℝ) * Real.sqrt p / a = -Real.sqrt p / a := by ring
    have h0p : -(0 : ℝ) * Real.sqrt p / a = 0 := by ring
    rw [hsub, h0p, Real.exp_zero]
    ring
  · change M 3 0 * v 0 + M 3 1 * v 1 + M 3 2 * v 2 + M 3 3 * v 3 = rhs 3
    have hM30 : M 3 0 = -boundaryChi a 0 p (1 - 0) / 2 := rfl
    have hM31 : M 3 1 = a * boundaryChi a 0 p (1 - 0) / (2 * Real.sqrt (0 + p)) := rfl
    have hM32 : M 3 2 = 1 / 2 := rfl
    have hM33 : M 3 3 = -a / (2 * Real.sqrt (0 + p)) := rfl
    rw [hM30, hM31, hM32, hM33, hv0, hv1, hv2, hv3, hrhs3, hR1, boundaryChi_apply, sub_zero,
      zero_add]
    have hsub : -(1 : ℝ) * Real.sqrt p / a = -Real.sqrt p / a := by ring
    have h0p : -(0 : ℝ) * Real.sqrt p / a = 0 := by ring
    rw [hsub, h0p, Real.exp_zero]
    ring

/-- Operational formula `(eq19)` reproduces `woodLaplaceSol a σ u₀ x p` for all `x ∈ [0, 1]`. -/
theorem operationalSol_woodLaplaceSol {a σ u₀ x p : ℝ} (ha : a ≠ 0) (hσ : σ ≠ -1) (hp : 0 < p)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    operationalSol a 0 p 0 1
      (woodLaplaceSol a σ u₀ 0 p) (woodLaplaceSolDeriv a σ u₀ 0 p)
      (woodLaplaceSol a σ u₀ 1 p) (woodLaplaceSolDeriv a σ u₀ 1 p)
      (laplaceSourceKernel a 0 p 0 1 (woodInitPotential a σ u₀)) x =
      woodLaplaceSol a σ u₀ x p := by
  have hq : Real.sqrt (0 + p) ≠ 0 := by
    rw [zero_add]
    exact (Real.sqrt_pos.mpr hp).ne'
  rw [operationalSol_apply, laplaceSourceKernel_woodInitPotential ha hσ hp hx,
    woodLaplaceSolDeriv_apply, woodLaplaceSolDeriv_apply]
  simp only [zero_add, mul_zero, Real.sin_zero, zero_mul, zero_div, mul_one, Real.sin_pi, sub_zero]
  field_simp [hq]
  ring

/-- Time-domain recovery `(eq27)` (`L443–445`) via Lerch's uniqueness theorem: for any functions
`u, ux` continuous in `t > 0` with `s₀`-exponential Laplace integrability whose
`realLaplaceTransform` matches `woodLaplaceSol` and `woodLaplaceSolDeriv` for all `p ≥ p₀`
(`p₀ > 0`), the Hopf–Cole Laplace ratio `-2 a^2 * ux(x, t) / u(x, t)` equals Wood's solution
`(eq31)` for all `t > 0`. -/
theorem hopfColeLaplaceRatio_eq_woodBurgersSol_of_realLaplaceTransform_eq
    {a σ u₀ x s₀ p₀ : ℝ} (ha : a ≠ 0) (hu₀ : u₀ ≠ 0) (hσ : 1 < σ) (hp₀ : 0 < p₀)
    {u ux : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun t ↦ u x t) (Set.Ioi 0))
    (hux_cont : ContinuousOn (fun t ↦ ux x t) (Set.Ioi 0))
    (hu_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * u x t) (Set.Ioi 0))
    (hux_int : IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * ux x t) (Set.Ioi 0))
    (hu_lap : ∀ p ≥ p₀, realLaplaceTransform (u x) p = woodLaplaceSol a σ u₀ x p)
    (hux_lap : ∀ p ≥ p₀, realLaplaceTransform (ux x) p = woodLaplaceSolDeriv a σ u₀ x p)
    {t : ℝ} (ht : 0 < t) :
    hopfColeLaplaceRatio a u ux x t = TauCeti.PDE.woodBurgersSol σ (a ^ 2) x t := by
  have hσ_ne : σ ≠ -1 := by linarith
  set q₀ := max p₀ (max s₀ 1)
  have hq₀_p : p₀ ≤ q₀ := le_max_left _ _
  have hq₀_s : s₀ ≤ q₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  have hq₀_pa : 0 < Real.pi ^ 2 * a ^ 2 + q₀ := by positivity
  have hw_cont : ContinuousOn (fun s ↦ woodHeatRescaledPotential a σ u₀ x s) (Set.Ioi 0) :=
    ((TauCeti.PDE.contDiff_woodHeatPotential σ (a ^ 2)).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn.const_mul _
  have hwx_cont : ContinuousOn
      (fun s ↦ deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y s) x) (Set.Ioi 0) := by
    have heq : (fun s ↦ deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y s) x) =
        fun s ↦ -(u₀ / (1 + σ)) * Real.pi * Real.exp (-a ^ 2 * Real.pi ^ 2 * s) *
          Real.sin (Real.pi * x) :=
      funext fun s ↦ deriv_woodHeatRescaledPotential_space a σ u₀ x s
    rw [heq]
    fun_prop
  have hw_int : IntegrableOn
      (fun s ↦ Real.exp (-(q₀ * s)) * woodHeatRescaledPotential a σ u₀ x s) (Set.Ioi 0) := by
    have heq : (fun s ↦ Real.exp (-(q₀ * s)) * woodHeatRescaledPotential a σ u₀ x s) =
        fun s ↦ (u₀ / (1 + σ) * σ) * Real.exp (-q₀ * s) +
          (u₀ / (1 + σ) * Real.cos (Real.pi * x)) *
            Real.exp (-(Real.pi ^ 2 * a ^ 2 + q₀) * s) := by
      ext s
      rw [woodHeatRescaledPotential_apply, TauCeti.PDE.woodHeatPotential_apply,
        show -(q₀ * s) = -q₀ * s by ring,
        show Real.exp (-q₀ * s) *
          ((u₀ / (1 + σ)) * (σ + Real.exp (-a ^ 2 * Real.pi ^ 2 * s) * Real.cos (Real.pi * x))) =
          (u₀ / (1 + σ) * σ) * Real.exp (-q₀ * s) +
          (u₀ / (1 + σ) * Real.cos (Real.pi * x)) *
            (Real.exp (-q₀ * s) * Real.exp (-a ^ 2 * Real.pi ^ 2 * s)) by ring,
        ← Real.exp_add,
        show -q₀ * s + -a ^ 2 * Real.pi ^ 2 * s = -(Real.pi ^ 2 * a ^ 2 + q₀) * s by ring]
    rw [heq]
    exact ((integrableOn_exp_neg_mul_pos hq₀_pos).const_mul _).add
      ((integrableOn_exp_neg_mul_pos hq₀_pa).const_mul _)
  have hwx_int : IntegrableOn (fun s ↦ Real.exp (-(q₀ * s)) *
      deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y s) x) (Set.Ioi 0) := by
    have heq : (fun s ↦ Real.exp (-(q₀ * s)) *
          deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y s) x) =
        fun s ↦ (-(u₀ / (1 + σ)) * Real.pi * Real.sin (Real.pi * x)) *
          Real.exp (-(Real.pi ^ 2 * a ^ 2 + q₀) * s) := by
      ext s
      rw [deriv_woodHeatRescaledPotential_space, show -(q₀ * s) = -q₀ * s by ring,
        show Real.exp (-q₀ * s) *
          (-(u₀ / (1 + σ)) * Real.pi * Real.exp (-a ^ 2 * Real.pi ^ 2 * s) *
            Real.sin (Real.pi * x)) =
          (-(u₀ / (1 + σ)) * Real.pi * Real.sin (Real.pi * x)) *
            (Real.exp (-q₀ * s) * Real.exp (-a ^ 2 * Real.pi ^ 2 * s)) by ring,
        ← Real.exp_add,
        show -q₀ * s + -a ^ 2 * Real.pi ^ 2 * s = -(Real.pi ^ 2 * a ^ 2 + q₀) * s by ring]
    rw [heq]
    exact (integrableOn_exp_neg_mul_pos hq₀_pa).const_mul _
  have hu_eq : u x t = woodHeatRescaledPotential a σ u₀ x t :=
    eq_of_laplace_eq_of_continuousOn hu_cont hw_cont
      (integrableOn_exp_neg_mul_of_le hu_int hq₀_s) hw_int (fun p hp ↦ by
        have hp_pos : 0 < p := lt_of_lt_of_le hq₀_pos hp
        have h1 := hu_lap p (hq₀_p.trans hp)
        have h2 := realLaplaceTransform_woodHeatRescaledPotential (a := a) (σ := σ) (u₀ := u₀)
          (x := x) hp_pos hσ_ne
        rw [realLaplaceTransform_def] at h1 h2
        have heq1 : (fun s ↦ Real.exp (-(p * s)) * u x s) =
            fun s ↦ Real.exp (-p * s) * u x s :=
          funext fun s ↦ by congr 2; ring
        have heq2 : (fun s ↦ Real.exp (-(p * s)) * woodHeatRescaledPotential a σ u₀ x s) =
            fun s ↦ Real.exp (-p * s) * woodHeatRescaledPotential a σ u₀ x s :=
          funext fun s ↦ by congr 2; ring
        rw [heq1, heq2, h1, h2]) ht
  have hux_eq : ux x t = deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y t) x :=
    eq_of_laplace_eq_of_continuousOn hux_cont hwx_cont
      (integrableOn_exp_neg_mul_of_le hux_int hq₀_s) hwx_int (fun p hp ↦ by
        have hp_pos : 0 < p := lt_of_lt_of_le hq₀_pos hp
        have h1 := hux_lap p (hq₀_p.trans hp)
        have h2 := realLaplaceTransform_deriv_woodHeatRescaledPotential (a := a) (σ := σ)
          (u₀ := u₀) (x := x) hp_pos hσ_ne
        rw [realLaplaceTransform_def] at h1 h2
        have heq1 : (fun s ↦ Real.exp (-(p * s)) * ux x s) =
            fun s ↦ Real.exp (-p * s) * ux x s :=
          funext fun s ↦ by congr 2; ring
        have heq2 : (fun s ↦ Real.exp (-(p * s)) *
              deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y s) x) =
            fun s ↦ Real.exp (-p * s) *
              deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y s) x :=
          funext fun s ↦ by congr 2; ring
        rw [heq1, heq2, h1, h2]) ht
  rw [hopfColeLaplaceRatio_apply, hu_eq, hux_eq]
  have hch := coleHopfTransform_woodHeatRescaledPotential (a := a) hu₀ hσ_ne x t
  rw [TauCeti.PDE.coleHopfTransform_apply] at hch
  rw [← hch]

/-- Non-vacuous end-to-end instantiation of Wood's solution `(eq31)` through the operational
Laplace pipeline: for any `a ≠ 0`, `u₀ ≠ 0`, `1 < σ`, `x : ℝ`, and `t > 0`,
`woodHeatRescaledPotential a σ u₀` and its spatial derivative jointly satisfy all hypotheses of
`hopfColeLaplaceRatio_eq_woodBurgersSol_of_realLaplaceTransform_eq`. -/
theorem hopfColeLaplaceRatio_woodHeatRescaledPotential_eq_woodBurgersSol
    {a σ u₀ x t : ℝ} (ha : a ≠ 0) (hu₀ : u₀ ≠ 0) (hσ : 1 < σ) (ht : 0 < t) :
    hopfColeLaplaceRatio a (woodHeatRescaledPotential a σ u₀)
      (fun y s ↦ deriv (fun z ↦ woodHeatRescaledPotential a σ u₀ z s) y) x t =
      TauCeti.PDE.woodBurgersSol σ (a ^ 2) x t := by
  have hσ_ne : σ ≠ -1 := by linarith
  have hpa : 0 < Real.pi ^ 2 * a ^ 2 + 1 := by positivity
  have hu_cont : ContinuousOn (fun s ↦ woodHeatRescaledPotential a σ u₀ x s) (Set.Ioi 0) :=
    ((TauCeti.PDE.contDiff_woodHeatPotential σ (a ^ 2)).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn.const_mul _
  have hux_cont : ContinuousOn
      (fun s ↦ deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y s) x) (Set.Ioi 0) := by
    have heq : (fun s ↦ deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y s) x) =
        fun s ↦ -(u₀ / (1 + σ)) * Real.pi * Real.exp (-a ^ 2 * Real.pi ^ 2 * s) *
          Real.sin (Real.pi * x) :=
      funext fun s ↦ deriv_woodHeatRescaledPotential_space a σ u₀ x s
    rw [heq]
    fun_prop
  have hu_int : IntegrableOn
      (fun s ↦ Real.exp (-(1 * s)) * woodHeatRescaledPotential a σ u₀ x s) (Set.Ioi 0) := by
    have heq : (fun s ↦ Real.exp (-(1 * s)) * woodHeatRescaledPotential a σ u₀ x s) =
        fun s ↦ (u₀ / (1 + σ) * σ) * Real.exp (-1 * s) +
          (u₀ / (1 + σ) * Real.cos (Real.pi * x)) *
            Real.exp (-(Real.pi ^ 2 * a ^ 2 + 1) * s) := by
      ext s
      rw [woodHeatRescaledPotential_apply, TauCeti.PDE.woodHeatPotential_apply,
        show -(1 * s) = -1 * s by ring,
        show Real.exp (-1 * s) *
          ((u₀ / (1 + σ)) * (σ + Real.exp (-a ^ 2 * Real.pi ^ 2 * s) * Real.cos (Real.pi * x))) =
          (u₀ / (1 + σ) * σ) * Real.exp (-1 * s) +
          (u₀ / (1 + σ) * Real.cos (Real.pi * x)) *
            (Real.exp (-1 * s) * Real.exp (-a ^ 2 * Real.pi ^ 2 * s)) by ring,
        ← Real.exp_add,
        show -1 * s + -a ^ 2 * Real.pi ^ 2 * s = -(Real.pi ^ 2 * a ^ 2 + 1) * s by ring]
    rw [heq]
    exact ((integrableOn_exp_neg_mul_pos one_pos).const_mul _).add
      ((integrableOn_exp_neg_mul_pos hpa).const_mul _)
  have hux_int : IntegrableOn (fun s ↦ Real.exp (-(1 * s)) *
      deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y s) x) (Set.Ioi 0) := by
    have heq : (fun s ↦ Real.exp (-(1 * s)) *
          deriv (fun y ↦ woodHeatRescaledPotential a σ u₀ y s) x) =
        fun s ↦ (-(u₀ / (1 + σ)) * Real.pi * Real.sin (Real.pi * x)) *
          Real.exp (-(Real.pi ^ 2 * a ^ 2 + 1) * s) := by
      ext s
      rw [deriv_woodHeatRescaledPotential_space, show -(1 * s) = -1 * s by ring,
        show Real.exp (-1 * s) *
          (-(u₀ / (1 + σ)) * Real.pi * Real.exp (-a ^ 2 * Real.pi ^ 2 * s) *
            Real.sin (Real.pi * x)) =
          (-(u₀ / (1 + σ)) * Real.pi * Real.sin (Real.pi * x)) *
            (Real.exp (-1 * s) * Real.exp (-a ^ 2 * Real.pi ^ 2 * s)) by ring,
        ← Real.exp_add,
        show -1 * s + -a ^ 2 * Real.pi ^ 2 * s = -(Real.pi ^ 2 * a ^ 2 + 1) * s by ring]
    rw [heq]
    exact (integrableOn_exp_neg_mul_pos hpa).const_mul _
  exact hopfColeLaplaceRatio_eq_woodBurgersSol_of_realLaplaceTransform_eq ha hu₀ hσ one_pos
    hu_cont hux_cont hu_int hux_int
    (fun p hp ↦ realLaplaceTransform_woodHeatRescaledPotential (lt_of_lt_of_le one_pos hp) hσ_ne)
    (fun p hp ↦ realLaplaceTransform_deriv_woodHeatRescaledPotential (lt_of_lt_of_le one_pos hp)
      hσ_ne) ht

end Papers.arxiv_2409_19240
