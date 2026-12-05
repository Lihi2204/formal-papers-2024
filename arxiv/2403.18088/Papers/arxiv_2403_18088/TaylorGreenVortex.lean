module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, Benjamin Sanderse,
   "Discretize first, filter next: learning divergence-consistent closure models for large-eddy
   simulation", arXiv:2403.18088, https://arxiv.org/abs/2403.18088, DOI:
   https://doi.org/10.1016/j.jcp.2024.113577. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2403_18088.ContinuousFilters
public import Papers.arxiv_2403_18088.ContinuousNavierStokes
public import Papers.arxiv_2403_18088.StaggeredGrid

import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Taylor–Green Vortex Continuous and Discrete Commutator Errors

Appendix F (`\label{sec:commutator}`) of Agdestein–Sanderse (`arXiv:2403.18088v2`) formalized
under standard Lean axioms.

## Main declarations

- Continuous vortex & Navier–Stokes solution: `tgVel2D`, `tgPress2D`, `contDiv_tgVel2D`,
  `contLaplacianVec_tgVel2D`, `contConvectiveDiv_tgVel2D`, `contGrad_tgPress2D`,
  `isContNavierStokesSolution_tgVel2D`.
- Filtering, stress $\tau$, commutator & Taylor bounds: `tgU0`, `tgV0`, `tgP0`,
  `topHatFilter_tgU0`, `topHatFilter_tgV0`, `topHatFilter_tgP0`, `tgTauXX`, `tgTauXY`, `tgTauYY`,
  `tgContCommutator`, `tgContCommutator_apply_zero`, `tgContCommutator_apply_one`,
  `abs_sinc_sub_taylor4_le`, `isBigO_tgContCommutator`.
- Discrete filter, convection & mismatch: `discTopHatTransfer`, `discTopHatBoxFilter`,
  `discTopHatBoxFilter_tgU0`, `discTopHatBoxFilter_tgV0`, `discTopHatBoxFilter_tgP0`,
  `tgDiscConvX`, `tgDiscConvY`, `tgDiscConvX_tgU0_tgV0`, `tgDiscConvY_tgU0_tgV0`,
  `isBigO_tgDiscConvX_sub_cont`, `tgGridVel`, `divOp_tgGridVel`, `uniform_convOp_tgGridVel_zero`,
  `uniform_convOp_tgGridVel_one`, `tgDiscCommutatorCoeff`, `tgDiscCommutator_x`,
  `tgDiscCommutator_y`, `exists_discrete_vs_continuous_commutator_ne`.

## Source correspondence

- `main.tex` (`arXiv:2403.18088v2`), Appendix F
  (`\label{sec:commutator}`, lines 3597–4175).

## Formalization notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2403_18088

open scoped BigOperators Topology

/-! ### Time-dependent 2D Taylor–Green vortex -/

/-- Time-dependent 2D Taylor–Green velocity field
$u(x, y, t) = (-\sin x \cos y, \cos x \sin y) e^{-2\nu t}$ on $\mathbb{R}^2$. -/
def tgVel2D (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sin (x 0) * Real.cos (x 1) * Real.exp (-2 * ν * t),
    Real.cos (x 0) * Real.sin (x 1) * Real.exp (-2 * ν * t)]
lemma tgVel2D_def (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : tgVel2D ν t x = WithLp.toLp 2
    ![-Real.sin (x 0) * Real.cos (x 1) * Real.exp (-2 * ν * t),
      Real.cos (x 0) * Real.sin (x 1) * Real.exp (-2 * ν * t)] := rfl
@[simp, grind =] lemma tgVel2D_apply_zero (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tgVel2D ν t x 0 = -Real.sin (x 0) * Real.cos (x 1) * Real.exp (-2 * ν * t) := rfl
@[simp, grind =] lemma tgVel2D_apply_one (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tgVel2D ν t x 1 = Real.cos (x 0) * Real.sin (x 1) * Real.exp (-2 * ν * t) := rfl

/-- Time-dependent 2D Taylor–Green pressure field
$p(x, y, t) = \frac{1}{4}(\cos(2x) + \cos(2y)) e^{-4\nu t}$ on $\mathbb{R}^2$. -/
def tgPress2D (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * (Real.cos (2 * x 0) + Real.cos (2 * x 1)) * Real.exp (-4 * ν * t)
lemma tgPress2D_def (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : tgPress2D ν t x =
    (1 / 4 : ℝ) * (Real.cos (2 * x 0) + Real.cos (2 * x 1)) * Real.exp (-4 * ν * t) := rfl

private abbrev proj2 (α : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) α
private lemma fin2_cases (α : Fin 2) : α = 0 ∨ α = 1 := by fin_cases α <;> simp
private lemma zero_ne_one_fin2 : (0 : Fin 2) ≠ 1 := by decide
private lemma one_ne_zero_fin2 : (1 : Fin 2) ≠ 0 := by decide
private lemma diffAt_cos2 (α : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (2 * z α)) x :=
  (Real.differentiable_cos.comp ((differentiable_const 2).mul (proj2 α).differentiable)) x
private lemma hasDerivAt_cos_mul (a r : ℝ) :
    HasDerivAt (fun t ↦ Real.cos (a * t)) (-a * Real.sin (a * r)) r := by
  simpa [mul_comm, neg_mul] using ((hasDerivAt_id r).const_mul a).cos
private lemma hasDerivAt_sin_mul (a r : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (a * t)) (a * Real.cos (a * r)) r := by
  simpa [mul_comm] using ((hasDerivAt_id r).const_mul a).sin
private lemma spatialPartial_comp_proj (α β : Fin 2) {f df : ℝ → ℝ}
    (hf : ∀ r, HasDerivAt f (df r) r) (y : EuclideanSpace ℝ (Fin 2)) :
    spatialPartial α (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (z β)) y =
      if α = β then df (y β) else 0 := by
  have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (z β))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (df (y β))).comp (proj2 β)) y :=
    (hf (y β)).hasFDerivAt.comp y (proj2 β).hasFDerivAt
  rw [spatialPartial_def, hfd.fderiv]; simp [proj2, PiLp.single_apply, eq_comm]
private lemma spatialPartial_prod2 (α : Fin 2) (c : ℝ) {f df g dg : ℝ → ℝ}
    (hf : ∀ r, HasDerivAt f (df r) r) (hg : ∀ r, HasDerivAt g (dg r) r)
    (y : EuclideanSpace ℝ (Fin 2)) :
    spatialPartial α (fun z : EuclideanSpace ℝ (Fin 2) ↦ c * (f (z 0) * g (z 1))) y =
      if α = 0 then c * (df (y 0) * g (y 1)) else c * (f (y 0) * dg (y 1)) := by
  have hd0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (z 0)) y :=
    (hf (y 0)).differentiableAt.comp y (proj2 0).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z 1)) y :=
    (hg (y 1)).differentiableAt.comp y (proj2 1).differentiableAt
  rw [spatialPartial_const_mul, spatialPartial_mul α hd0 hd1, spatialPartial_comp_proj α 0 hf,
    spatialPartial_comp_proj α 1 hg]
  rcases fin2_cases α with rfl | rfl <;>
    simp only [ite_true, ite_false, zero_ne_one_fin2, one_ne_zero_fin2] <;> ring
private lemma spatialPartial_tgVel2D (α β : Fin 2) (ν t : ℝ) :
    spatialPartial β (fun z : EuclideanSpace ℝ (Fin 2) ↦ tgVel2D ν t z α) =
      if α = 0 then if β = 0
        then fun z ↦ (-Real.exp (-2 * ν * t)) * (Real.cos (z 0) * Real.cos (z 1))
        else fun z ↦ Real.exp (-2 * ν * t) * (Real.sin (z 0) * Real.sin (z 1))
      else if β = 0
        then fun z ↦ (-Real.exp (-2 * ν * t)) * (Real.sin (z 0) * Real.sin (z 1))
        else fun z ↦ Real.exp (-2 * ν * t) * (Real.cos (z 0) * Real.cos (z 1)) := by
  ext z; rcases fin2_cases α with rfl | rfl
  · rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ tgVel2D ν t w 0) = fun w ↦
        (-Real.exp (-2 * ν * t)) * (Real.sin (w 0) * Real.cos (w 1)) by ext w; simp; ring,
      spatialPartial_prod2 β _ Real.hasDerivAt_sin Real.hasDerivAt_cos z]
    rcases fin2_cases β with rfl | rfl <;> simp
  · rw [show (fun w : EuclideanSpace ℝ (Fin 2) ↦ tgVel2D ν t w 1) = fun w ↦
        Real.exp (-2 * ν * t) * (Real.cos (w 0) * Real.sin (w 1)) by ext w; simp; ring,
      spatialPartial_prod2 β _ Real.hasDerivAt_cos Real.hasDerivAt_sin z]
    rcases fin2_cases β with rfl | rfl <;> simp
private lemma diffAt_tgVel2D_coord (ν t : ℝ) (α : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ tgVel2D ν t z α) y := by
  have hs (β : Fin 2) := (Real.differentiable_sin.comp (proj2 β).differentiable) y
  have hc (β : Fin 2) := (Real.differentiable_cos.comp (proj2 β).differentiable) y
  rcases fin2_cases α with rfl | rfl
  · exact ((hs 0).neg.mul (hc 1)).mul_const _
  · exact ((hc 0).mul (hs 1)).mul_const _

/-- The 2D Taylor–Green velocity field is everywhere divergence-free. -/
theorem contDiv_tgVel2D (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    contDiv (tgVel2D ν t) x = 0 := by
  rw [contDiv_def, Fin.sum_univ_two]; change spatialPartial 0 _ x + spatialPartial 1 _ x = 0
  rw [spatialPartial_tgVel2D, spatialPartial_tgVel2D]; simp

/-- Vector Laplacian of the 2D Taylor–Green velocity field: $\nabla^2 u = -2 u$. -/
theorem contLaplacianVec_tgVel2D (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    contLaplacianVec (tgVel2D ν t) x α = -2 * tgVel2D ν t x α := by
  rw [contLaplacianVec_apply, Fin.sum_univ_two, spatialPartial_tgVel2D α 0,
    spatialPartial_tgVel2D α 1]
  rcases fin2_cases α with rfl | rfl <;> simp only [ite_true, one_ne_zero_fin2, ite_false]
  · rw [spatialPartial_prod2 0 _ Real.hasDerivAt_cos Real.hasDerivAt_cos x,
      spatialPartial_prod2 1 _ Real.hasDerivAt_sin Real.hasDerivAt_sin x]; simp; ring
  · rw [spatialPartial_prod2 0 _ Real.hasDerivAt_sin Real.hasDerivAt_sin x,
      spatialPartial_prod2 1 _ Real.hasDerivAt_cos Real.hasDerivAt_cos x]; simp; ring

/-- Convective divergence of the 2D Taylor–Green velocity field:
$(\nabla \cdot (u u^\mathsf{T}))^\alpha = \frac{1}{2} \sin(2 x_\alpha) e^{-4\nu t}$. -/
theorem contConvectiveDiv_tgVel2D (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    contConvectiveDiv (tgVel2D ν t) x α =
      (1 / 2 : ℝ) * Real.sin (2 * x α) * Real.exp (-4 * ν * t) := by
  rw [contConvectiveDiv_apply, Fin.sum_univ_two]
  have hd0 := diffAt_tgVel2D_coord ν t 0 x; have hd1 := diffAt_tgVel2D_coord ν t 1 x
  have hexp : Real.exp (-2 * ν * t) * Real.exp (-2 * ν * t) = Real.exp (-4 * ν * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hp (a b : Fin 2) := congrFun (spatialPartial_tgVel2D a b ν t) x
  rcases fin2_cases α with rfl | rfl
  · rw [spatialPartial_mul 0 hd0 hd0, spatialPartial_mul 1 hd0 hd1, hp 0 0, hp 0 1, hp 1 1]
    simp only [ite_true, ite_false, one_ne_zero_fin2, tgVel2D_apply_zero, tgVel2D_apply_one,
      Real.sin_two_mul]; rw [← hexp]; ring_nf; rw [Real.sin_sq]; ring
  · rw [spatialPartial_mul 0 hd1 hd0, spatialPartial_mul 1 hd1 hd1, hp 0 0, hp 1 0, hp 1 1]
    simp only [ite_true, ite_false, one_ne_zero_fin2, tgVel2D_apply_zero, tgVel2D_apply_one,
      Real.sin_two_mul]; rw [← hexp]; ring_nf; rw [Real.sin_sq]; ring

/-- Spatial pressure gradient of the 2D Taylor–Green pressure field:
$(\nabla p)^\alpha = -\frac{1}{2} \sin(2 x_\alpha) e^{-4\nu t}$. -/
theorem contGrad_tgPress2D (ν t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    contGrad (tgPress2D ν t) x α = -(1 / 2 : ℝ) * Real.sin (2 * x α) * Real.exp (-4 * ν * t) := by
  have hp : tgPress2D ν t = fun z ↦ ((1 / 4 : ℝ) * Real.exp (-4 * ν * t)) *
      (Real.cos (2 * z 0) + Real.cos (2 * z 1)) := by ext z; simp [tgPress2D]; ring
  rw [contGrad_apply, hp, spatialPartial_const_mul, spatialPartial_add α (diffAt_cos2 0 x)
    (diffAt_cos2 1 x), spatialPartial_comp_proj α 0 (hasDerivAt_cos_mul 2),
    spatialPartial_comp_proj α 1 (hasDerivAt_cos_mul 2)]
  rcases fin2_cases α with rfl | rfl <;> simp <;> ring

/-- The time-dependent 2D Taylor–Green vortex `(tgVel2D ν, tgPress2D ν)` solves the unforced
continuous incompressible Navier–Stokes equations for every kinematic viscosity `ν : ℝ`. -/
theorem isContNavierStokesSolution_tgVel2D (ν : ℝ) :
    IsContNavierStokesSolution ν 0 (tgVel2D ν) (tgPress2D ν) := by
  refine ⟨fun x ↦ ?_, fun t ↦ ?_, fun t x ↦ (((diffAt_cos2 0 x).add (diffAt_cos2 1 x)).const_mul
      (1 / 4 : ℝ)).mul_const _, fun t x ↦ contDiv_tgVel2D ν t x, fun t x α ↦ ?_⟩
  · rw [show (fun t : ℝ ↦ tgVel2D ν t x) = fun t ↦ Real.exp (-2 * ν * t) • tgVel2D ν 0 x by
      ext t i; fin_cases i <;> simp [tgVel2D] <;> ring]
    exact (differentiable_id.const_mul (-2 * ν)).exp.smul_const _
  · rw [show tgVel2D ν t = fun x ↦ (-Real.sin (proj2 0 x) * Real.cos (proj2 1 x) *
        Real.exp (-2 * ν * t)) • EuclideanSpace.single (0 : Fin 2) 1 + (Real.cos (proj2 0 x) *
        Real.sin (proj2 1 x) * Real.exp (-2 * ν * t)) • EuclideanSpace.single (1 : Fin 2) 1 by
        ext x i; fin_cases i <;> simp [proj2]]; fun_prop
  · have hdt : deriv (fun s : ℝ ↦ tgVel2D ν s x α) t = -2 * ν * tgVel2D ν t x α := by
      rw [show (fun s : ℝ ↦ tgVel2D ν s x α) = fun s ↦ tgVel2D ν 0 x α * Real.exp (-2 * ν * s) by
          ext s; fin_cases α <;> simp [tgVel2D],
        (((hasDerivAt_id' t).const_mul (-2 * ν)).exp.const_mul (tgVel2D ν 0 x α)).deriv]
      fin_cases α <;> simp [tgVel2D] <;> ring
    rw [hdt, contConvectiveDiv_tgVel2D, contGrad_tgPress2D, contLaplacianVec_tgVel2D]
    change -2 * ν * tgVel2D ν t x α + _ = -_ + ν * (-2 * tgVel2D ν t x α) + 0; ring

/-! ### Stationary ($t = 0$) top-hat filtering and sub-filter stress tensor -/

/-- Stationary ($t = 0$) Taylor–Green $x$-velocity $u(x, y) = -\sin x \cos y$. -/
def tgU0 (x : Fin 2 → ℝ) : ℝ := -Real.sin (x 0) * Real.cos (x 1)
lemma tgU0_def (x : Fin 2 → ℝ) : tgU0 x = -Real.sin (x 0) * Real.cos (x 1) := rfl
/-- Stationary ($t = 0$) Taylor–Green $y$-velocity $v(x, y) = \cos x \sin y$. -/
def tgV0 (x : Fin 2 → ℝ) : ℝ := Real.cos (x 0) * Real.sin (x 1)
lemma tgV0_def (x : Fin 2 → ℝ) : tgV0 x = Real.cos (x 0) * Real.sin (x 1) := rfl
/-- Stationary ($t = 0$) Taylor–Green pressure $p(x, y) = \frac{1}{4}(\cos(2x) + \cos(2y))$. -/
def tgP0 (x : Fin 2 → ℝ) : ℝ := (Real.cos (2 * x 0) + Real.cos (2 * x 1)) / 4
lemma tgP0_def (x : Fin 2 → ℝ) : tgP0 x = (Real.cos (2 * x 0) + Real.cos (2 * x 1)) / 4 := rfl
/-- Identification of `tgVel2D ν 0 x 0` with `tgU0`. -/
theorem tgVel2D_zero_apply_zero (ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tgVel2D ν 0 x 0 = tgU0 x.ofLp := by simp [tgU0]
/-- Identification of `tgVel2D ν 0 x 1` with `tgV0`. -/
theorem tgVel2D_zero_apply_one (ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tgVel2D ν 0 x 1 = tgV0 x.ofLp := by simp [tgV0]
/-- Identification of `tgPress2D ν 0 x` with `tgP0`. -/
theorem tgPress2D_zero (ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tgPress2D ν 0 x = tgP0 x.ofLp := by simp [tgPress2D, tgP0]; ring

/-- Continuous top-hat filtering of `tgU0` (`0 < Δ`): $\bar{u} = \mathrm{sinc}^2(\Delta/2) u$. -/
theorem topHatFilter_tgU0 {Δ : ℝ} (hΔ : 0 < Δ) (x : Fin 2 → ℝ) :
    topHatFilter 2 Δ tgU0 x = Real.sinc (Δ / 2) ^ 2 * tgU0 x := topHatFilter_taylorGreen_u hΔ x

/-- Continuous top-hat filtering of `tgV0` (`0 < Δ`): $\bar{v} = \mathrm{sinc}^2(\Delta/2) v$. -/
theorem topHatFilter_tgV0 {Δ : ℝ} (hΔ : 0 < Δ) (x : Fin 2 → ℝ) :
    topHatFilter 2 Δ tgV0 x = Real.sinc (Δ / 2) ^ 2 * tgV0 x := by
  let φ : Fin 2 → ℝ → ℝ := ![fun t ↦ Real.cos (1 * t), fun t ↦ Real.sin (1 * t)]
  rw [show tgV0 = fun z ↦ ∏ α : Fin 2, φ α (z α) by
      ext z; simp [Fin.prod_univ_two, φ, tgV0], topHatFilter_prod hΔ, Fin.prod_univ_two]
  simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [topHat1D_cos_mul hΔ 1, topHat1D_sin_mul hΔ 1]; simp; ring

/-- Continuous top-hat filtering of `tgP0` (`0 < Δ`): $\bar{p} = \mathrm{sinc}(\Delta) p$. -/
theorem topHatFilter_tgP0 {Δ : ℝ} (hΔ : 0 < Δ) (x : Fin 2 → ℝ) :
    topHatFilter 2 Δ tgP0 x = Real.sinc Δ * tgP0 x := topHatFilter_taylorGreen_p hΔ x

private lemma sin_sq_eq (t : ℝ) : Real.sin t ^ 2 = (1 - Real.cos (2 * t)) / 2 := by
  rw [Real.sin_sq_eq_half_sub]; ring
private lemma cos_sq_eq (t : ℝ) : Real.cos t ^ 2 = (1 + Real.cos (2 * t)) / 2 := by
  rw [Real.cos_sq', Real.sin_sq_eq_half_sub]; ring
private lemma tgU0_sq_eq (z : Fin 2 → ℝ) : tgU0 z * tgU0 z =
    (1 / 4 : ℝ) * ((1 + (-1 : ℝ) * Real.cos (2 * z 0)) * (1 + (1 : ℝ) * Real.cos (2 * z 1))) := by
  rw [show tgU0 z * tgU0 z = Real.sin (z 0) ^ 2 * Real.cos (z 1) ^ 2 by simp [tgU0]; ring,
    sin_sq_eq, cos_sq_eq]; ring
private lemma tgV0_sq_eq (z : Fin 2 → ℝ) : tgV0 z * tgV0 z =
    (1 / 4 : ℝ) * ((1 + (1 : ℝ) * Real.cos (2 * z 0)) * (1 + (-1 : ℝ) * Real.cos (2 * z 1))) := by
  rw [show tgV0 z * tgV0 z = Real.cos (z 0) ^ 2 * Real.sin (z 1) ^ 2 by simp [tgV0]; ring,
    cos_sq_eq, sin_sq_eq]; ring

/-- Closed form for $\bar{u}\bar{u}$ (`0 < Δ`). -/
theorem topHatFilter_tgU0_mul_self {Δ : ℝ} (hΔ : 0 < Δ) (x : Fin 2 → ℝ) :
    topHatFilter 2 Δ tgU0 x * topHatFilter 2 Δ tgU0 x = (1 / 4 : ℝ) * Real.sinc (Δ / 2) ^ 4 *
      (1 - Real.cos (2 * x 0) + Real.cos (2 * x 1) - Real.cos (2 * x 0) * Real.cos (2 * x 1))
      := by rw [topHatFilter_tgU0 hΔ, mul_mul_mul_comm, ← pow_add, tgU0_sq_eq]; ring
/-- Closed form for $\bar{v}\bar{v}$ (`0 < Δ`). -/
theorem topHatFilter_tgV0_mul_self {Δ : ℝ} (hΔ : 0 < Δ) (x : Fin 2 → ℝ) :
    topHatFilter 2 Δ tgV0 x * topHatFilter 2 Δ tgV0 x = (1 / 4 : ℝ) * Real.sinc (Δ / 2) ^ 4 *
      (1 + Real.cos (2 * x 0) - Real.cos (2 * x 1) - Real.cos (2 * x 0) * Real.cos (2 * x 1))
      := by rw [topHatFilter_tgV0 hΔ, mul_mul_mul_comm, ← pow_add, tgV0_sq_eq]; ring
/-- Closed form for $\bar{u}\bar{v}$ (`0 < Δ`). -/
theorem topHatFilter_tgU0_mul_tgV0 {Δ : ℝ} (hΔ : 0 < Δ) (x : Fin 2 → ℝ) :
    topHatFilter 2 Δ tgU0 x * topHatFilter 2 Δ tgV0 x =
      -(1 / 4 : ℝ) * Real.sinc (Δ / 2) ^ 4 * Real.sin (2 * x 0) * Real.sin (2 * x 1) := by
  rw [topHatFilter_tgU0 hΔ, topHatFilter_tgV0 hΔ]; simp only [tgU0, tgV0, Real.sin_two_mul]; ring

private lemma topHat1D_one_add_mul_cos2 {Δ : ℝ} (hΔ : 0 < Δ) (s t : ℝ) :
    topHat1D Δ (fun y ↦ 1 + s * Real.cos (2 * y)) t = 1 + s * Real.sinc Δ * Real.cos (2 * t) := by
  have hi : IntervalIntegrable (fun y : ℝ ↦ s * Real.cos (2 * (t - y))) MeasureTheory.volume
      (-Δ / 2) (Δ / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [show topHat1D Δ (fun y ↦ 1 + s * Real.cos (2 * y)) t = topHat1D Δ (fun _ ↦ 1) t +
      s * topHat1D Δ (fun y ↦ Real.cos (2 * y)) t by
    simp only [topHat1D_def, intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _) hi, intervalIntegral.integral_const_mul]; ring,
    topHat1D_const hΔ, topHat1D_cos_mul hΔ 2, show 2 * Δ / 2 = Δ by ring]; ring

private lemma topHatFilter_one_add_cos2 {Δ : ℝ} (hΔ : 0 < Δ) (a b : ℝ) (x : Fin 2 → ℝ) :
    topHatFilter 2 Δ (fun z ↦ (1 / 4 : ℝ) *
        ((1 + a * Real.cos (2 * z 0)) * (1 + b * Real.cos (2 * z 1)))) x =
      (1 / 4 : ℝ) * (1 + a * Real.sinc Δ * Real.cos (2 * x 0)) *
        (1 + b * Real.sinc Δ * Real.cos (2 * x 1)) := by
  let φ := ![fun t ↦ 1 + a * Real.cos (2 * t), fun t ↦ 1 + b * Real.cos (2 * t)]
  rw [show (fun z : Fin 2 → ℝ ↦ (1 / 4 : ℝ) * ((1 + a * Real.cos (2 * z 0)) *
      (1 + b * Real.cos (2 * z 1)))) = fun z ↦ (1 / 4 : ℝ) * ∏ α : Fin 2, φ α (z α) by
      ext z; rw [Fin.prod_univ_two]; rfl,
    topHatFilter_const_mul, topHatFilter_prod hΔ, Fin.prod_univ_two]
  simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, topHat1D_one_add_mul_cos2 hΔ]; ring

/-- Closed form for $\overline{u u}$ (`0 < Δ`). -/
theorem topHatFilter_tgU0_sq {Δ : ℝ} (hΔ : 0 < Δ) (x : Fin 2 → ℝ) :
    topHatFilter 2 Δ (fun z ↦ tgU0 z * tgU0 z) x = (1 / 4 : ℝ) * (1 - Real.sinc Δ *
      (Real.cos (2 * x 0) - Real.cos (2 * x 1)) - Real.sinc Δ ^ 2 * Real.cos (2 * x 0) *
      Real.cos (2 * x 1)) := by
  rw [show (fun z ↦ tgU0 z * tgU0 z) = _ from funext tgU0_sq_eq,
    topHatFilter_one_add_cos2 hΔ]; ring
/-- Closed form for $\overline{v v}$ (`0 < Δ`). -/
theorem topHatFilter_tgV0_sq {Δ : ℝ} (hΔ : 0 < Δ) (x : Fin 2 → ℝ) :
    topHatFilter 2 Δ (fun z ↦ tgV0 z * tgV0 z) x = (1 / 4 : ℝ) * (1 + Real.sinc Δ *
      (Real.cos (2 * x 0) - Real.cos (2 * x 1)) - Real.sinc Δ ^ 2 * Real.cos (2 * x 0) *
      Real.cos (2 * x 1)) := by
  rw [show (fun z ↦ tgV0 z * tgV0 z) = _ from funext tgV0_sq_eq,
    topHatFilter_one_add_cos2 hΔ]; ring
/-- Closed form for $\overline{u v}$ (`0 < Δ`). -/
theorem topHatFilter_tgU0_tgV0 {Δ : ℝ} (hΔ : 0 < Δ) (x : Fin 2 → ℝ) :
    topHatFilter 2 Δ (fun z ↦ tgU0 z * tgV0 z) x =
      -(1 / 4 : ℝ) * Real.sinc Δ ^ 2 * Real.sin (2 * x 0) * Real.sin (2 * x 1) := by
  let φ := ![fun t ↦ Real.sin (2 * t), fun t ↦ Real.sin (2 * t)]
  rw [show (fun z : Fin 2 → ℝ ↦ tgU0 z * tgV0 z) = fun z ↦ -(1 / 4 : ℝ) * ∏ α : Fin 2,
      φ α (z α) by ext z; rw [Fin.prod_univ_two]; simp [tgU0, tgV0, φ, Real.sin_two_mul]; ring,
    topHatFilter_const_mul, topHatFilter_prod hΔ, Fin.prod_univ_two]
  simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, topHat1D_sin_mul hΔ 2,
    show 2 * Δ / 2 = Δ by ring]; ring

/-- Sub-filter stress component $\tau_{xx} = \overline{u u} - \bar{u}\bar{u}$. -/
def tgTauXX (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  topHatFilter 2 Δ (fun z ↦ tgU0 z * tgU0 z) x.ofLp -
    topHatFilter 2 Δ tgU0 x.ofLp * topHatFilter 2 Δ tgU0 x.ofLp
lemma tgTauXX_def (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : tgTauXX Δ x =
    topHatFilter 2 Δ (fun z ↦ tgU0 z * tgU0 z) x.ofLp -
      topHatFilter 2 Δ tgU0 x.ofLp * topHatFilter 2 Δ tgU0 x.ofLp := rfl
/-- Sub-filter stress component $\tau_{xy} = \overline{u v} - \bar{u}\bar{v}$. -/
def tgTauXY (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  topHatFilter 2 Δ (fun z ↦ tgU0 z * tgV0 z) x.ofLp -
    topHatFilter 2 Δ tgU0 x.ofLp * topHatFilter 2 Δ tgV0 x.ofLp
lemma tgTauXY_def (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : tgTauXY Δ x =
    topHatFilter 2 Δ (fun z ↦ tgU0 z * tgV0 z) x.ofLp -
      topHatFilter 2 Δ tgU0 x.ofLp * topHatFilter 2 Δ tgV0 x.ofLp := rfl
/-- Sub-filter stress component $\tau_{yy} = \overline{v v} - \bar{v}\bar{v}$. -/
def tgTauYY (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  topHatFilter 2 Δ (fun z ↦ tgV0 z * tgV0 z) x.ofLp -
    topHatFilter 2 Δ tgV0 x.ofLp * topHatFilter 2 Δ tgV0 x.ofLp
lemma tgTauYY_def (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : tgTauYY Δ x =
    topHatFilter 2 Δ (fun z ↦ tgV0 z * tgV0 z) x.ofLp -
      topHatFilter 2 Δ tgV0 x.ofLp * topHatFilter 2 Δ tgV0 x.ofLp := rfl

/-- Closed-form trigonometric expression for $\tau_{xx}$ (`0 < Δ`). -/
theorem tgTauXX_eq {Δ : ℝ} (hΔ : 0 < Δ) (x : EuclideanSpace ℝ (Fin 2)) :
    tgTauXX Δ x = (1 / 4 : ℝ) * (1 - Real.sinc (Δ / 2) ^ 4 +
      (Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ) * (Real.cos (2 * x 0) - Real.cos (2 * x 1)) +
      (Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ ^ 2) * Real.cos (2 * x 0) * Real.cos (2 * x 1)) := by
  rw [tgTauXX, topHatFilter_tgU0_sq hΔ, topHatFilter_tgU0_mul_self hΔ]; ring
/-- Closed-form trigonometric expression for $\tau_{yy}$ (`0 < Δ`). -/
theorem tgTauYY_eq {Δ : ℝ} (hΔ : 0 < Δ) (x : EuclideanSpace ℝ (Fin 2)) :
    tgTauYY Δ x = (1 / 4 : ℝ) * (1 - Real.sinc (Δ / 2) ^ 4 -
      (Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ) * (Real.cos (2 * x 0) - Real.cos (2 * x 1)) +
      (Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ ^ 2) * Real.cos (2 * x 0) * Real.cos (2 * x 1)) := by
  rw [tgTauYY, topHatFilter_tgV0_sq hΔ, topHatFilter_tgV0_mul_self hΔ]; ring
/-- Closed-form trigonometric expression for $\tau_{xy}$ (`0 < Δ`). -/
theorem tgTauXY_eq {Δ : ℝ} (hΔ : 0 < Δ) (x : EuclideanSpace ℝ (Fin 2)) :
    tgTauXY Δ x = (1 / 4 : ℝ) * (Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ ^ 2) *
      Real.sin (2 * x 0) * Real.sin (2 * x 1) := by
  rw [tgTauXY, topHatFilter_tgU0_tgV0 hΔ, topHatFilter_tgU0_mul_tgV0 hΔ]; ring

/-- Continuous convective commutator error $c = \nabla \cdot \tau$. -/
def tgContCommutator (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![spatialPartial 0 (tgTauXX Δ) x + spatialPartial 1 (tgTauXY Δ) x,
    spatialPartial 0 (tgTauXY Δ) x + spatialPartial 1 (tgTauYY Δ) x]
lemma tgContCommutator_def (Δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : tgContCommutator Δ x =
    WithLp.toLp 2 ![spatialPartial 0 (tgTauXX Δ) x + spatialPartial 1 (tgTauXY Δ) x,
      spatialPartial 0 (tgTauXY Δ) x + spatialPartial 1 (tgTauYY Δ) x] := rfl

private lemma spatialPartial_tgTauXY {Δ : ℝ} (hΔ : 0 < Δ) (α : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialPartial α (tgTauXY Δ) x =
      if α = 0 then (1 / 2 : ℝ) * (Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ ^ 2) *
        Real.cos (2 * x 0) * Real.sin (2 * x 1)
      else (1 / 2 : ℝ) * (Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ ^ 2) *
        Real.sin (2 * x 0) * Real.cos (2 * x 1) := by
  rw [show tgTauXY Δ = fun z : EuclideanSpace ℝ (Fin 2) ↦ ((1 / 4 : ℝ) * (Real.sinc (Δ / 2) ^ 4 -
      Real.sinc Δ ^ 2)) * (Real.sin (2 * z 0) * Real.sin (2 * z 1)) by
      ext z; rw [tgTauXY_eq hΔ z]; ring,
    spatialPartial_prod2 α _ (hasDerivAt_sin_mul 2) (hasDerivAt_sin_mul 2) x]
  rcases fin2_cases α with rfl | rfl <;> simp <;> ring

private lemma spatialPartial_tau_diag (c₀ c₁ c₂ : ℝ) (τ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hτ : τ = fun z ↦ c₀ + (c₁ * Real.cos (2 * z 0) - c₁ * Real.cos (2 * z 1)) +
      c₂ * (Real.cos (2 * z 0) * Real.cos (2 * z 1)))
    (α : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialPartial α τ x = if α = 0
      then -2 * c₁ * Real.sin (2 * x 0) - 2 * c₂ * Real.sin (2 * x 0) * Real.cos (2 * x 1)
      else 2 * c₁ * Real.sin (2 * x 1) - 2 * c₂ * Real.cos (2 * x 0) * Real.sin (2 * x 1) := by
  have hd (β : Fin 2) : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      c₁ * Real.cos (2 * z β)) x := (diffAt_cos2 β x).const_mul c₁
  have hda : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      c₁ * Real.cos (2 * z 0) - c₁ * Real.cos (2 * z 1)) x := (hd 0).sub (hd 1)
  have hdca : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      c₀ + (c₁ * Real.cos (2 * z 0) - c₁ * Real.cos (2 * z 1))) x :=
    (differentiableAt_const c₀).add hda
  have hdb : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ c₂ *
      (Real.cos (2 * z 0) * Real.cos (2 * z 1))) x :=
    ((diffAt_cos2 0 x).mul (diffAt_cos2 1 x)).const_mul c₂
  rw [hτ, spatialPartial_add α hdca hdb, spatialPartial_add α (differentiableAt_const c₀) hda,
    spatialPartial_const, zero_add, spatialPartial_sub α (hd 0) (hd 1), spatialPartial_const_mul,
    spatialPartial_const_mul, spatialPartial_comp_proj α 0 (hasDerivAt_cos_mul 2),
    spatialPartial_comp_proj α 1 (hasDerivAt_cos_mul 2),
    spatialPartial_prod2 α _ (hasDerivAt_cos_mul 2) (hasDerivAt_cos_mul 2) x]
  rcases fin2_cases α with rfl | rfl <;> simp <;> ring

/-- Continuous commutator $x$-component (`\eqref{eq:commutator_continuous}`, `0 < Δ`):
$c_x = -\frac{1}{2}(\mathrm{sinc}^4(\Delta/2) - \mathrm{sinc}(\Delta))\sin(2x)$. -/
theorem tgContCommutator_apply_zero {Δ : ℝ} (hΔ : 0 < Δ) (x : EuclideanSpace ℝ (Fin 2)) :
    tgContCommutator Δ x 0 =
      -(1 / 2 : ℝ) * (Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ) * Real.sin (2 * x 0) := by
  have hdx := spatialPartial_tau_diag ((1 - Real.sinc (Δ / 2) ^ 4) / 4)
    ((Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ) / 4) ((Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ ^ 2) / 4)
    (tgTauXX Δ) (funext fun z ↦ by rw [tgTauXX_eq hΔ z]; ring) 0 x
  have hdy := spatialPartial_tgTauXY hΔ 1 x
  simp [tgContCommutator, hdx, hdy]; ring
/-- Continuous commutator $y$-component (`\eqref{eq:commutator_continuous}`, `0 < Δ`):
$c_y = -\frac{1}{2}(\mathrm{sinc}^4(\Delta/2) - \mathrm{sinc}(\Delta))\sin(2y)$. -/
theorem tgContCommutator_apply_one {Δ : ℝ} (hΔ : 0 < Δ) (x : EuclideanSpace ℝ (Fin 2)) :
    tgContCommutator Δ x 1 =
      -(1 / 2 : ℝ) * (Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ) * Real.sin (2 * x 1) := by
  have hdy := spatialPartial_tau_diag ((1 - Real.sinc (Δ / 2) ^ 4) / 4)
    (-(Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ) / 4) ((Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ ^ 2) / 4)
    (tgTauYY Δ) (funext fun z ↦ by rw [tgTauYY_eq hΔ z]; ring) 1 x
  have hdx := spatialPartial_tgTauXY hΔ 0 x
  simp [tgContCommutator, hdy, hdx]; ring

/-! ### Taylor expansions and asymptotics (`\eqref{eq:taylor_sinc}`) -/

private lemma le_of_nonneg_deriv {f g g' : ℝ → ℝ} (h0 : f 0 = g 0)
    (hderiv : ∀ t, HasDerivAt (fun s ↦ g s - f s) (g' t) t) (hg' : ∀ t, 0 ≤ t → 0 ≤ g' t)
    {t : ℝ} (ht : 0 ≤ t) : f t ≤ g t :=
  sub_nonneg.mp <| (sub_eq_zero.mpr h0.symm) ▸ (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
      rw [(hderiv x).deriv, interior_Ici] at *; exact hg' x hx.le) Set.self_mem_Ici ht ht
private lemma hd_div (k : ℕ) (c s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ k / c) ((k : ℝ) * s ^ (k - 1) / c) s :=
  (hasDerivAt_pow k s).div_const c
private lemma cos_le_taylor4 {t : ℝ} (ht : 0 ≤ t) : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 :=
  le_of_nonneg_deriv (by simp) (fun s ↦ ((((hasDerivAt_const s 1).sub (hd_div 2 2 s)).add
    (hd_div 4 24 s)).sub (Real.hasDerivAt_cos s)).congr_deriv (by ring))
    (fun _ hs ↦ sub_nonneg.mpr (Real.sin_ge_sub_cube hs)) ht
private lemma sin_le_taylor5 {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 :=
  le_of_nonneg_deriv (by simp) (fun s ↦ ((((hasDerivAt_id s).sub (hd_div 3 6 s)).add
    (hd_div 5 120 s)).sub (Real.hasDerivAt_sin s)).congr_deriv (by ring))
    (fun _ hs ↦ sub_nonneg.mpr (cos_le_taylor4 hs)) ht
private lemma taylor6_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t :=
  le_of_nonneg_deriv (by simp) (fun s ↦ ((Real.hasDerivAt_cos s).sub ((((hasDerivAt_const s 1).sub
    (hd_div 2 2 s)).add (hd_div 4 24 s)).sub (hd_div 6 720 s))).congr_deriv (by ring))
    (fun _ hs ↦ sub_nonneg.mpr (sin_le_taylor5 hs)) ht
private lemma taylor7_le_sin {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t :=
  le_of_nonneg_deriv (by simp) (fun s ↦ ((Real.hasDerivAt_sin s).sub ((((hasDerivAt_id s).sub
    (hd_div 3 6 s)).add (hd_div 5 120 s)).sub (hd_div 7 5040 s))).congr_deriv (by ring))
    (fun _ hs ↦ sub_nonneg.mpr (taylor6_le_cos hs)) ht

/-- Global 4th-order Taylor remainder bound for `Real.sinc`:
$|\mathrm{sinc}(x) - (1 - x^2/6 + x^4/120)| \le |x|^6 / 5040$. -/
theorem abs_sinc_sub_taylor4_le (x : ℝ) :
    |Real.sinc x - (1 - x ^ 2 / 6 + x ^ 4 / 120)| ≤ |x| ^ 6 / 5040 := by
  wlog hx : 0 ≤ x
  · simpa [Real.sinc_neg, abs_neg, show (-x) ^ 2 = x ^ 2 by ring,
      show (-x) ^ 4 = x ^ 4 by ring, show (-x) ^ 6 = x ^ 6 by ring] using this (-x) (by linarith)
  rcases eq_or_lt_of_le hx with rfl | hxpos; · simp
  have hlo : 1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040 ≤ Real.sinc x := by
    rw [Real.sinc_of_ne_zero hxpos.ne', le_div_iff₀ hxpos]
    linarith [taylor7_le_sin hx, pow_succ x 2, pow_succ x 4, pow_succ x 6]
  have hhi : Real.sinc x ≤ 1 - x ^ 2 / 6 + x ^ 4 / 120 := by
    rw [Real.sinc_of_ne_zero hxpos.ne', div_le_iff₀ hxpos]
    linarith [sin_le_taylor5 hx, pow_succ x 2, pow_succ x 4]
  rw [abs_of_nonneg hx, abs_le]; constructor <;> linarith [pow_nonneg hx 6]

private lemma isBigO_nhds_zero_of_abs_le {f : ℝ → ℝ} {k : ℕ} (C r : ℝ) (hr : 0 < r)
    (h : ∀ x : ℝ, |x| ≤ r → |f x| ≤ C * |x| ^ k) : f =O[𝓝 0] (fun x : ℝ ↦ x ^ k) := by
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  simpa [Real.norm_eq_abs, abs_pow] using h x hx.le
private lemma pow_isBigO_pow_nhds_zero {m k : ℕ} (hm : m ≤ k) :
    (fun x : ℝ ↦ x ^ k) =O[𝓝 0] (fun x ↦ x ^ m) :=
  isBigO_nhds_zero_of_abs_le 1 1 zero_lt_one fun x hx ↦ by
    simpa [abs_pow] using pow_le_pow_of_le_one (abs_nonneg x) hx hm

/-- Taylor asymptotic (`\eqref{eq:taylor_sinc}`):
$\mathrm{sinc}(x) = 1 - \frac{1}{6}x^2 + \frac{1}{120}x^4 + \mathcal{O}(x^6)$. -/
theorem isBigO_sinc_sub_taylor4 :
    (fun x : ℝ ↦ Real.sinc x - (1 - x ^ 2 / 6 + x ^ 4 / 120)) =O[𝓝 0] (fun x ↦ x ^ 6) :=
  isBigO_nhds_zero_of_abs_le (1 / 5040) 1 zero_lt_one fun x _ ↦
    (abs_sinc_sub_taylor4_le x).trans_eq (by ring)

/-- Taylor asymptotic (`\eqref{eq:taylor_sinc}`):
$\mathrm{sinc}^4(x) = 1 - \frac{2}{3}x^2 + \frac{1}{5}x^4 + \mathcal{O}(x^6)$. -/
theorem isBigO_sinc_pow_four_sub_taylor4 :
    (fun x : ℝ ↦ Real.sinc x ^ 4 - (1 - 2 / 3 * x ^ 2 + x ^ 4 / 5)) =O[𝓝 0] (fun x ↦ x ^ 6) := by
  let u : ℝ → ℝ := fun x ↦ -1 / 6 + x ^ 2 / 120
  let p : ℝ → ℝ := fun x ↦ 1 + u x * x ^ 2
  let q : ℝ → ℝ := fun x ↦ -1 / 60 + x ^ 2 / 2400 + 4 * u x ^ 3 + x ^ 2 * u x ^ 4
  have hb1 : (fun x : ℝ ↦ (Real.sinc x + p x) * (Real.sinc x ^ 2 + p x ^ 2)) =O[𝓝 0]
      (fun _ ↦ (1 : ℝ)) := Asymptotics.isBigO_const_of_tendsto (((Real.continuous_sinc.add
    (by fun_prop)).mul ((Real.continuous_sinc.pow 2).add (by fun_prop))).tendsto 0) one_ne_zero
  have hb2 : q =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_const_of_tendsto ((by fun_prop : Continuous q).tendsto 0) one_ne_zero
  exact ((isBigO_sinc_sub_taylor4.mul hb1).add
    ((Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ 6) (𝓝 0)).mul hb2)).congr'
    (Filter.Eventually.of_forall fun _ ↦ by dsimp [p, u, q]; ring)
    (Filter.Eventually.of_forall fun _ ↦ by ring)

private lemma isBigO_comp_mul_pow6 (c : ℝ) {f : ℝ → ℝ} (hf : f =O[𝓝 0] (fun x ↦ x ^ 6)) :
    (fun x : ℝ ↦ f (c * x)) =O[𝓝 0] (fun x ↦ x ^ 6) :=
  (hf.comp_tendsto (by simpa only [mul_zero, id_eq] using
      (Filter.tendsto_id : Filter.Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul c)).trans
    (((Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ 6) (𝓝 0)).const_mul_left (c ^ 6)).congr'
      (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring) .rfl)

/-- Commutator-coefficient asymptotic:
$\mathrm{sinc}^4(\Delta/2) - \mathrm{sinc}(\Delta) = \frac{\Delta^4}{240} +
\mathcal{O}(\Delta^6)$. -/
theorem isBigO_sinc_half_pow_four_sub_sinc :
    (fun Δ : ℝ ↦ (Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ) - Δ ^ 4 / 240) =O[𝓝 0]
      (fun Δ ↦ Δ ^ 6) :=
  ((isBigO_comp_mul_pow6 (1 / 2) isBigO_sinc_pow_four_sub_taylor4).sub
    isBigO_sinc_sub_taylor4).congr'
    (Filter.Eventually.of_forall fun Δ ↦ by dsimp; rw [show Δ / 2 = 1 / 2 * Δ by ring]; ring) .rfl

/-- Leading-order asymptotic of the closed-form continuous commutator around $\Delta = 0$. -/
theorem isBigO_tgContCommutator_closedForm (x : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    (fun Δ : ℝ ↦ -(1 / 2 : ℝ) * (Real.sinc (Δ / 2) ^ 4 - Real.sinc Δ) * Real.sin (2 * x α) -
      -(Δ ^ 4 / 480) * Real.sin (2 * x α)) =O[𝓝 0] (fun Δ ↦ Δ ^ 6) :=
  (isBigO_sinc_half_pow_four_sub_sinc.const_mul_left (-(1 / 2 : ℝ) * Real.sin (2 * x α))).congr'
    (Filter.Eventually.of_forall fun _ ↦ by ring) .rfl

/-- Leading-order asymptotic of `tgContCommutator` for positive filter widths $\Delta \to 0^+$:
$(c(\Delta, x))_\alpha = -\frac{\Delta^4}{480} \sin(2 x_\alpha) + \mathcal{O}(\Delta^6)$. -/
theorem isBigO_tgContCommutator (x : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    (fun Δ : ℝ ↦ tgContCommutator Δ x α - -(Δ ^ 4 / 480) * Real.sin (2 * x α)) =O[𝓝[>] 0]
      (fun Δ ↦ Δ ^ 6) := by
  refine ((isBigO_tgContCommutator_closedForm x α).mono nhdsWithin_le_nhds).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
  rcases fin2_cases α with rfl | rfl <;>
    simp [tgContCommutator_apply_zero, tgContCommutator_apply_one, hΔ]

/-! ### Discrete top-hat filter and transfer function $G_{n,d}$ -/

/-- One-dimensional discrete top-hat transfer function
$G_{n,d} = \frac{1}{2n+1} \sum_{i=-n}^{n} \cos(i d)$. -/
def discTopHatTransfer (n : ℕ) (d : ℝ) : ℝ :=
  (2 * (n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.Icc (-(n : ℤ)) n, Real.cos ((i : ℝ) * d)
lemma discTopHatTransfer_def (n : ℕ) (d : ℝ) : discTopHatTransfer n d =
    (2 * (n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.Icc (-(n : ℤ)) n, Real.cos ((i : ℝ) * d) := rfl
/-- Two-dimensional discrete top-hat box filter $(\Phi \varphi)(x, y)$. -/
def discTopHatBoxFilter (n : ℕ) (d : ℝ) (φ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ((2 * (n : ℝ) + 1) ^ 2)⁻¹ * ∑ i ∈ Finset.Icc (-(n : ℤ)) n, ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
    φ ![x 0 + (i : ℝ) * d, x 1 + (j : ℝ) * d]
lemma discTopHatBoxFilter_def (n : ℕ) (d : ℝ) (φ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    discTopHatBoxFilter n d φ x = ((2 * (n : ℝ) + 1) ^ 2)⁻¹ * ∑ i ∈ Finset.Icc (-(n : ℤ)) n,
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n, φ ![x 0 + (i : ℝ) * d, x 1 + (j : ℝ) * d] := rfl

/-- Odd sine cancellation on $[-n, n] \cap \mathbb{Z}$: $\sum_{i=-n}^{n} \sin(i d) = 0$. -/
theorem sum_Icc_neg_sin (n : ℕ) (d : ℝ) :
    ∑ i ∈ Finset.Icc (-(n : ℤ)) n, Real.sin ((i : ℝ) * d) = 0 :=
  Finset.sum_involution (fun i _ ↦ -i) (fun _ _ ↦ by simp)
    (fun i _ hi heq ↦ hi (by rw [show i = 0 by omega]; simp))
    (fun _ hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega) (fun _ _ ↦ neg_neg _)

private lemma sum_Icc_sin_mul_add (n : ℕ) (k x d : ℝ) :
    ∑ i ∈ Finset.Icc (-(n : ℤ)) n, Real.sin (k * (x + (i : ℝ) * d)) =
      (∑ i ∈ Finset.Icc (-(n : ℤ)) n, Real.cos ((i : ℝ) * (k * d))) * Real.sin (k * x) := by
  simp_rw [mul_add, Real.sin_add, Finset.sum_add_distrib, ← Finset.mul_sum, mul_left_comm k _ d,
    sum_Icc_neg_sin, mul_zero, add_zero, mul_comm (Real.sin (k * x))]
private lemma sum_Icc_cos_mul_add (n : ℕ) (k x d : ℝ) :
    ∑ i ∈ Finset.Icc (-(n : ℤ)) n, Real.cos (k * (x + (i : ℝ) * d)) =
      (∑ i ∈ Finset.Icc (-(n : ℤ)) n, Real.cos ((i : ℝ) * (k * d))) * Real.cos (k * x) := by
  simp_rw [mul_add, Real.cos_add, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_left_comm k _ d,
    sum_Icc_neg_sin, mul_zero, sub_zero, mul_comm (Real.cos (k * x))]
private lemma card_Icc_neg_self (n : ℕ) :
    ((Finset.Icc (-(n : ℤ)) n).card : ℝ) = 2 * (n : ℝ) + 1 := by
  rw [Int.card_Icc, show ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 by omega]; push_cast; ring
private lemma discTopHatBoxFilter_sep (n : ℕ) (d : ℝ) (f g : ℝ → ℝ) (x : Fin 2 → ℝ) :
    discTopHatBoxFilter n d (fun z ↦ f (z 0) * g (z 1)) x =
      ((2 * (n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.Icc (-(n : ℤ)) n, f (x 0 + (i : ℝ) * d)) *
        ((2 * (n : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.Icc (-(n : ℤ)) n, g (x 1 + (j : ℝ) * d)) := by
  simp only [discTopHatBoxFilter, Matrix.cons_val_zero, Matrix.cons_val_one, ← Finset.mul_sum,
    ← Finset.sum_mul, ← inv_pow]; ring
private lemma discTopHatBoxFilter_axis (n : ℕ) (d : ℝ) (f : ℝ → ℝ) (α : Fin 2) (x : Fin 2 → ℝ) :
    discTopHatBoxFilter n d (fun z ↦ f (z α)) x =
      (2 * (n : ℝ) + 1)⁻¹ * ∑ i ∈ Finset.Icc (-(n : ℤ)) n, f (x α + (i : ℝ) * d) := by
  have hpos : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  rcases fin2_cases α with rfl | rfl
  · simpa only [mul_one, Finset.sum_const, nsmul_eq_mul, card_Icc_neg_self, inv_mul_cancel₀ hpos]
      using discTopHatBoxFilter_sep n d f (fun _ ↦ 1) x
  · simpa only [one_mul, mul_one, Finset.sum_const, nsmul_eq_mul, card_Icc_neg_self,
      inv_mul_cancel₀ hpos] using discTopHatBoxFilter_sep n d (fun _ ↦ 1) f x

/-- Discrete top-hat filtering of `tgU0`: $\Phi u = G_{n,d}^2 u$. -/
theorem discTopHatBoxFilter_tgU0 (n : ℕ) (d : ℝ) (x : Fin 2 → ℝ) :
    discTopHatBoxFilter n d tgU0 x = discTopHatTransfer n d ^ 2 * tgU0 x := by
  have h := discTopHatBoxFilter_sep n d (fun t ↦ -Real.sin t) Real.cos x
  have hs := sum_Icc_sin_mul_add n 1 (x 0) d; have hc := sum_Icc_cos_mul_add n 1 (x 1) d
  simp only [one_mul, Finset.sum_neg_distrib] at hs hc h; rw [hs, hc] at h
  change discTopHatBoxFilter n d tgU0 x = _ at h; rw [h, discTopHatTransfer, tgU0_def]; ring
/-- Discrete top-hat filtering of `tgV0`: $\Phi v = G_{n,d}^2 v$. -/
theorem discTopHatBoxFilter_tgV0 (n : ℕ) (d : ℝ) (x : Fin 2 → ℝ) :
    discTopHatBoxFilter n d tgV0 x = discTopHatTransfer n d ^ 2 * tgV0 x := by
  have h := discTopHatBoxFilter_sep n d Real.cos Real.sin x
  have hc := sum_Icc_cos_mul_add n 1 (x 0) d; have hs := sum_Icc_sin_mul_add n 1 (x 1) d
  simp only [one_mul] at hc hs; simp only [hc, hs] at h
  change discTopHatBoxFilter n d tgV0 x = _ at h; rw [h, discTopHatTransfer, tgV0_def]; ring
/-- Discrete top-hat filtering of `tgP0`: $\Phi p = G_{n,2d} p$. -/
theorem discTopHatBoxFilter_tgP0 (n : ℕ) (d : ℝ) (x : Fin 2 → ℝ) :
    discTopHatBoxFilter n d tgP0 x = discTopHatTransfer n (2 * d) * tgP0 x := by
  let f : ℝ → ℝ := fun t ↦ Real.cos (2 * t)
  have hp : discTopHatBoxFilter n d tgP0 x = (discTopHatBoxFilter n d (fun z ↦ f (z 0)) x +
      discTopHatBoxFilter n d (fun z ↦ f (z 1)) x) / 4 := by
    simp only [discTopHatBoxFilter, tgP0, f, ← Finset.sum_div, Finset.sum_add_distrib]; ring
  rw [hp, discTopHatBoxFilter_axis n d f 0, discTopHatBoxFilter_axis n d f 1,
    sum_Icc_cos_mul_add, sum_Icc_cos_mul_add, discTopHatTransfer, tgP0]; ring

/-! ### Discrete staggered convection, consistency, `StaggeredGrid` bridge, and commutator -/

/-- Staggered $x$-interpolation $A_x(\varphi)(x, y)$. -/
def tgInterpX (d : ℝ) (φ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (φ ![x 0 - d / 2, x 1] + φ ![x 0 + d / 2, x 1]) / 2
lemma tgInterpX_def (d : ℝ) (φ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    tgInterpX d φ x = (φ ![x 0 - d / 2, x 1] + φ ![x 0 + d / 2, x 1]) / 2 := rfl
/-- Staggered $y$-interpolation $A_y(\varphi)(x, y)$. -/
def tgInterpY (d : ℝ) (φ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (φ ![x 0, x 1 - d / 2] + φ ![x 0, x 1 + d / 2]) / 2
lemma tgInterpY_def (d : ℝ) (φ : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    tgInterpY d φ x = (φ ![x 0, x 1 - d / 2] + φ ![x 0, x 1 + d / 2]) / 2 := rfl
/-- Discrete staggered $xx$-convective difference $C_{xx, d}(u)(x, y)$. -/
def tgDiscConvXX (d : ℝ) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (tgInterpX d u ![x 0 + d / 2, x 1] * tgInterpX d u ![x 0 + d / 2, x 1] -
    tgInterpX d u ![x 0 - d / 2, x 1] * tgInterpX d u ![x 0 - d / 2, x 1]) / d
lemma tgDiscConvXX_def (d : ℝ) (u : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : tgDiscConvXX d u x =
    (tgInterpX d u ![x 0 + d / 2, x 1] * tgInterpX d u ![x 0 + d / 2, x 1] -
      tgInterpX d u ![x 0 - d / 2, x 1] * tgInterpX d u ![x 0 - d / 2, x 1]) / d := rfl
/-- Discrete staggered $xy$-convective difference $C_{xy, d}(u, v)(x, y)$. -/
def tgDiscConvXY (d : ℝ) (u v : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (tgInterpY d u ![x 0, x 1 + d / 2] * tgInterpX d v ![x 0, x 1 + d / 2] -
    tgInterpY d u ![x 0, x 1 - d / 2] * tgInterpX d v ![x 0, x 1 - d / 2]) / d
lemma tgDiscConvXY_def (d : ℝ) (u v : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : tgDiscConvXY d u v x =
    (tgInterpY d u ![x 0, x 1 + d / 2] * tgInterpX d v ![x 0, x 1 + d / 2] -
      tgInterpY d u ![x 0, x 1 - d / 2] * tgInterpX d v ![x 0, x 1 - d / 2]) / d := rfl
/-- Discrete staggered $x$-convective term
$\mathrm{conv}_{x, d}(u, v) = C_{xx, d} + C_{xy, d}$. -/
def tgDiscConvX (d : ℝ) (u v : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  tgDiscConvXX d u x + tgDiscConvXY d u v x
lemma tgDiscConvX_def (d : ℝ) (u v : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    tgDiscConvX d u v x = tgDiscConvXX d u x + tgDiscConvXY d u v x := rfl
/-- Discrete staggered $yx$-convective difference $C_{yx, d}(u, v)(x, y)$. -/
def tgDiscConvYX (d : ℝ) (u v : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (tgInterpY d u ![x 0 + d / 2, x 1] * tgInterpX d v ![x 0 + d / 2, x 1] -
    tgInterpY d u ![x 0 - d / 2, x 1] * tgInterpX d v ![x 0 - d / 2, x 1]) / d
lemma tgDiscConvYX_def (d : ℝ) (u v : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : tgDiscConvYX d u v x =
    (tgInterpY d u ![x 0 + d / 2, x 1] * tgInterpX d v ![x 0 + d / 2, x 1] -
      tgInterpY d u ![x 0 - d / 2, x 1] * tgInterpX d v ![x 0 - d / 2, x 1]) / d := rfl
/-- Discrete staggered $yy$-convective difference $C_{yy, d}(v)(x, y)$. -/
def tgDiscConvYY (d : ℝ) (v : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (tgInterpY d v ![x 0, x 1 + d / 2] * tgInterpY d v ![x 0, x 1 + d / 2] -
    tgInterpY d v ![x 0, x 1 - d / 2] * tgInterpY d v ![x 0, x 1 - d / 2]) / d
lemma tgDiscConvYY_def (d : ℝ) (v : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : tgDiscConvYY d v x =
    (tgInterpY d v ![x 0, x 1 + d / 2] * tgInterpY d v ![x 0, x 1 + d / 2] -
      tgInterpY d v ![x 0, x 1 - d / 2] * tgInterpY d v ![x 0, x 1 - d / 2]) / d := rfl
/-- Discrete staggered $y$-convective term
$\mathrm{conv}_{y, d}(u, v) = C_{yx, d} + C_{yy, d}$. -/
def tgDiscConvY (d : ℝ) (u v : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  tgDiscConvYX d u v x + tgDiscConvYY d v x
lemma tgDiscConvY_def (d : ℝ) (u v : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    tgDiscConvY d u v x = tgDiscConvYX d u v x + tgDiscConvYY d v x := rfl

private lemma tgInterpX_tgU0 (d a b : ℝ) :
    tgInterpX d tgU0 ![a, b] = -Real.sin a * Real.cos (d / 2) * Real.cos b := by
  simp [tgInterpX, tgU0, Real.sin_sub, Real.sin_add]; ring
private lemma tgInterpY_tgU0 (d a b : ℝ) :
    tgInterpY d tgU0 ![a, b] = -Real.sin a * Real.cos b * Real.cos (d / 2) := by
  simp [tgInterpY, tgU0, Real.cos_sub, Real.cos_add]; ring
private lemma tgInterpX_tgV0 (d a b : ℝ) :
    tgInterpX d tgV0 ![a, b] = Real.cos a * Real.cos (d / 2) * Real.sin b := by
  simp [tgInterpX, tgV0, Real.cos_sub, Real.cos_add]; ring
private lemma sin_eq_half_trig (d : ℝ) :
    Real.sin d = 2 * Real.sin (d / 2) * Real.cos (d / 2) := by
  rw [← Real.sin_two_mul, show 2 * (d / 2) = d by ring]
private lemma one_add_cos_eq_half_trig (d : ℝ) : 1 + Real.cos d = 2 * Real.cos (d / 2) ^ 2 := by
  have h := Real.cos_two_mul (d / 2); rw [show 2 * (d / 2) = d by ring] at h; linarith

/-- Closed form for $C_{xx, d}(u)$ on the Taylor–Green field (`d ≠ 0`). -/
theorem tgDiscConvXX_tgU0 {d : ℝ} (hd : d ≠ 0) (x : Fin 2 → ℝ) :
    tgDiscConvXX d tgU0 x = (1 / (4 * d)) * Real.sin (2 * x 0) * (1 + Real.cos (2 * x 1)) *
      Real.sin d * (1 + Real.cos d) := by
  rw [tgDiscConvXX, tgInterpX_tgU0, tgInterpX_tgU0, Real.sin_add, Real.sin_sub,
    Real.sin_two_mul (x 0), sin_eq_half_trig d, one_add_cos_eq_half_trig d,
    show 1 + Real.cos (2 * x 1) = 2 * Real.cos (x 1) ^ 2 by linarith [cos_sq_eq (x 1)]]
  field_simp [hd]; ring
/-- Closed form for $C_{xy, d}(u, v)$ on the Taylor–Green field (`d ≠ 0`). -/
theorem tgDiscConvXY_tgU0_tgV0 {d : ℝ} (hd : d ≠ 0) (x : Fin 2 → ℝ) :
    tgDiscConvXY d tgU0 tgV0 x = -(1 / (4 * d)) * Real.sin (2 * x 0) * Real.cos (2 * x 1) *
      Real.sin d * (1 + Real.cos d) := by
  rw [tgDiscConvXY, tgInterpY_tgU0, tgInterpY_tgU0, tgInterpX_tgV0, tgInterpX_tgV0, Real.cos_add,
    Real.cos_sub, Real.sin_add, Real.sin_sub, Real.sin_two_mul (x 0), sin_eq_half_trig d,
    one_add_cos_eq_half_trig d, Real.cos_two_mul' (x 1)]
  field_simp [hd]; ring

/-- Closed form for the discrete $x$-convective term (`d ≠ 0`):
$\mathrm{conv}_{x, d}(u, v) = \frac{1}{4}\sin(2x)(\mathrm{sinc}(d) + \mathrm{sinc}(2d))$. -/
theorem tgDiscConvX_tgU0_tgV0 {d : ℝ} (hd : d ≠ 0) (x : Fin 2 → ℝ) :
    tgDiscConvX d tgU0 tgV0 x =
      (1 / 4 : ℝ) * Real.sin (2 * x 0) * (Real.sinc d + Real.sinc (2 * d)) := by
  rw [tgDiscConvX, tgDiscConvXX_tgU0 hd, tgDiscConvXY_tgU0_tgV0 hd, Real.sinc_of_ne_zero hd,
    Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero hd), Real.sin_two_mul d]; field_simp [hd]; ring

private lemma tgDiscConvY_tgU0_tgV0_eq_swap (d : ℝ) (x : Fin 2 → ℝ) :
    tgDiscConvY d tgU0 tgV0 x = tgDiscConvX d tgU0 tgV0 ![x 1, x 0] := by
  simp only [tgDiscConvY, tgDiscConvYX, tgDiscConvYY, tgDiscConvX, tgDiscConvXX, tgDiscConvXY,
    tgInterpX, tgInterpY, tgU0, tgV0, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Closed form for the discrete $y$-convective term (`d ≠ 0`):
$\mathrm{conv}_{y, d}(u, v) = \frac{1}{4}\sin(2y)(\mathrm{sinc}(d) + \mathrm{sinc}(2d))$. -/
theorem tgDiscConvY_tgU0_tgV0 {d : ℝ} (hd : d ≠ 0) (x : Fin 2 → ℝ) :
    tgDiscConvY d tgU0 tgV0 x =
      (1 / 4 : ℝ) * Real.sin (2 * x 1) * (Real.sinc d + Real.sinc (2 * d)) := by
  rw [tgDiscConvY_tgU0_tgV0_eq_swap, tgDiscConvX_tgU0_tgV0 hd]; rfl

/-- Taylor asymptotic for $\mathrm{sinc}(d) + \mathrm{sinc}(2d)$. -/
theorem isBigO_sinc_add_sinc_two_sub_taylor4 :
    (fun d : ℝ ↦ (Real.sinc d + Real.sinc (2 * d)) - (2 - 5 / 6 * d ^ 2 + 17 / 120 * d ^ 4))
      =O[𝓝 0] (fun d ↦ d ^ 6) :=
  (isBigO_sinc_sub_taylor4.add (isBigO_comp_mul_pow6 2 isBigO_sinc_sub_taylor4)).congr'
    (Filter.Eventually.of_forall fun _ ↦ by dsimp; ring) .rfl

/-- Second-order consistency of the closed-form discrete $x$-convective term around $d = 0$. -/
theorem isBigO_tgDiscConvX_closedForm_sub_cont (x : Fin 2 → ℝ) :
    (fun d : ℝ ↦ (1 / 4 : ℝ) * Real.sin (2 * x 0) * (Real.sinc d + Real.sinc (2 * d)) -
      (1 / 2 : ℝ) * Real.sin (2 * x 0)) =O[𝓝 0] (fun d ↦ d ^ 2) :=
  (((isBigO_sinc_add_sinc_two_sub_taylor4.trans (pow_isBigO_pow_nhds_zero (by norm_num))).add
    (((Asymptotics.isBigO_refl (fun d : ℝ ↦ d ^ 2) (𝓝 0)).const_mul_left (-5 / 6 : ℝ)).add
      ((pow_isBigO_pow_nhds_zero (by norm_num : 2 ≤ 4)).const_mul_left
        (17 / 120 : ℝ)))).const_mul_left ((1 / 4 : ℝ) * Real.sin (2 * x 0))).congr'
    (Filter.Eventually.of_forall fun _ ↦ by ring) .rfl

/-- Second-order consistency of `tgDiscConvX` on $\mathcal{N}_{\neq}(0)$. -/
theorem isBigO_tgDiscConvX_sub_cont (x : Fin 2 → ℝ) :
    (fun d : ℝ ↦ tgDiscConvX d tgU0 tgV0 x - (1 / 2 : ℝ) * Real.sin (2 * x 0)) =O[𝓝[≠] 0]
      (fun d ↦ d ^ 2) := by
  refine ((isBigO_tgDiscConvX_closedForm_sub_cont x).mono nhdsWithin_le_nhds).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with d (hd : d ≠ 0); rw [tgDiscConvX_tgU0_tgV0 hd x]
/-- Second-order consistency of `tgDiscConvY` on $\mathcal{N}_{\neq}(0)$. -/
theorem isBigO_tgDiscConvY_sub_cont (x : Fin 2 → ℝ) :
    (fun d : ℝ ↦ tgDiscConvY d tgU0 tgV0 x - (1 / 2 : ℝ) * Real.sin (2 * x 1)) =O[𝓝[≠] 0]
      (fun d ↦ d ^ 2) := by
  refine (isBigO_tgDiscConvX_sub_cont ![x 1, x 0]).congr' ?_ .rfl
  filter_upwards [self_mem_nhdsWithin] with d _; rw [tgDiscConvY_tgU0_tgV0_eq_swap]; rfl

/-- Uniform $M \times M$ staggered grid on $[0, 2\pi]^2$ with cell width $d = 2\pi / M$. -/
abbrev tgGrid2D (M : ℕ) (hM : 0 < M) : StaggeredGrid 2 :=
  StaggeredGrid.uniform 2 (fun _ ↦ M) (fun _ ↦ hM)
    (fun _ ↦ 2 * Real.pi / (M : ℝ)) (fun _ ↦ by positivity)
/-- Staggered $u$-face coordinate $((I_0 + \frac{1}{2})d, I_1 d)$ on `tgGrid2D M hM`. -/
def tgFacePoint0 (M : ℕ) (hM : 0 < M) (I : (tgGrid2D M hM).CellIdx) : Fin 2 → ℝ :=
  ![((I 0).val + 1 / 2 : ℝ) * (2 * Real.pi / (M : ℝ)), ((I 1).val : ℝ) * (2 * Real.pi / (M : ℝ))]
lemma tgFacePoint0_def (M : ℕ) (hM : 0 < M) (I : (tgGrid2D M hM).CellIdx) :
    tgFacePoint0 M hM I = ![((I 0).val + 1 / 2 : ℝ) * (2 * Real.pi / (M : ℝ)),
      ((I 1).val : ℝ) * (2 * Real.pi / (M : ℝ))] := rfl
/-- Staggered $v$-face coordinate $(I_0 d, (I_1 + \frac{1}{2})d)$ on `tgGrid2D M hM`. -/
def tgFacePoint1 (M : ℕ) (hM : 0 < M) (I : (tgGrid2D M hM).CellIdx) : Fin 2 → ℝ :=
  ![((I 0).val : ℝ) * (2 * Real.pi / (M : ℝ)), ((I 1).val + 1 / 2 : ℝ) * (2 * Real.pi / (M : ℝ))]
lemma tgFacePoint1_def (M : ℕ) (hM : 0 < M) (I : (tgGrid2D M hM).CellIdx) :
    tgFacePoint1 M hM I = ![((I 0).val : ℝ) * (2 * Real.pi / (M : ℝ)),
      ((I 1).val + 1 / 2 : ℝ) * (2 * Real.pi / (M : ℝ))] := rfl
/-- Sampled Taylor–Green staggered velocity field on `tgGrid2D M hM`. -/
def tgGridVel (M : ℕ) (hM : 0 < M) : (tgGrid2D M hM).VelocityField :=
  fun α I ↦ if α = 0 then tgU0 (tgFacePoint0 M hM I) else tgV0 (tgFacePoint1 M hM I)
lemma tgGridVel_def (M : ℕ) (hM : 0 < M) (α : Fin 2) (I : (tgGrid2D M hM).CellIdx) :
    tgGridVel M hM α I =
      if α = 0 then tgU0 (tgFacePoint0 M hM I) else tgV0 (tgFacePoint1 M hM I) := rfl

private lemma zmod_trig_shift {M' M : ℕ} (hM : 0 < M) (z : ZMod M') (k : ℤ) (c : ℝ)
    (hEq : M' = M) :
    Real.sin ((((z + (k : ZMod M')).val : ℝ) + c) * (2 * Real.pi / (M : ℝ))) =
      Real.sin (((z.val : ℝ) + c) * (2 * Real.pi / M) + k * (2 * Real.pi / M)) ∧
    Real.cos ((((z + (k : ZMod M')).val : ℝ) + c) * (2 * Real.pi / (M : ℝ))) =
      Real.cos (((z.val : ℝ) + c) * (2 * Real.pi / M) + k * (2 * Real.pi / M)) := by
  rcases hEq.symm with rfl; have : NeZero M := ⟨hM.ne'⟩
  have hze : ((((z + (k : ZMod M)).val : ℤ) - ((z.val : ℤ) + k) : ℤ) : ZMod M) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp hze
  have hr : (((z + (k : ZMod M)).val : ℕ) : ℝ) = z.val + k + M * m := by
    exact_mod_cast (by linarith : ((z + (k : ZMod M)).val : ℤ) = z.val + k + M * m)
  rw [hr, show ((z.val : ℝ) + k + M * m + c) * (2 * Real.pi / M) = ((z.val : ℝ) + c) *
      (2 * Real.pi / M) + k * (2 * Real.pi / M) + m * (2 * Real.pi) by
      field_simp [Nat.cast_ne_zero.mpr hM.ne']; ring,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]; exact ⟨rfl, rfl⟩
private lemma tgGridVel_zero_shift (M : ℕ) (hM : 0 < M) (I : (tgGrid2D M hM).CellIdx)
    (k₀ k₁ : ℤ) :
    tgGridVel M hM 0 ((tgGrid2D M hM).shift 0 k₀ ((tgGrid2D M hM).shift 1 k₁ I)) =
      tgU0 ![tgFacePoint0 M hM I 0 + (k₀ : ℝ) * (2 * Real.pi / (M : ℝ)),
        tgFacePoint0 M hM I 1 + (k₁ : ℝ) * (2 * Real.pi / (M : ℝ))] := by
  simp only [tgGridVel, ↓reduceIte, tgU0, tgFacePoint0, Matrix.cons_val_zero, Matrix.cons_val_one,
    (tgGrid2D M hM).shift_apply_self, (tgGrid2D M hM).shift_apply_of_ne one_ne_zero_fin2,
    (tgGrid2D M hM).shift_apply_of_ne zero_ne_one_fin2,
    (zmod_trig_shift hM (I 0) k₀ (1 / 2) rfl).1,
    by simpa only [add_zero] using (zmod_trig_shift hM (I 1) k₁ 0 rfl).2]
private lemma tgGridVel_one_shift (M : ℕ) (hM : 0 < M) (I : (tgGrid2D M hM).CellIdx)
    (k₀ k₁ : ℤ) :
    tgGridVel M hM 1 ((tgGrid2D M hM).shift 0 k₀ ((tgGrid2D M hM).shift 1 k₁ I)) =
      tgV0 ![tgFacePoint1 M hM I 0 + (k₀ : ℝ) * (2 * Real.pi / (M : ℝ)),
        tgFacePoint1 M hM I 1 + (k₁ : ℝ) * (2 * Real.pi / (M : ℝ))] := by
  simp only [tgGridVel, one_ne_zero_fin2, ↓reduceIte, tgV0, tgFacePoint1, Matrix.cons_val_zero,
    Matrix.cons_val_one, (tgGrid2D M hM).shift_apply_self,
    (tgGrid2D M hM).shift_apply_of_ne one_ne_zero_fin2,
    (tgGrid2D M hM).shift_apply_of_ne zero_ne_one_fin2,
    (zmod_trig_shift hM (I 1) k₁ (1 / 2) rfl).1,
    by simpa only [add_zero] using (zmod_trig_shift hM (I 0) k₀ 0 rfl).2]

/-- The staggered Taylor–Green velocity field `tgGridVel` is discretely divergence-free. -/
theorem divOp_tgGridVel (M : ℕ) (hM : 0 < M) : (tgGrid2D M hM).divOp (tgGridVel M hM) = 0 := by
  ext I; let d : ℝ := 2 * Real.pi / (M : ℝ); have hd : d ≠ 0 := by positivity
  rw [StaggeredGrid.divOp_apply, Fin.sum_univ_two]
  change (tgGridVel M hM 0 I - tgGridVel M hM 0 ((tgGrid2D M hM).shiftNeg 0 I)) / d +
    (tgGridVel M hM 1 I - tgGridVel M hM 1 ((tgGrid2D M hM).shiftNeg 1 I)) / d = 0
  have h00 := tgGridVel_zero_shift M hM I 0 0; have h0m := tgGridVel_zero_shift M hM I (-1) 0
  have h10 := tgGridVel_one_shift M hM I 0 0; have h1m := tgGridVel_one_shift M hM I 0 (-1)
  simp only [StaggeredGrid.shift_zero, Int.cast_zero, zero_mul, add_zero] at h00 h0m h10 h1m
  rw [← StaggeredGrid.shiftNeg_def] at h0m h1m; rw [h00, h0m, h10, h1m]
  simp only [tgU0, tgV0, tgFacePoint0, tgFacePoint1, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_neg, Int.cast_one]
  have hsd (s : ℝ) : Real.sin ((s + 1 / 2) * d + -1 * d) =
      Real.sin ((s + 1 / 2) * d) - 2 * Real.cos (s * d) * Real.sin (d / 2) := by
    rw [show (s + 1 / 2) * d + -1 * d = s * d - d / 2 by ring,
      show (s + 1 / 2) * d = s * d + d / 2 by ring, Real.sin_sub, Real.sin_add]; ring
  rw [hsd, hsd]; dsimp only [d]; field_simp [hd]; ring

/-- Bridge to `StaggeredGrid.convOp` ($x$-component). -/
theorem uniform_convOp_tgGridVel_zero (M : ℕ) (hM : 0 < M) (I : (tgGrid2D M hM).CellIdx) :
    (tgGrid2D M hM).convOp (tgGridVel M hM) (tgGridVel M hM) 0 I =
      -tgDiscConvX (2 * Real.pi / (M : ℝ)) tgU0 tgV0 (tgFacePoint0 M hM I) := by
  have hu := tgGridVel_zero_shift M hM I
  have hv (k₀ k₁ : ℤ) : tgGridVel M hM 1 ((tgGrid2D M hM).shift 0 k₀
      ((tgGrid2D M hM).shift 1 k₁ I)) = tgV0 ![tgFacePoint0 M hM I 0 - (2 * Real.pi / M) / 2 +
        k₀ * (2 * Real.pi / M), tgFacePoint0 M hM I 1 + (2 * Real.pi / M) / 2 +
        k₁ * (2 * Real.pi / M)] := by
    rw [tgGridVel_one_shift]; simp only [tgFacePoint0, tgFacePoint1, Matrix.cons_val_zero,
      Matrix.cons_val_one]; congr 1; ext i; fin_cases i <;> dsimp <;> ring
  have hs0 (k : ℤ) := hu k 0; have hs1 (k : ℤ) := hu 0 k; have h00 := hu 0 0
  have vs0 (k : ℤ) := hv k 0; have vs1 (k : ℤ) := hv 0 k; have v00 := hv 0 0
  simp only [StaggeredGrid.shift_zero] at hs0 hs1 vs0 vs1 h00 v00
  rw [StaggeredGrid.uniform_convOp_apply, Fin.sum_univ_two]
  simp only [StaggeredGrid.shiftPos_shiftNeg]
  simp only [StaggeredGrid.shiftPos_def, StaggeredGrid.shiftNeg_def]
  rw [h00, hs0 1, hs0 (-1), hs1 1, hs1 (-1), v00, vs0 1, vs1 (-1), hv 1 (-1)]
  simp only [tgDiscConvX, tgDiscConvXX, tgDiscConvXY, tgInterpX, tgInterpY, Int.cast_zero,
    Int.cast_one, Int.cast_neg, Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf

/-- Bridge to `StaggeredGrid.convOp` ($y$-component). -/
theorem uniform_convOp_tgGridVel_one (M : ℕ) (hM : 0 < M) (I : (tgGrid2D M hM).CellIdx) :
    (tgGrid2D M hM).convOp (tgGridVel M hM) (tgGridVel M hM) 1 I =
      -tgDiscConvY (2 * Real.pi / (M : ℝ)) tgU0 tgV0 (tgFacePoint1 M hM I) := by
  have hu (k₀ k₁ : ℤ) : tgGridVel M hM 0 ((tgGrid2D M hM).shift 0 k₀
      ((tgGrid2D M hM).shift 1 k₁ I)) = tgU0 ![tgFacePoint1 M hM I 0 + (2 * Real.pi / M) / 2 +
        k₀ * (2 * Real.pi / M), tgFacePoint1 M hM I 1 - (2 * Real.pi / M) / 2 +
        k₁ * (2 * Real.pi / M)] := by
    rw [tgGridVel_zero_shift]; simp only [tgFacePoint0, tgFacePoint1, Matrix.cons_val_zero,
      Matrix.cons_val_one]; congr 1; ext i; fin_cases i <;> dsimp <;> ring
  have hv := tgGridVel_one_shift M hM I
  have vs0 (k : ℤ) := hv k 0; have vs1 (k : ℤ) := hv 0 k; have v00 := hv 0 0
  have us0 (k : ℤ) := hu k 0; have us1 (k : ℤ) := hu 0 k; have u00 := hu 0 0
  simp only [StaggeredGrid.shift_zero] at vs0 vs1 us0 us1 v00 u00
  rw [StaggeredGrid.uniform_convOp_apply, Fin.sum_univ_two]
  simp only [StaggeredGrid.shiftPos_shiftNeg]
  simp only [StaggeredGrid.shiftPos_def, StaggeredGrid.shiftNeg_def]
  rw [(tgGrid2D M hM).shift_comm 1 0 1 (-1) I,
    v00, vs0 1, vs0 (-1), vs1 1, vs1 (-1), u00, us1 1, us0 (-1), hu (-1) 1]
  simp only [tgDiscConvY, tgDiscConvYX, tgDiscConvYY, tgInterpX, tgInterpY, Int.cast_zero,
    Int.cast_one, Int.cast_neg, Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf

private lemma discTopHatBoxFilter_const_mul_sin2 (n : ℕ) (d c : ℝ) (α : Fin 2) (x : Fin 2 → ℝ) :
    discTopHatBoxFilter n d (fun z ↦ c * Real.sin (2 * z α)) x =
      discTopHatTransfer n (2 * d) * (c * Real.sin (2 * x α)) := by
  rw [discTopHatBoxFilter_axis n d (fun t ↦ c * Real.sin (2 * t)) α x,
    ← Finset.mul_sum, sum_Icc_sin_mul_add, discTopHatTransfer]; ring

/-- Discrete top-hat filtering of the discrete $x$-convective term (`d ≠ 0`). -/
theorem discTopHatBoxFilter_tgDiscConvX (n : ℕ) {d : ℝ} (hd : d ≠ 0) (x : Fin 2 → ℝ) :
    discTopHatBoxFilter n d (tgDiscConvX d tgU0 tgV0) x =
      discTopHatTransfer n (2 * d) * tgDiscConvX d tgU0 tgV0 x := by
  rw [show tgDiscConvX d tgU0 tgV0 = fun z ↦ ((1 / 4 : ℝ) * (Real.sinc d + Real.sinc (2 * d))) *
      Real.sin (2 * z 0) from funext fun z ↦ by rw [tgDiscConvX_tgU0_tgV0 hd]; ring,
    discTopHatBoxFilter_const_mul_sin2]
/-- Discrete top-hat filtering of the discrete $y$-convective term (`d ≠ 0`). -/
theorem discTopHatBoxFilter_tgDiscConvY (n : ℕ) {d : ℝ} (hd : d ≠ 0) (x : Fin 2 → ℝ) :
    discTopHatBoxFilter n d (tgDiscConvY d tgU0 tgV0) x =
      discTopHatTransfer n (2 * d) * tgDiscConvY d tgU0 tgV0 x := by
  rw [show tgDiscConvY d tgU0 tgV0 = fun z ↦ ((1 / 4 : ℝ) * (Real.sinc d + Real.sinc (2 * d))) *
      Real.sin (2 * z 1) from funext fun z ↦ by rw [tgDiscConvY_tgU0_tgV0 hd]; ring,
    discTopHatBoxFilter_const_mul_sin2]

/-- Discrete $x$-convective term applied to filtered Taylor–Green velocities (`Δ ≠ 0`). -/
theorem tgDiscConvX_filtered_tgU0_tgV0 (n : ℕ) (d : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) (x : Fin 2 → ℝ) :
    tgDiscConvX Δ (discTopHatBoxFilter n d tgU0) (discTopHatBoxFilter n d tgV0) x =
      discTopHatTransfer n d ^ 4 * (1 / 4 : ℝ) * Real.sin (2 * x 0) *
        (Real.sinc Δ + Real.sinc (2 * Δ)) := by
  rw [show tgDiscConvX Δ (discTopHatBoxFilter n d tgU0) (discTopHatBoxFilter n d tgV0) x =
      discTopHatTransfer n d ^ 4 * tgDiscConvX Δ tgU0 tgV0 x by
      simp only [tgDiscConvX, tgDiscConvXX, tgDiscConvXY, tgInterpX, tgInterpY,
        discTopHatBoxFilter_tgU0, discTopHatBoxFilter_tgV0]; ring, tgDiscConvX_tgU0_tgV0 hΔ]; ring
/-- Discrete $y$-convective term applied to filtered Taylor–Green velocities (`Δ ≠ 0`). -/
theorem tgDiscConvY_filtered_tgU0_tgV0 (n : ℕ) (d : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0) (x : Fin 2 → ℝ) :
    tgDiscConvY Δ (discTopHatBoxFilter n d tgU0) (discTopHatBoxFilter n d tgV0) x =
      discTopHatTransfer n d ^ 4 * (1 / 4 : ℝ) * Real.sin (2 * x 1) *
        (Real.sinc Δ + Real.sinc (2 * Δ)) := by
  rw [show tgDiscConvY Δ (discTopHatBoxFilter n d tgU0) (discTopHatBoxFilter n d tgV0) x =
      discTopHatTransfer n d ^ 4 * tgDiscConvY Δ tgU0 tgV0 x by
      simp only [tgDiscConvY, tgDiscConvYX, tgDiscConvYY, tgInterpX, tgInterpY,
        discTopHatBoxFilter_tgU0, discTopHatBoxFilter_tgV0]; ring, tgDiscConvY_tgU0_tgV0 hΔ]; ring

/-- Discrete convective commutator error coefficient $E$. -/
def tgDiscCommutatorCoeff (n : ℕ) (d Δ : ℝ) : ℝ :=
  discTopHatTransfer n d ^ 4 * (Real.sinc Δ + Real.sinc (2 * Δ)) -
    discTopHatTransfer n (2 * d) * (Real.sinc d + Real.sinc (2 * d))
lemma tgDiscCommutatorCoeff_def (n : ℕ) (d Δ : ℝ) : tgDiscCommutatorCoeff n d Δ =
    discTopHatTransfer n d ^ 4 * (Real.sinc Δ + Real.sinc (2 * Δ)) -
      discTopHatTransfer n (2 * d) * (Real.sinc d + Real.sinc (2 * d)) := rfl

/-- Discrete convective commutator $x$-component (`\eqref{eq:commutator_discrete}`). -/
theorem tgDiscCommutator_x (n : ℕ) {d Δ : ℝ} (hd : d ≠ 0) (hΔ : Δ ≠ 0) (x : Fin 2 → ℝ) :
    discTopHatBoxFilter n d (tgDiscConvX d tgU0 tgV0) x -
        tgDiscConvX Δ (discTopHatBoxFilter n d tgU0) (discTopHatBoxFilter n d tgV0) x =
      -tgDiscCommutatorCoeff n d Δ * (1 / 4 : ℝ) * Real.sin (2 * x 0) := by
  rw [discTopHatBoxFilter_tgDiscConvX n hd x, tgDiscConvX_tgU0_tgV0 hd x,
    tgDiscConvX_filtered_tgU0_tgV0 n d hΔ x, tgDiscCommutatorCoeff]; ring
/-- Discrete convective commutator $y$-component (`\eqref{eq:commutator_discrete}`). -/
theorem tgDiscCommutator_y (n : ℕ) {d Δ : ℝ} (hd : d ≠ 0) (hΔ : Δ ≠ 0) (x : Fin 2 → ℝ) :
    discTopHatBoxFilter n d (tgDiscConvY d tgU0 tgV0) x -
        tgDiscConvY Δ (discTopHatBoxFilter n d tgU0) (discTopHatBoxFilter n d tgV0) x =
      -tgDiscCommutatorCoeff n d Δ * (1 / 4 : ℝ) * Real.sin (2 * x 1) := by
  rw [discTopHatBoxFilter_tgDiscConvY n hd x, tgDiscConvY_tgU0_tgV0 hd x,
    tgDiscConvY_filtered_tgU0_tgV0 n d hΔ x, tgDiscCommutatorCoeff]; ring

/-- Strict non-equality of continuous and discrete convective commutator errors at
$(n, d, \Delta, x) = (1, \pi/4, \pi/2, (\pi/4, 0))$. -/
theorem exists_discrete_vs_continuous_commutator_ne :
    ∃ (n : ℕ) (d Δ : ℝ) (x : Fin 2 → ℝ), 0 < n ∧ 0 < d ∧ Δ = 2 * (n : ℝ) * d ∧
      tgContCommutator Δ (WithLp.toLp 2 x) 0 < 0 ∧
      0 < discTopHatBoxFilter n d (tgDiscConvX d tgU0 tgV0) x -
        tgDiscConvX Δ (discTopHatBoxFilter n d tgU0) (discTopHatBoxFilter n d tgV0) x ∧
      discTopHatBoxFilter n d (tgDiscConvX d tgU0 tgV0) x -
        tgDiscConvX Δ (discTopHatBoxFilter n d tgU0) (discTopHatBoxFilter n d tgV0) x ≠
        tgContCommutator Δ (WithLp.toLp 2 x) 0 := by
  let d : ℝ := Real.pi / 4; let Δ : ℝ := Real.pi / 2; let x : Fin 2 → ℝ := ![Real.pi / 4, 0]
  have hd : 0 < d := (by positivity); have hΔ : 0 < Δ := (by positivity)
  have hs4 : Real.sinc d = 2 * Real.sqrt 2 / Real.pi := by
    rw [Real.sinc_of_ne_zero hd.ne']; simp only [d, Real.sin_pi_div_four]; ring
  have hs2 : Real.sinc Δ = 2 / Real.pi := by rw [Real.sinc_of_ne_zero hΔ.ne']; simp [Δ]
  have hs1 : Real.sinc (2 * Δ) = 0 := by
    rw [show 2 * Δ = Real.pi by dsimp [Δ]; ring, Real.sinc_of_ne_zero Real.pi_ne_zero]; simp
  have hcont_neg : tgContCommutator Δ (WithLp.toLp 2 x) 0 < 0 := by
    rw [tgContCommutator_apply_zero hΔ, show 2 * (WithLp.toLp 2 x) 0 = Real.pi / 2 by
        simp [x]; ring, Real.sin_pi_div_two, mul_one, show Δ / 2 = d by dsimp [d, Δ]; ring,
      hs4, hs2, div_pow, mul_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by norm_num)]
    have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    rw [show -(1 / 2 : ℝ) * (2 ^ 4 * 2 ^ 2 / Real.pi ^ 4 - 2 / Real.pi) =
      -(32 - Real.pi ^ 3) / Real.pi ^ 4 by field_simp [Real.pi_ne_zero]; ring]
    exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_lt_d2, Real.pi_pos, hpi2]) (by positivity)
  have hG (t : ℝ) : discTopHatTransfer 1 t = (1 + 2 * Real.cos t) / 3 := by
    rw [discTopHatTransfer, show Finset.Icc (-((1 : ℕ) : ℤ)) (1 : ℕ) = {-1, 0, 1} by decide]
    norm_num [Real.cos_neg]; ring
  have hdisc_pos : 0 < discTopHatBoxFilter 1 d (tgDiscConvX d tgU0 tgV0) x -
      tgDiscConvX Δ (discTopHatBoxFilter 1 d tgU0) (discTopHatBoxFilter 1 d tgV0) x := by
    rw [tgDiscCommutator_x 1 hd.ne' hΔ.ne' x, tgDiscCommutatorCoeff, hG d, hG (2 * d),
      show 2 * d = Δ by dsimp [d, Δ]; ring, hs4, hs2, hs1, show d = Real.pi / 4 from rfl,
      Real.cos_pi_div_four, show Δ = Real.pi / 2 from rfl, Real.cos_pi_div_two,
      show 2 * x 0 = Real.pi / 2 by dsimp [x]; ring, Real.sin_pi_div_two, mul_one]
    let a := (1 + 2 * (Real.sqrt 2 / 2)) / 3
    have ha : 0 < 1 - a := by
      dsimp [a]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    rw [show -(a ^ 4 * (2 / Real.pi + 0) - (1 + 2 * 0) / 3 * (2 * Real.sqrt 2 / Real.pi +
        2 / Real.pi)) * (1 / 4) = a * (1 - a) * (1 + a + a ^ 2) / (2 * Real.pi) by
        dsimp [a]; field_simp [Real.pi_ne_zero]; ring]
    positivity
  exact ⟨1, d, Δ, x, Nat.one_pos, hd, by dsimp [d, Δ]; ring, hcont_neg, hdisc_pos, by linarith⟩

end Papers.arxiv_2403_18088
