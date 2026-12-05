module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfred S. Carasso, "Data assimilation in 2D
   incompressible Navier-Stokes equations, using a stabilized explicit $O(\Delta t)^2$ leapfrog
   finite difference scheme run backward in time", arXiv:2411.14617,
   https://arxiv.org/abs/2411.14617, DOI: https://doi.org/10.6028/NIST.TN.2299. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14617.KnopsPayne

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Taylor–Green Vortex Non-Vacuity Witness and Streamfunction–Vorticity Bridge

Provides (A) a non-degenerate two-solution Taylor–Green vortex witness demonstrating joint
satisfiability and strict positivity of the difference energy for the Knops–Payne PDE backward
stability theorem, and (B) the bidirectional equivalence between the 2D velocity–pressure
Navier–Stokes system and the streamfunction–vorticity formulation, yielding the Knops–Payne a priori
backward bound directly for smooth `IsStreamVorticityNS` solutions, under standard Lean axioms.

## Main declarations

* `taylorGreenVel`, `taylorGreenPressure`: exact decaying 2D Taylor–Green vortex velocity and
  pressure fields.
* `isClassicalNavierStokesOn_taylorGreen`, `satisfiesKnopsPayneBdy_taylorGreen`,
  `knopsPayne_pde_nonvacuity_witness`: classical NS verification, free-slip boundary verification,
  and non-degenerate two-solution Knops–Payne witness with strictly positive difference energy.
* `IsClassicalNavierStokesOn.vorticity_eq`, `exists_pressure_of_vorticity_eq`,
  `knopsPayne_streamVorticity_aPriori_bound`: curl elimination of pressure, Poincaré pressure
  reconstruction on convex neighborhoods, and direct Knops–Payne bound for smooth
  `IsStreamVorticityNS` solutions.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace Real ContDiff Gradient
open InnerProductSpace Laplacian MeasureTheory Set Metric Filter Topology
open TauCeti.PDE (directionalConvection IsClassicalNavierStokesOn IsClassicalDivergenceFreeOn)

namespace Papers.arxiv_2411_14617

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### Part A: Non-Degenerate Taylor–Green Vortex Witness -/

section TaylorGreenWitness

/-- Decaying 2D Taylor–Green vortex velocity field
$u(t, x) = c e^{-2\nu\pi^2 t} (\sin(\pi x_0)\cos(\pi x_1), -\cos(\pi x_0)\sin(\pi x_1))$. -/
@[expose] def taylorGreenVel (ν c : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[c * Real.exp (-2 * ν * π ^ 2 * t) * Real.sin (π * x 0) * Real.cos (π * x 1),
    -c * Real.exp (-2 * ν * π ^ 2 * t) * Real.cos (π * x 0) * Real.sin (π * x 1)]

/-- Unfolding identity for `taylorGreenVel`. -/
theorem taylorGreenVel_def (ν c t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVel ν c t x =
      !₂[c * Real.exp (-2 * ν * π ^ 2 * t) * Real.sin (π * x 0) * Real.cos (π * x 1),
        -c * Real.exp (-2 * ν * π ^ 2 * t) * Real.cos (π * x 0) * Real.sin (π * x 1)] := rfl

/-- First coordinate of `taylorGreenVel`. -/
@[simp, grind =]
theorem taylorGreenVel_apply_zero (ν c t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVel ν c t x 0 =
      c * Real.exp (-2 * ν * π ^ 2 * t) * Real.sin (π * x 0) * Real.cos (π * x 1) := rfl

/-- Second coordinate of `taylorGreenVel`. -/
@[simp, grind =]
theorem taylorGreenVel_apply_one (ν c t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenVel ν c t x 1 =
      -c * Real.exp (-2 * ν * π ^ 2 * t) * Real.cos (π * x 0) * Real.sin (π * x 1) := rfl

/-- Associated pressure field
$p(t, x) = \frac{c^2}{4} e^{-4\nu\pi^2 t} (\cos(2\pi x_0) + \cos(2\pi x_1))$ for the 2D
Taylor–Green vortex solving $u_t + (u \cdot \nabla)u - \nu \Delta u + \nabla p = 0$. -/
@[expose] def taylorGreenPressure (ν c : ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (c ^ 2 / 4) * Real.exp (-4 * ν * π ^ 2 * t) *
    (Real.cos (2 * π * x 0) + Real.cos (2 * π * x 1))

/-- Unfolding identity for `taylorGreenPressure`. -/
theorem taylorGreenPressure_def (ν c t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenPressure ν c t x =
      (c ^ 2 / 4) * Real.exp (-4 * ν * π ^ 2 * t) *
        (Real.cos (2 * π * x 0) + Real.cos (2 * π * x 1)) := rfl

/-- Pointwise evaluation formula for `taylorGreenPressure`. -/
@[simp, grind =]
theorem taylorGreenPressure_apply (ν c t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    taylorGreenPressure ν c t x =
      (c ^ 2 / 4) * Real.exp (-4 * ν * π ^ 2 * t) *
        (Real.cos (2 * π * x 0) + Real.cos (2 * π * x 1)) := rfl

private lemma hasFDerivAt_comp_proj {g : ℝ → ℝ} {g' : ℝ} (i : Fin 2) {x : E2}
    (hg : HasDerivAt g g' (x i)) :
    HasFDerivAt (fun y : E2 ↦ g (y i)) (g' • (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ)) x :=
  hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).hasFDerivAt

private lemma partialDeriv_sep {f g : ℝ → ℝ} {f' g' : ℝ} {x : E2}
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 1)) :
    partialDeriv 0 (fun y : E2 ↦ f (y 0) * g (y 1)) x = f' * g (x 1) ∧
    partialDeriv 1 (fun y : E2 ↦ f (y 0) * g (y 1)) x = f (x 0) * g' := by
  have hfd := (hasFDerivAt_comp_proj 0 hf).fun_mul (hasFDerivAt_comp_proj 1 hg)
  constructor <;> (rw [partialDeriv_apply, hfd.fderiv]; simp [mul_comm])

private lemma hasDerivAt_sin_mul (k r : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (k * s)) (k * Real.cos (k * r)) r :=
  ((Real.hasDerivAt_sin (k * r)).comp r ((hasDerivAt_id r).const_mul k)).congr_deriv (by ring)

private lemma hasDerivAt_cos_mul (k r : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (k * s)) (-k * Real.sin (k * r)) r :=
  ((Real.hasDerivAt_cos (k * r)).comp r ((hasDerivAt_id r).const_mul k)).congr_deriv (by ring)

private lemma contDiff_taylorGreenVel (ν c : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (taylorGreenVel ν c)) := by
  have hre : Function.uncurry (taylorGreenVel ν c) = fun p : ℝ × E2 ↦
      (c * Real.exp (-2 * ν * π ^ 2 * p.1) * Real.sin (π * p.2 0) * Real.cos (π * p.2 1)) •
        EuclideanSpace.single (0 : Fin 2) 1 +
      (-c * Real.exp (-2 * ν * π ^ 2 * p.1) * Real.cos (π * p.2 0) * Real.sin (π * p.2 1)) •
        EuclideanSpace.single (1 : Fin 2) 1 := by
    ext ⟨t, x⟩ i; fin_cases i <;> simp
  rw [hre]
  have ht : ContDiff ℝ ∞ (fun p : ℝ × E2 ↦ Real.exp (-2 * ν * π ^ 2 * p.1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
  have hx0 : ContDiff ℝ ∞ (fun p : ℝ × E2 ↦ π * p.2 0) :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.comp
      contDiff_snd)
  have hx1 : ContDiff ℝ ∞ (fun p : ℝ × E2 ↦ π * p.2 1) :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.comp
      contDiff_snd)
  exact ((((contDiff_const.mul ht).mul (Real.contDiff_sin.comp hx0)).mul
      (Real.contDiff_cos.comp hx1)).smul contDiff_const).add
    ((((contDiff_const.mul ht).mul (Real.contDiff_cos.comp hx0)).mul
      (Real.contDiff_sin.comp hx1)).smul contDiff_const)

private lemma contDiff_taylorGreenPressure_slice (ν c t : ℝ) :
    ContDiff ℝ ∞ (taylorGreenPressure ν c t) := by
  have hx0 : ContDiff ℝ ∞ (fun x : E2 ↦ 2 * π * x 0) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  have hx1 : ContDiff ℝ ∞ (fun x : E2 ↦ 2 * π * x 1) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul ((Real.contDiff_cos.comp hx0).add (Real.contDiff_cos.comp hx1))

private lemma taylorGreenVel_partials (ν c t : ℝ) (x : E2) :
    let α := c * Real.exp (-2 * ν * π ^ 2 * t)
    partialDeriv 0 (fun y ↦ taylorGreenVel ν c t y 0) x =
      α * π * Real.cos (π * x 0) * Real.cos (π * x 1) ∧
    partialDeriv 1 (fun y ↦ taylorGreenVel ν c t y 0) x =
      -α * π * Real.sin (π * x 0) * Real.sin (π * x 1) ∧
    partialDeriv 0 (fun y ↦ taylorGreenVel ν c t y 1) x =
      α * π * Real.sin (π * x 0) * Real.sin (π * x 1) ∧
    partialDeriv 1 (fun y ↦ taylorGreenVel ν c t y 1) x =
      -α * π * Real.cos (π * x 0) * Real.cos (π * x 1) := by
  intro α
  have h0 := partialDeriv_sep (x := x)
    ((hasDerivAt_sin_mul π (x 0)).const_mul α) (hasDerivAt_cos_mul π (x 1))
  have h1 := partialDeriv_sep (x := x)
    ((hasDerivAt_cos_mul π (x 0)).const_mul (-α)) (hasDerivAt_sin_mul π (x 1))
  have heq0 : (fun y ↦ taylorGreenVel ν c t y 0) =
      fun y ↦ (α * Real.sin (π * y 0)) * Real.cos (π * y 1) := funext fun _ ↦ by simp [α]
  have heq1 : (fun y ↦ taylorGreenVel ν c t y 1) =
      fun y ↦ (-α * Real.cos (π * y 0)) * Real.sin (π * y 1) := funext fun _ ↦ by simp [α]
  rw [heq0, heq1, h0.1, h0.2, h1.1, h1.2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

private lemma taylorGreenVel_hasDerivAt_time (ν c t : ℝ) (x : E2) :
    HasDerivAt (fun s ↦ taylorGreenVel ν c s x) ((-2 * ν * π ^ 2) • taylorGreenVel ν c t x) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (-2 * ν * π ^ 2 * s))
      ((-2 * ν * π ^ 2) * Real.exp (-2 * ν * π ^ 2 * t)) t :=
    ((Real.hasDerivAt_exp (-2 * ν * π ^ 2 * t)).comp t
      ((hasDerivAt_id t).const_mul (-2 * ν * π ^ 2))).congr_deriv (by ring)
  have heq : (fun s ↦ taylorGreenVel ν c s x) = fun s ↦
      Real.exp (-2 * ν * π ^ 2 * s) •
        !₂[c * Real.sin (π * x 0) * Real.cos (π * x 1),
          -c * Real.cos (π * x 0) * Real.sin (π * x 1)] := by
    ext s i; fin_cases i <;> simp <;> ring
  rw [heq]
  refine (hexp.smul_const _).congr_deriv ?_
  ext i; fin_cases i <;> simp <;> ring

private lemma taylorGreenVel_laplacian (ν c t : ℝ) (x : E2) :
    Δ (taylorGreenVel ν c t) x = (-2 * π ^ 2) • taylorGreenVel ν c t x := by
  have hcd : ContDiffAt ℝ 2 (taylorGreenVel ν c t) x :=
    ((contDiff_taylorGreenVel ν c).comp (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le
      (by simp)
  set α := c * Real.exp (-2 * ν * π ^ 2 * t)
  ext i; rw [laplacian_vec_apply hcd i, PiLp.smul_apply, smul_eq_mul]
  have hcdi : ContDiffAt ℝ 2 (fun y ↦ taylorGreenVel ν c t y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).contDiff.contDiffAt.comp x hcd
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hcdi, Fin.sum_univ_two]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have h00 : partialDeriv 0 (fun y ↦ taylorGreenVel ν c t y 0) =
        fun y ↦ (α * π * Real.cos (π * y 0)) * Real.cos (π * y 1) :=
      funext fun y ↦ (taylorGreenVel_partials ν c t y).1
    have h01 : partialDeriv 1 (fun y ↦ taylorGreenVel ν c t y 0) =
        fun y ↦ (-α * π * Real.sin (π * y 0)) * Real.sin (π * y 1) :=
      funext fun y ↦ (taylorGreenVel_partials ν c t y).2.1
    rw [h00, h01,
      (partialDeriv_sep (x := x) ((hasDerivAt_cos_mul π (x 0)).const_mul (α * π))
        (hasDerivAt_cos_mul π (x 1))).1,
      (partialDeriv_sep (x := x) ((hasDerivAt_sin_mul π (x 0)).const_mul (-α * π))
        (hasDerivAt_sin_mul π (x 1))).2]
    simp only [taylorGreenVel_apply_zero, α]; ring
  · have h10 : partialDeriv 0 (fun y ↦ taylorGreenVel ν c t y 1) =
        fun y ↦ (α * π * Real.sin (π * y 0)) * Real.sin (π * y 1) :=
      funext fun y ↦ (taylorGreenVel_partials ν c t y).2.2.1
    have h11 : partialDeriv 1 (fun y ↦ taylorGreenVel ν c t y 1) =
        fun y ↦ (-α * π * Real.cos (π * y 0)) * Real.cos (π * y 1) :=
      funext fun y ↦ (taylorGreenVel_partials ν c t y).2.2.2
    rw [h10, h11,
      (partialDeriv_sep (x := x) ((hasDerivAt_sin_mul π (x 0)).const_mul (α * π))
        (hasDerivAt_sin_mul π (x 1))).1,
      (partialDeriv_sep (x := x) ((hasDerivAt_cos_mul π (x 0)).const_mul (-α * π))
        (hasDerivAt_cos_mul π (x 1))).2]
    simp only [taylorGreenVel_apply_one, α]; ring

private lemma taylorGreenPressure_gradient (ν c t : ℝ) (x : E2) (i : Fin 2) :
    ∇ (taylorGreenPressure ν c t) x i =
      -(c ^ 2 * Real.exp (-4 * ν * π ^ 2 * t) * π * Real.sin (π * x i) * Real.cos (π * x i)) := by
  rw [← spatialGrad_eq_gradient, spatialGrad_apply, partialDeriv_apply]
  have hfd := ((hasFDerivAt_comp_proj 0 (hasDerivAt_cos_mul (2 * π) (x 0))).fun_add
    (hasFDerivAt_comp_proj 1 (hasDerivAt_cos_mul (2 * π) (x 1)))).const_mul
    ((c ^ 2 / 4) * Real.exp (-4 * ν * π ^ 2 * t))
  rw [show taylorGreenPressure ν c t = fun y : E2 ↦ (c ^ 2 / 4) * Real.exp (-4 * ν * π ^ 2 * t) *
    (Real.cos (2 * π * y 0) + Real.cos (2 * π * y 1)) from rfl, hfd.fderiv]
  have hsin : Real.sin (2 * π * x i) = 2 * Real.sin (π * x i) * Real.cos (π * x i) := by
    rw [show 2 * π * x i = 2 * (π * x i) by ring, Real.sin_two_mul]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · simp only [Fin.isValue, neg_mul, neg_smul, smul_add, smul_neg, add_apply, neg_apply,
      smul_apply, PiLp.proj_apply, PiLp.single_eq_same, smul_eq_mul, mul_one, ne_eq, one_ne_zero,
      not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, neg_zero, add_zero, neg_inj]
    rw [hsin]; ring
  · simp only [Fin.isValue, neg_mul, neg_smul, smul_add, smul_neg, add_apply, neg_apply,
      smul_apply, PiLp.proj_apply, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne,
      smul_eq_mul, mul_zero, neg_zero, PiLp.single_eq_same, mul_one, zero_add, neg_inj]
    rw [hsin]; ring

/-- The decaying 2D Taylor–Green vortex `(taylorGreenVel ν c, taylorGreenPressure ν c)` is a
global classical unforced 2D incompressible Navier–Stokes solution on `univ × univ`. -/
theorem isClassicalNavierStokesOn_taylorGreen (ν c : ℝ) :
    IsClassicalNavierStokesOn ν 0 univ univ
      (Function.uncurry (taylorGreenVel ν c)) (Function.uncurry (taylorGreenPressure ν c)) := by
  intro t _
  have hu_cd : ContDiffOn ℝ 2 (taylorGreenVel ν c t) univ :=
    ((contDiff_taylorGreenVel ν c).comp (contDiff_const.prodMk contDiff_id)).contDiffOn.of_le
      (by simp)
  have hp_diff : DifferentiableOn ℝ (taylorGreenPressure ν c t) univ :=
    (contDiff_taylorGreenPressure_slice ν c t).differentiable (by simp) |>.differentiableOn
  have hdiv : IsClassicalDivergenceFreeOn univ (taylorGreenVel ν c t) := by
    refine ⟨hu_cd.differentiableOn (by norm_num), fun x _ ↦ ?_⟩
    rw [← spatialDiv_eq_pointwiseDiv ((hu_cd.differentiableOn (by norm_num)).differentiableAt
      (isOpen_univ.mem_nhds (mem_univ x))), spatialDiv_apply, Fin.sum_univ_two]
    have hp := taylorGreenVel_partials ν c t x; linarith [hp.1, hp.2.2.2]
  refine ⟨hu_cd, hdiv, hp_diff, fun x _ ↦ ?_⟩
  have hdt := taylorGreenVel_hasDerivAt_time ν c t x
  refine ⟨hdt.differentiableAt, ?_⟩
  have hda : DifferentiableAt ℝ (taylorGreenVel ν c t) x :=
    (hu_cd.differentiableOn (by norm_num)).differentiableAt (isOpen_univ.mem_nhds (mem_univ x))
  have hexp_sq : Real.exp (-2 * ν * π ^ 2 * t) ^ 2 = Real.exp (-4 * ν * π ^ 2 * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  ext i
  simp only [Function.uncurry_apply_pair, Pi.zero_apply, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, hdt.deriv, taylorGreenVel_laplacian,
    taylorGreenPressure_gradient]
  have hconv : directionalConvection (taylorGreenVel ν c t) (taylorGreenVel ν c t) x i =
      ∑ j : Fin 2, taylorGreenVel ν c t x j *
        partialDeriv j (fun y ↦ taylorGreenVel ν c t y i) x := by
    rw [TauCeti.PDE.directionalConvection_apply]
    have hrepr : taylorGreenVel ν c t x =
        ∑ j : Fin 2, (taylorGreenVel ν c t x j) • EuclideanSpace.single j (1 : ℝ) := by
      ext k; fin_cases k <;> simp [Fin.sum_univ_two]
    conv_lhs => rw [hrepr, map_sum]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_eq_mul, ← partialDeriv_apply, ← partialDeriv_apply,
      ← partialDeriv_proj 0 i hda, ← partialDeriv_proj 1 i hda]
  rw [hconv, Fin.sum_univ_two]
  have hp := taylorGreenVel_partials ν c t x
  have hpy0 := Real.sin_sq_add_cos_sq (π * x 0); have hpy1 := Real.sin_sq_add_cos_sq (π * x 1)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · rw [hp.1, hp.2.1]; simp only [taylorGreenVel_apply_zero, taylorGreenVel_apply_one,
      PiLp.zero_apply]
    rw [← hexp_sq]
    linear_combination (c ^ 2 * Real.exp (-2 * ν * π ^ 2 * t) ^ 2 * π *
      Real.sin (π * x 0) * Real.cos (π * x 0)) * hpy1
  · rw [hp.2.2.1, hp.2.2.2]; simp only [taylorGreenVel_apply_zero, taylorGreenVel_apply_one,
      PiLp.zero_apply]
    rw [← hexp_sq]
    linear_combination (c ^ 2 * Real.exp (-2 * ν * π ^ 2 * t) ^ 2 * π *
      Real.sin (π * x 1) * Real.cos (π * x 1)) * hpy0

/-- Any pair of Taylor–Green vortex solutions satisfies the free-slip Knops–Payne boundary
condition `SatisfiesKnopsPayneBdy` on `[0, 1]^2` for all times. -/
theorem satisfiesKnopsPayneBdy_taylorGreen (ν c₁ c₂ : ℝ) :
    SatisfiesKnopsPayneBdy univ (taylorGreenVel ν c₁) (taylorGreenVel ν c₂) := by
  have hsin_zero : ∀ r : ℝ, r = 0 ∨ r = 1 → Real.sin (π * r) = 0 := by
    rintro r (rfl | rfl) <;> simp [Real.sin_pi]
  have hdiff : ∀ (c t : ℝ) (x : E2) (i : Fin 2),
      DifferentiableAt ℝ (fun y ↦ taylorGreenVel ν c t y i) x := fun c t x i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).differentiableAt.comp x
      (((contDiff_taylorGreenVel ν c).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) x)
  refine ⟨fun t _ x _ h0 ↦ by simp [hsin_zero (x 0) h0],
    fun t _ x _ h1 ↦ by simp [hsin_zero (x 1) h1], Or.inr ⟨fun t _ x _ h0 ↦ ?_,
      fun t _ x _ h1 ↦ ?_⟩⟩
  · rw [partialDeriv_sub 0 (hdiff c₁ t x 1) (hdiff c₂ t x 1),
      (taylorGreenVel_partials ν c₁ t x).2.2.1, (taylorGreenVel_partials ν c₂ t x).2.2.1,
      hsin_zero (x 0) h0]; ring
  · rw [partialDeriv_sub 1 (hdiff c₁ t x 0) (hdiff c₂ t x 0),
      (taylorGreenVel_partials ν c₁ t x).2.1, (taylorGreenVel_partials ν c₂ t x).2.1,
      hsin_zero (x 1) h1]; ring

private lemma taylorGreenVel_norm_sq_le {ν c t : ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (x : E2) :
    ‖taylorGreenVel ν c t x‖ ^ 2 ≤ 2 * c ^ 2 := by
  have hexp : Real.exp (-2 * ν * π ^ 2 * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ ν * π ^ 2 * t := mul_nonneg (mul_nonneg hν (sq_nonneg π)) ht
      linarith)
  have he2 : Real.exp (-2 * ν * π ^ 2 * t) ^ 2 ≤ 1 := by
    nlinarith [Real.exp_pos (-2 * ν * π ^ 2 * t)]
  have hnorm : ‖taylorGreenVel ν c t x‖ ^ 2 =
      taylorGreenVel ν c t x 0 ^ 2 + taylorGreenVel ν c t x 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hsc1 : (Real.sin (π * x 0) * Real.cos (π * x 1)) ^ 2 ≤ 1 := by
    rw [mul_pow]; nlinarith [Real.sin_sq_le_one (π * x 0), Real.cos_sq_le_one (π * x 1),
      sq_nonneg (Real.sin (π * x 0)), sq_nonneg (Real.cos (π * x 1))]
  have hsc2 : (Real.cos (π * x 0) * Real.sin (π * x 1)) ^ 2 ≤ 1 := by
    rw [mul_pow]; nlinarith [Real.cos_sq_le_one (π * x 0), Real.sin_sq_le_one (π * x 1),
      sq_nonneg (Real.cos (π * x 0)), sq_nonneg (Real.sin (π * x 1))]
  rw [hnorm, taylorGreenVel_apply_zero, taylorGreenVel_apply_one]
  have hfac : (c * Real.exp (-2 * ν * π ^ 2 * t) * Real.sin (π * x 0) * Real.cos (π * x 1)) ^ 2 +
      (-c * Real.exp (-2 * ν * π ^ 2 * t) * Real.cos (π * x 0) * Real.sin (π * x 1)) ^ 2 =
      c ^ 2 * Real.exp (-2 * ν * π ^ 2 * t) ^ 2 *
        ((Real.sin (π * x 0) * Real.cos (π * x 1)) ^ 2 +
          (Real.cos (π * x 0) * Real.sin (π * x 1)) ^ 2) := by ring
  rw [hfac]
  calc c ^ 2 * Real.exp (-2 * ν * π ^ 2 * t) ^ 2 *
        ((Real.sin (π * x 0) * Real.cos (π * x 1)) ^ 2 +
          (Real.cos (π * x 0) * Real.sin (π * x 1)) ^ 2)
      ≤ c ^ 2 * 1 * (1 + 1) := by gcongr
    _ = 2 * c ^ 2 := by ring

/-- **Non-degenerate two-solution Knops–Payne PDE witness.** With $\nu = 1$, $T = 1$, and distinct
nonzero Taylor–Green vortices $u = \mathrm{taylorGreenVel}\; 1\; 1$ and
$v = \mathrm{taylorGreenVel}\; 1\; 2$, all hypotheses of `knopsPayne_aPriori_bound_general` hold
jointly with $E = 2$, $Q = 100$, the difference energy is strictly positive throughout $[0, 1]$,
and the Knops–Payne a priori bound is satisfied. -/
theorem knopsPayne_pde_nonvacuity_witness :
    let u := taylorGreenVel 1 1
    let v := taylorGreenVel 1 2
    IsClassicalNavierStokesOn 1 0 univ (unitSquareDomain : Set _)
      (Function.uncurry u) (Function.uncurry (taylorGreenPressure 1 1)) ∧
    IsClassicalNavierStokesOn 1 0 univ (unitSquareDomain : Set _)
      (Function.uncurry v) (Function.uncurry (taylorGreenPressure 1 2)) ∧
    SatisfiesKnopsPayneBdy univ u v ∧
    InClassE 2 1 u ∧ InClassQ 100 1 v ∧
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < nsDiffEnergy u v t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      nsDiffEnergy u v t ≤
        kpGamma 2 100 1 t 1 *
          nsDiffEnergy u v 0 ^ (1 - kpMu (kpA 2 1) 1 t) *
          nsDiffEnergy u v 1 ^ kpMu (kpA 2 1) 1 t) := by
  intro u v
  have hres : ∀ c : ℝ, IsClassicalNavierStokesOn 1 0 univ (unitSquareDomain : Set _)
      (Function.uncurry (taylorGreenVel 1 c)) (Function.uncurry (taylorGreenPressure 1 c)) :=
    fun c t ht ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := isClassicalNavierStokesOn_taylorGreen 1 c t ht
      exact ⟨h1.mono (subset_univ _),
        ⟨h2.differentiableOn.mono (subset_univ _), fun x _ ↦ h2.pointwiseDiv_eq_zero (mem_univ x)⟩,
        h3.mono (subset_univ _), fun x _ ↦ h4 x (mem_univ x)⟩
  have hu_ns := hres 1; have hv_ns := hres 2
  have hbdy : SatisfiesKnopsPayneBdy univ u v := satisfiesKnopsPayneBdy_taylorGreen 1 1 2
  have hu_E : InClassE 2 1 u := fun t ht x _ ↦ by
    linarith [taylorGreenVel_norm_sq_le (ν := 1) (c := 1) zero_le_one ht.1 x]
  have hv_Q : InClassQ 100 1 v := fun t ht x _ ↦ by
    have hv_norm : ‖v t x‖ ^ 2 ≤ 8 := by
      linarith [taylorGreenVel_norm_sq_le (ν := 1) (c := 2) zero_le_one ht.1 x]
    have hexp_le : Real.exp (-2 * 1 * π ^ 2 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [ht.1, sq_nonneg π])
    have he2 : Real.exp (-2 * 1 * π ^ 2 * t) ^ 2 ≤ 1 := by
      nlinarith [Real.exp_pos (-2 * 1 * π ^ 2 * t)]
    have hpi2 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have hvort : vorticity (v t) x ^ 2 ≤ 256 := by
      rw [vorticity_apply, (taylorGreenVel_partials 1 2 t x).2.2.1,
        (taylorGreenVel_partials 1 2 t x).2.1]
      have hform : (2 * Real.exp (-2 * 1 * π ^ 2 * t) * π * Real.sin (π * x 0) * Real.sin (π * x 1)
          - -(2 * Real.exp (-2 * 1 * π ^ 2 * t)) * π * Real.sin (π * x 0) * Real.sin (π * x 1)) ^ 2
          = 16 * (Real.exp (-2 * 1 * π ^ 2 * t) ^ 2 * π ^ 2) *
            (Real.sin (π * x 0) ^ 2 * Real.sin (π * x 1) ^ 2) := by ring
      rw [hform]
      have h3 : Real.sin (π * x 0) ^ 2 * Real.sin (π * x 1) ^ 2 ≤ 1 := by
        nlinarith [Real.sin_sq_le_one (π * x 0), Real.sin_sq_le_one (π * x 1),
          sq_nonneg (Real.sin (π * x 0)), sq_nonneg (Real.sin (π * x 1))]
      have h12 : Real.exp (-2 * 1 * π ^ 2 * t) ^ 2 * π ^ 2 ≤ 16 := by nlinarith [sq_nonneg π]
      calc 16 * (Real.exp (-2 * 1 * π ^ 2 * t) ^ 2 * π ^ 2) *
            (Real.sin (π * x 0) ^ 2 * Real.sin (π * x 1) ^ 2)
          ≤ 16 * 16 * 1 := by gcongr
        _ = 256 := by norm_num
    have hvt : ‖deriv (fun s ↦ v s x) t‖ ^ 2 ≤ 8192 := by
      rw [(taylorGreenVel_hasDerivAt_time 1 2 t x).deriv, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs]
      have hpi4 : (-2 * 1 * π ^ 2) ^ 2 ≤ 1024 := by nlinarith [sq_nonneg π]
      nlinarith [sq_nonneg ‖v t x‖]
    linarith
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < nsDiffEnergy u v t := fun t _ ↦ by
    rw [nsDiffEnergy_def]
    let x₀ : E2 := !₂[1 / 2, 1 / 4]
    have hx₀_dom : x₀ ∈ (unitSquareDomain : Set E2) := by
      rw [SetLike.mem_coe, mem_unitSquareDomain_iff]; intro i; fin_cases i <;> norm_num [x₀]
    have hdiff_eq : ∀ y : E2, u t y - v t y = -taylorGreenVel 1 1 t y := fun y ↦ by
      ext i; fin_cases i <;> simp [u, v] <;> ring
    have hg_cont : Continuous (fun y : E2 ↦ ‖u t y - v t y‖ ^ 2) :=
      (((contDiff_taylorGreenVel 1 1).comp (contDiff_const.prodMk contDiff_id)).continuous.sub
        ((contDiff_taylorGreenVel 1 2).comp
          (contDiff_const.prodMk contDiff_id)).continuous).norm.pow 2
    have hval_pos : 0 < ‖u t x₀ - v t x₀‖ ^ 2 := by
      rw [hdiff_eq x₀, norm_neg, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, taylorGreenVel_apply_zero,
        taylorGreenVel_apply_one, x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hs : Real.sin (π * (1 / 2)) = 1 := by
        rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two]
      have hc : 0 < Real.cos (π * (1 / 4)) := by
        rw [show π * (1 / 4) = π / 4 by ring, Real.cos_pi_div_four]; positivity
      rw [hs]; nlinarith [mul_pos (Real.exp_pos (-2 * 1 * π ^ 2 * t)) hc,
        sq_nonneg (-(1 * Real.exp (-2 * 1 * π ^ 2 * t)) *
          Real.cos (π * (1 / 2)) * Real.sin (π * (1 / 4)))]
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
      (hg_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hval_pos)))
      (unitSquareDomain.isOpen.mem_nhds hx₀_dom)
    have hball_int : IntegrableOn (fun y : E2 ↦ ‖u t y - v t y‖ ^ 2)
        (unitSquareDomain : Set E2) volume :=
      (hg_cont.continuousOn.integrableOn_compact isCompact_unitSquareBox).mono_set
        (interior_unitSquareBox ▸ interior_subset)
    have hmeas_pos : 0 < volume.real (Metric.ball x₀ r) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨measure_ball_pos volume x₀ hr, measure_ball_lt_top⟩
    have hconst_le : (‖u t x₀ - v t x₀‖ ^ 2 / 2) * volume.real (Metric.ball x₀ r) ≤
        ∫ y in Metric.ball x₀ r, ‖u t y - v t y‖ ^ 2 := by
      rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_on (integrableOn_const (by simp [measure_ball_lt_top.ne]))
        (hball_int.mono_set fun y hy ↦ (hball hy).2) measurableSet_ball
        fun y hy ↦ le_of_lt (hball hy).1
    have hsub_le : ∫ y in Metric.ball x₀ r, ‖u t y - v t y‖ ^ 2 ≤
        ∫ y in (unitSquareDomain : Set E2), ‖u t y - v t y‖ ^ 2 :=
      setIntegral_mono_set hball_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun y hy ↦ (hball hy).2)
    exact lt_of_lt_of_le (mul_pos (half_pos hval_pos) hmeas_pos) (hconst_le.trans hsub_le)
  exact ⟨hu_ns, hv_ns, hbdy, hu_E, hv_Q, hpos, fun t ht ↦
    knopsPayne_aPriori_bound_general zero_lt_one zero_lt_one isOpen_univ (subset_univ _)
      isOpen_univ (subset_univ _) hu_ns hv_ns
      ((contDiff_taylorGreenVel 1 1).contDiffOn.of_le (by simp))
      ((contDiff_taylorGreenVel 1 2).contDiffOn.of_le (by simp))
      (fun s _ ↦ (contDiff_taylorGreenPressure_slice 1 1 s).contDiffOn.of_le (by simp))
      (fun s _ ↦ (contDiff_taylorGreenPressure_slice 1 2 s).contDiffOn.of_le (by simp))
      hbdy hu_E hv_Q le_rfl le_rfl ht⟩

end TaylorGreenWitness

/-! ### Part B: Streamfunction–Vorticity ↔ Velocity–Pressure Bridge -/

section StreamVorticityBridge

private def nsResidual (ν : ℝ) (u : ℝ → E2 → E2) (t : ℝ) (x : E2) : E2 :=
  deriv (fun s ↦ u s x) t + directionalConvection (u t) (u t) x - ν • Δ (u t) x

private lemma partialDeriv_mul {f g : E2 → ℝ} {x : E2} (j : Fin 2)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv j (fun y ↦ f y * g y) x =
      partialDeriv j f x * g x + f x * partialDeriv j g x := by
  rw [partialDeriv_apply, (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, partialDeriv_apply]; ring

private lemma deriv_uncurry_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E2 → E} {Ut : Set ℝ} {Ux : Set E2} (hUt : IsOpen Ut) (hUx : IsOpen Ux)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ut ×ˢ Ux)) {t : ℝ} (ht : t ∈ Ut)
    {x : E2} (hx : x ∈ Ux) :
    HasDerivAt (fun s ↦ f s x) (fderiv ℝ (Function.uncurry f) (t, x) (1, 0)) t := by
  have hda : DifferentiableAt ℝ (Function.uncurry f) (t, x) :=
    (hf.contDiffAt ((hUt.prod hUx).mem_nhds ⟨ht, hx⟩)).differentiableAt one_ne_zero
  have hpair : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, (0 : E2)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact hda.hasFDerivAt.comp_hasDerivAt t hpair

private lemma deriv_partialDeriv_comm {f : ℝ → E2 → ℝ} {Ut : Set ℝ} {Ux : Set E2}
    (hUt : IsOpen Ut) (hUx : IsOpen Ux) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ut ×ˢ Ux))
    (j : Fin 2) {t : ℝ} (ht : t ∈ Ut) {x : E2} (hx : x ∈ Ux) :
    HasDerivAt (fun s ↦ partialDeriv j (f s) x)
      (partialDeriv j (fun y ↦ deriv (fun s ↦ f s y) t) x) t := by
  let U := Function.uncurry f
  let vt : ℝ × E2 := (1, 0); let vx : ℝ × E2 := (0, EuclideanSpace.single j 1)
  have hU_at : ContDiffAt ℝ 2 U (t, x) := hf.contDiffAt ((hUt.prod hUx).mem_nhds ⟨ht, hx⟩)
  have hU_fd : DifferentiableAt ℝ (fderiv ℝ U) (t, x) :=
    (hU_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev_t : (fun s ↦ partialDeriv j (f s) x) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ U (s, x) vx :=
    Filter.eventually_of_mem (hUt.mem_nhds ht) fun s hs ↦ by
      have hda : DifferentiableAt ℝ U (s, x) :=
        (hf.contDiffAt ((hUt.prod hUx).mem_nhds ⟨hs, hx⟩)).differentiableAt (by norm_num)
      have hin : HasFDerivAt (fun y : E2 ↦ (s, y)) (ContinuousLinearMap.inr ℝ ℝ E2) x :=
        (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
      dsimp only; rw [partialDeriv_apply]
      change (fderiv ℝ (U ∘ (s, ·)) x) (EuclideanSpace.single j 1) = _
      rw [(hda.hasFDerivAt.comp x hin).fderiv]; rfl
  have hev_x : (fun y ↦ deriv (fun s ↦ f s y) t) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ U (t, y) vt :=
    Filter.eventually_of_mem (hUx.mem_nhds hx) fun y hy ↦
      (deriv_uncurry_hasDerivAt hUt hUx (hf.of_le (by norm_num)) ht hy).deriv
  have hd_left : HasDerivAt (fun s ↦ fderiv ℝ U (s, x) vx)
      (fderiv ℝ (fderiv ℝ U) (t, x) vt vx) t := by
    have h1 : HasDerivAt (fun s ↦ (s, x)) vt t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    simpa using (hU_fd.hasFDerivAt.comp_hasDerivAt t h1).clm_apply (hasDerivAt_const t vx)
  have hd_right : HasFDerivAt (fun y ↦ fderiv ℝ U (t, y) vt)
      ((fderiv ℝ (fderiv ℝ U) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _) |>.flip vt) x := by
    have h1 : HasFDerivAt (fun y : E2 ↦ (t, y)) (ContinuousLinearMap.inr ℝ ℝ E2) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    exact ((hU_fd.hasFDerivAt.comp x h1).clm_apply (hasFDerivAt_const vt x)).congr_fderiv (by simp)
  have heq : fderiv ℝ (fderiv ℝ U) (t, x) vt vx =
      partialDeriv j (fun y ↦ deriv (fun s ↦ f s y) t) x := by
    rw [partialDeriv_apply, hev_x.fderiv_eq, hd_right.fderiv]
    exact (ContDiffAt.isSymmSndFDerivAt hU_at (by norm_num)).eq vt vx
  exact (hd_left.congr_of_eventuallyEq hev_t).congr_deriv heq

private lemma contDiffOn_nsResidual (ν : ℝ) {u : ℝ → E2 → E2} {Ut : Set ℝ} {Ux : Set E2}
    (hUt : IsOpen Ut) (hUx : IsOpen Ux) (hu_cd : ContDiffOn ℝ 3 (Function.uncurry u) (Ut ×ˢ Ux))
    {t : ℝ} (ht : t ∈ Ut) : ContDiffOn ℝ 1 (nsResidual ν u t) Ux := by
  have hu3 : ContDiffOn ℝ 3 (u t) Ux :=
    hu_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx ↦ ⟨ht, hx⟩
  have hdt : ContDiffOn ℝ 1 (fun x ↦ deriv (fun s ↦ u s x) t) Ux :=
    (((hu_cd.fderiv_of_isOpen (hUt.prod hUx) (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : E2))))).congr fun p hp ↦
        (deriv_uncurry_hasDerivAt hUt hUx (hu_cd.of_le (by norm_num)) hp.1 hp.2).deriv).of_le
      (by norm_num) |>.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hx ↦ ⟨ht, hx⟩
  have hconv : ContDiffOn ℝ 1 (fun x ↦ directionalConvection (u t) (u t) x) Ux :=
    (hu3.fderiv_of_isOpen hUx (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      (hu3.of_le (by norm_num))
  have hlap : ContDiffOn ℝ 1 (Δ (u t)) Ux :=
    (ContDiffOn.sum fun j _ ↦ contDiffOn_partialDeriv hUx
      (contDiffOn_partialDeriv hUx hu3 (m := 2) (by norm_num) j) (m := 1) (by norm_num) j).congr
      fun x hx ↦ laplacian_eq_sum_partialDeriv_of_contDiffAt
        ((hu3.of_le (by norm_num)).contDiffAt (hUx.mem_nhds hx))
  exact (hdt.add hconv).sub (hlap.const_smul ν)

private lemma curl_nsResidual_eq_vorticity_lhs {ν : ℝ} {u : ℝ → E2 → E2} {Ut : Set ℝ} {Ux : Set E2}
    (hUt : IsOpen Ut) (hUx : IsOpen Ux) (hu_cd : ContDiffOn ℝ 3 (Function.uncurry u) (Ut ×ˢ Ux))
    (hdiv : ∀ t ∈ Ut, IsClassicalDivergenceFreeOn Ux (u t)) {t : ℝ} (ht : t ∈ Ut)
    {x : E2} (hx : x ∈ Ux) :
    partialDeriv 0 (fun y ↦ nsResidual ν u t y 1) x -
      partialDeriv 1 (fun y ↦ nsResidual ν u t y 0) x =
      deriv (fun s ↦ vorticity (u s) x) t +
        u t x 0 * partialDeriv 0 (vorticity (u t)) x +
        u t x 1 * partialDeriv 1 (vorticity (u t)) x -
        ν * Δ (vorticity (u t)) x := by
  have hu3 : ContDiffOn ℝ 3 (u t) Ux :=
    hu_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy ↦ ⟨ht, hy⟩
  have hui : ∀ i : Fin 2, ContDiffOn ℝ 3 (fun y ↦ u t y i) Ux := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).contDiff.contDiffOn.comp hu3 (mapsTo_univ _ _)
  have hdt_cd : ContDiffOn ℝ 1 (fun y ↦ deriv (fun s ↦ u s y) t) Ux :=
    (((hu_cd.fderiv_of_isOpen (hUt.prod hUx) (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      (contDiffOn_const (c := ((1 : ℝ), (0 : E2))))).congr fun p hp ↦
        (deriv_uncurry_hasDerivAt hUt hUx (hu_cd.of_le (by norm_num)) hp.1 hp.2).deriv).of_le
      (by norm_num) |>.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy ↦ ⟨ht, hy⟩
  have hconv_cd : ContDiffOn ℝ 1 (fun y ↦ directionalConvection (u t) (u t) y) Ux :=
    (hu3.fderiv_of_isOpen hUx (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply
      (hu3.of_le (by norm_num))
  have hlap_cd : ContDiffOn ℝ 1 (Δ (u t)) Ux :=
    (ContDiffOn.sum fun j _ ↦ contDiffOn_partialDeriv hUx
      (contDiffOn_partialDeriv hUx hu3 (m := 2) (by norm_num) j) (m := 1) (by norm_num) j).congr
      fun y hy ↦ laplacian_eq_sum_partialDeriv_of_contDiffAt
        ((hu3.of_le (by norm_num)).contDiffAt (hUx.mem_nhds hy))
  have hd_dt : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ u s y) t i) x := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).differentiableAt.comp x
      ((hdt_cd.differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds hx))
  have hd_conv : ∀ i : Fin 2,
      DifferentiableAt ℝ (fun y ↦ directionalConvection (u t) (u t) y i) x := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).differentiableAt.comp x
      ((hconv_cd.differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds hx))
  have hd_lap : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ Δ (u t) y i) x := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).differentiableAt.comp x
      ((hlap_cd.differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds hx))
  have hsplit : ∀ j i : Fin 2, partialDeriv j (fun y ↦ nsResidual ν u t y i) x =
      partialDeriv j (fun y ↦ deriv (fun s ↦ u s y) t i) x +
      partialDeriv j (fun y ↦ directionalConvection (u t) (u t) y i) x -
      ν * partialDeriv j (fun y ↦ Δ (u t) y i) x := fun j i ↦ by
    change partialDeriv j (fun y ↦ (deriv (fun s ↦ u s y) t i +
      directionalConvection (u t) (u t) y i) - ν • Δ (u t) y i) x = _
    have hsm : DifferentiableAt ℝ (fun y ↦ ν • Δ (u t) y i) x := (hd_lap i).const_smul ν
    rw [partialDeriv_sub j ((hd_dt i).fun_add (hd_conv i)) hsm,
      partialDeriv_add j (hd_dt i) (hd_conv i), partialDeriv_const_smul j ν (hd_lap i),
      smul_eq_mul]
  have hcurl_dt : partialDeriv 0 (fun y ↦ deriv (fun s ↦ u s y) t 1) x -
      partialDeriv 1 (fun y ↦ deriv (fun s ↦ u s y) t 0) x =
      deriv (fun s ↦ vorticity (u s) x) t := by
    have hui_tu : ∀ i : Fin 2, ContDiffOn ℝ 2 (Function.uncurry fun s y ↦ u s y i) (Ut ×ˢ Ux) :=
      fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).contDiff.contDiffOn.comp hu_cd
        (mapsTo_univ _ _)).of_le (by norm_num)
    have hproj : ∀ i j : Fin 2, partialDeriv j (fun y ↦ deriv (fun s ↦ u s y) t i) x =
        partialDeriv j (fun y ↦ deriv (fun s ↦ u s y i) t) x := fun i j ↦
      partialDeriv_congr_nhds j (Filter.eventually_of_mem (hUx.mem_nhds hx) fun y hy ↦ by
        dsimp only
        have hd := deriv_uncurry_hasDerivAt hUt hUx (hu_cd.of_le (by norm_num)) ht hy
        have h' := (EuclideanSpace.proj (𝕜 := ℝ) i : E2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
        rw [← hd.deriv] at h'; exact h'.deriv.symm)
    rw [hproj 1 0, hproj 0 1, ← ((deriv_partialDeriv_comm hUt hUx (hui_tu 1) 0 ht hx).fun_sub
      (deriv_partialDeriv_comm hUt hUx (hui_tu 0) 1 ht hx)).deriv]; rfl
  have hda_pd : ∀ i j : Fin 2, DifferentiableAt ℝ (partialDeriv j (fun y ↦ u t y i)) x :=
    fun i j ↦ ((contDiffOn_partialDeriv hUx (hui i) (m := 2) (by norm_num) j).differentiableOn
      (by norm_num)).differentiableAt (hUx.mem_nhds hx)
  have hda_ui : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ u t y i) x := fun i ↦
    ((hui i).differentiableOn (by norm_num)).differentiableAt (hUx.mem_nhds hx)
  have hconv_coord : ∀ i : Fin 2, (fun y ↦ directionalConvection (u t) (u t) y i) =ᶠ[𝓝 x]
      fun y ↦ u t y 0 * partialDeriv 0 (fun z ↦ u t z i) y +
        u t y 1 * partialDeriv 1 (fun z ↦ u t z i) y := fun i ↦
    Filter.eventually_of_mem (hUx.mem_nhds hx) fun y hy ↦ by
      dsimp only
      have hdy := (hu3.differentiableOn (by norm_num)).differentiableAt (hUx.mem_nhds hy)
      rw [TauCeti.PDE.directionalConvection_apply]
      have hrepr : u t y = (u t y 0) • EuclideanSpace.single (0 : Fin 2) 1 +
          (u t y 1) • EuclideanSpace.single (1 : Fin 2) 1 := by ext k; fin_cases k <;> simp
      conv_lhs => rw [hrepr, map_add, map_smul, map_smul]
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        ← partialDeriv_apply, ← partialDeriv_apply,
        ← partialDeriv_proj 0 i hdy, ← partialDeriv_proj 1 i hdy]
  have hdiv_x : partialDeriv 0 (fun y ↦ u t y 0) x + partialDeriv 1 (fun y ↦ u t y 1) x = 0 := by
    have hpt := (hdiv t ht).pointwiseDiv_eq_zero hx
    rw [← spatialDiv_eq_pointwiseDiv ((hu3.differentiableOn (by norm_num)).differentiableAt
      (hUx.mem_nhds hx)), spatialDiv_apply, Fin.sum_univ_two] at hpt; exact hpt
  have hsym_u0 :=
    partialDeriv_comm ((hui 0).of_le (by norm_num) |>.contDiffAt (hUx.mem_nhds hx)) 1 0
  have hsym_u1 :=
    partialDeriv_comm ((hui 1).of_le (by norm_num) |>.contDiffAt (hUx.mem_nhds hx)) 0 1
  have hvort_pd : ∀ j : Fin 2, partialDeriv j (vorticity (u t)) x =
      partialDeriv j (partialDeriv 0 (fun y ↦ u t y 1)) x -
        partialDeriv j (partialDeriv 1 (fun y ↦ u t y 0)) x := fun j ↦
    partialDeriv_sub j (hda_pd 1 0) (hda_pd 0 1)
  have hcurl_conv : partialDeriv 0 (fun y ↦ directionalConvection (u t) (u t) y 1) x -
      partialDeriv 1 (fun y ↦ directionalConvection (u t) (u t) y 0) x =
      u t x 0 * partialDeriv 0 (vorticity (u t)) x +
        u t x 1 * partialDeriv 1 (vorticity (u t)) x := by
    rw [partialDeriv_congr_nhds 0 (hconv_coord 1), partialDeriv_congr_nhds 1 (hconv_coord 0),
      partialDeriv_add 0 ((hda_ui 0).fun_mul (hda_pd 1 0)) ((hda_ui 1).fun_mul (hda_pd 1 1)),
      partialDeriv_add 1 ((hda_ui 0).fun_mul (hda_pd 0 0)) ((hda_ui 1).fun_mul (hda_pd 0 1)),
      partialDeriv_mul 0 (hda_ui 0) (hda_pd 1 0), partialDeriv_mul 0 (hda_ui 1) (hda_pd 1 1),
      partialDeriv_mul 1 (hda_ui 0) (hda_pd 0 0), partialDeriv_mul 1 (hda_ui 1) (hda_pd 0 1),
      hvort_pd 0, hvort_pd 1, hsym_u0, hsym_u1]
    linear_combination (partialDeriv 0 (fun y ↦ u t y 1) x -
      partialDeriv 1 (fun y ↦ u t y 0) x) * hdiv_x
  have hvort_cd2 : ContDiffOn ℝ 2 (vorticity (u t)) Ux :=
    (contDiffOn_partialDeriv hUx (hui 1) (m := 2) (by norm_num) 0).sub
      (contDiffOn_partialDeriv hUx (hui 0) (m := 2) (by norm_num) 1)
  have hcurl_lap : partialDeriv 0 (fun y ↦ Δ (u t) y 1) x -
      partialDeriv 1 (fun y ↦ Δ (u t) y 0) x = Δ (vorticity (u t)) x := by
    have hlap_i : ∀ i : Fin 2, (fun y ↦ Δ (u t) y i) =ᶠ[𝓝 x]
        fun y ↦ partialDeriv 0 (partialDeriv 0 (fun z ↦ u t z i)) y +
          partialDeriv 1 (partialDeriv 1 (fun z ↦ u t z i)) y := fun i ↦
      Filter.eventually_of_mem (hUx.mem_nhds hx) fun y hy ↦ by
        dsimp only
        rw [laplacian_vec_apply ((hu3.of_le (by norm_num)).contDiffAt (hUx.mem_nhds hy)) i,
          laplacian_eq_sum_partialDeriv_of_contDiffAt
            ((hui i).of_le (by norm_num) |>.contDiffAt (hUx.mem_nhds hy)), Fin.sum_univ_two]
    have hpd2 : ∀ i j : Fin 2,
        DifferentiableAt ℝ (partialDeriv j (partialDeriv j (fun z ↦ u t z i))) x := fun i j ↦
      ((contDiffOn_partialDeriv hUx (contDiffOn_partialDeriv hUx (hui i) (m := 2) (by norm_num) j)
        (m := 1) (by norm_num) j).differentiableOn one_ne_zero).differentiableAt (hUx.mem_nhds hx)
    have hpd_cd2 : ∀ i j : Fin 2, ContDiffAt ℝ 2 (partialDeriv j (fun z ↦ u t z i)) x := fun i j ↦
      (contDiffOn_partialDeriv hUx (hui i) (m := 2) (by norm_num) j).contDiffAt (hUx.mem_nhds hx)
    have hs1 : partialDeriv 0 (partialDeriv 1 (partialDeriv 1 (fun z ↦ u t z 1))) x =
        partialDeriv 1 (partialDeriv 1 (partialDeriv 0 (fun z ↦ u t z 1))) x := by
      rw [partialDeriv_comm (hpd_cd2 1 1) 0 1]
      exact partialDeriv_congr_nhds 1 (Filter.eventually_of_mem (hUx.mem_nhds hx) fun y hy ↦
        partialDeriv_comm ((hui 1).of_le (by norm_num) |>.contDiffAt (hUx.mem_nhds hy)) 0 1)
    have hs0 : partialDeriv 1 (partialDeriv 0 (partialDeriv 0 (fun z ↦ u t z 0))) x =
        partialDeriv 0 (partialDeriv 0 (partialDeriv 1 (fun z ↦ u t z 0))) x := by
      rw [partialDeriv_comm (hpd_cd2 0 0) 1 0]
      exact partialDeriv_congr_nhds 0 (Filter.eventually_of_mem (hUx.mem_nhds hx) fun y hy ↦
        partialDeriv_comm ((hui 0).of_le (by norm_num) |>.contDiffAt (hUx.mem_nhds hy)) 1 0)
    have hv_pp : ∀ j : Fin 2, partialDeriv j (partialDeriv j (vorticity (u t))) x =
        partialDeriv j (partialDeriv j (partialDeriv 0 (fun z ↦ u t z 1))) x -
          partialDeriv j (partialDeriv j (partialDeriv 1 (fun z ↦ u t z 0))) x := fun j ↦ by
      have hev : partialDeriv j (vorticity (u t)) =ᶠ[𝓝 x]
          fun y ↦ partialDeriv j (partialDeriv 0 (fun z ↦ u t z 1)) y -
            partialDeriv j (partialDeriv 1 (fun z ↦ u t z 0)) y :=
        Filter.eventually_of_mem (hUx.mem_nhds hx) fun y hy ↦ partialDeriv_sub j
          (((contDiffOn_partialDeriv hUx (hui 1) (m := 2) (by norm_num) 0).differentiableOn
            (by norm_num)).differentiableAt (hUx.mem_nhds hy))
          (((contDiffOn_partialDeriv hUx (hui 0) (m := 2) (by norm_num) 1).differentiableOn
            (by norm_num)).differentiableAt (hUx.mem_nhds hy))
      rw [partialDeriv_congr_nhds j hev]
      exact partialDeriv_sub j
        (((contDiffOn_partialDeriv hUx
          (contDiffOn_partialDeriv hUx (hui 1) (m := 2) (by norm_num) 0)
          (m := 1) (by norm_num) j).differentiableOn one_ne_zero).differentiableAt
            (hUx.mem_nhds hx))
        (((contDiffOn_partialDeriv hUx
          (contDiffOn_partialDeriv hUx (hui 0) (m := 2) (by norm_num) 1)
          (m := 1) (by norm_num) j).differentiableOn one_ne_zero).differentiableAt
            (hUx.mem_nhds hx))
    rw [partialDeriv_congr_nhds 0 (hlap_i 1), partialDeriv_congr_nhds 1 (hlap_i 0),
      partialDeriv_add 0 (hpd2 1 0) (hpd2 1 1), partialDeriv_add 1 (hpd2 0 0) (hpd2 0 1),
      laplacian_eq_sum_partialDeriv_of_contDiffAt (hvort_cd2.contDiffAt (hUx.mem_nhds hx)),
      Fin.sum_univ_two, hv_pp 0, hv_pp 1, hs1, hs0]; ring
  rw [hsplit 0 1, hsplit 1 0]; linear_combination hcurl_dt + hcurl_conv - ν * hcurl_lap

/-- **Velocity–pressure to vorticity equation.** Taking the 2D curl of a $C^3$ classical unforced
Navier–Stokes solution $(u, p)$ with $C^2$ pressure eliminates $\nabla p$ via Schwarz symmetry and
yields the scalar vorticity transport equation $\omega_t + u_0 \omega_x + u_1 \omega_y -
\nu \Delta \omega = 0$. -/
theorem IsClassicalNavierStokesOn.vorticity_eq {ν : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {Ut : Set ℝ} {Ux : Set (EuclideanSpace ℝ (Fin 2))}
    (hUt : IsOpen Ut) (hUx : IsOpen Ux)
    (hu_ns : IsClassicalNavierStokesOn ν 0 Ut Ux (Function.uncurry u) (Function.uncurry p))
    (hu_cd : ContDiffOn ℝ 3 (Function.uncurry u) (Ut ×ˢ Ux))
    (hp_cd : ∀ t ∈ Ut, ContDiffOn ℝ 2 (p t) Ux) {t : ℝ} (ht : t ∈ Ut)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ux) :
    deriv (fun s ↦ vorticity (u s) x) t +
      u t x 0 * partialDeriv 0 (vorticity (u t)) x +
      u t x 1 * partialDeriv 1 (vorticity (u t)) x -
      ν * Δ (vorticity (u t)) x = 0 := by
  rw [← curl_nsResidual_eq_vorticity_lhs hUt hUx hu_cd (fun s hs ↦ (hu_ns s hs).2.1) ht hx]
  have hres_eq : ∀ i : Fin 2, (fun y ↦ nsResidual ν u t y i) =ᶠ[𝓝 x]
      fun y ↦ -partialDeriv i (p t) y := fun i ↦
    Filter.eventually_of_mem (hUx.mem_nhds hx) fun y hy ↦ by
      dsimp only
      have h0 : nsResidual ν u t y + ∇ (p t) y = 0 := by
        simpa only [nsResidual, Function.uncurry_apply_pair, Pi.zero_apply] using
          ((hu_ns t ht).2.2.2 y hy).2
      rw [eq_neg_of_add_eq_zero_left h0, PiLp.neg_apply, ← spatialGrad_eq_gradient,
        spatialGrad_apply]
  rw [partialDeriv_congr_nhds 0 (hres_eq 1), partialDeriv_congr_nhds 1 (hres_eq 0),
    partialDeriv_neg, partialDeriv_neg,
    partialDeriv_comm ((hp_cd t ht).contDiffAt (hUx.mem_nhds hx)) 0 1, sub_self]

/-! #### Radial Poincaré Lemma for Curl-Free $C^1$ Planar Vector Fields -/

private def radialPotential (F : E2 → E2) (c x : E2) : ℝ :=
  -∫ s in Icc (0 : ℝ) 1, ⟪F (c + s • (x - c)), x - c⟫_ℝ

private lemma radialPotential_hasFDerivAt {F : E2 → E2} {Ux : Set E2} {c : E2}
    (hUx_open : IsOpen Ux) (hUx_conv : Convex ℝ Ux) (hc : c ∈ Ux) (hF : ContDiffOn ℝ 1 F Ux)
    {x : E2} (hx : x ∈ Ux) :
    HasFDerivAt (radialPotential F c)
      (-∫ s in Icc (0 : ℝ) 1,
        fderiv ℝ (fun y ↦ ⟪F (c + s • (y - c)), y - c⟫_ℝ) x) x := by
  have hseg : ∀ p : E2 × ℝ, p ∈ Ux ×ˢ Icc (0 : ℝ) 1 → c + p.2 • (p.1 - c) ∈ Ux := fun p hp ↦ by
    have heq : c + p.2 • (p.1 - c) = (1 - p.2) • c + p.2 • p.1 := by module
    rw [heq]; exact hUx_conv hc hp.1 (sub_nonneg.mpr hp.2.2) hp.2.1 (by ring)
  have hH_cd : ContDiffOn ℝ 1 (fun p : E2 × ℝ ↦ ⟪F (c + p.2 • (p.1 - c)), p.1 - c⟫_ℝ)
      (Ux ×ˢ Icc (0 : ℝ) 1) :=
    (hF.comp (contDiffOn_const.add (contDiffOn_snd.smul (contDiffOn_fst.sub contDiffOn_const)))
      hseg).inner ℝ (contDiffOn_fst.sub contDiffOn_const)
  exact (hasFDerivAt_integral_of_contDiffOn (μ := volume) (hUx_open.mem_nhds hx)
    isCompact_Icc isCompact_Icc.measure_lt_top.ne Subset.rfl hH_cd).neg

private lemma radialPotential_fderiv_integrand {F : E2 → E2} {Ux : Set E2} {c : E2}
    (hUx_open : IsOpen Ux) (hUx_conv : Convex ℝ Ux) (hc : c ∈ Ux) (hF : ContDiffOn ℝ 1 F Ux)
    {x : E2} (hx : x ∈ Ux) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    HasFDerivAt (fun y : E2 ↦ ⟪F (c + s • (y - c)), y - c⟫_ℝ)
      ((innerSL ℝ (F (c + s • (x - c)))) +
        ((innerSL ℝ (x - c)).comp (s • fderiv ℝ F (c + s • (x - c))))) x := by
  have hmem : c + s • (x - c) ∈ Ux := by
    have heq : c + s • (x - c) = (1 - s) • c + s • x := by module
    rw [heq]; exact hUx_conv hc hx (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hF_da : DifferentiableAt ℝ F (c + s • (x - c)) :=
    (hF.differentiableOn one_ne_zero).differentiableAt (hUx_open.mem_nhds hmem)
  have hlin : HasFDerivAt (fun y : E2 ↦ c + s • (y - c))
      (s • ContinuousLinearMap.id ℝ E2) x := by
    simpa using (((hasFDerivAt_id x).sub_const c).const_smul s).const_add c
  have hcomp : HasFDerivAt (fun y : E2 ↦ F (c + s • (y - c)))
      (s • fderiv ℝ F (c + s • (x - c))) x := by
    have h1 := hF_da.hasFDerivAt.comp x hlin
    exact h1.congr_fderiv (by ext v; simp)
  exact (hcomp.inner ℝ ((hasFDerivAt_id x).sub_const c)).congr_fderiv (by
    ext v; simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, id_eq]
    rw [real_inner_smul_left, real_inner_comm _ (x - c)])

private lemma contDiffOn_one_radialPotential {F : E2 → E2} {Ux : Set E2} {c : E2}
    (hUx_open : IsOpen Ux) (hUx_conv : Convex ℝ Ux) (hc : c ∈ Ux) (hF : ContDiffOn ℝ 1 F Ux) :
    ContDiffOn ℝ 1 (radialPotential F c) Ux := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hUx_open]
  refine ⟨fun x hx ↦ (radialPotential_hasFDerivAt hUx_open hUx_conv hc hF hx).differentiableAt
    |>.differentiableWithinAt, by simp, contDiffOn_zero.mpr ?_⟩
  let D : E2 → ℝ → (E2 →L[ℝ] ℝ) := fun x s ↦
    (innerSL ℝ (F (c + s • (x - c)))) +
      ((innerSL ℝ (x - c)).comp (s • fderiv ℝ F (c + s • (x - c))))
  have hD_cont : ContinuousOn (Function.uncurry D) (Ux ×ˢ Icc (0 : ℝ) 1) := by
    have hseg : ∀ p : E2 × ℝ, p ∈ Ux ×ˢ Icc (0 : ℝ) 1 → c + p.2 • (p.1 - c) ∈ Ux := fun p hp ↦ by
      have heq : c + p.2 • (p.1 - c) = (1 - p.2) • c + p.2 • p.1 := by module
      rw [heq]; exact hUx_conv hc hp.1 (sub_nonneg.mpr hp.2.2) hp.2.1 (by ring)
    have hmap : ContinuousOn (fun p : E2 × ℝ ↦ c + p.2 • (p.1 - c)) (Ux ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_const.add (continuousOn_snd.smul (continuousOn_fst.sub continuousOn_const))
    have hfdF : ContinuousOn (fderiv ℝ F) Ux :=
      (hF.fderiv_of_isOpen hUx_open (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    exact ((innerSL ℝ).continuous.comp_continuousOn (hF.continuousOn.comp hmap hseg)).add
      ((ContinuousLinearMap.compL ℝ E2 E2 ℝ).continuous₂.comp_continuousOn
        (((innerSL ℝ).continuous.comp_continuousOn (continuousOn_fst.sub continuousOn_const)).prodMk
          (continuousOn_snd.smul (hfdF.comp hmap hseg))))
  have hfeq : Set.EqOn (fderiv ℝ (radialPotential F c))
      (fun x ↦ -∫ s in Icc (0 : ℝ) 1, D x s) Ux := fun x hx ↦ by
    rw [(radialPotential_hasFDerivAt hUx_open hUx_conv hc hF hx).fderiv]
    exact congrArg Neg.neg (setIntegral_congr_fun measurableSet_Icc fun s hs ↦
      (radialPotential_fderiv_integrand hUx_open hUx_conv hc hF hx hs).fderiv)
  refine ContinuousOn.congr (ContinuousOn.neg fun x hx ↦ ?_) hfeq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUx_open x hx
  have hcb_sub : Metric.closedBall x (r / 2) ⊆ Ux :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall x (r / 2)).prod isCompact_Icc).exists_bound_of_continuousOn
    (hD_cont.mono (Set.prod_mono_left hcb_sub))
  exact (MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ M)
    (Filter.eventually_of_mem (Metric.closedBall_mem_nhds x (half_pos hr)) fun y hy ↦
      (hD_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦ ⟨hcb_sub hy, hs⟩).aestronglyMeasurable measurableSet_Icc)
    (Filter.eventually_of_mem (Metric.closedBall_mem_nhds x (half_pos hr)) fun y hy ↦
      (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs ↦ hM (y, s) ⟨hy, hs⟩))
    (integrableOn_const (by simp))
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun s hs ↦
      (hD_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨hy, hs⟩).continuousAt (hUx_open.mem_nhds hx)))).continuousWithinAt

private lemma gradient_radialPotential_eq_neg {F : E2 → E2} {Ux Ω : Set E2} {c : E2}
    (hUx_open : IsOpen Ux) (hUx_conv : Convex ℝ Ux) (hΩ_sub : Ω ⊆ Ux)
    (hΩ_conv : Convex ℝ Ω) (hc : c ∈ Ω) (hF : ContDiffOn ℝ 1 F Ux)
    (hcurl : ∀ y ∈ Ω, partialDeriv 0 (fun z ↦ F z 1) y = partialDeriv 1 (fun z ↦ F z 0) y)
    {x : E2} (hx : x ∈ Ω) : ∇ (radialPotential F c) x = -F x := by
  have hfd := radialPotential_hasFDerivAt hUx_open hUx_conv (hΩ_sub hc) hF (hΩ_sub hx)
  have hsym : ∀ y ∈ Ω, ∀ a b : E2, ⟪fderiv ℝ F y a, b⟫_ℝ = ⟪fderiv ℝ F y b, a⟫_ℝ :=
    fun y hy a b ↦ by
      have hdy := (hF.differentiableOn one_ne_zero).differentiableAt (hUx_open.mem_nhds (hΩ_sub hy))
      have happly : ∀ v w : E2, ⟪fderiv ℝ F y v, w⟫_ℝ =
          w 0 * (v 0 * partialDeriv 0 (fun z ↦ F z 0) y + v 1 * partialDeriv 1 (fun z ↦ F z 0) y) +
          w 1 * (v 0 * partialDeriv 0 (fun z ↦ F z 1) y + v 1 * partialDeriv 1 (fun z ↦ F z 1) y) :=
        fun v w ↦ by
          have hv : v = v 0 • EuclideanSpace.single (0 : Fin 2) 1 +
              v 1 • EuclideanSpace.single (1 : Fin 2) 1 := by ext k; fin_cases k <;> simp
          rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]
          conv_lhs => rw [hv, map_add, map_smul, map_smul]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← partialDeriv_apply,
            ← partialDeriv_proj 0 0 hdy, ← partialDeriv_proj 1 0 hdy,
            ← partialDeriv_proj 0 1 hdy, ← partialDeriv_proj 1 1 hdy]
      rw [happly a b, happly b a, hcurl y hy]; ring
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_gradient_left, hfd.fderiv, neg_apply]
  have hint_D : IntegrableOn (fun s : ℝ ↦
      fderiv ℝ (fun y ↦ ⟪F (c + s • (y - c)), y - c⟫_ℝ) x) (Icc (0 : ℝ) 1) volume := by
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, c + s • (x - c) ∈ Ux := fun s hs ↦ by
      have heq : c + s • (x - c) = (1 - s) • c + s • x := by module
      rw [heq]; exact hUx_conv (hΩ_sub hc) (hΩ_sub hx) (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hmap : ContinuousOn (fun s : ℝ ↦ c + s • (x - c)) (Icc (0 : ℝ) 1) :=
      continuousOn_const.add (continuousOn_id.smul continuousOn_const)
    have hfdF : ContinuousOn (fderiv ℝ F) Ux :=
      (hF.fderiv_of_isOpen hUx_open (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    have hcont : ContinuousOn (fun s : ℝ ↦ (innerSL ℝ (F (c + s • (x - c)))) +
        ((innerSL ℝ (x - c)).comp (s • fderiv ℝ F (c + s • (x - c))))) (Icc (0 : ℝ) 1) :=
      ((innerSL ℝ).continuous.comp_continuousOn (hF.continuousOn.comp hmap hseg)).add
        ((ContinuousLinearMap.compL ℝ E2 E2 ℝ).continuous₂.comp_continuousOn
          (continuousOn_const.prodMk (continuousOn_id.smul (hfdF.comp hmap hseg))))
    exact (hcont.congr fun s hs ↦ (radialPotential_fderiv_integrand hUx_open hUx_conv
      (hΩ_sub hc) hF (hΩ_sub hx) hs).fderiv).integrableOn_compact isCompact_Icc
  rw [ContinuousLinearMap.integral_apply hint_D v, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h01]
  have hseg_Ω : ∀ s ∈ Icc (0 : ℝ) 1, c + s • (x - c) ∈ Ω := fun s hs ↦ by
    have heq : c + s • (x - c) = (1 - s) • c + s • x := by module
    rw [heq]; exact hΩ_conv hc hx (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hderiv_s : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ ↦ r * ⟪F (c + r • (x - c)), v⟫_ℝ)
        (fderiv ℝ (fun y ↦ ⟪F (c + s • (y - c)), y - c⟫_ℝ) x v) s := fun s hs ↦ by
    have hmem := hseg_Ω s hs
    have hF_da := (hF.differentiableOn one_ne_zero).differentiableAt (hUx_open.mem_nhds
      (hΩ_sub hmem))
    have hγ : HasDerivAt (fun r : ℝ ↦ c + r • (x - c)) (x - c) s := by
      simpa using ((hasDerivAt_id s).smul_const (x - c)).const_add c
    have hcomp : HasDerivAt (fun r : ℝ ↦ ⟪F (c + r • (x - c)), v⟫_ℝ)
        (⟪fderiv ℝ F (c + s • (x - c)) (x - c), v⟫_ℝ) s := by
      simpa using ((hF_da.hasFDerivAt.comp_hasDerivAt s hγ).inner ℝ (hasDerivAt_const s v))
    refine ((hasDerivAt_id s).fun_mul hcomp).congr_deriv ?_
    rw [(radialPotential_fderiv_integrand hUx_open hUx_conv (hΩ_sub hc) hF (hΩ_sub hx) hs).fderiv]
    simp only [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      real_inner_smul_right, id_eq]
    rw [one_mul, hsym _ hmem (x - c) v, real_inner_comm (x - c)]
  have hcongr : EqOn (fun s ↦ fderiv ℝ (fun y ↦ ⟪F (c + s • (y - c)), y - c⟫_ℝ) x v)
      (deriv fun r : ℝ ↦ r * ⟪F (c + r • (x - c)), v⟫_ℝ) (uIcc (0 : ℝ) 1) := fun s hs ↦
    (hderiv_s s (uIcc_of_le h01 ▸ hs)).deriv.symm
  have hint_v : IntervalIntegrable (deriv fun r : ℝ ↦ r * ⟪F (c + r • (x - c)), v⟫_ℝ)
      volume 0 1 := by
    have h1 : IntervalIntegrable (fun s ↦ fderiv ℝ (fun y ↦ ⟪F (c + s • (y - c)), y - c⟫_ℝ) x v)
        volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h01).mpr
        ((ContinuousLinearMap.apply ℝ ℝ v).integrable_comp hint_D)
    exact h1.congr fun s hs ↦
      hcongr (uIcc_of_le h01 ▸ Set.Ioc_subset_Icc_self (uIoc_of_le h01 ▸ hs))
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_deriv_eq_sub
      (fun s hs ↦ (hderiv_s s (uIcc_of_le h01 ▸ hs)).differentiableAt) hint_v]
  simp [inner_neg_left]

/-- **Vorticity equation to velocity–pressure Navier–Stokes (Poincaré pressure reconstruction).**
On an open convex neighborhood `Ux ⊇ unitSquareBox`, any $C^3$ divergence-free velocity field
solving the 2D vorticity PDE admits a $C^1$ spatial pressure field `p t` on `Ux` such that
`(u, p)` is a classical unforced 2D Navier–Stokes solution on `Ut × unitSquareDomain`. -/
theorem exists_pressure_of_vorticity_eq {ν : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Ut : Set ℝ} {Ux : Set (EuclideanSpace ℝ (Fin 2))}
    (hUt : IsOpen Ut) (hUx_open : IsOpen Ux) (hUx_conv : Convex ℝ Ux)
    (hUx_sub : unitSquareBox ⊆ Ux)
    (hu_cd : ContDiffOn ℝ 3 (Function.uncurry u) (Ut ×ˢ Ux))
    (hdiv : ∀ t ∈ Ut, IsClassicalDivergenceFreeOn Ux (u t))
    (hvort : ∀ t ∈ Ut, ∀ x ∈ Ux,
      deriv (fun s ↦ vorticity (u s) x) t +
        u t x 0 * partialDeriv 0 (vorticity (u t)) x +
        u t x 1 * partialDeriv 1 (vorticity (u t)) x -
        ν * Δ (vorticity (u t)) x = 0) :
    ∃ p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ,
      (∀ t ∈ Ut, ContDiffOn ℝ 1 (p t) Ux) ∧
      IsClassicalNavierStokesOn ν 0 Ut (unitSquareDomain : Set _)
        (Function.uncurry u) (Function.uncurry p) := by
  let c : E2 := !₂[1 / 2, 1 / 2]
  have hc_dom : c ∈ (unitSquareDomain : Set E2) := by
    rw [SetLike.mem_coe, mem_unitSquareDomain_iff]; intro i; fin_cases i <;> norm_num [c]
  have hdom_sub : (unitSquareDomain : Set E2) ⊆ Ux :=
    (interior_unitSquareBox ▸ interior_subset).trans hUx_sub
  refine ⟨fun t x ↦ radialPotential (nsResidual ν u t) c x, fun t ht ↦
    contDiffOn_one_radialPotential hUx_open hUx_conv (hdom_sub hc_dom)
      (contDiffOn_nsResidual ν hUt hUx_open hu_cd ht), fun t ht ↦ ?_⟩
  have hres_cd := contDiffOn_nsResidual ν hUt hUx_open hu_cd ht
  have hp_cd := contDiffOn_one_radialPotential hUx_open hUx_conv (hdom_sub hc_dom) hres_cd
  have hcurl : ∀ y ∈ Ux, partialDeriv 0 (fun z ↦ nsResidual ν u t z 1) y =
      partialDeriv 1 (fun z ↦ nsResidual ν u t z 0) y := fun y hy ↦ sub_eq_zero.mp <| by
    rw [curl_nsResidual_eq_vorticity_lhs hUt hUx_open hu_cd hdiv ht hy]; exact hvort t ht y hy
  refine ⟨(hu_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hx ↦ ⟨ht, hdom_sub hx⟩).of_le (by norm_num),
    ⟨(hdiv t ht).differentiableOn.mono hdom_sub, fun x hx ↦
      (hdiv t ht).pointwiseDiv_eq_zero (hdom_sub hx)⟩,
    (hp_cd.differentiableOn one_ne_zero).mono hdom_sub, fun x hx ↦
      ⟨(deriv_uncurry_hasDerivAt hUt hUx_open (hu_cd.of_le (by norm_num)) ht
        (hdom_sub hx)).differentiableAt, ?_⟩⟩
  have hgrad := gradient_radialPotential_eq_neg hUx_open hUx_conv Subset.rfl hUx_conv
    (hdom_sub hc_dom) hres_cd hcurl (hdom_sub hx)
  change nsResidual ν u t x + ∇ (radialPotential (nsResidual ν u t) c) x = 0
  rw [hgrad, add_neg_cancel]

private lemma convex_unitSquareDomain : Convex ℝ (unitSquareDomain : Set E2) := by
  intro x hx y hy a b ha hb hab
  rw [SetLike.mem_coe, mem_unitSquareDomain_iff] at hx hy ⊢
  intro i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [hb1]; exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩
  · exact ⟨by nlinarith [(hx i).1, (hy i).1], by nlinarith [(hx i).2, (hy i).2]⟩

/-- **Knops–Payne a priori backward stability bound directly for smooth `IsStreamVorticityNS`
solutions.** Reconstructs classical pressures on `Ioo 0 T × unitSquareDomain` via the radial
Poincaré lemma and applies `knopsPayne_aPriori_bound` on interior subintervals $[\varepsilon,
T - \varepsilon]$ before passing to the limit $\varepsilon \to 0^+$. -/
theorem knopsPayne_streamVorticity_aPriori_bound {ν T E Q M δ : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {ψ₁ ψ₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u v : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vort₁ vort₂ : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {Ut : Set ℝ} {Ux : Set (EuclideanSpace ℝ (Fin 2))}
    (hUt_open : IsOpen Ut) (hUt_sub : Icc 0 T ⊆ Ut)
    (hUx_open : IsOpen Ux) (hUx_conv : Convex ℝ Ux) (hUx_sub : unitSquareBox ⊆ Ux)
    (hu_sv : IsStreamVorticityNS ν T ψ₁ u vort₁) (hv_sv : IsStreamVorticityNS ν T ψ₂ v vort₂)
    (hu_cd : ContDiffOn ℝ 3 (Function.uncurry u) (Ut ×ˢ Ux))
    (hv_cd : ContDiffOn ℝ 3 (Function.uncurry v) (Ut ×ˢ Ux))
    (hu_E : InClassE E T u) (hv_Q : InClassQ Q T v)
    (hM : nsDiffEnergy u v 0 ≤ M) (hδ : nsDiffEnergy u v T ≤ δ)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    nsDiffEnergy u v t ≤ kpGamma E Q ν t T *
      M ^ (1 - kpMu (kpA E ν) T t) * δ ^ kpMu (kpA E ν) T t := by
  have ha_pos : 0 < kpA E ν := kpA_pos E hν
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [hM]
  rcases eq_or_lt_of_le ht.2 with rfl | htT
  · simp [kpMu_one ha_pos.ne' hT.ne', kpGamma_T hν.ne' hT.ne', hδ]
  let c : E2 := !₂[1 / 2, 1 / 2]
  have hc_dom : c ∈ (unitSquareDomain : Set E2) := by
    rw [SetLike.mem_coe, mem_unitSquareDomain_iff]; intro i; fin_cases i <;> norm_num [c]
  have hdom_sub : (unitSquareDomain : Set E2) ⊆ Ux :=
    (interior_unitSquareBox ▸ interior_subset).trans hUx_sub
  have hmk_ns : ∀ {ψ : ℝ → E2 → ℝ} {w : ℝ → E2 → E2} {vort : ℝ → E2 → ℝ},
      IsStreamVorticityNS ν T ψ w vort → ContDiffOn ℝ 3 (Function.uncurry w) (Ut ×ˢ Ux) →
      ∃ p : ℝ → E2 → ℝ, (∀ s ∈ Ut, ContDiffOn ℝ 1 (p s) Ux) ∧
        IsClassicalNavierStokesOn ν 0 (Ioo 0 T) (unitSquareDomain : Set _)
          (Function.uncurry w) (Function.uncurry p) := fun {ψ w vort} hsv hcd ↦ by
    refine ⟨fun s x ↦ radialPotential (nsResidual ν w s) c x, fun s hs ↦
      contDiffOn_one_radialPotential hUx_open hUx_conv (hdom_sub hc_dom)
        (contDiffOn_nsResidual ν hUt_open hUx_open hcd hs), fun s hs ↦ ?_⟩
    have hs_Ut : s ∈ Ut := hUt_sub (Ioo_subset_Icc_self hs)
    have hres_cd := contDiffOn_nsResidual ν hUt_open hUx_open hcd hs_Ut
    have hp_cd := contDiffOn_one_radialPotential hUx_open hUx_conv (hdom_sub hc_dom) hres_cd
    have hvort_eq : ∀ r ∈ Icc 0 T, ∀ y ∈ unitSquareDomain, vorticity (w r) y = vort r y :=
      fun r hr y hy ↦ by
        obtain ⟨hψ_cd, _, _, _, _, hkin, _⟩ := hsv.1 r hr
        have hnhds : w r =ᶠ[𝓝 y] streamVel (ψ r) :=
          Filter.eventually_of_mem (unitSquareDomain.isOpen.mem_nhds hy) fun z hz ↦ (hkin z hz).1
        have hv1 : vorticity (w r) y = vorticity (streamVel (ψ r)) y := by
          rw [vorticity_apply, vorticity_apply,
            partialDeriv_congr_nhds 0 (hnhds.mono fun z hz ↦ congrArg (· 1) hz),
            partialDeriv_congr_nhds 1 (hnhds.mono fun z hz ↦ congrArg (· 0) hz)]
        rw [hv1, vorticity_streamVel_eq_neg_laplacian
          (hψ_cd.contDiffAt (unitSquareDomain.isOpen.mem_nhds hy)), (hkin y hy).2, neg_neg]
    have hcurl : ∀ y ∈ (unitSquareDomain : Set E2),
        partialDeriv 0 (fun z ↦ nsResidual ν w s z 1) y =
        partialDeriv 1 (fun z ↦ nsResidual ν w s z 0) y := fun y hy ↦ sub_eq_zero.mp <| by
      rw [curl_nsResidual_eq_vorticity_lhs isOpen_Ioo unitSquareDomain.isOpen
        (hcd.mono (Set.prod_mono (Ioo_subset_Icc_self.trans hUt_sub) hdom_sub))
        (fun r hr ↦ hsv.isClassicalDivergenceFreeOn (Ioo_subset_Icc_self hr)) hs hy]
      have hev_t : (fun r ↦ vorticity (w r) y) =ᶠ[𝓝 s] fun r ↦ vort r y :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦
          hvort_eq r (Ioo_subset_Icc_self hr) y hy
      have hev_x : vorticity (w s) =ᶠ[𝓝 y] vort s :=
        Filter.eventually_of_mem (unitSquareDomain.isOpen.mem_nhds hy) fun z hz ↦
          hvort_eq s (Ioo_subset_Icc_self hs) z hz
      have hlap_eq : Δ (vorticity (w s)) y = Δ (vort s) y := by
        have hws : ContDiffOn ℝ 3 (w s) Ux :=
          hcd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz ↦ ⟨hs_Ut, hz⟩
        have hcd_v : ContDiffAt ℝ 2 (vorticity (w s)) y :=
          ((contDiffOn_partialDeriv hUx_open ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :
              E2 →L[ℝ] ℝ).contDiff.contDiffOn.comp hws (mapsTo_univ _ _)) (m :=
                2) (by norm_num) 0).sub
            (contDiffOn_partialDeriv hUx_open ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :
              E2 →L[ℝ] ℝ).contDiff.contDiffOn.comp hws (mapsTo_univ _ _)) (m := 2) (by norm_num)
              1)).contDiffAt (hUx_open.mem_nhds (hdom_sub hy))
        have hcd_ω : ContDiffAt ℝ 2 (vort s) y :=
          (hsv.1 s (Ioo_subset_Icc_self hs)).2.2.2.1.contDiffAt
            (unitSquareDomain.isOpen.mem_nhds hy)
        rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hcd_v,
          laplacian_eq_sum_partialDeriv_of_contDiffAt hcd_ω, Fin.sum_univ_two, Fin.sum_univ_two]
        have h2 : ∀ j : Fin 2, partialDeriv j (partialDeriv j (vorticity (w s))) y =
            partialDeriv j (partialDeriv j (vort s)) y := fun j ↦
          partialDeriv_congr_nhds j (Filter.eventually_of_mem (unitSquareDomain.isOpen.mem_nhds hy)
            fun z hz ↦ partialDeriv_congr_nhds j
              (Filter.eventually_of_mem (unitSquareDomain.isOpen.mem_nhds hz)
                fun z' hz' ↦ hvort_eq s (Ioo_subset_Icc_self hs) z' hz'))
        rw [h2 0, h2 1]
      rw [hev_t.deriv_eq, partialDeriv_congr_nhds 0 hev_x, partialDeriv_congr_nhds 1 hev_x, hlap_eq]
      exact (hsv.2 s (Ioo_subset_Ioc_self hs) y hy).2
    refine ⟨(hcd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ hx ↦ ⟨hs_Ut, hdom_sub hx⟩).of_le (by norm_num),
      hsv.isClassicalDivergenceFreeOn (Ioo_subset_Icc_self hs),
      (hp_cd.differentiableOn one_ne_zero).mono hdom_sub, fun x hx ↦
        ⟨(deriv_uncurry_hasDerivAt hUt_open hUx_open (hcd.of_le (by norm_num)) hs_Ut
          (hdom_sub hx)).differentiableAt, ?_⟩⟩
    have hgrad := gradient_radialPotential_eq_neg hUx_open hUx_conv hdom_sub
      convex_unitSquareDomain hc_dom hres_cd hcurl hx
    change nsResidual ν w s x + ∇ (radialPotential (nsResidual ν w s) c) x = 0
    rw [hgrad, add_neg_cancel]
  obtain ⟨p₁, hp₁_cd, hu_ns⟩ := hmk_ns hu_sv hu_cd
  obtain ⟨p₂, hp₂_cd, hv_ns⟩ := hmk_ns hv_sv hv_cd
  have hF_cont : ContinuousOn (nsDiffEnergy u v) Ut := fun s hs ↦ by
    have hcd_w : ContDiffOn ℝ 1 (Function.uncurry fun r x ↦ ‖u r x - v r x‖ ^ 2) (Ut ×ˢ Ux) :=
      ((hu_cd.sub hv_cd).norm_sq ℝ).of_le (by norm_num)
    have hfd := hasFDerivAt_integral_of_contDiffOn (μ := volume) (hUt_open.mem_nhds hs)
      isCompact_unitSquareBox isCompact_unitSquareBox.measure_lt_top.ne Subset.rfl
      (hcd_w.mono (Set.prod_mono_right hUx_sub))
    rw [show nsDiffEnergy u v = fun r ↦ ∫ x in unitSquareBox, ‖u r x - v r x‖ ^ 2 from
      funext (nsDiffEnergy_eq_integral_unitSquareBox u v)]
    exact hfd.continuousAt.continuousWithinAt
  have hbound_eta : ∀ η > 0, nsDiffEnergy u v t ≤
      kpGamma E Q ν t T * (M + η) ^ (1 - kpMu (kpA E ν) T t) * (δ + η) ^ kpMu (kpA E ν) T t := by
    intro η hη
    have hMη : 0 < M + η := by linarith [nsDiffEnergy_nonneg u v 0]
    have hδη : 0 < δ + η := by linarith [nsDiffEnergy_nonneg u v T]
    have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hev_F0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), nsDiffEnergy u v ε ≤ M + η :=
      (((hF_cont.continuousAt (hUt_open.mem_nhds (hUt_sub ⟨le_rfl, hT.le⟩))).tendsto.mono_left
        nhdsWithin_le_nhds).eventually (gt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    have hev_FT : ∀ᶠ ε in 𝓝[>] (0 : ℝ), nsDiffEnergy u v (T - ε) ≤ δ + η := by
      have hsub : Tendsto (fun ε : ℝ ↦ T - ε) (𝓝[>] 0) (𝓝 T) := by
        simpa using (tendsto_const_nhds (x := T)).sub hid
      exact (((hF_cont.continuousAt (hUt_open.mem_nhds (hUt_sub ⟨hT.le, le_rfl⟩))).tendsto.comp
        hsub).eventually (gt_mem_nhds (by linarith))).mono fun _ h ↦ h.le
    have hev_le : ∀ᶠ ε in 𝓝[>] (0 : ℝ), nsDiffEnergy u v t ≤
        kpGamma E Q ν (t - ε) (T - 2 * ε) *
          (M + η) ^ (1 - kpMu (kpA E ν) (T - 2 * ε) (t - ε)) *
          (δ + η) ^ kpMu (kpA E ν) (T - 2 * ε) (t - ε) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht0),
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr htT)), hev_F0, hev_FT] with
        ε hε0 hεt hεT hF0 hFT
      have hε0' : 0 < ε := hε0; have hεt' : ε < t := hεt; have hεT' : ε < T - t := hεT
      let T' := T - 2 * ε; have hT' : 0 < T' := by dsimp only [T']; linarith
      let uε : ℝ → E2 → E2 := fun s x ↦ u (s + ε) x
      let vε : ℝ → E2 → E2 := fun s x ↦ v (s + ε) x
      let Utε : Set ℝ := Ioo (-ε) (T - ε)
      have hsh : ∀ s ∈ Utε, s + ε ∈ Ioo 0 T := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsh_cd : ContDiffOn ℝ 2 (fun p : ℝ × E2 ↦ (p.1 + ε, p.2)) (Utε ×ˢ Ux) :=
        ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
      have hsh_maps : MapsTo (fun p : ℝ × E2 ↦ (p.1 + ε, p.2)) (Utε ×ˢ Ux) (Ut ×ˢ Ux) :=
        fun p hp ↦ ⟨hUt_sub (Ioo_subset_Icc_self (hsh p.1 hp.1)), hp.2⟩
      have hns_sh : ∀ {w : ℝ → E2 → E2} {p : ℝ → E2 → ℝ},
          IsClassicalNavierStokesOn ν 0 (Ioo 0 T) (unitSquareDomain : Set _)
            (Function.uncurry w) (Function.uncurry p) →
          IsClassicalNavierStokesOn ν 0 Utε (unitSquareDomain : Set _)
            (Function.uncurry fun s x ↦ w (s + ε) x) (Function.uncurry fun s x ↦ p (s + ε) x) :=
        fun {w p} hns s hs ↦ by
          obtain ⟨h1, h2, h3, h4⟩ := hns (s + ε) (hsh s hs)
          refine ⟨h1, h2, h3, fun x hx ↦ ?_⟩
          obtain ⟨hd, heq⟩ := h4 x hx
          refine ⟨hd.comp s (differentiableAt_id.add_const ε), ?_⟩
          have hd_eq : deriv (fun r ↦ w (r + ε) x) s = deriv (fun r ↦ w r x) (s + ε) :=
            deriv_comp_add_const (fun r ↦ w r x) ε s
          simpa only [Function.uncurry_apply_pair, Pi.zero_apply, hd_eq] using heq
      have hbd := knopsPayne_aPriori_bound (u := uε) (v := vε) (p₁ := fun s x ↦ p₁ (s + ε) x)
        (p₂ := fun s x ↦ p₂ (s + ε) x) (Ut := Utε) (Ux := Ux) (M := M + η) (δ := δ + η) hν hT'
        isOpen_Ioo (fun s hs ↦ ⟨by linarith [hs.1], by dsimp only [T'] at hs; linarith [hs.2]⟩)
        hUx_open hUx_sub (hns_sh hu_ns) (hns_sh hv_ns)
        ((hu_cd.of_le (by norm_num)).comp hsh_cd hsh_maps)
        ((hv_cd.of_le (by norm_num)).comp hsh_cd hsh_maps)
        (fun s hs ↦ hp₁_cd (s + ε) (hUt_sub (Ioo_subset_Icc_self (hsh s hs))))
        (fun s hs ↦ hp₂_cd (s + ε) (hUt_sub (Ioo_subset_Icc_self (hsh s hs))))
        (fun s hs x hx ↦ ((hu_sv.1 (s + ε) (Ioo_subset_Icc_self (hsh s hs))).2.2.2.2.2.2 x
          (frontier_unitSquareDomain_eq_frontier_unitSquareBox ▸ hx)).2.1)
        (fun s hs x hx ↦ ((hv_sv.1 (s + ε) (Ioo_subset_Icc_self (hsh s hs))).2.2.2.2.2.2 x
          (frontier_unitSquareDomain_eq_frontier_unitSquareBox ▸ hx)).2.1)
        (fun s hs x hx ↦ hu_E (s + ε)
          ⟨by linarith [hs.1], by dsimp only [T'] at hs; linarith [hs.2]⟩ x hx)
        (fun s hs x hx ↦ by
          have h := hv_Q (s + ε)
            ⟨by linarith [hs.1], by dsimp only [T'] at hs; linarith [hs.2]⟩ x hx
          rwa [show deriv (fun r ↦ vε r x) s = deriv (fun r ↦ v r x) (s + ε) from
            deriv_comp_add_const (fun r ↦ v r x) ε s])
        (by simpa [nsDiffEnergy_def, uε, vε] using hF0)
        (by simpa [nsDiffEnergy_def, uε, vε, T', show T - 2 * ε + ε = T - ε by ring] using hFT)
        (t := t - ε) ⟨by linarith, by dsimp only [T']; linarith⟩
      simpa [nsDiffEnergy_def, uε, vε, show t - ε + ε = t by ring] using hbd
    have ht_t : Tendsto (fun ε : ℝ ↦ t - ε) (𝓝[>] 0) (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub hid
    have hT_t : Tendsto (fun ε : ℝ ↦ T - 2 * ε) (𝓝[>] 0) (𝓝 T) := by
      simpa using (tendsto_const_nhds (x := T)).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hid)
    have hmu_t : Tendsto (fun ε : ℝ ↦ kpMu (kpA E ν) (T - 2 * ε) (t - ε)) (𝓝[>] 0)
        (𝓝 (kpMu (kpA E ν) T t)) :=
      (((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul ht_t)).sub
        tendsto_const_nhds).div
      (((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hT_t)).sub
        tendsto_const_nhds) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos ha_pos hT))).ne'
    have hgam_t : Tendsto (fun ε : ℝ ↦ kpGamma E Q ν (t - ε) (T - 2 * ε)) (𝓝[>] 0)
        (𝓝 (kpGamma E Q ν t T)) := by
      simp only [kpGamma_def]
      exact (Real.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.mul (ht_t.sub (hmu_t.mul hT_t)))
    exact ge_of_tendsto ((hgam_t.mul (tendsto_const_nhds.rpow (tendsto_const_nhds.sub hmu_t)
      (Or.inl hMη.ne'))).mul (tendsto_const_nhds.rpow hmu_t (Or.inl hδη.ne'))) hev_le
  have hmu := kpMu_mem_Icc ha_pos hT ht
  have hid : Tendsto (fun η : ℝ ↦ η) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hM_t : Tendsto (fun η : ℝ ↦ M + η) (𝓝[>] 0) (𝓝 M) := by
    simpa using (tendsto_const_nhds (x := M)).add hid
  have hδ_t : Tendsto (fun η : ℝ ↦ δ + η) (𝓝[>] 0) (𝓝 δ) := by
    simpa using (tendsto_const_nhds (x := δ)).add hid
  exact ge_of_tendsto ((tendsto_const_nhds.mul
      ((Real.continuous_rpow_const (sub_nonneg.mpr hmu.2)).tendsto M |>.comp hM_t)).mul
      ((Real.continuous_rpow_const hmu.1).tendsto δ |>.comp hδ_t))
    (Filter.eventually_of_mem self_mem_nhdsWithin hbound_eta)

end StreamVorticityBridge

end Papers.arxiv_2411_14617

end
