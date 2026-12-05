module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Brown, Shawn D. Ryan,
   Mykhailo Potomkin, "Boundary accumulations of active rods in microchannels with elliptical
   cross-section", arXiv:2409.04950 (v1), https://arxiv.org/abs/2409.04950v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.PDE.Biharmonic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Stokes-Poisson Reduction, Elliptical Poiseuille Flow, and Cross-Section Geometry

This module formalizes the background Stokes flow reduction, the analytical elliptical Poiseuille
velocity profile, exact cross-sectional Lebesgue area and volume flow-rate integrals, and the
elliptical cross-sectional geometry formulas from Sections 2 and 3 of Brown, Ryan, and Potomkin
(`arXiv:2409.04950v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_04950.ellipseInterior`, `ellipseBoundary`, `ellipticChannel`,
  `ellipticChannelWall`: open interior and boundary of the elliptical cross-section in
  `EuclideanSpace ℝ (Fin 2)` and the corresponding 3D cylindrical microchannel in
  `EuclideanSpace ℝ (Fin 3)`.
- `Papers.arxiv_2409_04950.stokes_momentum_iff_poisson`: equivalence between the 3D Stokes
  momentum balance `-μ • Δ u + ∇ Π = 0` for axial flow `u(x, y, z) = (0, 0, w(x, y))` with
  linear pressure `Π(x, y, z) = [Π] z` and the 2D Poisson equation `Δ w = [Π] / μ`.
- `Papers.arxiv_2409_04950.poiseuilleVelocity`, `unitPoiseuille`,
  `laplacian_poiseuilleVelocity`: exact analytical Poiseuille solution on the ellipse and its
  constant Laplacian `pGrad / μ`.
- `Papers.arxiv_2409_04950.ellipseInterior_volume_real`, `integral_abs_unitPoiseuille`,
  `integral_abs_poiseuilleVelocity`, `integral_abs_poiseuilleVelocity_eq_centerline`: exact
  cross-sectional area `π a b`, geometric conductance `κ = π a³ b³ / (4 (a² + b²))`, volume flow
  rate `ν_e = |pGrad| κ / μ`, and centerline flow-rate identity `ν_e = (π a b / 2) |w(0, 0)|`.
- `Papers.arxiv_2409_04950.wallProjection_stationary_iff`,
  `equal_area_curvature_vicinities_iff`, `geometricAngle_eq_arctan`,
  `eccentricity_axes_properties`: closest-point wall projection stationarity, equal-area
  high/low-curvature vicinity ratio `n_a / n_b = a / b`, geometric angle formula `α*`, and
  area-preserving eccentricity parameterization `(a, b)` in terms of `(s, e)`.

## Source correspondence

- `main.tex` lines 252–271 (`\eqref{eqn:stokes}`, `\eqref{eqn:bvp}`):
  Stokes-to-Poisson reduction (`channelVelocity_divergence_eq_zero`, `gradient_channelPressure`,
  `stokes_momentum_iff_poisson`, `channelVelocity_noSlip_iff`).
- `main.tex` lines 273–289 (`\eqref{eq:express-flow}`): analytical
  elliptical Poiseuille flow, geometric conductance `κ`, volume flow rate `ν_e`, and centerline
  identity.
- `main.tex` lines 296–299: closest-point wall projection
  stationarity (`wallProjection_stationary_iff`).
- `main.tex` lines 337, 344, 372: equal-area curvature vicinities,
  geometric angle `α*`, and eccentricity parameterization (`equal_area_curvature_vicinities_iff`,
  `geometricAngle_eq_arctan`, `eccentricity_axes_properties`).

## Formalization Notes

In `main.tex` line 283, the volume flow rate is written
`ν_e = ∫_Ω |w(x, y)| dx dy = [Π] κ / μ` without explicitly restricting the sign of `[Π]`. Since
`∫_Ω |w| ≥ 0` and `κ > 0` for `a, b > 0`, the right-hand side equals `|pGrad| * κ / μ` in general
(`integral_abs_poiseuilleVelocity`) and differs from `pGrad * κ / μ` when `pGrad < 0`
(`integral_abs_poiseuilleVelocity_neg_pGrad_counterexample`).
-/

public section

namespace Papers.arxiv_2409_04950

open Filter MeasureTheory Laplacian Gradient
open scoped Topology

/-! ### Elliptical cross-section and 3D cylindrical microchannel -/

/-- Open elliptical cross-section `{(x, y) ∈ ℝ² | x² / a² + y² / b² < 1}`. -/
def ellipseInterior (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0) ^ 2 / a ^ 2 + (x 1) ^ 2 / b ^ 2 < 1}

theorem ellipseInterior_def (a b : ℝ) :
    ellipseInterior a b = {x | (x 0) ^ 2 / a ^ 2 + (x 1) ^ 2 / b ^ 2 < 1} := by
  rfl

@[simp]
theorem mem_ellipseInterior_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ellipseInterior a b ↔ (x 0) ^ 2 / a ^ 2 + (x 1) ^ 2 / b ^ 2 < 1 := by
  rfl

/-- Elliptical cross-section boundary `{(x, y) ∈ ℝ² | x² / a² + y² / b² = 1}`. -/
def ellipseBoundary (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (x 0) ^ 2 / a ^ 2 + (x 1) ^ 2 / b ^ 2 = 1}

theorem ellipseBoundary_def (a b : ℝ) :
    ellipseBoundary a b = {x | (x 0) ^ 2 / a ^ 2 + (x 1) ^ 2 / b ^ 2 = 1} := by
  rfl

@[simp]
theorem mem_ellipseBoundary_iff {a b : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ellipseBoundary a b ↔ (x 0) ^ 2 / a ^ 2 + (x 1) ^ 2 / b ^ 2 = 1 := by
  rfl

/-- Open 3D cylindrical microchannel `{(x, y, z) ∈ ℝ³ | x² / a² + y² / b² < 1}`. -/
def ellipticChannel (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r | (r 0) ^ 2 / a ^ 2 + (r 1) ^ 2 / b ^ 2 < 1}

theorem ellipticChannel_def (a b : ℝ) :
    ellipticChannel a b = {r | (r 0) ^ 2 / a ^ 2 + (r 1) ^ 2 / b ^ 2 < 1} := by
  rfl

@[simp]
theorem mem_ellipticChannel_iff {a b : ℝ} {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ ellipticChannel a b ↔ (r 0) ^ 2 / a ^ 2 + (r 1) ^ 2 / b ^ 2 < 1 := by
  rfl

/-- Cylindrical microchannel wall `{(x, y, z) ∈ ℝ³ | x² / a² + y² / b² = 1}`. -/
def ellipticChannelWall (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r | (r 0) ^ 2 / a ^ 2 + (r 1) ^ 2 / b ^ 2 = 1}

theorem ellipticChannelWall_def (a b : ℝ) :
    ellipticChannelWall a b = {r | (r 0) ^ 2 / a ^ 2 + (r 1) ^ 2 / b ^ 2 = 1} := by
  rfl

@[simp]
theorem mem_ellipticChannelWall_iff {a b : ℝ} {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ ellipticChannelWall a b ↔ (r 0) ^ 2 / a ^ 2 + (r 1) ^ 2 / b ^ 2 = 1 := by
  rfl

/-- Orthogonal projection `(x, y, z) ↦ (x, y)` onto the cross-sectional plane. -/
noncomputable def crossSectionProj (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r 0, r 1]

theorem crossSectionProj_def :
    crossSectionProj = fun r : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 ![r 0, r 1] := by
  rfl

@[simp]
theorem crossSectionProj_apply_zero (r : EuclideanSpace ℝ (Fin 3)) :
    crossSectionProj r 0 = r 0 := by
  simp [crossSectionProj]

@[simp]
theorem crossSectionProj_apply_one (r : EuclideanSpace ℝ (Fin 3)) :
    crossSectionProj r 1 = r 1 := by
  simp [crossSectionProj]

theorem mem_ellipticChannel_iff_crossSectionProj {a b : ℝ} {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ ellipticChannel a b ↔ crossSectionProj r ∈ ellipseInterior a b := by
  simp [mem_ellipticChannel_iff, mem_ellipseInterior_iff]

theorem mem_ellipticChannelWall_iff_crossSectionProj {a b : ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} :
    r ∈ ellipticChannelWall a b ↔ crossSectionProj r ∈ ellipseBoundary a b := by
  simp [mem_ellipticChannelWall_iff, mem_ellipseBoundary_iff]

/-- The open elliptical cross-section `ellipseInterior a b` is open in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_ellipseInterior (a b : ℝ) : IsOpen (ellipseInterior a b) := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0) ^ 2 / a ^ 2 + (x 1) ^ 2 / b ^ 2 := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    fun_prop
  rw [ellipseInterior_def]
  exact isOpen_lt hcont continuous_const

/-- The open elliptical cross-section `ellipseInterior a b` is Lebesgue measurable. -/
theorem measurableSet_ellipseInterior (a b : ℝ) : MeasurableSet (ellipseInterior a b) :=
  (isOpen_ellipseInterior a b).measurableSet

/-- The open 3D cylindrical microchannel `ellipticChannel a b` is open. -/
theorem isOpen_ellipticChannel (a b : ℝ) : IsOpen (ellipticChannel a b) := by
  have hcont : Continuous fun r : EuclideanSpace ℝ (Fin 3) ↦
      (r 0) ^ 2 / a ^ 2 + (r 1) ^ 2 / b ^ 2 := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
    fun_prop
  rw [ellipticChannel_def]
  exact isOpen_lt hcont continuous_const

/-! ### Stokes-to-Poisson reduction -/

/-- Axial background velocity field `u(x, y, z) = (0, 0, w(x, y))` in the microchannel. -/
noncomputable def channelVelocity (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 2 (w (crossSectionProj r))

theorem channelVelocity_def (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    channelVelocity w = fun r ↦ EuclideanSpace.single 2 (w (crossSectionProj r)) := by
  rfl

@[simp]
theorem channelVelocity_apply_zero (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : channelVelocity w r 0 = 0 := by
  simp [channelVelocity]

@[simp]
theorem channelVelocity_apply_one (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : channelVelocity w r 1 = 0 := by
  simp [channelVelocity]

@[simp]
theorem channelVelocity_apply_two (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : channelVelocity w r 2 = w (crossSectionProj r) := by
  simp [channelVelocity]

/-- Linear axial pressure field `Π(x, y, z) = pGrad * z` along the microchannel. -/
def channelPressure (pGrad : ℝ) (r : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  pGrad * r 2

theorem channelPressure_def (pGrad : ℝ) :
    channelPressure pGrad = fun r : EuclideanSpace ℝ (Fin 3) ↦ pGrad * r 2 := by
  rfl

@[simp]
theorem channelPressure_apply (pGrad : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    channelPressure pGrad r = pGrad * r 2 := by
  rfl

private noncomputable def crossSectionProjCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := crossSectionProj
     map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
     map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp } :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearMap

private noncomputable def axialEmbedCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ({ toFun := EuclideanSpace.single 2
     map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
     map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp } :
    ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).toContinuousLinearMap

private lemma crossSectionProjCLM_single_two :
    crossSectionProjCLM (EuclideanSpace.single 2 1) = 0 := by
  ext i; fin_cases i <;> simp [crossSectionProjCLM]

private lemma channelVelocity_eq_comp (w : EuclideanSpace ℝ (Fin 2) → ℝ) :
    channelVelocity w = axialEmbedCLM ∘ (w ∘ crossSectionProjCLM) := by
  ext z i; fin_cases i <;> simp [axialEmbedCLM, crossSectionProjCLM]

private lemma channelVelocity_differentiableAt_iff {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} :
    DifferentiableAt ℝ (channelVelocity w) r ↔ DifferentiableAt ℝ (w ∘ crossSectionProjCLM) r := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp r h
    convert this using 1; ext s; simp [crossSectionProjCLM]
  · rw [channelVelocity_eq_comp]; exact axialEmbedCLM.differentiableAt.comp r h

/-- Any purely axial velocity field `u(x, y, z) = (0, 0, w(x, y))` is divergence-free:
`∇ · u = 0`. -/
theorem channelVelocity_divergence_eq_zero (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 3, fderiv ℝ (channelVelocity w) r (EuclideanSpace.single i 1) i = 0 := by
  by_cases hw : DifferentiableAt ℝ (w ∘ crossSectionProjCLM) r
  · have hf : fderiv ℝ (channelVelocity w) r =
        axialEmbedCLM.comp (fderiv ℝ (w ∘ crossSectionProjCLM) r) := by
      rw [channelVelocity_eq_comp]
      exact (axialEmbedCLM.hasFDerivAt.comp r hw.hasFDerivAt).fderiv
    have hconst : (fun t : ℝ ↦ (w ∘ crossSectionProjCLM) (r + t • EuclideanSpace.single 2 1)) =
        fun _ ↦ w (crossSectionProj r) := by
      ext t
      simp only [Function.comp_apply, map_add, map_smul, crossSectionProjCLM_single_two,
        smul_zero, add_zero]
      rfl
    have hline : HasDerivAt (fun t : ℝ ↦ (w ∘ crossSectionProjCLM)
        (r + t • EuclideanSpace.single 2 1))
        (fderiv ℝ (w ∘ crossSectionProjCLM) r (EuclideanSpace.single 2 1)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ r + t • EuclideanSpace.single 2 1)
          (EuclideanSpace.single 2 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 2 1)).const_add r
      exact (by simpa using hw.hasFDerivAt : HasFDerivAt (w ∘ crossSectionProjCLM)
        (fderiv ℝ (w ∘ crossSectionProjCLM) r)
        (r + (0 : ℝ) • EuclideanSpace.single 2 1)).comp_hasDerivAt 0 h1
    have h2 : fderiv ℝ (w ∘ crossSectionProjCLM) r (EuclideanSpace.single 2 1) = 0 :=
      hline.unique (by rw [hconst]; exact hasDerivAt_const 0 _)
    rw [hf, Fin.sum_univ_three]
    simp [axialEmbedCLM, h2]
  · simp [fderiv_zero_of_not_differentiableAt (mt channelVelocity_differentiableAt_iff.mp hw)]

/-- The gradient of the linear pressure `Π(x, y, z) = pGrad * z` is `(0, 0, pGrad)`. -/
theorem gradient_channelPressure (pGrad : ℝ) (r : EuclideanSpace ℝ (Fin 3)) :
    gradient (channelPressure pGrad) r = EuclideanSpace.single 2 pGrad := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
    pGrad • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hf : HasFDerivAt (channelPressure pGrad) L r := by
    have : channelPressure pGrad = (L : EuclideanSpace ℝ (Fin 3) → ℝ) := by
      ext x; simp [L, channelPressure_apply]
    rw [this]; exact L.hasFDerivAt
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
  rw [toDual_gradient, hf.fderiv]
  ext v
  simp [L, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma partialDeriv_comp_crossSectionProj (g : EuclideanSpace ℝ (Fin 2) → ℝ) (i : Fin 3) :
    PaperLib.Analysis.PDE.partialDeriv i (g ∘ crossSectionProjCLM) =
      if h : i = 2 then fun _ ↦ 0
      else (PaperLib.Analysis.PDE.partialDeriv ⟨i.val, by omega⟩ g) ∘ crossSectionProjCLM := by
  ext y
  rw [PaperLib.Analysis.PDE.partialDeriv_apply]
  by_cases hy : DifferentiableAt ℝ g (crossSectionProjCLM y)
  · have hgy : DifferentiableAt ℝ (g ∘ crossSectionProjCLM) y :=
      hy.comp y crossSectionProjCLM.differentiableAt
    rw [(hy.hasFDerivAt.comp y crossSectionProjCLM.hasFDerivAt).fderiv]
    fin_cases i
    · have h0 : crossSectionProjCLM (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
        ext k; fin_cases k <;> simp [crossSectionProjCLM]
      simp [PaperLib.Analysis.PDE.partialDeriv_apply, h0]
    · have h1 : crossSectionProjCLM (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 := by
        ext k; fin_cases k <;> simp [crossSectionProjCLM]
      simp [PaperLib.Analysis.PDE.partialDeriv_apply, h1]
    · simp [crossSectionProjCLM_single_two]
  · have hnd : ¬DifferentiableAt ℝ (g ∘ crossSectionProjCLM) y := by
      intro hdiff
      apply hy
      let secLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
        { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, 0]
          map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp
          map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp }
      let sec : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
        fun x ↦ secLM.toContinuousLinearMap x + EuclideanSpace.single 2 (y 2)
      have hcomp_eq : g = (g ∘ crossSectionProjCLM) ∘ sec := by
        ext x
        have hx : crossSectionProjCLM (sec x) = x := by
          ext k; fin_cases k <;> simp [crossSectionProjCLM, sec, secLM]
        simp [hx]
      have hy_sec : sec (crossSectionProjCLM y) = y := by
        ext k; fin_cases k <;> simp [crossSectionProjCLM, sec, secLM]
      rw [hcomp_eq]
      exact (hy_sec.symm ▸ hdiff).comp (crossSectionProjCLM y)
        (secLM.toContinuousLinearMap.differentiableAt.add_const _)
    rw [fderiv_zero_of_not_differentiableAt hnd]
    split_ifs <;>
      simp [PaperLib.Analysis.PDE.partialDeriv_apply, fderiv_zero_of_not_differentiableAt hy]

/-- The 3D vector Laplacian of `u(x, y, z) = (0, 0, w(x, y))` equals `(0, 0, Δ w(x, y))` when `w`
is `C²` at `(x, y)`. -/
theorem laplacian_channelVelocity {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} (hw : ContDiffAt ℝ 2 w (crossSectionProj r)) :
    Δ (channelVelocity w) r = EuclideanSpace.single 2 (Δ w (crossSectionProj r)) := by
  have hw_c2 : ContDiffAt ℝ 2 (w ∘ crossSectionProjCLM) r :=
    hw.comp r crossSectionProjCLM.contDiff.contDiffAt
  have h2 : ContDiffAt ℝ 2 (channelVelocity w) r := by
    rw [channelVelocity_eq_comp]; exact axialEmbedCLM.contDiff.contDiffAt.comp r hw_c2
  ext k
  rw [PaperLib.Analysis.PDE.laplacian_vec_apply h2 k]
  fin_cases k
  · have h0 : (fun y ↦ channelVelocity w y 0) = fun _ ↦ (0 : ℝ) := by ext y; simp
    have hc := congr_fun (InnerProductSpace.laplacian_const (E := EuclideanSpace ℝ (Fin 3))
      (c := (0 : ℝ))) r
    change Δ (fun y ↦ channelVelocity w y 0) r = 0
    rw [h0, hc]; rfl
  · have h1 : (fun y ↦ channelVelocity w y 1) = fun _ ↦ (0 : ℝ) := by ext y; simp
    have hc := congr_fun (InnerProductSpace.laplacian_const (E := EuclideanSpace ℝ (Fin 3))
      (c := (0 : ℝ))) r
    change Δ (fun y ↦ channelVelocity w y 1) r = 0
    rw [h1, hc]; rfl
  · have h2f : (fun y ↦ channelVelocity w y 2) = w ∘ crossSectionProjCLM := by
      ext y; simp [crossSectionProjCLM]
    change Δ (fun y ↦ channelVelocity w y 2) r = Δ w (crossSectionProj r)
    rw [h2f, PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hw_c2,
      PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hw,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [partialDeriv_comp_crossSectionProj, Fin.isValue, Fin.reduceEq, ↓reduceDIte,
      Fin.val_zero, Fin.val_one, PaperLib.Analysis.PDE.partialDeriv_const, add_zero]
    simp [crossSectionProjCLM]

/-- Reduction of the 3D Stokes momentum equation `-μ Δ u + ∇ Π = 0` to the 2D Poisson equation
`Δ w = pGrad / μ` (`\eqref{eqn:stokes}` → `\eqref{eqn:bvp}`). -/
theorem stokes_momentum_iff_poisson {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {r : EuclideanSpace ℝ (Fin 3)} {pGrad μ : ℝ} (hμ : μ ≠ 0)
    (hw : ContDiffAt ℝ 2 w (crossSectionProj r)) :
    -μ • Δ (channelVelocity w) r + gradient (channelPressure pGrad) r = 0 ↔
      Δ w (crossSectionProj r) = pGrad / μ := by
  rw [laplacian_channelVelocity hw, gradient_channelPressure]
  constructor
  · intro h
    have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      PiLp.single_apply, ↓reduceIte] at h2
    rw [eq_div_iff hμ]; linarith
  · intro h
    ext i; fin_cases i
    · simp
    · simp
    · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        PiLp.single_apply, ↓reduceIte]
      have hmul : Δ w (crossSectionProj r) * μ = pGrad := (eq_div_iff hμ).mp h
      linarith

/-- Equivalence of the 3D no-slip condition `u = 0` on `ellipticChannelWall a b` and the 2D
Dirichlet boundary condition `w = 0` on `ellipseBoundary a b`. -/
theorem channelVelocity_noSlip_iff (w : EuclideanSpace ℝ (Fin 2) → ℝ) (a b : ℝ) :
    (∀ r ∈ ellipticChannelWall a b, channelVelocity w r = 0) ↔
      (∀ x ∈ ellipseBoundary a b, w x = 0) := by
  constructor
  · intro h x hx
    let r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x 0, x 1, 0]
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) (h r hx)
    have hproj : crossSectionProj r = x := by ext i; fin_cases i <;> simp [r]
    simpa [hproj] using h0
  · intro h r hr
    ext i; fin_cases i <;> simp [h (crossSectionProj r) hr]

/-! ### Analytical elliptical Poiseuille flow -/

/-- Exact Poiseuille axial velocity profile `w(x, y)` on an elliptical cross-section with
semi-axes `a`, `b`, axial pressure gradient `pGrad`, and dynamic viscosity `μ`. -/
noncomputable def poiseuilleVelocity (a b pGrad μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((a ^ 2 * b ^ 2 * pGrad) / (2 * μ * (a ^ 2 + b ^ 2))) *
    ((x 0) ^ 2 / a ^ 2 + (x 1) ^ 2 / b ^ 2 - 1)

theorem poiseuilleVelocity_def (a b pGrad μ : ℝ) :
    poiseuilleVelocity a b pGrad μ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((a ^ 2 * b ^ 2 * pGrad) / (2 * μ * (a ^ 2 + b ^ 2))) *
        ((x 0) ^ 2 / a ^ 2 + (x 1) ^ 2 / b ^ 2 - 1) := by
  rfl

@[simp]
theorem poiseuilleVelocity_apply (a b pGrad μ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    poiseuilleVelocity a b pGrad μ x =
      ((a ^ 2 * b ^ 2 * pGrad) / (2 * μ * (a ^ 2 + b ^ 2))) *
        ((x 0) ^ 2 / a ^ 2 + (x 1) ^ 2 / b ^ 2 - 1) := by
  rfl

/-- Normalized Poiseuille velocity profile `ŵ` solving `Δ ŵ = 1` with `ŵ = 0` on the boundary. -/
noncomputable def unitPoiseuille (a b : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  poiseuilleVelocity a b 1 1

theorem unitPoiseuille_def (a b : ℝ) :
    unitPoiseuille a b = poiseuilleVelocity a b 1 1 := by
  rfl

@[simp]
theorem unitPoiseuille_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    unitPoiseuille a b x =
      ((a ^ 2 * b ^ 2) / (2 * (a ^ 2 + b ^ 2))) *
        ((x 0) ^ 2 / a ^ 2 + (x 1) ^ 2 / b ^ 2 - 1) := by
  simp [unitPoiseuille]

/-- Linearity of `poiseuilleVelocity` in the ratio `pGrad / μ`. -/
theorem poiseuilleVelocity_eq_mul_unitPoiseuille (a b pGrad μ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    poiseuilleVelocity a b pGrad μ x = (pGrad / μ) * unitPoiseuille a b x := by
  simp only [poiseuilleVelocity_apply, unitPoiseuille_apply]
  have h1 : (a ^ 2 * b ^ 2 * pGrad) / (2 * μ * (a ^ 2 + b ^ 2)) =
      (pGrad / μ) * ((a ^ 2 * b ^ 2) / (2 * (a ^ 2 + b ^ 2))) := by
    rw [div_mul_div_comm]; congr 1 <;> ring
  rw [h1, mul_assoc]

/-- The analytical Poiseuille profile `poiseuilleVelocity a b pGrad μ` is smooth (`C^∞`). -/
theorem contDiff_poiseuilleVelocity (a b pGrad μ : ℝ) :
    ContDiff ℝ ⊤ (poiseuilleVelocity a b pGrad μ) := by
  rw [poiseuilleVelocity_def]
  have h0 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  fun_prop

private lemma laplacian_coord_sq (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y j) ^ 2) x = 2 := by
  have hp : ContDiff ℝ ⊤ (EuclideanSpace.proj (𝕜 := ℝ) j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have hpa : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) x :=
    (hp.of_le le_top).contDiffAt
  have hsq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y j) ^ 2) = fun y ↦ y j * y j := by
    ext y; ring
  have hL : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL]
    have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) =
        fun _ ↦ EuclideanSpace.proj (𝕜 := ℝ) j := by
      ext y v; exact congr_fun (congr_arg DFunLike.coe
        ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := y)).fderiv) v
    rw [hfd]
    have hfc : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.proj (𝕜 := ℝ) j) x =
        0 := congr_fun (fderiv_const (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace.proj (𝕜 := ℝ) j)) x
    rw [hfc]; simp
  have hg : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) x =
      EuclideanSpace.single j 1 := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient]
    have hfx : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j) x =
        EuclideanSpace.proj (𝕜 := ℝ) j :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := x)).fderiv
    rw [hfx]
    ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [hsq, hpa.laplacian_fun_mul hpa, hL, hg, EuclideanSpace.inner_single_left]
  simp

/-- The analytical elliptical Poiseuille velocity profile solves `Δ w = pGrad / μ` everywhere on
`EuclideanSpace ℝ (Fin 2)` whenever `a ≠ 0`, `b ≠ 0`, and `μ ≠ 0`. -/
theorem laplacian_poiseuilleVelocity {a b pGrad μ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hμ : μ ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (poiseuilleVelocity a b pGrad μ) x = pGrad / μ := by
  let c : ℝ := (a ^ 2 * b ^ 2 * pGrad) / (2 * μ * (a ^ 2 + b ^ 2))
  let f0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (c * (a ^ 2)⁻¹) * (y 0) ^ 2
  let f1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (c * (b ^ 2)⁻¹) * (y 1) ^ 2
  let f2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -c
  have hc_eq : poiseuilleVelocity a b pGrad μ = f0 + fun y ↦ f1 y + f2 y := by
    ext y; simp only [poiseuilleVelocity_apply, c, f0, f1, f2, Pi.add_apply]; ring
  have h0 : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2
  have h1 : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2
  have hc0 : ContDiffAt ℝ 2 f0 x := ((contDiff_const.mul h0).of_le le_top).contDiffAt
  have hc1 : ContDiffAt ℝ 2 f1 x := ((contDiff_const.mul h1).of_le le_top).contDiffAt
  have hc2 : ContDiffAt ℝ 2 f2 x := (contDiff_const.of_le le_top).contDiffAt
  have hs0 : Δ f0 x = (c * (a ^ 2)⁻¹) * Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2) x := by
    simpa [f0, Pi.smul_def, smul_eq_mul] using
      InnerProductSpace.laplacian_smul (𝕜 := ℝ) (c * (a ^ 2)⁻¹)
        ((h0.of_le le_top).contDiffAt (x := x))
  have hs1 : Δ f1 x = (c * (b ^ 2)⁻¹) * Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2) x := by
    simpa [f1, Pi.smul_def, smul_eq_mul] using
      InnerProductSpace.laplacian_smul (𝕜 := ℝ) (c * (b ^ 2)⁻¹)
        ((h1.of_le le_top).contDiffAt (x := x))
  have hs2 : Δ f2 x = 0 := congr_fun
    (InnerProductSpace.laplacian_const (E := EuclideanSpace ℝ (Fin 2)) (c := -c)) x
  rw [hc_eq, hc0.laplacian_add (hc1.add hc2)]
  change Δ f0 x + Δ (f1 + f2) x = pGrad / μ
  rw [hc1.laplacian_add hc2, hs0, hs1, hs2, laplacian_coord_sq 0 x, laplacian_coord_sq 1 x]
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  dsimp only [c]; field_simp [ha, hb, hμ, hab]; ring

/-- The normalized Poiseuille profile `unitPoiseuille a b` solves `Δ ŵ = 1` for `a ≠ 0, b ≠ 0`. -/
theorem laplacian_unitPoiseuille {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (unitPoiseuille a b) x = 1 := by
  simpa [unitPoiseuille_def] using laplacian_poiseuilleVelocity ha hb one_ne_zero x

/-- The Poiseuille velocity vanishes on `ellipseBoundary a b`. -/
theorem poiseuilleVelocity_eq_zero_of_mem_ellipseBoundary {a b pGrad μ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ ellipseBoundary a b) :
    poiseuilleVelocity a b pGrad μ x = 0 := by
  simp only [mem_ellipseBoundary_iff] at hx
  simp [poiseuilleVelocity_apply, hx]

/-- Centerline value `w(0, 0)` of the elliptical Poiseuille profile. -/
theorem poiseuilleVelocity_zero (a b pGrad μ : ℝ) :
    poiseuilleVelocity a b pGrad μ 0 =
      -((a ^ 2 * b ^ 2 * pGrad) / (2 * μ * (a ^ 2 + b ^ 2))) := by
  simp [poiseuilleVelocity_apply]

/-! ### Exact 2D Lebesgue integrals and volume flow rate -/

private noncomputable def scaleEllipse (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let fwd : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun u ↦ WithLp.toLp 2 ![a * u 0, b * u 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  let inv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 ![a⁻¹ * x 0, b⁻¹ * x 1]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm] }
  { fwd with
    invFun := inv
    left_inv := fun u ↦ by ext i; fin_cases i <;> simp [fwd, inv, ha, hb]
    right_inv := fun x ↦ by ext i; fin_cases i <;> simp [fwd, inv, ha, hb]
    continuous_toFun := fwd.continuous_of_finiteDimensional
    continuous_invFun := inv.continuous_of_finiteDimensional }

@[simp] private lemma scaleEllipse_apply_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2)) : scaleEllipse a b ha hb u 0 = a * u 0 := rfl

@[simp] private lemma scaleEllipse_apply_one {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2)) : scaleEllipse a b ha hb u 1 = b * u 1 := rfl

@[simp] private lemma scaleEllipse_symm_apply_zero {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) : (scaleEllipse a b ha hb).symm x 0 = a⁻¹ * x 0 := rfl

@[simp] private lemma scaleEllipse_symm_apply_one {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) : (scaleEllipse a b ha hb).symm x 1 = b⁻¹ * x 1 := rfl

private lemma det_scaleEllipse {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearMap.det ((scaleEllipse a b ha hb :
      EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = a * b := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hmat : LinearMap.toMatrix e.toBasis e.toBasis
      ((scaleEllipse a b ha hb : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = !![a, 0; 0, b] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, LinearMap.toMatrix_apply]
  rw [← LinearMap.det_toMatrix e.toBasis, hmat, Matrix.det_fin_two]; simp

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma scaleEllipse_image_ball {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (scaleEllipse a b ha hb) '' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      ellipseInterior a b := by
  let T := scaleEllipse a b ha hb
  ext x
  simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, mem_ellipseInterior_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hsq : (u 0) ^ 2 + (u 1) ^ 2 < 1 := by
      rw [← norm_sq_fin2]; nlinarith [norm_nonneg u]
    simp only [scaleEllipse_apply_zero, scaleEllipse_apply_one]
    convert hsq using 1; field_simp [ha, hb]
  · intro hx
    refine ⟨T.symm x, ?_, T.apply_symm_apply x⟩
    have hsq : (a⁻¹ * x 0) ^ 2 + (b⁻¹ * x 1) ^ 2 < 1 := by
      convert hx using 1; field_simp [ha, hb]
    have hns : ‖T.symm x‖ ^ 2 = (a⁻¹ * x 0) ^ 2 + (b⁻¹ * x 1) ^ 2 := by
      rw [norm_sq_fin2]; rfl
    nlinarith [norm_nonneg (T.symm x)]

/-- Exact area `π a b` of the open elliptical cross-section for `a > 0, b > 0`. -/
theorem ellipseInterior_volume_real {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    volume.real (ellipseInterior a b) = Real.pi * a * b := by
  let T := scaleEllipse a b ha.ne' hb.ne'
  have hvol : volume (ellipseInterior a b) =
      ENNReal.ofReal |LinearMap.det (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2))| * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [← scaleEllipse_image_ball ha.ne' hb.ne']
    exact volume.addHaar_image_continuousLinearEquiv T _
  rw [Measure.real, hvol, det_scaleEllipse ha.ne' hb.ne', abs_of_pos (mul_pos ha hb),
    EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_mul (mul_pos ha hb).le, ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma integral_unitBall_one_sub_norm_sq :
    ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (1 - ‖u‖ ^ 2) = Real.pi / 2 := by
  let f : ℝ → ℝ := (Set.Iio (1 : ℝ)).indicator (fun r ↦ 1 - r ^ 2)
  have hEq : (∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, (1 - ‖u‖ ^ 2)) =
      ∫ u : EuclideanSpace ℝ (Fin 2), f ‖u‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1 with u; simp [f, Set.indicator, Metric.mem_ball]
  rw [hEq, MeasureTheory.integral_fun_norm_addHaar volume f]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hball : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_nonneg]
  have hint : (∫ y in Set.Ioi (0 : ℝ), y ^ (2 - 1) • f y) = ∫ y in (0 : ℝ)..1, (y - y ^ 3) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hIoo : Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) ∩ Set.Iio 1 := by ext y; simp [Set.mem_Ioo]
    rw [hIoo, ← setIntegral_indicator measurableSet_Iio]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    by_cases hy : y < 1
    · simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hy), f, smul_eq_mul]; ring
    · simp [f, Set.indicator, hy]
  have hcalc : (∫ y in (0 : ℝ)..1, (y - y ^ 3)) = 1 / 4 := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_id, integral_pow]
    norm_num
  rw [hdim, hball, hint, hcalc]; simp only [nsmul_eq_mul, smul_eq_mul]; ring

private lemma setIntegral_scaleEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∫ x in ellipseInterior a b, g x) =
      (a * b) * ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
        g (scaleEllipse a b ha.ne' hb.ne' u) := by
  let T := scaleEllipse a b ha.ne' hb.ne'
  let fLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
  have hdet : LinearMap.det fLin = a * b := det_scaleEllipse ha.ne' hb.ne'
  have hmap : Measure.map T volume = ENNReal.ofReal ((a * b)⁻¹) • volume := by
    change Measure.map fLin volume = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; positivity), hdet,
      abs_of_pos (inv_pos.mpr (mul_pos ha hb))]
  have hpre : T ⁻¹' (ellipseInterior a b) = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [← scaleEllipse_image_ball ha.ne' hb.ne']; exact Set.preimage_image_eq _ T.injective
  have h1 : ∫ x in ellipseInterior a b, g x ∂(Measure.map T volume) =
      ((a * b)⁻¹) * ∫ x in ellipseInterior a b, g x := by
    rw [hmap, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have h2 : ∫ x in ellipseInterior a b, g x ∂(Measure.map T volume) =
      ∫ u in T ⁻¹' (ellipseInterior a b), g (T u) ∂volume :=
    setIntegral_map_equiv (μ := volume) T.toHomeomorph.toMeasurableEquiv g (ellipseInterior a b)
  rw [← hpre, ← h2, h1, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- Exact geometric conductance `κ = ∫_Ω |ŵ(x, y)| dx dy = π a³ b³ / (4 (a² + b²))` for
`a > 0, b > 0` (`main.tex:285`). -/
theorem integral_abs_unitPoiseuille {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in ellipseInterior a b, |unitPoiseuille a b x| =
      Real.pi * a ^ 3 * b ^ 3 / (4 * (a ^ 2 + b ^ 2)) := by
  rw [setIntegral_scaleEllipse ha hb]
  have hcongr : Set.EqOn
      (fun u ↦ |unitPoiseuille a b (scaleEllipse a b ha.ne' hb.ne' u)|)
      (fun u ↦ (a ^ 2 * b ^ 2 / (2 * (a ^ 2 + b ^ 2))) * (1 - ‖u‖ ^ 2))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    intro u hu; dsimp only; rw [Metric.mem_ball, dist_zero_right] at hu
    have hval : unitPoiseuille a b (scaleEllipse a b ha.ne' hb.ne' u) =
        -((a ^ 2 * b ^ 2 / (2 * (a ^ 2 + b ^ 2))) * (1 - ‖u‖ ^ 2)) := by
      simp only [unitPoiseuille_apply, scaleEllipse_apply_zero, scaleEllipse_apply_one,
        norm_sq_fin2]
      field_simp [ha.ne', hb.ne']; ring
    have hnonneg : 0 ≤ (a ^ 2 * b ^ 2 / (2 * (a ^ 2 + b ^ 2))) * (1 - ‖u‖ ^ 2) := by
      have h1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr h1)
    rw [hval, abs_neg, abs_of_nonneg hnonneg]
  rw [setIntegral_congr_fun measurableSet_ball hcongr, integral_const_mul,
    integral_unitBall_one_sub_norm_sq]
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  field_simp [hab]; ring

/-- Volume flow rate `ν_e = ∫_Ω |w(x, y)| dx dy = |pGrad| κ / μ` for `a > 0, b > 0, μ > 0`
(`main.tex:283`). -/
theorem integral_abs_poiseuilleVelocity {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (pGrad : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    ∫ x in ellipseInterior a b, |poiseuilleVelocity a b pGrad μ x| =
      (|pGrad| * (Real.pi * a ^ 3 * b ^ 3 / (4 * (a ^ 2 + b ^ 2)))) / μ := by
  have hfun : (fun x ↦ |poiseuilleVelocity a b pGrad μ x|) =
      fun x ↦ (|pGrad| / μ) * |unitPoiseuille a b x| := by
    ext x; rw [poiseuilleVelocity_eq_mul_unitPoiseuille, abs_mul, abs_div, abs_of_pos hμ]
  rw [hfun, integral_const_mul, integral_abs_unitPoiseuille ha hb]; ring

/-- Counterexample showing that for negative pressure gradient `pGrad = -1` (with `a = b = μ = 1`),
`∫_Ω |w| = π / 8 ≠ (-1) * κ / 1 = -π / 8` (`main.tex:283`). -/
theorem integral_abs_poiseuilleVelocity_neg_pGrad_counterexample :
    ∫ x in ellipseInterior 1 1, |poiseuilleVelocity 1 1 (-1) 1 x| ≠
      (-1) * (Real.pi * 1 ^ 3 * 1 ^ 3 / (4 * (1 ^ 2 + 1 ^ 2))) / 1 := by
  rw [integral_abs_poiseuilleVelocity zero_lt_one zero_lt_one (-1) zero_lt_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  norm_num; linarith

/-- Centerline flow rate identity `\eqref{eq:express-flow}` (`main.tex:287`):
`ν_e = (π a b / 2) |w(0, 0)|` for `a > 0, b > 0, μ > 0`. -/
theorem integral_abs_poiseuilleVelocity_eq_centerline {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (pGrad : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∫ x in ellipseInterior a b, |poiseuilleVelocity a b pGrad μ x| =
      (Real.pi * a * b / 2) * |poiseuilleVelocity a b pGrad μ 0| := by
  rw [integral_abs_poiseuilleVelocity ha hb pGrad hμ, poiseuilleVelocity_zero, abs_neg, abs_div,
    abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos ha, abs_of_pos hb,
    abs_of_pos (by positivity : 0 < 2 * μ * (a ^ 2 + b ^ 2))]
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  field_simp [hμ.ne', hab]; ring

/-! ### Cross-sectional geometry -/

/-- Closest-point projection stationarity condition (`main.tex:298`): `α` is a critical point of
`t ↦ (x_f - a cos t)² + (y_f - b sin t)²` iff
`(a² - b²) cos α sin α - a x_f sin α + b y_f cos α = 0`. -/
theorem wallProjection_stationary_iff (a b x_f y_f α : ℝ) :
    HasDerivAt (fun t ↦ (x_f - a * Real.cos t) ^ 2 + (y_f - b * Real.sin t) ^ 2) 0 α ↔
      (a ^ 2 - b ^ 2) * Real.cos α * Real.sin α - a * x_f * Real.sin α + b * y_f * Real.cos α =
        0 := by
  have hd1 := ((Real.hasDerivAt_cos α).const_mul a |>.const_sub x_f).pow 2
  have hd2 := ((Real.hasDerivAt_sin α).const_mul b |>.const_sub y_f).pow 2
  have hd : HasDerivAt (fun t ↦ (x_f - a * Real.cos t) ^ 2 + (y_f - b * Real.sin t) ^ 2)
      (-2 * ((a ^ 2 - b ^ 2) * Real.cos α * Real.sin α -
        a * x_f * Real.sin α + b * y_f * Real.cos α)) α := by
    convert hd1.add hd2 using 1; push_cast; ring
  exact ⟨fun h0 ↦ by linarith [hd.unique h0], fun h0 ↦ by convert hd using 1; linarith⟩

private noncomputable def unitCapArea (r : ℝ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {u | r < |u 0|})

private lemma unitCapArea_strictAntiOn : StrictAntiOn unitCapArea (Set.Ico (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  let S₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {u | r₁ < |u 0|}
  let S₂ := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {u | r₂ < |u 0|}
  have hsub : S₂ ⊆ S₁ := fun u hu ↦ ⟨hu.1, lt_trans hlt hu.2⟩
  have hm : ∀ r, MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {u | r < |u 0|}) :=
    fun _ ↦ measurableSet_ball.inter (measurableSet_lt measurable_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.norm)
  have hfin₁ : volume S₁ ≠ ⊤ := ne_top_of_le_ne_top
    (by simp [EuclideanSpace.volume_ball_fin_two]) (measure_mono Set.inter_subset_left)
  have hfin₂ : volume S₂ ≠ ⊤ := ne_top_of_le_ne_top hfin₁ (measure_mono hsub)
  have hdiff_pos : 0 < volume (S₁ \ S₂) := by
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(r₁ + r₂) / 2, 0]
    have hu₀_norm : ‖u₀‖ = (r₁ + r₂) / 2 := by
      have hsq : ‖u₀‖ ^ 2 = ((r₁ + r₂) / 2) ^ 2 := by rw [norm_sq_fin2]; simp [u₀]
      nlinarith [norm_nonneg u₀, hr₁.1, hlt]
    let δ : ℝ := min ((1 - r₂) / 2) ((r₂ - r₁) / 4)
    have hδ : 0 < δ := lt_min (by linarith [hr₂.2]) (by linarith)
    have hball_sub : Metric.ball u₀ δ ⊆ S₁ \ S₂ := by
      intro u hu; rw [Metric.mem_ball, dist_eq_norm] at hu
      have h0_diff : |u 0 - u₀ 0| ≤ ‖u - u₀‖ := by
        have hsq : |u 0 - u₀ 0| ^ 2 ≤ ‖u - u₀‖ ^ 2 := by
          rw [norm_sq_fin2]; simp only [PiLp.sub_apply]
          nlinarith [sq_abs (u 0 - u₀ 0), sq_nonneg (u 1 - u₀ 1)]
        nlinarith [abs_nonneg (u 0 - u₀ 0), norm_nonneg (u - u₀)]
      have h_ab := abs_lt.mp (lt_of_le_of_lt h0_diff hu)
      have hδ1 : δ ≤ (1 - r₂) / 2 := min_le_left _ _
      have hδ2 : δ ≤ (r₂ - r₁) / 4 := min_le_right _ _
      have hu₀0 : u₀ 0 = (r₁ + r₂) / 2 := rfl
      have hnorm_lt : ‖u‖ < 1 := by
        calc ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by simpa using norm_add_le (u - u₀) u₀
          _ < δ + (r₁ + r₂) / 2 := by linarith
          _ < 1 := by linarith [hr₂.2]
      refine ⟨⟨by simpa [Metric.mem_ball] using hnorm_lt, ?_⟩, ?_⟩
      · calc r₁ < (r₁ + r₂) / 2 - δ := by linarith
          _ < u 0 := by linarith
          _ ≤ |u 0| := le_abs_self _
      · simp only [S₂, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq,
          not_and, not_lt]
        intro _; rw [abs_le]; constructor <;> linarith [hr₁.1]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume u₀ hδ) (measure_mono hball_sub)
  have hlt_vol : volume S₂ < volume S₁ := by
    rw [(Set.union_sdiff_cancel hsub).symm, measure_union disjoint_sdiff_self_right
      ((hm r₁).diff (hm r₂))]
    exact ENNReal.lt_add_right hfin₂ hdiff_pos.ne'
  exact (ENNReal.toReal_lt_toReal hfin₂ hfin₁).mpr hlt_vol

private noncomputable def swapFin2 :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun u := WithLp.toLp 2 ![u 1, u 0]
  invFun u := WithLp.toLp 2 ![u 1, u 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  left_inv _ := by ext i; fin_cases i <;> simp
  right_inv _ := by ext i; fin_cases i <;> simp
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_fin2, norm_sq_fin2]
    simp [add_comm]

private lemma volume_real_cap_coord {a b n : ℝ} (ha : 0 < a) (hb : 0 < b) (i : Fin 2) :
    volume.real (ellipseInterior a b ∩ {x | n < |x i|}) =
      (a * b) * unitCapArea (n / (if i = 0 then a else b)) := by
  let T := scaleEllipse a b ha.ne' hb.ne'
  let s : ℝ := if i = 0 then a else b
  have hs : 0 < s := by fin_cases i <;> assumption
  have hTi : ∀ u, (T u) i = s * u i := by fin_cases i <;> intro u <;> simp [T, s]
  have himg : T '' (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {u | n / s < |u i|}) =
      ellipseInterior a b ∩ {x | n < |x i|} := by
    ext x; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]; constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      refine ⟨(scaleEllipse_image_ball ha.ne' hb.ne') ▸ ⟨u, hu1, rfl⟩, ?_⟩
      rw [hTi, abs_mul, abs_of_pos hs, mul_comm, ← div_lt_iff₀ hs]; exact hu2
    · rintro ⟨hx1, hx2⟩
      obtain ⟨u, hu1, rfl⟩ := (scaleEllipse_image_ball ha.ne' hb.ne').symm ▸ hx1
      refine ⟨u, ⟨hu1, ?_⟩, rfl⟩
      rw [hTi, abs_mul, abs_of_pos hs, mul_comm] at hx2; rwa [div_lt_iff₀ hs]
  have hswap : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {u | n / s < |u i|}) =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {u | n / s < |u 0|}) := by
    fin_cases i
    · rfl
    · change volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {u | n / s < |u 1|}) =
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {u | n / s < |u 0|})
      have hpre : swapFin2 ⁻¹'
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {u | n / s < |u 0|}) =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {u | n / s < |u 1|} := by
        ext u
        have hn : ‖swapFin2 u‖ = ‖u‖ := swapFin2.norm_map u
        have h0 : swapFin2 u 0 = u 1 := rfl
        simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right,
          Set.mem_ofPred_eq, hn, h0]
      rw [← hpre]
      exact swapFin2.measurePreserving.measure_preimage
        (measurableSet_ball.inter (measurableSet_lt measurable_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).measurable.norm)).nullMeasurableSet
  rw [← himg, Measure.real, volume.addHaar_image_continuousLinearEquiv T,
    det_scaleEllipse ha.ne' hb.ne', abs_of_pos (mul_pos ha hb), hswap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_pos ha hb).le]
  rfl

/-- Equal-area curvature vicinities (`main.tex:337`): the high-curvature slice `{|x| > n_a}` and
low-curvature slice `{|y| > n_b}` of the elliptical cross-section have equal 2D area iff
`n_a / n_b = a / b`. -/
theorem equal_area_curvature_vicinities_iff {a b n_a n_b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hna0 : 0 < n_a) (hna : n_a < a) (hnb0 : 0 < n_b) (hnb : n_b < b) :
    volume.real (ellipseInterior a b ∩ {x | n_a < |x 0|}) =
      volume.real (ellipseInterior a b ∩ {x | n_b < |x 1|}) ↔ n_a / n_b = a / b := by
  rw [volume_real_cap_coord ha hb 0, volume_real_cap_coord ha hb 1]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h10, mul_right_inj' (mul_pos ha hb).ne']
  have hm1 : n_a / a ∈ Set.Ico (0 : ℝ) 1 := ⟨div_nonneg hna0.le ha.le, (div_lt_one ha).mpr hna⟩
  have hm2 : n_b / b ∈ Set.Ico (0 : ℝ) 1 := ⟨div_nonneg hnb0.le hb.le, (div_lt_one hb).mpr hnb⟩
  rw [unitCapArea_strictAntiOn.injOn.eq_iff hm1 hm2,
    div_eq_div_iff ha.ne' hb.ne', div_eq_div_iff hnb0.ne' hb.ne']
  constructor <;> intro h <;> linarith

/-- Geometric angle `α*` of an ellipse boundary point `(a cos α, b sin α)` (`main.tex:344`):
`arcsin(b sin α / √(a² cos² α + b² sin² α)) = arctan((b / a) tan α)` for `α ∈ (-π/2, π/2)`. -/
theorem geometricAngle_eq_arctan {a b α : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hα : α ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    Real.arcsin (b * Real.sin α /
        Real.sqrt (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2)) =
      Real.arctan ((b / a) * Real.tan α) := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo (by simpa [neg_div] using hα)
  let D : ℝ := Real.sqrt (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2)
  have hD_sq : D ^ 2 = a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  let y : ℝ := b * Real.sin α / D
  have hy_sq : y ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (sq_pos_of_pos hD_pos), hD_sq]; nlinarith [sq_nonneg (a * Real.cos α)]
  have hcos_arcsin : Real.cos (Real.arcsin y) = a * Real.cos α / D := by
    rw [Real.cos_arcsin]
    have h1 : 1 - y ^ 2 = (a * Real.cos α / D) ^ 2 := by
      dsimp only [y]; rw [div_pow, one_sub_div (sq_pos_of_pos hD_pos).ne', hD_sq, div_pow]
      have hsc : Real.sin α ^ 2 + Real.cos α ^ 2 = 1 := Real.sin_sq_add_cos_sq α
      field_simp [hD_pos.ne']; rw [hD_sq]; ring
    rw [h1, Real.sqrt_sq (by positivity)]
  have harcsin_mem : Real.arcsin y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hpos : 0 < a * Real.cos α / D := by positivity
    refine ⟨lt_of_le_of_ne (Real.neg_pi_div_two_le_arcsin y) fun h ↦ ?_,
      lt_of_le_of_ne (Real.arcsin_le_pi_div_two y) fun h ↦ ?_⟩
    · have hc := congr_arg Real.cos h
      rw [Real.cos_neg, Real.cos_pi_div_two, hcos_arcsin] at hc; linarith
    · have hc := congr_arg Real.cos h
      rw [Real.cos_pi_div_two, hcos_arcsin] at hc; linarith
  have htan : Real.tan (Real.arcsin y) = (b / a) * Real.tan α := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_arcsin (by nlinarith) (by nlinarith), hcos_arcsin,
      Real.tan_eq_sin_div_cos]
    dsimp only [y]; field_simp [ha.ne', hcos.ne', hD_pos.ne']
  rw [← Real.arctan_tan harcsin_mem.1 harcsin_mem.2, htan]

/-- Area-preserving eccentricity parameterization (`main.tex:372`): for `s > 0` and `0 ≤ e < 1`,
`a = s^{1/2} (1 - e²)^{-1/4}` and `b = s^{1/2} (1 - e²)^{1/4}` satisfy `a * b = s`, `b ≤ a`,
`0 < b`, and `√(1 - b² / a²) = e`. -/
theorem eccentricity_axes_properties {s e : ℝ} (hs : 0 < s) (he0 : 0 ≤ e) (he1 : e < 1) :
    let a := s ^ (1 / 2 : ℝ) * (1 - e ^ 2) ^ (-1 / 4 : ℝ)
    let b := s ^ (1 / 2 : ℝ) * (1 - e ^ 2) ^ (1 / 4 : ℝ)
    a * b = s ∧ b ≤ a ∧ 0 < b ∧ Real.sqrt (1 - b ^ 2 / a ^ 2) = e := by
  dsimp only
  have h1e_pos : 0 < 1 - e ^ 2 := by nlinarith
  have hs_half_pos : 0 < s ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hs _
  refine ⟨?_, ?_, mul_pos hs_half_pos (Real.rpow_pos_of_pos h1e_pos _), ?_⟩
  · calc (s ^ (1 / 2 : ℝ) * (1 - e ^ 2) ^ (-1 / 4 : ℝ)) *
          (s ^ (1 / 2 : ℝ) * (1 - e ^ 2) ^ (1 / 4 : ℝ))
      _ = (s ^ (1 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) *
          ((1 - e ^ 2) ^ (-1 / 4 : ℝ) * (1 - e ^ 2) ^ (1 / 4 : ℝ)) := by ring
      _ = s ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) * (1 - e ^ 2) ^ ((-1 / 4 : ℝ) + (1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hs, ← Real.rpow_add h1e_pos]
      _ = s := by norm_num
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge h1e_pos
      (by nlinarith) (by norm_num)) hs_half_pos.le
  · have hratio : (s ^ (1 / 2 : ℝ) * (1 - e ^ 2) ^ (1 / 4 : ℝ)) ^ 2 /
        (s ^ (1 / 2 : ℝ) * (1 - e ^ 2) ^ (-1 / 4 : ℝ)) ^ 2 = 1 - e ^ 2 := by
      calc (s ^ (1 / 2 : ℝ) * (1 - e ^ 2) ^ (1 / 4 : ℝ)) ^ 2 /
            (s ^ (1 / 2 : ℝ) * (1 - e ^ 2) ^ (-1 / 4 : ℝ)) ^ 2
        _ = ((1 - e ^ 2) ^ (1 / 4 : ℝ)) ^ 2 / ((1 - e ^ 2) ^ (-1 / 4 : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow]; field_simp [hs_half_pos.ne']
        _ = ((1 - e ^ 2) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) / ((1 - e ^ 2) ^ (-1 / 4 : ℝ)) ^ (2 : ℝ) := by
            norm_cast
        _ = (1 - e ^ 2) ^ (((1 / 4 : ℝ) * 2) - ((-1 / 4 : ℝ) * 2)) := by
            rw [← Real.rpow_mul h1e_pos.le, ← Real.rpow_mul h1e_pos.le, ← Real.rpow_sub h1e_pos]
        _ = 1 - e ^ 2 := by norm_num
    rw [hratio, sub_sub_cancel, Real.sqrt_sq he0]

end Papers.arxiv_2409_04950
