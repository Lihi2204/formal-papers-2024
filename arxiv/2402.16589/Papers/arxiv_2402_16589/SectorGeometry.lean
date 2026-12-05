module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# Polar Coordinates and Circular Sector Domains

This module formalizes the geometric setting for the Laplace eigenvalue problem on planar circular
sectors
$\Omega = \{(r\cos\varphi, r\sin\varphi) \in \mathbb{R}^2 : 0 < r < 1,\, 0 < \varphi < \omega\}$
with opening angle $\omega \in (0, 2\pi]$ and mixed Dirichlet–Neumann boundary parts
$\Gamma_D$ (the outer circular arc) and $\Gamma_N$ (the two straight legs), following
Section 2.1 of T. Apel and P. Zilk, *Isogeometric analysis of the Laplace eigenvalue problem on
circular sectors: Regularity properties, graded meshes & variational crimes* (`arXiv:2402.16589`).

## Main declarations

* `Papers.«arxiv-2402.16589».toComplexEquiv`, `Papers.«arxiv-2402.16589».polarPoint`,
  `Papers.«arxiv-2402.16589».sectorSlitPlane`, `Papers.«arxiv-2402.16589».sectorAngle`: isometric
  complex identification of `EuclideanSpace ℝ (Fin 2)`, polar point parametrization, the
  positive-axis slit plane $\mathbb{R}^2 \setminus ([0, \infty) \times \{0\})$, and the smooth
  angular coordinate $\varphi \in (0, 2\pi)$ on `sectorSlitPlane`.
* `Papers.«arxiv-2402.16589».sectorDomainRadiusSet`, `Papers.«arxiv-2402.16589».sectorDomainSet`,
  `Papers.«arxiv-2402.16589».sectorDomainRadius`, `Papers.«arxiv-2402.16589».sectorDomain`,
  `Papers.«arxiv-2402.16589».extendedSectorDomain`: open sector domains of radius $R$, together
  with boundedness, nonemptiness, preconnectedness, and exact Lebesgue area $R^2 \omega / 2$.
* `Papers.«arxiv-2402.16589».dirichletBoundary`, `Papers.«arxiv-2402.16589».neumannBoundary`,
  `Papers.«arxiv-2402.16589».mem_dirichletBoundary_of_mem_closure_sectorDomain`,
  `Papers.«arxiv-2402.16589».sectorOrder`: the outer circular arc $\Gamma_D$, the straight legs
  $\Gamma_N$, disjointness from $\Omega$, boundary identification of unit-norm closure points,
  and the angular frequency parameter $\nu_k = k \pi / \omega$.

## Source correspondence

In `2024_ApelZilk_CAMWA_preprint.tex` (`arXiv:2402.16589`):

* Section 2.1 (`\label{eq: model problem}`, lines 201–210): `polarPoint`, `sectorSlitPlane`,
  `sectorAngle`, `sectorDomain`, `dirichletBoundary`, `neumannBoundary`.
* Section 2.2 (line 278): `sectorOrder`.
-/

public section

noncomputable section

open Bornology MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2402_16589

/-! ### Complex identification, polar coordinates, and the sector angle -/

section PolarGeometry

/-- The canonical real-linear isometry identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ` via
`x ↦ x 0 + x 1 * I`. -/
def toComplexEquiv : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ where
  toFun x := (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  invFun z := !₂[z.re, z.im]
  map_add' x y := by apply Complex.ext <;> simp
  map_smul' c x := by apply Complex.ext <;> simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp
  norm_map' x := by
    change ‖((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring

/-- Explicit defining formula for `toComplexEquiv`. -/
theorem toComplexEquiv_def (x : EuclideanSpace ℝ (Fin 2)) :
    toComplexEquiv x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by rfl

/-- Evaluation of `toComplexEquiv`. -/
@[simp, grind =]
theorem toComplexEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    toComplexEquiv x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by rfl

/-- Real part of `toComplexEquiv`. -/
theorem toComplexEquiv_apply_re (x : EuclideanSpace ℝ (Fin 2)) :
    (toComplexEquiv x).re = x 0 := by
  simp [toComplexEquiv_apply]

/-- Imaginary part of `toComplexEquiv`. -/
theorem toComplexEquiv_apply_im (x : EuclideanSpace ℝ (Fin 2)) :
    (toComplexEquiv x).im = x 1 := by
  simp [toComplexEquiv_apply]

/-- Evaluation of the inverse of `toComplexEquiv`. -/
@[simp, grind =]
theorem toComplexEquiv_symm_apply (z : ℂ) :
    toComplexEquiv.symm z = !₂[z.re, z.im] := by rfl

/-- First coordinate of `toComplexEquiv.symm`. -/
theorem toComplexEquiv_symm_apply_zero (z : ℂ) :
    toComplexEquiv.symm z 0 = z.re := by rfl

/-- Second coordinate of `toComplexEquiv.symm`. -/
theorem toComplexEquiv_symm_apply_one (z : ℂ) :
    toComplexEquiv.symm z 1 = z.im := by rfl

/-- `toComplexEquiv` preserves the Euclidean norm. -/
theorem norm_toComplexEquiv (x : EuclideanSpace ℝ (Fin 2)) :
    ‖toComplexEquiv x‖ = ‖x‖ :=
  toComplexEquiv.norm_map x

/-- Point in `EuclideanSpace ℝ (Fin 2)` with polar radius `r` and angle `φ`. -/
def polarPoint (r φ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * Real.cos φ, r * Real.sin φ]

/-- Explicit definition of `polarPoint`. -/
theorem polarPoint_def (r φ : ℝ) :
    polarPoint r φ = !₂[r * Real.cos φ, r * Real.sin φ] := by rfl

/-- Pointwise coordinate evaluation of `polarPoint`. -/
@[simp, grind =]
theorem polarPoint_apply (r φ : ℝ) (i : Fin 2) :
    polarPoint r φ i = (!₂[r * Real.cos φ, r * Real.sin φ] : EuclideanSpace ℝ (Fin 2)) i := by rfl

/-- First coordinate of `polarPoint`. -/
theorem polarPoint_apply_zero (r φ : ℝ) :
    polarPoint r φ 0 = r * Real.cos φ := by rfl

/-- Second coordinate of `polarPoint`. -/
theorem polarPoint_apply_one (r φ : ℝ) :
    polarPoint r φ 1 = r * Real.sin φ := by rfl

/-- Complex coordinate of `polarPoint r φ`. -/
theorem toComplexEquiv_polarPoint (r φ : ℝ) :
    toComplexEquiv (polarPoint r φ) = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
  rw [toComplexEquiv_apply, polarPoint_apply_zero, polarPoint_apply_one, Complex.exp_mul_I]
  push_cast
  simp [mul_add, mul_assoc]

/-- Norm of `polarPoint r φ`. -/
@[simp]
theorem norm_polarPoint (r φ : ℝ) : ‖polarPoint r φ‖ = |r| := by
  rw [← norm_toComplexEquiv, toComplexEquiv_polarPoint, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Norm of `polarPoint r φ` for nonnegative `r`. -/
theorem norm_polarPoint_of_nonneg {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    ‖polarPoint r φ‖ = r := by
  rw [norm_polarPoint, abs_of_nonneg hr]

/-- Smoothness of `polarPoint` as a map `ℝ × ℝ → EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
theorem contDiff_polarPoint {n : WithTop ℕ∞} :
    ContDiff ℝ n (Function.uncurry polarPoint) := by
  have h : Function.uncurry polarPoint = fun p : ℝ × ℝ =>
      toComplexEquiv.symm
        ((p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I)) := by
    funext ⟨r, φ⟩
    apply toComplexEquiv.injective
    rw [toComplexEquiv.apply_symm_apply, Function.uncurry_apply_pair,
      toComplexEquiv_polarPoint, Complex.exp_mul_I]
    push_cast
    ring
  rw [h]
  refine toComplexEquiv.symm.contDiff.comp ?_
  have hcos : ContDiff ℝ n (fun p : ℝ × ℝ => (Real.cos p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp contDiff_snd)
  have hsin : ContDiff ℝ n (fun p : ℝ × ℝ => (Real.sin p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp contDiff_snd)
  exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    (hcos.add (hsin.mul contDiff_const))

/-- Continuity of `polarPoint` as a map `ℝ × ℝ → EuclideanSpace ℝ (Fin 2)`. -/
@[fun_prop]
theorem continuous_polarPoint : Continuous (Function.uncurry polarPoint) :=
  (contDiff_polarPoint (n := 1)).continuous

/-- The slit plane `ℝ² \ ([0, ∞) × {0})`, on which `sectorAngle` takes values smoothly in
`(0, 2π)`. -/
def sectorSlitPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 < 0 ∨ x 1 ≠ 0}

/-- Explicit definition of `sectorSlitPlane`. -/
theorem sectorSlitPlane_def :
    sectorSlitPlane = {x : EuclideanSpace ℝ (Fin 2) | x 0 < 0 ∨ x 1 ≠ 0} := by rfl

/-- Membership characterization for `sectorSlitPlane`. -/
@[simp, grind =]
theorem mem_sectorSlitPlane_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sectorSlitPlane ↔ x 0 < 0 ∨ x 1 ≠ 0 := by rfl

/-- `sectorSlitPlane` is the complement of the closed ray `[0, ∞) × {0}`. -/
theorem sectorSlitPlane_eq_compl :
    sectorSlitPlane = ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 = 0})ᶜ := by
  ext x
  simp only [mem_sectorSlitPlane_iff, mem_compl_iff, mem_ofPred_eq, not_and,
    or_iff_not_imp_left, ne_eq, not_lt]

/-- `x ∈ sectorSlitPlane` iff `-(toComplexEquiv x)` belongs to `Complex.slitPlane`. -/
theorem mem_sectorSlitPlane_iff_neg_mem_slitPlane {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sectorSlitPlane ↔ -(toComplexEquiv x) ∈ Complex.slitPlane := by
  simp only [mem_sectorSlitPlane_iff, Complex.mem_slitPlane_iff, Complex.neg_re,
    toComplexEquiv_apply_re, Complex.neg_im, toComplexEquiv_apply_im, Left.neg_pos_iff,
    neg_ne_zero]

/-- `sectorSlitPlane` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_sectorSlitPlane : IsOpen sectorSlitPlane := by
  have heq : sectorSlitPlane = (fun x => -(toComplexEquiv x)) ⁻¹' Complex.slitPlane := by
    ext x
    exact mem_sectorSlitPlane_iff_neg_mem_slitPlane
  rw [heq]
  exact Complex.isOpen_slitPlane.preimage toComplexEquiv.continuous.neg

/-- Every point of `sectorSlitPlane` is nonzero. -/
theorem ne_zero_of_mem_sectorSlitPlane {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorSlitPlane) : x ≠ 0 := by
  intro h0
  rw [mem_sectorSlitPlane_iff, h0] at hx
  simp at hx

/-- Every point of `sectorSlitPlane` has positive norm. -/
theorem norm_pos_of_mem_sectorSlitPlane {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorSlitPlane) : 0 < ‖x‖ :=
  norm_pos_iff.2 (ne_zero_of_mem_sectorSlitPlane hx)

/-- Any polar point with `0 < r` and `φ ∈ (0, 2π)` belongs to `sectorSlitPlane`. -/
theorem polarPoint_mem_sectorSlitPlane {r φ : ℝ} (hr : 0 < r)
    (hφ : φ ∈ Ioo 0 (2 * Real.pi)) : polarPoint r φ ∈ sectorSlitPlane := by
  rw [mem_sectorSlitPlane_iff, polarPoint_apply_zero, polarPoint_apply_one]
  by_cases hsin : Real.sin φ = 0
  · left
    have hcos : Real.cos φ = -1 := by
      rcases Real.sin_eq_zero_iff_cos_eq.1 hsin with h1 | h1
      · exfalso
        have hlt : -(2 * Real.pi) < φ := by linarith [hφ.1, Real.pi_pos]
        have hangle : φ = 0 := (Real.cos_eq_one_iff_of_lt_of_lt hlt hφ.2).1 h1
        linarith [hφ.1]
      · exact h1
    nlinarith
  · right
    exact mul_ne_zero hr.ne' hsin

/-- Polar angle shifted to `(0, 2π)` along the positive real slit, defined by
`Complex.arg (-(toComplexEquiv x)) + π`. -/
def sectorAngle (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (-(toComplexEquiv x)) + Real.pi

/-- Explicit defining formula for `sectorAngle`. -/
theorem sectorAngle_def (x : EuclideanSpace ℝ (Fin 2)) :
    sectorAngle x = Complex.arg (-(toComplexEquiv x)) + Real.pi := by rfl

/-- Evaluation of `sectorAngle`. -/
@[simp, grind =]
theorem sectorAngle_apply (x : EuclideanSpace ℝ (Fin 2)) :
    sectorAngle x = Complex.arg (-(toComplexEquiv x)) + Real.pi := by rfl

/-- Measurability of `sectorAngle`. -/
@[fun_prop]
theorem measurable_sectorAngle : Measurable sectorAngle :=
  (Complex.measurable_arg.comp toComplexEquiv.continuous.neg.measurable).add_const _

/-- `sectorAngle` always lies in `(0, 2π]`. -/
theorem sectorAngle_mem_Ioc (x : EuclideanSpace ℝ (Fin 2)) :
    sectorAngle x ∈ Ioc 0 (2 * Real.pi) := by
  rw [sectorAngle_def]
  refine ⟨by linarith [Complex.neg_pi_lt_arg (-(toComplexEquiv x))],
    by linarith [Complex.arg_le_pi (-(toComplexEquiv x))]⟩

/-- On `sectorSlitPlane`, `sectorAngle` lies strictly in `(0, 2π)`. -/
theorem sectorAngle_mem_Ioo_of_mem_sectorSlitPlane {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ sectorSlitPlane) : sectorAngle x ∈ Ioo 0 (2 * Real.pi) := by
  rw [sectorAngle_def]
  have hlt : Complex.arg (-(toComplexEquiv x)) < Real.pi :=
    Complex.arg_lt_pi_iff.2 <| by
      have hsl := mem_sectorSlitPlane_iff_neg_mem_slitPlane.1 hx
      rw [Complex.mem_slitPlane_iff] at hsl
      exact hsl.imp le_of_lt id
  exact ⟨by linarith [Complex.neg_pi_lt_arg (-(toComplexEquiv x))], by linarith⟩

/-- `sectorAngle` recovers `φ ∈ (0, 2π)` on `polarPoint r φ` when `r > 0`. -/
theorem sectorAngle_polarPoint {r φ : ℝ} (hr : 0 < r) (hφ : φ ∈ Ioo 0 (2 * Real.pi)) :
    sectorAngle (polarPoint r φ) = φ := by
  rw [sectorAngle_def, toComplexEquiv_polarPoint]
  have hneg : -((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      (r : ℂ) * (Complex.cos ((φ - Real.pi : ℝ) : ℂ) +
        Complex.sin ((φ - Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos φ, ← Complex.ofReal_sin φ,
      ← Complex.ofReal_cos (φ - Real.pi), ← Complex.ofReal_sin (φ - Real.pi),
      Real.cos_sub_pi, Real.sin_sub_pi]
    push_cast
    ring
  rw [hneg, Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩]
  ring

/-- Polar reconstruction `polarPoint ‖x‖ (sectorAngle x) = x` for every `x`. -/
theorem polarPoint_norm_sectorAngle (x : EuclideanSpace ℝ (Fin 2)) :
    polarPoint ‖x‖ (sectorAngle x) = x := by
  apply toComplexEquiv.injective
  have hnorm : ‖-(toComplexEquiv x)‖ = ‖x‖ := by
    rw [norm_neg, norm_toComplexEquiv]
  have hmul : (‖x‖ : ℂ) * Complex.exp ((sectorAngle x : ℂ) * Complex.I) = toComplexEquiv x := by
    rw [sectorAngle_def]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, mul_neg, ← hnorm,
      Complex.norm_mul_exp_arg_mul_I, neg_neg]
  rw [toComplexEquiv_polarPoint, hmul]

/-- Characterization of `sectorAngle x < π` as the open upper half-plane `0 < x 1`. -/
theorem sectorAngle_lt_pi_iff {x : EuclideanSpace ℝ (Fin 2)} :
    sectorAngle x < Real.pi ↔ 0 < x 1 := by
  rw [sectorAngle_def, add_lt_iff_neg_right Real.pi, Complex.arg_neg_iff]
  simp

/-- Smoothness of `sectorAngle` on `sectorSlitPlane`. -/
theorem contDiffAt_sectorAngle {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sectorSlitPlane)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n sectorAngle x := by
  have hneg : ContDiffAt ℝ n (fun y => -(toComplexEquiv y)) x :=
    (-toComplexEquiv.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.contDiffAt
  have harg : ContDiffAt ℝ n (fun y => Complex.arg (-(toComplexEquiv y))) x :=
    (Complex.contDiffAt_arg (mem_sectorSlitPlane_iff_neg_mem_slitPlane.1 hx)).fun_comp x hneg
  exact harg.add contDiffAt_const

/-- Smoothness of `sectorAngle` on the open set `sectorSlitPlane`. -/
theorem contDiffOn_sectorAngle {n : WithTop ℕ∞} :
    ContDiffOn ℝ n sectorAngle sectorSlitPlane := fun _ hx =>
  (contDiffAt_sectorAngle hx).contDiffWithinAt

/-- Continuity of `sectorAngle` on `sectorSlitPlane`. -/
theorem continuousOn_sectorAngle : ContinuousOn sectorAngle sectorSlitPlane :=
  (contDiffOn_sectorAngle (n := 1)).continuousOn

end PolarGeometry

/-! ### Circular sector domains and boundary decomposition -/

section SectorDomains

/-- Unbundled polar-parametrization set of the open circular sector of radius `R` and opening
`ω`. -/
def sectorDomainRadiusSet (R ω : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ r φ : ℝ, 0 < r ∧ r < R ∧ 0 < φ ∧ φ < ω ∧ x = polarPoint r φ}

/-- Explicit definition of `sectorDomainRadiusSet`. -/
theorem sectorDomainRadiusSet_def (R ω : ℝ) :
    sectorDomainRadiusSet R ω =
      {x : EuclideanSpace ℝ (Fin 2) | ∃ r φ : ℝ, 0 < r ∧ r < R ∧ 0 < φ ∧ φ < ω ∧
        x = polarPoint r φ} := by rfl

/-- Membership in `sectorDomainRadiusSet`. -/
@[simp, grind =]
theorem mem_sectorDomainRadiusSet_iff {R ω : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sectorDomainRadiusSet R ω ↔
      ∃ r φ : ℝ, 0 < r ∧ r < R ∧ 0 < φ ∧ φ < ω ∧ x = polarPoint r φ := by rfl

/-- Unbundled polar-parametrization set of the unit-radius circular sector `Ω` of opening `ω`. -/
def sectorDomainSet (ω : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  sectorDomainRadiusSet 1 ω

/-- Explicit definition of `sectorDomainSet`. -/
theorem sectorDomainSet_def (ω : ℝ) :
    sectorDomainSet ω = sectorDomainRadiusSet 1 ω := by rfl

/-- Membership in `sectorDomainSet`. -/
@[simp, grind =]
theorem mem_sectorDomainSet_iff {ω : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sectorDomainSet ω ↔
      ∃ r φ : ℝ, 0 < r ∧ r < 1 ∧ 0 < φ ∧ φ < ω ∧ x = polarPoint r φ := by rfl

/-- The open circular sector of radius `R` and opening angle `ω` as an element of
`Opens (EuclideanSpace ℝ (Fin 2))`. -/
@[expose] def sectorDomainRadius (R ω : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨sectorSlitPlane ∩ {x | ‖x‖ < R ∧ sectorAngle x < ω}, by
    have hnorm : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) => ‖x‖) sectorSlitPlane :=
      continuous_norm.continuousOn
    have hsub : sectorSlitPlane ∩ {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ < R ∧ sectorAngle x < ω} =
        {x ∈ sectorSlitPlane | (fun x => (‖x‖, sectorAngle x)) x ∈ Iio R ×ˢ Iio ω} := by
      ext x
      simp [mem_prod, mem_Iio]
    rw [hsub]
    exact (hnorm.prodMk continuousOn_sectorAngle).isOpen_inter_preimage
      isOpen_sectorSlitPlane (isOpen_Iio.prod isOpen_Iio)⟩

/-- Explicit definition of `sectorDomainRadius`. -/
theorem sectorDomainRadius_def (R ω : ℝ) :
    sectorDomainRadius R ω =
      ⟨sectorSlitPlane ∩ {x | ‖x‖ < R ∧ sectorAngle x < ω},
        (sectorDomainRadius R ω).isOpen⟩ := by rfl

/-- Coercion of `sectorDomainRadius` to a set. -/
theorem coe_sectorDomainRadius (R ω : ℝ) :
    (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))) =
      sectorSlitPlane ∩ {x | ‖x‖ < R ∧ sectorAngle x < ω} := by rfl

/-- Pointwise membership in `sectorDomainRadius`. -/
@[simp, grind =]
theorem mem_sectorDomainRadius_iff {R ω : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sectorDomainRadius R ω ↔ x ∈ sectorSlitPlane ∧ ‖x‖ < R ∧ sectorAngle x < ω := by rfl

/-- For `ω ≤ 2π`, the open set `sectorDomainRadius R ω` coincides with the polar-parametrization
set `sectorDomainRadiusSet R ω`. -/
theorem coe_sectorDomainRadius_eq_sectorDomainRadiusSet {R ω : ℝ} (hω : ω ≤ 2 * Real.pi) :
    (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))) = sectorDomainRadiusSet R ω := by
  ext x
  constructor
  · intro hx
    rw [SetLike.mem_coe, mem_sectorDomainRadius_iff] at hx
    exact ⟨‖x‖, sectorAngle x, norm_pos_of_mem_sectorSlitPlane hx.1, hx.2.1,
      (sectorAngle_mem_Ioo_of_mem_sectorSlitPlane hx.1).1, hx.2.2,
      (polarPoint_norm_sectorAngle x).symm⟩
  · rintro ⟨r, φ, hr, hrR, hφ0, hφω, rfl⟩
    have hφ : φ ∈ Ioo 0 (2 * Real.pi) := ⟨hφ0, hφω.trans_le hω⟩
    rw [SetLike.mem_coe, mem_sectorDomainRadius_iff, norm_polarPoint_of_nonneg hr.le,
      sectorAngle_polarPoint hr hφ]
    exact ⟨polarPoint_mem_sectorSlitPlane hr hφ, hrR, hφω⟩

/-- Monotonicity of `sectorDomainRadius` in the radius. -/
theorem sectorDomainRadius_mono {R₁ R₂ ω : ℝ} (hR : R₁ ≤ R₂) :
    sectorDomainRadius R₁ ω ≤ sectorDomainRadius R₂ ω := fun _ hx =>
  ⟨hx.1, hx.2.1.trans_le hR, hx.2.2⟩

/-- `sectorDomainRadius R ω` is contained in `Metric.ball 0 R`, hence bounded. -/
theorem sectorDomainRadius_subset_ball (R ω : ℝ) :
    (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ball 0 R := fun _ hx => by
  simpa [mem_ball_zero_iff] using hx.2.1

/-- `sectorDomainRadius R ω` is bounded for all `R` and `ω`. -/
theorem isBounded_sectorDomainRadius (R ω : ℝ) :
    Bornology.IsBounded (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  isBounded_ball.subset (sectorDomainRadius_subset_ball R ω)

/-- `sectorDomainRadius R ω` has finite Lebesgue measure for all `R` and `ω`. -/
theorem volume_sectorDomainRadius_lt_top (R ω : ℝ) :
    volume (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
  (isBounded_sectorDomainRadius R ω).measure_lt_top

/-- `sectorDomainRadius R ω` is nonempty whenever `0 < R` and `0 < ω`. -/
theorem nonempty_sectorDomainRadius {R ω : ℝ} (hR : 0 < R) (hω : 0 < ω) :
    (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  refine ⟨polarPoint (R / 2) (min ω (2 * Real.pi) / 2), ?_⟩
  have hφ0 : 0 < min ω (2 * Real.pi) / 2 := div_pos (lt_min hω (by positivity)) zero_lt_two
  have hφpi : min ω (2 * Real.pi) / 2 < 2 * Real.pi := by
    linarith [min_le_right ω (2 * Real.pi), Real.pi_pos]
  have hφω : min ω (2 * Real.pi) / 2 < ω := by linarith [min_le_left ω (2 * Real.pi)]
  rw [SetLike.mem_coe, mem_sectorDomainRadius_iff,
    norm_polarPoint_of_nonneg (by positivity),
    sectorAngle_polarPoint (by positivity) ⟨hφ0, hφpi⟩]
  exact ⟨polarPoint_mem_sectorSlitPlane (by positivity) ⟨hφ0, hφpi⟩, by linarith, hφω⟩

/-- `sectorDomainRadius R ω` is preconnected for all `R` and `ω`. -/
theorem isPreconnected_sectorDomainRadius (R ω : ℝ) :
    IsPreconnected (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))) := by
  set ω' := min ω (2 * Real.pi)
  have heq : (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))) =
      Function.uncurry polarPoint '' (Ioo 0 R ×ˢ Ioo 0 ω') := by
    have hset : (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))) =
        (sectorDomainRadius R ω' : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      simp only [SetLike.mem_coe, mem_sectorDomainRadius_iff]
      exact ⟨fun ⟨hs, hr, hωx⟩ =>
          ⟨hs, hr, lt_min_iff.2 ⟨hωx, (sectorAngle_mem_Ioo_of_mem_sectorSlitPlane hs).2⟩⟩,
        fun ⟨hs, hr, hωx⟩ => ⟨hs, hr, (lt_min_iff.1 hωx).1⟩⟩
    rw [hset, coe_sectorDomainRadius_eq_sectorDomainRadiusSet (min_le_right _ _)]
    ext x
    simp only [mem_sectorDomainRadiusSet_iff, mem_image, mem_prod, mem_Ioo, Prod.exists,
      Function.uncurry]
    tauto
  rw [heq]
  exact ((convex_Ioo 0 R).prod (convex_Ioo 0 ω')).isPreconnected.image _
    continuous_polarPoint.continuousOn

/-- Lebesgue area of `sectorDomainRadius R ω` equals `ENNReal.ofReal (R² * ω / 2)` for `0 ≤ R`
and `ω ≤ 2π` (which equals `0` if `ω ≤ 0`). -/
theorem volume_sectorDomainRadius {R ω : ℝ} (hR : 0 ≤ R) (hω : ω ≤ 2 * Real.pi) :
    volume (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))) =
      ENNReal.ofReal (R ^ 2 * ω / 2) := by
  let negToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
    toComplexEquiv.trans (LinearIsometryEquiv.neg ℝ)
  have hneg_apply (z : ℂ) : (LinearIsometryEquiv.neg ℝ) z = -z := by rfl
  have hmp : MeasurePreserving negToComplex.symm volume volume :=
    negToComplex.symm.measurePreserving
  let B : Set (ℝ × ℝ) := Ioo 0 R ×ˢ Ioo (-Real.pi) (ω - Real.pi)
  have hBmeas : MeasurableSet B := measurableSet_Ioo.prod measurableSet_Ioo
  have hBsub : B ⊆ polarCoord.target := by
    intro ⟨r, θ⟩ ⟨hr, hθ⟩
    exact ⟨hr.1, hθ.1, by linarith [hθ.2]⟩
  have himg : negToComplex '' (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))) =
      Complex.polarCoord.symm '' B := by
    rw [coe_sectorDomainRadius_eq_sectorDomainRadiusSet hω]
    ext z
    constructor
    · rintro ⟨x, ⟨r, φ, hr, hrR, hφ0, hφω, rfl⟩, rfl⟩
      refine ⟨(r, φ - Real.pi), ⟨⟨hr, hrR⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
      simp only [negToComplex, LinearIsometryEquiv.trans_apply, hneg_apply,
        toComplexEquiv_polarPoint, Complex.polarCoord_symm_apply, Complex.exp_mul_I,
        Real.cos_sub_pi, Real.sin_sub_pi]
      push_cast
      ring
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr, hrR⟩, ⟨hθ1, hθ2⟩⟩, rfl⟩
      refine ⟨polarPoint r (θ + Real.pi),
        ⟨r, θ + Real.pi, hr, hrR, by linarith, by linarith, rfl⟩, ?_⟩
      simp only [negToComplex, LinearIsometryEquiv.trans_apply, hneg_apply,
        toComplexEquiv_polarPoint, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_add, Complex.sin_add, Complex.cos_pi, Complex.sin_pi]
      ring
  have himg_pre :
      negToComplex '' (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))) =
        negToComplex.symm ⁻¹' (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))) :=
    negToComplex.toEquiv.image_eq_preimage_symm _
  have hvol : volume (sectorDomainRadius R ω : Set (EuclideanSpace ℝ (Fin 2))) =
      volume (Complex.polarCoord.symm '' B) := by
    rw [← himg, himg_pre]
    exact (hmp.measure_preimage
      (sectorDomainRadius R ω).isOpen.measurableSet.nullMeasurableSet).symm
  have hmeas_img : MeasurableSet (Complex.polarCoord.symm '' B) := by
    rw [← himg]
    exact (negToComplex.toHomeomorph.isOpenMap _ (sectorDomainRadius R ω).isOpen).measurableSet
  rw [hvol, ← lintegral_indicator_one hmeas_img, ← Complex.lintegral_comp_polarCoord_symm]
  have hind : EqOn (fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • (Complex.polarCoord.symm '' B).indicator (1 : ℂ → ℝ≥0∞)
        (Complex.polarCoord.symm p))
      (B.indicator fun p : ℝ × ℝ => ENNReal.ofReal p.1) polarCoord.target := by
    intro p hp
    have hmem : Complex.polarCoord.symm p ∈ Complex.polarCoord.symm '' B ↔ p ∈ B :=
      ⟨fun ⟨q, hq, hqp⟩ => by rwa [Complex.polarCoord.symm.injOn (hBsub hq) hp hqp] at hq,
        fun hpB => ⟨p, hpB, rfl⟩⟩
    by_cases hpB : p ∈ B
    · simp only [smul_eq_mul, indicator_of_mem (hmem.2 hpB), Pi.one_apply, mul_one,
        indicator_of_mem hpB]
    · simp only [smul_eq_mul, indicator_of_notMem (mt hmem.1 hpB), mul_zero,
        indicator_of_notMem hpB]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hind,
    setLIntegral_indicator hBmeas, inter_eq_self_of_subset_left hBsub]
  dsimp only [B]
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _
      (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1).aemeasurable]
  have hint_r : ∫⁻ r in Ioo 0 R, ENNReal.ofReal r = ENNReal.ofReal (R ^ 2 / 2) := by
    have h1 : IntegrableOn id (Ioo (0 : ℝ) R) :=
      continuous_id.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have h2 : ∫⁻ r in Ioo 0 R, ENNReal.ofReal r = ENNReal.ofReal (∫ r in Ioo 0 R, r) :=
      (ofReal_integral_eq_lintegral_ofReal h1
        ((ae_restrict_mem measurableSet_Ioo).mono fun _ hr => hr.1.le)).symm
    rw [h2, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hR, integral_id]
    congr 1
    ring
  simp_rw [setLIntegral_const, Real.volume_Ioo, show ω - Real.pi - -Real.pi = ω by ring]
  rw [lintegral_mul_const _ (by fun_prop), hint_r, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The open unit-radius circular sector `Ω = {(r cos φ, r sin φ) : 0 < r < 1, 0 < φ < ω}`. -/
def sectorDomain (ω : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  sectorDomainRadius 1 ω

/-- Explicit definition of `sectorDomain`. -/
theorem sectorDomain_def (ω : ℝ) :
    sectorDomain ω = sectorDomainRadius 1 ω := by rfl

/-- Coercion of `sectorDomain` to a set. -/
theorem coe_sectorDomain (ω : ℝ) :
    (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))) =
      sectorSlitPlane ∩ {x | ‖x‖ < 1 ∧ sectorAngle x < ω} := by rfl

/-- Pointwise membership in `sectorDomain`. -/
@[simp, grind =]
theorem mem_sectorDomain_iff {ω : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ sectorDomain ω ↔ x ∈ sectorSlitPlane ∧ ‖x‖ < 1 ∧ sectorAngle x < ω := by rfl

/-- For `ω ≤ 2π`, `sectorDomain ω` coincides with `sectorDomainSet ω`. -/
theorem coe_sectorDomain_eq_sectorDomainSet {ω : ℝ} (hω : ω ≤ 2 * Real.pi) :
    (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))) = sectorDomainSet ω :=
  coe_sectorDomainRadius_eq_sectorDomainRadiusSet hω

/-- `sectorDomain ω` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isBounded_sectorDomain (ω : ℝ) :
    Bornology.IsBounded (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  isBounded_sectorDomainRadius 1 ω

/-- `sectorDomain ω` is nonempty whenever `0 < ω`. -/
theorem nonempty_sectorDomain {ω : ℝ} (hω : 0 < ω) :
    (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  nonempty_sectorDomainRadius zero_lt_one hω

/-- `sectorDomain ω` is preconnected for all `ω`. -/
theorem isPreconnected_sectorDomain (ω : ℝ) :
    IsPreconnected (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  isPreconnected_sectorDomainRadius 1 ω

/-- Lebesgue area of `sectorDomain ω` equals `ENNReal.ofReal (ω / 2)` for `ω ≤ 2π` (which
equals `ω / 2` when `0 ≤ ω` and `0` otherwise). -/
theorem volume_sectorDomain {ω : ℝ} (hω : ω ≤ 2 * Real.pi) :
    volume (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))) = ENNReal.ofReal (ω / 2) := by
  simpa [sectorDomain_def] using volume_sectorDomainRadius zero_le_one hω

/-- Lebesgue measure of `sectorDomain ω` is finite. -/
theorem volume_sectorDomain_lt_top (ω : ℝ) :
    volume (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
  volume_sectorDomainRadius_lt_top 1 ω

/-- Lebesgue measure of `sectorDomain ω` is strictly positive whenever `0 < ω`. -/
theorem volume_sectorDomain_pos {ω : ℝ} (hω : 0 < ω) :
    0 < volume (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))) :=
  (sectorDomain ω).isOpen.measure_pos volume (nonempty_sectorDomain hω)

/-- The extended open circular sector `sectorDomainRadius 2 ω` of radius `2` and angle `ω`, used
to enforce the homogeneous Dirichlet condition on `Γ_D` without forcing vanishing on `Γ_N`. -/
def extendedSectorDomain (ω : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  sectorDomainRadius 2 ω

/-- Explicit definition of `extendedSectorDomain`. -/
theorem extendedSectorDomain_def (ω : ℝ) :
    extendedSectorDomain ω = sectorDomainRadius 2 ω := by rfl

/-- Pointwise membership in `extendedSectorDomain`. -/
@[simp, grind =]
theorem mem_extendedSectorDomain_iff {ω : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ extendedSectorDomain ω ↔ x ∈ sectorSlitPlane ∧ ‖x‖ < 2 ∧ sectorAngle x < ω := by rfl

/-- `sectorDomain ω ≤ extendedSectorDomain ω`. -/
theorem sectorDomain_le_extendedSectorDomain (ω : ℝ) :
    sectorDomain ω ≤ extendedSectorDomain ω :=
  sectorDomainRadius_mono one_le_two

/-- The outer circular Dirichlet boundary `Γ_D = {(cos φ, sin φ) : 0 ≤ φ ≤ ω}`. -/
def dirichletBoundary (ω : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ ω ∧ x = polarPoint 1 φ}

/-- Explicit definition of `dirichletBoundary`. -/
theorem dirichletBoundary_def (ω : ℝ) :
    dirichletBoundary ω =
      {x : EuclideanSpace ℝ (Fin 2) | ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ ω ∧ x = polarPoint 1 φ} := by rfl

/-- Membership in `dirichletBoundary`. -/
@[simp, grind =]
theorem mem_dirichletBoundary_iff {ω : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ dirichletBoundary ω ↔ ∃ φ : ℝ, 0 ≤ φ ∧ φ ≤ ω ∧ x = polarPoint 1 φ := by rfl

/-- The two straight Neumann angle legs `Γ_N = {(r cos φ, r sin φ) : 0 ≤ r < 1, φ ∈ {0, ω}}`. -/
def neumannBoundary (ω : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ r φ : ℝ, 0 ≤ r ∧ r < 1 ∧ (φ = 0 ∨ φ = ω) ∧ x = polarPoint r φ}

/-- Explicit definition of `neumannBoundary`. -/
theorem neumannBoundary_def (ω : ℝ) :
    neumannBoundary ω =
      {x : EuclideanSpace ℝ (Fin 2) |
        ∃ r φ : ℝ, 0 ≤ r ∧ r < 1 ∧ (φ = 0 ∨ φ = ω) ∧ x = polarPoint r φ} := by rfl

/-- Membership in `neumannBoundary`. -/
@[simp, grind =]
theorem mem_neumannBoundary_iff {ω : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ neumannBoundary ω ↔
      ∃ r φ : ℝ, 0 ≤ r ∧ r < 1 ∧ (φ = 0 ∨ φ = ω) ∧ x = polarPoint r φ := by rfl

/-- `sectorDomain ω` and `dirichletBoundary ω` are disjoint. -/
theorem disjoint_sectorDomain_dirichletBoundary (ω : ℝ) :
    Disjoint (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))) (dirichletBoundary ω) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨φ, _, _, rfl⟩
  rw [SetLike.mem_coe, mem_sectorDomain_iff, norm_polarPoint_of_nonneg zero_le_one] at hx
  exact lt_irrefl 1 hx.2.1

/-- `sectorDomain ω` and `neumannBoundary ω` are disjoint whenever `ω ≤ 2π`. -/
theorem disjoint_sectorDomain_neumannBoundary {ω : ℝ} (hω : ω ≤ 2 * Real.pi) :
    Disjoint (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))) (neumannBoundary ω) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨r, φ, hr, _, hφ, rfl⟩
  rw [SetLike.mem_coe, mem_sectorDomain_iff] at hx
  rcases hr.eq_or_lt with rfl | hrpos
  · apply ne_zero_of_mem_sectorSlitPlane hx.1
    ext i
    fin_cases i <;> simp
  · rcases hφ with rfl | hφω
    · have h0 : polarPoint r 0 ∉ sectorSlitPlane := by
        simp [mem_sectorSlitPlane_iff, hrpos.le]
      exact h0 hx.1
    · rw [hφω] at hx
      by_cases hω0 : ω ≤ 0
      · have := (sectorAngle_mem_Ioo_of_mem_sectorSlitPlane hx.1).1
        linarith [hx.2.2]
      · have hωpos : 0 < ω := lt_of_not_ge hω0
        rcases eq_or_lt_of_le hω with rfl | hωlt
        · have h0 : polarPoint r (2 * Real.pi) ∉ sectorSlitPlane := by
            simp [mem_sectorSlitPlane_iff, hrpos.le]
          exact h0 hx.1
        · rw [sectorAngle_polarPoint hrpos ⟨hωpos, hωlt⟩] at hx
          exact lt_irrefl ω hx.2.2

/-- Every point of `closure (sectorDomain ω)` with unit norm lies on `dirichletBoundary ω`. -/
theorem mem_dirichletBoundary_of_mem_closure_sectorDomain {ω : ℝ} (hω : ω ∈ Ioc 0 (2 * Real.pi))
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))))
    (hx1 : ‖x‖ = 1) : x ∈ dirichletBoundary ω := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) :=
    Function.uncurry polarPoint '' (Icc 0 1 ×ˢ Icc 0 ω)
  have hKcompact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image continuous_polarPoint
  have hsub : (sectorDomain ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ K := by
    rw [coe_sectorDomain_eq_sectorDomainSet hω.2]
    rintro y ⟨r, φ, hr0, hr1, hφ0, hφω, rfl⟩
    exact ⟨(r, φ), ⟨⟨hr0.le, hr1.le⟩, ⟨hφ0.le, hφω.le⟩⟩, rfl⟩
  obtain ⟨⟨r, φ⟩, ⟨⟨hr0, _⟩, ⟨hφ0, hφω⟩⟩, hxy⟩ := (closure_minimal hsub hKcompact.isClosed) hx
  have hr : r = 1 := by
    have := congrArg norm hxy
    dsimp [Function.uncurry] at this
    rw [norm_polarPoint_of_nonneg hr0, hx1] at this
    exact this
  refine ⟨φ, hφ0, hφω, ?_⟩
  rw [← hr, ← hxy]
  rfl

/-- Angular frequency parameter `ν_k = k * π / ω` of a circular sector of opening angle `ω`. -/
def sectorOrder (ω : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * Real.pi / ω

/-- Unapplied unfolding of `sectorOrder`. -/
theorem sectorOrder_def : sectorOrder = fun (ω : ℝ) (k : ℕ) ↦ (k : ℝ) * Real.pi / ω := by rfl

@[simp, grind =]
theorem sectorOrder_apply (ω : ℝ) (k : ℕ) : sectorOrder ω k = (k : ℝ) * Real.pi / ω := by rfl

/-- Vanishing of `sectorOrder` at `k = 0`. -/
theorem sectorOrder_zero (ω : ℝ) : sectorOrder ω 0 = 0 := by
  simp [sectorOrder_apply]

/-- Nonnegativity of `sectorOrder ω k` for `0 ≤ ω`. -/
theorem sectorOrder_nonneg {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) : 0 ≤ sectorOrder ω k :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg k) Real.pi_pos.le) hω

/-- Strict positivity of `sectorOrder ω k` for `0 < ω` and `0 < k`. -/
theorem sectorOrder_pos {ω : ℝ} (hω : 0 < ω) {k : ℕ} (hk : 0 < k) : 0 < sectorOrder ω k :=
  div_pos (mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos) hω

end SectorDomains

end Papers.arxiv_2402_16589

end
