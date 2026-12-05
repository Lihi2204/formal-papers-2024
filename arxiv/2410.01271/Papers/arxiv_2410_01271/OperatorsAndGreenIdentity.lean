module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, B. Purtić,
   "Green function for $T_\alpha$-Laplacian in higher dimensions", arXiv:2410.01271,
   https://arxiv.org/abs/2410.01271. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Divergence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Geometry.Euclidean.Volume.Polar

/-!
# Differential Operators and Weighted Green's Second Identity for the $T_\alpha$-Laplacian

This module formalizes in Lean with standard axioms the differential operators on the Euclidean
unit ball $\mathbb{B}^n \subset \mathbb{R}^n$, their algebraic and geometric invariance
properties, radial and harmonic-polynomial reductions, and the weighted Green's second identities
on balls and annuli from M. Mateljević, N. Mutavdžić, and B. Purtić, *"Green function for
$T_\alpha$-Laplacian in higher dimensions"* (`arXiv:2410.01271v1`).

## Main declarations

* `Papers.arxiv_2410_01271.radialDeriv`: Euler radial derivative
  $R u(x) = \langle x, \nabla u(x)\rangle$.
* `Papers.arxiv_2410_01271.liuPengOp`: Liu–Peng operator $\Delta_\gamma$ on $\mathbb{R}^n$.
* `Papers.arxiv_2410_01271.tAlphaOp`: weighted elliptic operator
  $T_\alpha u(x) = (1 - \|x\|^2)\Delta u(x) + 2\alpha R u(x) + (n - 2 - \alpha)\alpha u(x)$,
  with bridges `mul_tAlphaOp_eq_liuPengOp` and `tAlphaOp_eq_div_liuPengOp`.
* `Papers.arxiv_2410_01271.hyperbolicLaplacian`: hyperbolic Laplace–Beltrami operator $\Delta_h$
  and bridges `hyperbolicLaplacian_eq_mul_tAlphaOp` and `hyperbolicLaplacian_eq_mul_liuPengOp`.
* `Papers.arxiv_2410_01271.tAlphaVecOp`, `Papers.arxiv_2410_01271.hyperbolicVecLaplacian`:
  componentwise vector-valued extensions to `EuclideanSpace ℝ (Fin m)`.
* `Papers.arxiv_2410_01271.IsTAlphaHarmonic`, `Papers.arxiv_2410_01271.IsLiuPengHarmonic`:
  $T_\alpha$-harmonic and $\Delta_\gamma$-harmonic predicates on the open unit ball, plus compact
  parametric-integral differentiation `tAlphaOp_integral_smul_of_contDiffOn`.
* `Papers.arxiv_2410_01271.tAlphaOp_comp_norm_sq`,
  `Papers.arxiv_2410_01271.tAlphaOp_comp_norm_sq_mul_harmonic`: hypergeometric ODE reductions of
  $T_\alpha$ on radial functions $f(\|x\|^2)$ and spherical-harmonic modes $g(\|x\|^2) H_k(x)$.
* `Papers.arxiv_2410_01271.weighted_green_second_identity`: weighted Green's second identity for
  $T_\alpha$ on concentric balls $r \mathbb{B}^n$ ($0 < r < 1$).
* `Papers.arxiv_2410_01271.weighted_green_annulus_identity`: annular weighted Green formula on
  $r \mathbb{B}^n \setminus \varepsilon \mathbb{B}^n$ ($0 < \varepsilon < r < 1$), together with
  `weighted_green_annulus_of_tAlphaOp_right_eq_zero` and
  `weighted_green_annulus_sign_counterexample`.
* `Papers.arxiv_2410_01271.sphericalMean_eq_mul_of_isTAlphaHarmonic_radial`: spherical-mean
  Wronskian identity for $T_\alpha$-harmonic functions against radial $T_\alpha$-harmonic profiles.

## Source correspondence

* Equation `(\ref{gamaLap})` (`main.tex` line 253): `liuPengOp`, `liuPengOp_eq_sum_fderiv`.
* Equation `(\ref{alfaLap})` (`main.tex` line 259) and bridge (`main.tex` line 784): `tAlphaOp`,
  `mul_tAlphaOp_eq_liuPengOp`, `tAlphaOp_eq_div_liuPengOp`.
* Hyperbolic Laplacian (`main.tex` lines 333–334): `hyperbolicLaplacian`,
  `hyperbolicLaplacian_eq_mul_tAlphaOp`, `hyperbolicLaplacian_eq_mul_liuPengOp`,
  `tAlphaVecOp`, `hyperbolicVecLaplacian`.
* Radial reduction (`main.tex` lines 553–564, 610): `radialDeriv`, `radialDeriv_comp_norm_sq`,
  `tAlphaOp_comp_norm_sq`, `tAlphaOp_comp_norm_sq_mul_harmonic`.
* Weighted Green's second identity (`\ref{a-GrFla}`, `main.tex` lines 611–656):
  `weighted_green_second_identity`, `weighted_green_second_identity_of_isTAlphaHarmonic`.
* Punctured-ball / annular Green identity (`\ref{GrinBr}`, `main.tex` lines 702–708):
  `weighted_green_annulus_identity_punctured`, `weighted_green_annulus_identity`,
  `weighted_green_annulus_of_tAlphaOp_right_eq_zero`.
* $T_\alpha$-harmonicity (`main.tex` line 1057): `IsTAlphaHarmonic`, `IsLiuPengHarmonic`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2410_01271

/-! ### 1. Differential Operators on Euclidean Space -/

section Operators

variable {n m : ℕ}

/-- Euler radial derivative $R u(x) = \langle x, \nabla u(x)\rangle$ on $\mathbb{R}^n$. -/
def radialDeriv (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, gradient u x⟫_ℝ

/-- Definitional unfolding of `radialDeriv` as a function. -/
theorem radialDeriv_def (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    radialDeriv u = fun x ↦ ⟪x, gradient u x⟫_ℝ := by
  ext x; rw [radialDeriv]

/-- Pointwise evaluation of `radialDeriv`. -/
theorem radialDeriv_apply (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialDeriv u x = ⟪x, gradient u x⟫_ℝ := by
  rw [radialDeriv]

/-- The radial derivative equals the Fréchet derivative evaluated along the position vector $x$. -/
theorem radialDeriv_eq_fderiv_self (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialDeriv u x = fderiv ℝ u x x := by
  simp [radialDeriv]

/-- Coordinate expansion $R u(x) = \sum_{i=1}^n x_i \frac{\partial u}{\partial x_i}(x)$. -/
theorem radialDeriv_eq_sum_single (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialDeriv u x =
      ∑ i : Fin n, x i * fderiv ℝ u x (EuclideanSpace.single i 1) := by
  rw [radialDeriv_eq_fderiv_self]
  have hx : x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => enter [2]; rw [hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

@[simp] theorem radialDeriv_apply_zero (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    radialDeriv u 0 = 0 := by simp [radialDeriv]

@[simp] theorem radialDeriv_zero (x : EuclideanSpace ℝ (Fin n)) :
    radialDeriv (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by simp [radialDeriv_eq_fderiv_self]

@[simp] theorem radialDeriv_const (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialDeriv (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by
  simp [radialDeriv_eq_fderiv_self]

@[simp] theorem radialDeriv_neg (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialDeriv (-u) x = -radialDeriv u x := by simp [radialDeriv]

@[simp] theorem radialDeriv_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialDeriv (c • u) x = c * radialDeriv u x := by
  rw [radialDeriv, TauCeti.gradient_const_smul, conj_trivial, real_inner_smul_right, radialDeriv]

@[simp] theorem radialDeriv_const_mul (c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialDeriv (fun y ↦ c * u y) x = c * radialDeriv u x :=
  radialDeriv_smul c u x

theorem radialDeriv_add {u v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    radialDeriv (u + v) x = radialDeriv u x + radialDeriv v x := by
  rw [radialDeriv, TauCeti.gradient_add hu hv, inner_add_right, radialDeriv, radialDeriv]

theorem radialDeriv_sub {u v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    radialDeriv (u - v) x = radialDeriv u x - radialDeriv v x := by
  rw [radialDeriv, TauCeti.gradient_sub hu hv, inner_sub_right, radialDeriv, radialDeriv]

/-- Leibniz product rule for the Euler radial derivative. -/
theorem radialDeriv_mul {u v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    radialDeriv (fun y ↦ u y * v y) x = u x * radialDeriv v x + v x * radialDeriv u x := by
  simp only [radialDeriv_eq_fderiv_self]
  change fderiv ℝ (u * v) x x = _
  rw [(hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]

theorem radialDeriv_congr_nhds {u v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : u =ᶠ[𝓝 x] v) :
    radialDeriv u x = radialDeriv v x := by
  simp only [radialDeriv_eq_fderiv_self, h.fderiv_eq]

/-- Orthogonal invariance of the radial derivative under `O(n)`. -/
theorem radialDeriv_comp_linearIsometryEquiv
    (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    radialDeriv (u ∘ l) x = radialDeriv u (l x) := by
  rw [radialDeriv, TauCeti.gradient_comp_linearIsometryEquiv_right,
    ← LinearIsometryEquiv.inner_map_eq_flip, radialDeriv]

/-- Scale invariance of the Euler radial derivative under origin-centered dilations. -/
theorem radialDeriv_comp_smul (r : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    radialDeriv (fun y ↦ u (r • y)) x = radialDeriv u (r • x) := by
  by_cases hr : r = 0
  · subst hr; simp
  · simp only [radialDeriv_eq_fderiv_self]
    let l : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)
    have hcomp : (fun y : EuclideanSpace ℝ (Fin n) ↦ u (r • y)) = u ∘ l := by funext y; simp [l]
    rw [hcomp, ContinuousLinearEquiv.comp_right_fderiv]
    simp [l]

theorem contDiff_radialDeriv {k m : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ k u) (hmk : m + 1 ≤ k) :
    ContDiff ℝ m (radialDeriv u) :=
  contDiff_id.inner ℝ (hu.gradient_right hmk)

theorem contDiffOn_radialDeriv {k m : WithTop ℕ∞} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hu : ContDiffOn ℝ k u s) (hs : IsOpen s)
    (hmk : m + 1 ≤ k) :
    ContDiffOn ℝ m (radialDeriv u) s := fun _ hx ↦
  (contDiffAt_id.inner ℝ ((hu.contDiffAt (hs.mem_nhds hx)).gradient_right hmk)).contDiffWithinAt

theorem continuousOn_radialDeriv {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hu : ContDiffOn ℝ 1 u s) (hs : IsOpen s) :
    ContinuousOn (radialDeriv u) s :=
  (contDiffOn_radialDeriv hu hs (m := 0) (by simp)).continuousOn

/-- Liu–Peng differential operator
$\Delta_\gamma u(x) = (1 - \|x\|^2)\bigl(\frac{1 - \|x\|^2}{4}\Delta u(x) + \gamma R u(x) +
\gamma(\frac{n}{2} - 1 - \gamma) u(x)\bigr)$ on $\mathbb{R}^n$. -/
def liuPengOp (γ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ‖x‖ ^ 2) *
    ((1 - ‖x‖ ^ 2) / 4 * Δ u x + γ * radialDeriv u x + γ * ((n : ℝ) / 2 - 1 - γ) * u x)

/-- Definitional unfolding of `liuPengOp` as a function. -/
theorem liuPengOp_def (γ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    liuPengOp γ u = fun x ↦ (1 - ‖x‖ ^ 2) *
      ((1 - ‖x‖ ^ 2) / 4 * Δ u x + γ * radialDeriv u x + γ * ((n : ℝ) / 2 - 1 - γ) * u x) := by
  ext x; rw [liuPengOp]

/-- Pointwise evaluation of `liuPengOp`. -/
theorem liuPengOp_apply (γ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    liuPengOp γ u x = (1 - ‖x‖ ^ 2) *
      ((1 - ‖x‖ ^ 2) / 4 * Δ u x + γ * radialDeriv u x + γ * ((n : ℝ) / 2 - 1 - γ) * u x) := by
  rw [liuPengOp]

/-- Coordinate partial-derivative form of `liuPengOp` when `fderiv ℝ u` is differentiable at $x$. -/
theorem liuPengOp_eq_sum_fderiv (γ : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : DifferentiableAt ℝ (fderiv ℝ u) x) :
    liuPengOp γ u x = (1 - ‖x‖ ^ 2) *
      ((1 - ‖x‖ ^ 2) / 4 *
          ∑ j : Fin n, fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single j 1) +
        γ * ∑ j : Fin n, x j * fderiv ℝ u x (EuclideanSpace.single j 1) +
        γ * ((n : ℝ) / 2 - 1 - γ) * u x) := by
  rw [liuPengOp_apply, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
    (EuclideanSpace.basisFun (Fin n) ℝ) hu, radialDeriv_eq_sum_single]
  simp [EuclideanSpace.basisFun_apply]

@[simp] theorem liuPengOp_zero (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    liuPengOp γ (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n) → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  simp [liuPengOp_apply, h0]

@[simp] theorem liuPengOp_const (γ c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    liuPengOp γ (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x =
      (1 - ‖x‖ ^ 2) * (γ * ((n : ℝ) / 2 - 1 - γ) * c) := by simp [liuPengOp_apply]

@[simp] theorem liuPengOp_neg (γ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    liuPengOp γ (-u) x = -liuPengOp γ u x := by
  simp only [liuPengOp_apply, laplacian_neg, Pi.neg_apply, radialDeriv_neg]; ring

theorem liuPengOp_smul (γ c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    liuPengOp γ (c • u) x = c * liuPengOp γ u x := by
  simp only [liuPengOp_apply, laplacian_smul c hu, smul_eq_mul, radialDeriv_smul, Pi.smul_apply]
  ring

theorem liuPengOp_add (γ : ℝ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    liuPengOp γ (u + v) x = liuPengOp γ u x + liuPengOp γ v x := by
  simp only [liuPengOp_apply, hu.laplacian_add hv,
    radialDeriv_add (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)),
    Pi.add_apply]
  ring

theorem liuPengOp_sub (γ : ℝ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    liuPengOp γ (u - v) x = liuPengOp γ u x - liuPengOp γ v x := by
  simp only [liuPengOp_apply, hu.laplacian_sub hv,
    radialDeriv_sub (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)),
    Pi.sub_apply]
  ring

theorem liuPengOp_congr_nhds (γ : ℝ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : u =ᶠ[𝓝 x] v) :
    liuPengOp γ u x = liuPengOp γ v x := by
  simp only [liuPengOp_apply, (laplacian_congr_nhds h).self_of_nhds, radialDeriv_congr_nhds h,
    h.self_of_nhds]

theorem liuPengOp_comp_linearIsometryEquiv (γ : ℝ)
    (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    liuPengOp γ (u ∘ l) x = liuPengOp γ u (l x) := by
  simp only [liuPengOp_apply, LinearIsometryEquiv.norm_map,
    congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right l u) x,
    Function.comp_apply, radialDeriv_comp_linearIsometryEquiv]

/-- Weighted $T_\alpha$-Laplacian
$T_\alpha u(x) = (1 - \|x\|^2)\Delta u(x) + 2\alpha \langle x, \nabla u(x)\rangle +
(n - 2 - \alpha)\alpha u(x)$ on $\mathbb{R}^n$. -/
def tAlphaOp (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ‖x‖ ^ 2) * Δ u x + 2 * α * radialDeriv u x + ((n : ℝ) - 2 - α) * α * u x

/-- Definitional unfolding of `tAlphaOp` as a function. -/
theorem tAlphaOp_def (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    tAlphaOp α u = fun x ↦
      (1 - ‖x‖ ^ 2) * Δ u x + 2 * α * radialDeriv u x + ((n : ℝ) - 2 - α) * α * u x := by
  ext x; rw [tAlphaOp]

/-- Pointwise evaluation of `tAlphaOp`. -/
theorem tAlphaOp_apply (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaOp α u x =
      (1 - ‖x‖ ^ 2) * Δ u x + 2 * α * radialDeriv u x + ((n : ℝ) - 2 - α) * α * u x := by
  rw [tAlphaOp]

/-- Unconditional algebraic bridge $(1 - \|x\|^2) T_\alpha u(x) = 4\,\Delta_{\alpha / 2} u(x)$. -/
theorem mul_tAlphaOp_eq_liuPengOp (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 - ‖x‖ ^ 2) * tAlphaOp α u x = 4 * liuPengOp (α / 2) u x := by
  simp only [tAlphaOp_apply, liuPengOp_apply]; ring

/-- Pointwise bridge $T_\alpha u(x) = \frac{4}{1 - \|x\|^2}\,\Delta_{\alpha / 2} u(x)$ away from the
unit sphere. -/
theorem tAlphaOp_eq_div_liuPengOp (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≠ 1) :
    tAlphaOp α u x = 4 / (1 - ‖x‖ ^ 2) * liuPengOp (α / 2) u x := by
  have hne : 1 - ‖x‖ ^ 2 ≠ 0 := fun h0 ↦ hx (by nlinarith [norm_nonneg x])
  rw [div_mul_eq_mul_div, eq_div_iff hne, mul_comm, mul_tAlphaOp_eq_liuPengOp]

@[simp] theorem tAlphaOp_zero_param (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaOp 0 u x = (1 - ‖x‖ ^ 2) * Δ u x := by simp [tAlphaOp_apply]

@[simp] theorem tAlphaOp_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaOp α (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n) → ℝ) = fun _ ↦ (0 : ℝ) := rfl
  simp [tAlphaOp_apply, h0]

@[simp] theorem tAlphaOp_const (α c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaOp α (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = ((n : ℝ) - 2 - α) * α * c := by
  simp [tAlphaOp_apply]

@[simp] theorem tAlphaOp_neg (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaOp α (-u) x = -tAlphaOp α u x := by
  simp only [tAlphaOp_apply, laplacian_neg, Pi.neg_apply, radialDeriv_neg]; ring

theorem tAlphaOp_smul (α c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    tAlphaOp α (c • u) x = c * tAlphaOp α u x := by
  simp only [tAlphaOp_apply, laplacian_smul c hu, smul_eq_mul, radialDeriv_smul, Pi.smul_apply]
  ring

theorem tAlphaOp_const_mul (α c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    tAlphaOp α (fun y ↦ c * u y) x = c * tAlphaOp α u x :=
  tAlphaOp_smul α c hu

theorem tAlphaOp_add (α : ℝ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    tAlphaOp α (u + v) x = tAlphaOp α u x + tAlphaOp α v x := by
  simp only [tAlphaOp_apply, hu.laplacian_add hv,
    radialDeriv_add (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)),
    Pi.add_apply]
  ring

theorem tAlphaOp_sub (α : ℝ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    tAlphaOp α (u - v) x = tAlphaOp α u x - tAlphaOp α v x := by
  simp only [tAlphaOp_apply, hu.laplacian_sub hv,
    radialDeriv_sub (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num)),
    Pi.sub_apply]
  ring

/-- Product rule for $T_\alpha$ on $C^2$ scalar functions. -/
theorem tAlphaOp_mul (α : ℝ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    tAlphaOp α (fun y ↦ u y * v y) x =
      u x * tAlphaOp α v x +
        v x * ((1 - ‖x‖ ^ 2) * Δ u x + 2 * α * radialDeriv u x) +
        2 * (1 - ‖x‖ ^ 2) * ⟪gradient u x, gradient v x⟫_ℝ := by
  simp only [tAlphaOp_apply, hu.laplacian_fun_mul hv,
    radialDeriv_mul (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))]
  ring

theorem tAlphaOp_congr_nhds (α : ℝ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : u =ᶠ[𝓝 x] v) :
    tAlphaOp α u x = tAlphaOp α v x := by
  simp only [tAlphaOp_apply, (laplacian_congr_nhds h).self_of_nhds, radialDeriv_congr_nhds h,
    h.self_of_nhds]

/-- Orthogonal invariance of $T_\alpha$ under `O(n)`. -/
theorem tAlphaOp_comp_linearIsometryEquiv (α : ℝ)
    (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaOp α (u ∘ l) x = tAlphaOp α u (l x) := by
  simp only [tAlphaOp_apply, LinearIsometryEquiv.norm_map,
    congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right l u) x,
    Function.comp_apply, radialDeriv_comp_linearIsometryEquiv]

theorem continuousOn_tAlphaOp (α : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hu : ContDiffOn ℝ 2 u s) (hs : IsOpen s) :
    ContinuousOn (tAlphaOp α u) s :=
  (((continuousOn_const.sub (continuousOn_id.norm.pow 2)).mul
    (hu.continuousOn_laplacian hs)).add
    (continuousOn_const.mul (continuousOn_radialDeriv (hu.of_le (by norm_num)) hs))).add
    (continuousOn_const.mul hu.continuousOn)

/-- Hyperbolic Laplace–Beltrami operator
$\Delta_h u(x) = (1 - \|x\|^2)^2 \Delta u(x) + 2(n - 2)(1 - \|x\|^2) R u(x)$ on $\mathbb{R}^n$. -/
def hyperbolicLaplacian (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ‖x‖ ^ 2) ^ 2 * Δ u x + 2 * ((n : ℝ) - 2) * (1 - ‖x‖ ^ 2) * radialDeriv u x

/-- Definitional unfolding of `hyperbolicLaplacian` as a function. -/
theorem hyperbolicLaplacian_def (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    hyperbolicLaplacian u = fun x ↦
      (1 - ‖x‖ ^ 2) ^ 2 * Δ u x + 2 * ((n : ℝ) - 2) * (1 - ‖x‖ ^ 2) * radialDeriv u x := by
  ext x; rw [hyperbolicLaplacian]

/-- Pointwise evaluation of `hyperbolicLaplacian`. -/
theorem hyperbolicLaplacian_apply (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian u x =
      (1 - ‖x‖ ^ 2) ^ 2 * Δ u x + 2 * ((n : ℝ) - 2) * (1 - ‖x‖ ^ 2) * radialDeriv u x := by
  rw [hyperbolicLaplacian]

/-- The hyperbolic Laplacian specializes $T_\alpha$ at $\alpha = n - 2$ up to $(1 - \|x\|^2)$. -/
theorem hyperbolicLaplacian_eq_mul_tAlphaOp (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian u x = (1 - ‖x‖ ^ 2) * tAlphaOp ((n : ℝ) - 2) u x := by
  simp only [hyperbolicLaplacian_apply, tAlphaOp_apply]; ring

/-- The hyperbolic Laplacian equals $4\,\Delta_{(n - 2) / 2}$. -/
theorem hyperbolicLaplacian_eq_mul_liuPengOp (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian u x = 4 * liuPengOp (((n : ℝ) - 2) / 2) u x := by
  rw [hyperbolicLaplacian_eq_mul_tAlphaOp, mul_tAlphaOp_eq_liuPengOp]

@[simp] theorem hyperbolicLaplacian_zero (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
  rw [hyperbolicLaplacian_eq_mul_tAlphaOp, tAlphaOp_zero, mul_zero]

@[simp] theorem hyperbolicLaplacian_const (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by
  rw [hyperbolicLaplacian_eq_mul_tAlphaOp, tAlphaOp_const]; ring

@[simp] theorem hyperbolicLaplacian_neg (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian (-u) x = -hyperbolicLaplacian u x := by
  rw [hyperbolicLaplacian_eq_mul_tAlphaOp, tAlphaOp_neg, mul_neg,
    hyperbolicLaplacian_eq_mul_tAlphaOp]

theorem hyperbolicLaplacian_smul (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    hyperbolicLaplacian (c • u) x = c * hyperbolicLaplacian u x := by
  rw [hyperbolicLaplacian_eq_mul_tAlphaOp, tAlphaOp_smul _ c hu,
    hyperbolicLaplacian_eq_mul_tAlphaOp]; ring

theorem hyperbolicLaplacian_add {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    hyperbolicLaplacian (u + v) x = hyperbolicLaplacian u x + hyperbolicLaplacian v x := by
  rw [hyperbolicLaplacian_eq_mul_tAlphaOp, tAlphaOp_add _ hu hv, mul_add,
    hyperbolicLaplacian_eq_mul_tAlphaOp, hyperbolicLaplacian_eq_mul_tAlphaOp]

theorem hyperbolicLaplacian_sub {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    hyperbolicLaplacian (u - v) x = hyperbolicLaplacian u x - hyperbolicLaplacian v x := by
  rw [hyperbolicLaplacian_eq_mul_tAlphaOp, tAlphaOp_sub _ hu hv, mul_sub,
    hyperbolicLaplacian_eq_mul_tAlphaOp, hyperbolicLaplacian_eq_mul_tAlphaOp]

theorem hyperbolicLaplacian_comp_linearIsometryEquiv
    (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicLaplacian (u ∘ l) x = hyperbolicLaplacian u (l x) := by
  simp only [hyperbolicLaplacian_eq_mul_tAlphaOp, LinearIsometryEquiv.norm_map,
    tAlphaOp_comp_linearIsometryEquiv]

/-- Componentwise $T_\alpha$ operator on vector-valued maps $\mathbb{R}^n \to \mathbb{R}^m$. -/
def tAlphaVecOp (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ tAlphaOp α (fun y ↦ u y i) x

/-- Definitional unfolding of `tAlphaVecOp`. -/
theorem tAlphaVecOp_def (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    tAlphaVecOp α u x = WithLp.toLp 2 fun i ↦ tAlphaOp α (fun y ↦ u y i) x := by rw [tAlphaVecOp]

@[simp] theorem tAlphaVecOp_apply (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    tAlphaVecOp α u x i = tAlphaOp α (fun y ↦ u y i) x := by rw [tAlphaVecOp]

/-- Intrinsic vector-valued formula for `tAlphaVecOp` at any $C^2$ point. -/
theorem tAlphaVecOp_eq_of_contDiffAt (α : ℝ)
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    tAlphaVecOp α u x =
      (1 - ‖x‖ ^ 2) • Δ u x + (2 * α) • fderiv ℝ u x x + (((n : ℝ) - 2 - α) * α) • u x := by
  ext i
  let πᵢ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (EuclideanSpace.equiv (Fin m) ℝ).toContinuousLinearMap
  have hπu : (fun y ↦ u y i) = πᵢ ∘ u := rfl
  have hΔ : Δ (fun y ↦ u y i) x = Δ u x i := by
    simpa [hπu, πᵢ] using hu.laplacian_CLM_comp_left (l := πᵢ)
  have hR : radialDeriv (fun y ↦ u y i) x = fderiv ℝ u x x i := by
    rw [radialDeriv_eq_fderiv_self, hπu,
      (πᵢ.hasFDerivAt.comp x (hu.differentiableAt (by norm_num)).hasFDerivAt).fderiv]; rfl
  simp [tAlphaOp_apply, hΔ, hR]

/-- Componentwise hyperbolic Laplacian on vector-valued maps $\mathbb{R}^n \to \mathbb{R}^m$. -/
def hyperbolicVecLaplacian (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ hyperbolicLaplacian (fun y ↦ u y i) x

/-- Definitional unfolding of `hyperbolicVecLaplacian`. -/
theorem hyperbolicVecLaplacian_def (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicVecLaplacian u x = WithLp.toLp 2 fun i ↦ hyperbolicLaplacian (fun y ↦ u y i) x := by
  rw [hyperbolicVecLaplacian]

@[simp] theorem hyperbolicVecLaplacian_apply
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    hyperbolicVecLaplacian u x i = hyperbolicLaplacian (fun y ↦ u y i) x := by
  rw [hyperbolicVecLaplacian]

theorem hyperbolicVecLaplacian_eq_smul_tAlphaVecOp
    (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    hyperbolicVecLaplacian u x = (1 - ‖x‖ ^ 2) • tAlphaVecOp ((n : ℝ) - 2) u x := by
  ext i; simp [hyperbolicLaplacian_eq_mul_tAlphaOp]

/-- Intrinsic vector-valued formula for `hyperbolicVecLaplacian` at any $C^2$ point. -/
theorem hyperbolicVecLaplacian_eq_of_contDiffAt
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) :
    hyperbolicVecLaplacian u x =
      (1 - ‖x‖ ^ 2) ^ 2 • Δ u x + (2 * ((n : ℝ) - 2) * (1 - ‖x‖ ^ 2)) • fderiv ℝ u x x := by
  rw [hyperbolicVecLaplacian_eq_smul_tAlphaVecOp, tAlphaVecOp_eq_of_contDiffAt _ hu]
  ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

end Operators

/-! ### 2. $T_\alpha$-Harmonic Functions and Parametric Integrals -/

section Harmonic

variable {n : ℕ}

/-- A scalar function $u$ on $\mathbb{R}^n$ is $T_\alpha$-harmonic if it is $C^2$ on the open unit
ball $\mathbb{B}^n$ and satisfies $T_\alpha u(x) = 0$ for all $x \in \mathbb{B}^n$. -/
def IsTAlphaHarmonic (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (ball 0 1) ∧ ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, tAlphaOp α u x = 0

theorem isTAlphaHarmonic_def (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsTAlphaHarmonic α u ↔ ContDiffOn ℝ 2 u (ball 0 1) ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, tAlphaOp α u x = 0 := by rw [IsTAlphaHarmonic]

@[simp] theorem isTAlphaHarmonic_iff (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsTAlphaHarmonic α u ↔ ContDiffOn ℝ 2 u (ball 0 1) ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, tAlphaOp α u x = 0 := by rw [IsTAlphaHarmonic]

/-- A scalar function $u$ on $\mathbb{R}^n$ is $\Delta_\gamma$-harmonic in the sense of Liu–Peng if
it is $C^2$ on $\mathbb{B}^n$ and satisfies $\Delta_\gamma u(x) = 0$ on $\mathbb{B}^n$. -/
def IsLiuPengHarmonic (γ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (ball 0 1) ∧ ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, liuPengOp γ u x = 0

theorem isLiuPengHarmonic_def (γ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLiuPengHarmonic γ u ↔ ContDiffOn ℝ 2 u (ball 0 1) ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, liuPengOp γ u x = 0 := by rw [IsLiuPengHarmonic]

@[simp] theorem isLiuPengHarmonic_iff (γ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLiuPengHarmonic γ u ↔ ContDiffOn ℝ 2 u (ball 0 1) ∧
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, liuPengOp γ u x = 0 := by rw [IsLiuPengHarmonic]

private lemma one_sub_norm_sq_pos_of_mem_ball {E : Type*} [SeminormedAddCommGroup E]
    {x : E} (hx : x ∈ ball (0 : E) 1) : 0 < 1 - ‖x‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hx, norm_nonneg x]

/-- Equivalence between $T_\alpha$-harmonicity and $\Delta_{\alpha / 2}$-harmonicity on
$\mathbb{B}^n$. -/
theorem isTAlphaHarmonic_iff_isLiuPengHarmonic (α : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsTAlphaHarmonic α u ↔ IsLiuPengHarmonic (α / 2) u := by
  rw [isTAlphaHarmonic_iff, isLiuPengHarmonic_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
  have hpos : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball hx
  have hbridge := mul_tAlphaOp_eq_liuPengOp α u x
  constructor
  · intro h0; rw [h0, mul_zero] at hbridge; linarith
  · intro h0; rw [h0, mul_zero] at hbridge; exact (mul_eq_zero.mp hbridge).resolve_left hpos.ne'

theorem isLiuPengHarmonic_iff_isTAlphaHarmonic (γ : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLiuPengHarmonic γ u ↔ IsTAlphaHarmonic (2 * γ) u := by
  rw [isTAlphaHarmonic_iff_isLiuPengHarmonic]; ring_nf

theorem IsTAlphaHarmonic.zero (α : ℝ) :
    IsTAlphaHarmonic α (0 : EuclideanSpace ℝ (Fin n) → ℝ) :=
  (isTAlphaHarmonic_iff α _).mpr ⟨contDiffOn_const, fun x _ ↦ tAlphaOp_zero α x⟩

theorem IsTAlphaHarmonic.neg {α : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsTAlphaHarmonic α u) : IsTAlphaHarmonic α (-u) := by
  rw [isTAlphaHarmonic_iff] at hu ⊢
  exact ⟨hu.1.neg, fun x hx ↦ by rw [tAlphaOp_neg, hu.2 x hx, neg_zero]⟩

theorem IsTAlphaHarmonic.smul {α : ℝ} (c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsTAlphaHarmonic α u) : IsTAlphaHarmonic α (c • u) := by
  rw [isTAlphaHarmonic_iff] at hu ⊢
  exact ⟨hu.1.const_smul c, fun x hx ↦ by
    rw [tAlphaOp_smul α c (hu.1.contDiffAt (isOpen_ball.mem_nhds hx)), hu.2 x hx, mul_zero]⟩

theorem IsTAlphaHarmonic.add {α : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsTAlphaHarmonic α u) (hv : IsTAlphaHarmonic α v) : IsTAlphaHarmonic α (u + v) := by
  rw [isTAlphaHarmonic_iff] at hu hv ⊢
  exact ⟨hu.1.add hv.1, fun x hx ↦ by
    rw [tAlphaOp_add α (hu.1.contDiffAt (isOpen_ball.mem_nhds hx))
      (hv.1.contDiffAt (isOpen_ball.mem_nhds hx)), hu.2 x hx, hv.2 x hx, add_zero]⟩

theorem IsTAlphaHarmonic.sub {α : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsTAlphaHarmonic α u) (hv : IsTAlphaHarmonic α v) : IsTAlphaHarmonic α (u - v) := by
  rw [isTAlphaHarmonic_iff] at hu hv ⊢
  exact ⟨hu.1.sub hv.1, fun x hx ↦ by
    rw [tAlphaOp_sub α (hu.1.contDiffAt (isOpen_ball.mem_nhds hx))
      (hv.1.contDiffAt (isOpen_ball.mem_nhds hx)), hu.2 x hx, hv.2 x hx, sub_zero]⟩

theorem IsTAlphaHarmonic.comp_linearIsometryEquiv {α : ℝ}
    (l : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsTAlphaHarmonic α u) :
    IsTAlphaHarmonic α (u ∘ l) := by
  rw [isTAlphaHarmonic_iff] at hu ⊢
  refine ⟨hu.1.comp l.contDiff.contDiffOn fun x hx ↦ by simpa using hx, fun x hx ↦ ?_⟩
  rw [tAlphaOp_comp_linearIsometryEquiv]
  exact hu.2 (l x) (by simpa using hx)

/-- The constant function $1$ is $T_\alpha$-harmonic if and only if $\alpha = 0$ or
$\alpha = n - 2$. -/
theorem isTAlphaHarmonic_const_one_iff (α : ℝ) :
    IsTAlphaHarmonic α (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) ↔
      α = 0 ∨ α = (n : ℝ) - 2 := by
  rw [isTAlphaHarmonic_iff]
  constructor
  · intro h
    have h0 := h.2 0 (mem_ball_self zero_lt_one)
    rw [tAlphaOp_const, mul_one, mul_eq_zero] at h0
    exact h0.elim (fun hsub ↦ Or.inr (by linarith)) Or.inl
  · intro h
    refine ⟨contDiffOn_const, fun x _ ↦ ?_⟩
    rw [tAlphaOp_const, mul_one]
    rcases h with rfl | rfl <;> ring

/-- Differentiation of $T_\alpha$ under an integral over a compact parameter space. -/
theorem tAlphaOp_integral_smul_of_contDiffOn {P β : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace β] [CompactSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {μ : Measure β} {ι : β → P} {g : β → ℝ} {W : Set (EuclideanSpace ℝ (Fin n) × P)}
    {F : EuclideanSpace ℝ (Fin n) × P → ℝ} (α : ℝ) (hg : Integrable g μ)
    (hι : Continuous ι) (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ∀ y, (x₀, ι y) ∈ W) :
    tAlphaOp α (fun x ↦ ∫ y, g y • F (x, ι y) ∂μ) x₀ =
      ∫ y, g y • tAlphaOp α (fun x ↦ F (x, ι y)) x₀ ∂μ := by
  have hF1 : ContDiffOn ℝ 1 F W := hF.of_le (by norm_num)
  have hΔ := TauCeti.laplacian_integral_smul_of_contDiffOn hg hι hW hF hx₀
  have hfd := (TauCeti.hasFDerivAt_integral_smul_of_contDiffOn hg hι hW hF1 hx₀).fderiv
  set D : EuclideanSpace ℝ (Fin n) × P → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun p ↦ fderiv ℝ (fun x ↦ F (x, p.2)) p.1
  let inl : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × P :=
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) P
  have hD_eq : ∀ p ∈ W, D p = (fderiv ℝ F p).comp inl := fun p hp ↦ by
    have hFp : DifferentiableAt ℝ F p :=
      (hF1.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
    have harg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, p.2)) inl p.1 :=
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).congr_fderiv (by ext <;> simp [inl])
    exact (hFp.hasFDerivAt.comp p.1 harg).fderiv
  have hD_cont : ContinuousOn D W :=
    ((hF1.continuousOn_fderiv_of_isOpen hW le_rfl).clm_comp continuousOn_const).congr hD_eq
  have hint_F : Integrable (fun y ↦ g y • F (x₀, ι y)) μ :=
    TauCeti.integrable_smul_of_continuousOn hg hι hF.continuousOn hx₀
  have hint_D : Integrable (fun y ↦ g y • D (x₀, ι y)) μ :=
    TauCeti.integrable_smul_of_continuousOn hg hι hD_cont hx₀
  have hint_R : Integrable (fun y ↦ g y • radialDeriv (fun x ↦ F (x, ι y)) x₀) μ := by
    have hDx₀ : ContinuousOn (fun p ↦ D p x₀) W :=
      (ContinuousLinearMap.apply ℝ ℝ x₀).continuous.comp_continuousOn hD_cont
    simpa [radialDeriv_eq_fderiv_self, D] using
      TauCeti.integrable_smul_of_continuousOn hg hι hDx₀ hx₀
  have hD_cd : ContDiffOn ℝ 1 D W := by
    let compInl : ((EuclideanSpace ℝ (Fin n) × P) →L[ℝ] ℝ) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) × P) ℝ).flip inl
    have hF_df : ContDiffOn ℝ 1 (fderiv ℝ F) W := hF.fderiv_of_isOpen hW (by norm_num)
    exact (compInl.contDiff.comp_contDiffOn hF_df).congr hD_eq
  have hD2_eq : ∀ p ∈ W, fderiv ℝ (fun x ↦ D (x, p.2)) p.1 = (fderiv ℝ D p).comp inl :=
    fun p hp ↦ by
      have hDp : DifferentiableAt ℝ D p :=
        (hD_cd.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
      have harg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (x, p.2)) inl p.1 :=
        ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).congr_fderiv
          (by ext <;> simp [inl])
      exact (hDp.hasFDerivAt.comp p.1 harg).fderiv
  have hD2_cont : ContinuousOn (fun p ↦ fderiv ℝ (fun x ↦ D (x, p.2)) p.1) W :=
    ((hD_cd.continuousOn_fderiv_of_isOpen hW le_rfl).clm_comp continuousOn_const).congr hD2_eq
  have hint_Δ : Integrable (fun y ↦ g y • Δ (fun x ↦ F (x, ι y)) x₀) μ := by
    have hΔ_cont : ContinuousOn (fun p ↦ TauCeti.traceL (fderiv ℝ (fun x ↦ D (x, p.2)) p.1)) W :=
      TauCeti.traceL.continuous.comp_continuousOn hD2_cont
    simpa [TauCeti.laplacian_eq_traceL, D] using
      TauCeti.integrable_smul_of_continuousOn hg hι hΔ_cont hx₀
  have hR : radialDeriv (fun x ↦ ∫ y, g y • F (x, ι y) ∂μ) x₀ =
      ∫ y, g y • radialDeriv (fun x ↦ F (x, ι y)) x₀ ∂μ := by
    rw [radialDeriv_eq_fderiv_self, hfd, ContinuousLinearMap.integral_apply hint_D]
    simp [radialDeriv_eq_fderiv_self, D]
  simp only [smul_eq_mul] at hΔ hR hint_F hint_R hint_Δ ⊢
  have hi1 : Integrable (fun y ↦ (1 - ‖x₀‖ ^ 2) * (g y * Δ (fun x ↦ F (x, ι y)) x₀)) μ :=
    hint_Δ.const_mul (1 - ‖x₀‖ ^ 2)
  have hi2 : Integrable (fun y ↦ (2 * α) * (g y * radialDeriv (fun x ↦ F (x, ι y)) x₀)) μ :=
    hint_R.const_mul (2 * α)
  have hi3 : Integrable (fun y ↦ ((n : ℝ) - 2 - α) * α * (g y * F (x₀, ι y))) μ :=
    hint_F.const_mul (((n : ℝ) - 2 - α) * α)
  have hi12 : Integrable (fun y ↦
      (1 - ‖x₀‖ ^ 2) * (g y * Δ (fun x ↦ F (x, ι y)) x₀) +
        (2 * α) * (g y * radialDeriv (fun x ↦ F (x, ι y)) x₀)) μ := hi1.add hi2
  have hsum : (fun y ↦ g y * tAlphaOp α (fun x ↦ F (x, ι y)) x₀) =
      fun y ↦ ((1 - ‖x₀‖ ^ 2) * (g y * Δ (fun x ↦ F (x, ι y)) x₀) +
        (2 * α) * (g y * radialDeriv (fun x ↦ F (x, ι y)) x₀)) +
        ((n : ℝ) - 2 - α) * α * (g y * F (x₀, ι y)) := by
    funext y; rw [tAlphaOp_apply]; ring
  rw [hsum, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
    integral_const_mul, integral_const_mul, tAlphaOp_apply, hΔ, hR]

/-- Parametric integrals of $T_\alpha$-harmonic kernels against integrable weights are
$T_\alpha$-harmonic on $\mathbb{B}^n$. -/
theorem isTAlphaHarmonic_integral_smul_of_contDiffOn {P β : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace β] [CompactSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    {μ : Measure β} {ι : β → P} {g : β → ℝ} {W : Set (EuclideanSpace ℝ (Fin n) × P)}
    {F : EuclideanSpace ℝ (Fin n) × P → ℝ} (α : ℝ) (hg : Integrable g μ)
    (hι : Continuous ι) (hW : IsOpen W) (hF : ContDiffOn ℝ 2 F W)
    (hUW : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ y, (x, ι y) ∈ W)
    (hharm : ∀ y, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      tAlphaOp α (fun z ↦ F (z, ι y)) x = 0) :
    IsTAlphaHarmonic α (fun x ↦ ∫ y, g y • F (x, ι y) ∂μ) := by
  rw [isTAlphaHarmonic_iff]
  refine ⟨TauCeti.contDiffOn_integral_smul_of_contDiffOn hg hι hW hF hUW, fun x hx ↦ ?_⟩
  rw [tAlphaOp_integral_smul_of_contDiffOn α hg hι hW hF (hUW x hx)]
  simp [hharm _ x hx]

end Harmonic

/-! ### 3. Radial Profiles and Harmonic Homogeneous Polynomial Modes -/

section RadialAndModes

variable {n : ℕ}

/-- Gradient of a radial function $y \mapsto f(\|y\|^2)$ at $x$. -/
theorem gradient_comp_norm_sq {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f (‖x‖ ^ 2)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ f (‖y‖ ^ 2)) x =
      (2 * deriv f (‖x‖ ^ 2)) • x := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ f (‖y‖ ^ 2))
      (toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 * deriv f (‖x‖ ^ 2)) • x)) x := by
    refine (hf.hasDerivAt.comp_hasFDerivAt x
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).congr_fderiv ?_
    ext z
    simp only [smul_apply, innerSL_apply_apply, toDual_apply_apply, real_inner_smul_left,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  simpa using hd.hasGradientAt.gradient

/-- Radial derivative of $y \mapsto f(\|y\|^2)$ at $x$:
$R(f \circ \|\cdot\|^2)(x) = 2\|x\|^2 f'(\|x\|^2)$. -/
theorem radialDeriv_comp_norm_sq {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f (‖x‖ ^ 2)) :
    radialDeriv (fun y : EuclideanSpace ℝ (Fin n) ↦ f (‖y‖ ^ 2)) x =
      2 * ‖x‖ ^ 2 * deriv f (‖x‖ ^ 2) := by
  rw [radialDeriv_apply, gradient_comp_norm_sq hf, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  ring

/-- Pointwise Laplacian of $y \mapsto f(\|y\|^2)$ at $x$, requiring $C^2$ regularity of $f$ only at
$\|x\|^2$ so singular profiles at the origin or boundary are covered. -/
theorem laplacian_comp_norm_sq_at {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (‖x‖ ^ 2)) :
    Δ (fun y : EuclideanSpace ℝ (Fin n) ↦ f (‖y‖ ^ 2)) x =
      4 * ‖x‖ ^ 2 * deriv (deriv f) (‖x‖ ^ 2) + 2 * (n : ℝ) * deriv f (‖x‖ ^ 2) := by
  have h := hf.laplacian_comp (q := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
    (contDiff_norm_sq ℝ).contDiffAt
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) x = (2 : ℝ) • x := by
    simpa using TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin n)) 2 0 x
  rw [Function.comp_def] at h
  rw [h, hgrad, norm_smul, Real.norm_of_nonneg two_pos.le, TauCeti.laplacian_norm_sq,
    finrank_euclideanSpace_fin]
  ring

/-- Hypergeometric ODE reduction of $T_\alpha$ on a radial profile $y \mapsto f(\|y\|^2)$ at $x$:
$T_\alpha(f \circ \|\cdot\|^2)(x) = 4\bigl(\|x\|^2(1-\|x\|^2)f''(\|x\|^2) +
(\frac{n}{2} - (\frac{n}{2} - \alpha)\|x\|^2)f'(\|x\|^2) +
\frac{(n-2-\alpha)\alpha}{4}f(\|x\|^2)\bigr)$. -/
theorem tAlphaOp_comp_norm_sq (α : ℝ) {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f (‖x‖ ^ 2)) :
    tAlphaOp α (fun y : EuclideanSpace ℝ (Fin n) ↦ f (‖y‖ ^ 2)) x =
      4 * (‖x‖ ^ 2 * (1 - ‖x‖ ^ 2) * deriv (deriv f) (‖x‖ ^ 2) +
        ((n : ℝ) / 2 - ((n : ℝ) / 2 - α) * ‖x‖ ^ 2) * deriv f (‖x‖ ^ 2) +
        ((n : ℝ) - 2 - α) * α / 4 * f (‖x‖ ^ 2)) := by
  rw [tAlphaOp_apply, laplacian_comp_norm_sq_at hf,
    radialDeriv_comp_norm_sq (hf.differentiableAt (by norm_num))]
  ring

/-- Euler's homogeneous polynomial identity in terms of `radialDeriv`: for $p$ homogeneous of
degree $k$, $R(\mathrm{eval}(\cdot, p))(x) = k\,p(x)$. -/
theorem radialDeriv_eval_homogeneous {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) (x : EuclideanSpace ℝ (Fin n)) :
    radialDeriv (fun y : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval y p) x =
      (k : ℝ) * MvPolynomial.eval x p := by
  rw [radialDeriv_eq_fderiv_self, MvPolynomial.fderiv_eval_euclidean_apply]
  have heuler := congrArg (MvPolynomial.eval x) hp.sum_X_mul_pderiv
  simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at heuler
  calc ∑ i : Fin n, MvPolynomial.eval x (MvPolynomial.pderiv i p) * x i
      = ∑ i : Fin n, x i * MvPolynomial.eval x (MvPolynomial.pderiv i p) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    _ = (k : ℝ) * MvPolynomial.eval x p := heuler

/-- Action of $T_\alpha$ on a radial profile multiplied by a homogeneous harmonic polynomial of
degree $k$: reduces to the shifted Gauss hypergeometric operator with parameters
$a = -\alpha / 2$, $b = k + (n - 2 - \alpha) / 2$, $c = k + n / 2$. -/
theorem tAlphaOp_comp_norm_sq_mul_harmonic (α : ℝ) {k : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k)
    {g : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 2 g (‖x‖ ^ 2)) :
    tAlphaOp α (fun y : EuclideanSpace ℝ (Fin n) ↦ g (‖y‖ ^ 2) * MvPolynomial.eval y p) x =
      4 * MvPolynomial.eval x p *
        (‖x‖ ^ 2 * (1 - ‖x‖ ^ 2) * deriv (deriv g) (‖x‖ ^ 2) +
          (((n : ℝ) / 2 + k) - ((n : ℝ) / 2 + k - α) * ‖x‖ ^ 2) * deriv g (‖x‖ ^ 2) +
          α * (2 * (k : ℝ) + (n : ℝ) - 2 - α) / 4 * g (‖x‖ ^ 2)) := by
  obtain ⟨hp_hom, hp_lap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ g (‖y‖ ^ 2)
  let H : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ MvPolynomial.eval y p
  have hG : ContDiffAt ℝ 2 G x := hg.comp x (contDiff_norm_sq ℝ).contDiffAt
  have hH : ContDiffAt ℝ 2 H x :=
    ((AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap p).contDiff).contDiffAt
  have hΔH : Δ H x = 0 := by simp [H, MvPolynomial.laplacian_eval_euclidean, hp_lap]
  have hRH : radialDeriv H x = (k : ℝ) * H x := radialDeriv_eval_homogeneous hp_hom x
  have hgrad_inner : ⟪gradient G x, gradient H x⟫_ℝ =
      2 * deriv g (‖x‖ ^ 2) * ((k : ℝ) * H x) := by
    rw [show gradient G x = (2 * deriv g (‖x‖ ^ 2)) • x from
      gradient_comp_norm_sq (hg.differentiableAt (by norm_num)),
      real_inner_smul_left, ← radialDeriv_apply, hRH]
  change tAlphaOp α (fun y ↦ G y * H y) x = _
  rw [tAlphaOp_mul α hG hH]
  have hTH : tAlphaOp α H x = (2 * α * (k : ℝ) + ((n : ℝ) - 2 - α) * α) * H x := by
    rw [tAlphaOp_apply, hΔH, hRH]; ring
  rw [hTH, laplacian_comp_norm_sq_at hg,
    radialDeriv_comp_norm_sq (hg.differentiableAt (by norm_num)), hgrad_inner]
  dsimp only [G, H]; ring

end RadialAndModes

/-! ### 4. Weighted Green's Second Identity and Annular Formula -/

section GreenIdentity

variable {n : ℕ}

/-- Weighted Wronskian vector field
$W_\alpha(u, v)(x) = (1 - \|x\|^2)^{-\alpha}(u(x)\nabla v(x) - v(x)\nabla u(x))$. -/
private def greenVectorField (α : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 - ‖x‖ ^ 2) ^ (-α) • (u x • gradient v x - v x • gradient u x)

private lemma contDiffAt_weight_rpow (α : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖y‖ ^ 2) ^ (-α)) x :=
  (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).rpow_const_of_ne
    (one_sub_norm_sq_pos_of_mem_ball hx).ne'

private lemma hasFDerivAt_weight_rpow (α : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖y‖ ^ 2) ^ (-α))
      ((2 * α * (1 - ‖x‖ ^ 2) ^ (-α - 1)) • innerSL ℝ x) x := by
  have hpos : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball hx
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 - ‖y‖ ^ 2)
      (-(2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_sub 1
  refine (hsq.rpow_const (Or.inl hpos.ne')).congr_fderiv ?_
  ext z
  simp only [smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

private lemma contDiffOn_greenVectorField (α : ℝ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hU_sub : U ⊆ ball 0 1)
    (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    ContDiffOn ℝ 1 (greenVectorField α u v) U := fun x hx ↦ by
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hU.mem_nhds hx)
  have hv_at : ContDiffAt ℝ 2 v x := hv.contDiffAt (hU.mem_nhds hx)
  have hw_at : ContDiffAt ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 - ‖y‖ ^ 2) ^ (-α)) x :=
    (contDiffAt_weight_rpow α (hU_sub hx)).of_le (by simp)
  have hF_at : ContDiffAt ℝ 1 (fun y ↦ u y • gradient v y - v y • gradient u y) x :=
    ((hu_at.of_le (by norm_num)).smul (hv_at.gradient_right (by norm_num))).sub
      ((hv_at.of_le (by norm_num)).smul (hu_at.gradient_right (by norm_num)))
  exact (hw_at.smul hF_at).contDiffWithinAt

private lemma trace_smulRight_euc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ℓ : E →L[ℝ] ℝ) (w : E) :
    LinearMap.trace ℝ E ((ℓ.smulRight w : E →L[ℝ] E) : E →ₗ[ℝ] E) = ℓ w := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
    real_inner_smul_right]
  have hsum : ∑ i, ℓ (b i) * ⟪b i, w⟫_ℝ = ℓ (∑ i, ⟪b i, w⟫_ℝ • b i) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hsum, b.sum_repr']

private lemma trace_fderiv_smul_field {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {F : E → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y ↦ f y • F y) x : E →ₗ[ℝ] E) =
      fderiv ℝ f x (F x) + f x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) := by
  have hfd : fderiv ℝ (fun y ↦ f y • F y) x =
      f x • fderiv ℝ F x + (fderiv ℝ f x).smulRight (F x) :=
    (hf.hasFDerivAt.smul hF.hasFDerivAt).fderiv
  rw [hfd, add_comm]
  change LinearMap.trace ℝ E
      (((fderiv ℝ f x).smulRight (F x) : E →L[ℝ] E) +
        f x • fderiv ℝ F x : E →ₗ[ℝ] E) = _
  rw [map_add, LinearMap.map_smul, smul_eq_mul, trace_smulRight_euc]

/-- Pointwise divergence identity:
$\mathrm{tr}(D W_\alpha(u, v)(x)) =
(u(x) T_\alpha v(x) - v(x) T_\alpha u(x))(1 - \|x\|^2)^{-\alpha - 1}$. -/
private lemma trace_fderiv_greenVectorField (α : ℝ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ (greenVectorField α u v) x :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (u x * tAlphaOp α v x - v x * tAlphaOp α u x) * (1 - ‖x‖ ^ 2) ^ (-α - 1) := by
  let X := EuclideanSpace ℝ (Fin n)
  have hpos : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball hx
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hv1 : DifferentiableAt ℝ v x := hv.differentiableAt (by norm_num)
  have hgu : DifferentiableAt ℝ (gradient u) x :=
    (hu.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgv : DifferentiableAt ℝ (gradient v) x :=
    (hv.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let F₀ : X → X := fun y ↦ u y • gradient v y - v y • gradient u y
  have hF₁ : DifferentiableAt ℝ (fun y ↦ u y • gradient v y) x := hu1.smul hgv
  have hF₂ : DifferentiableAt ℝ (fun y ↦ v y • gradient u y) x := hv1.smul hgu
  have hF₀ : DifferentiableAt ℝ F₀ x := hF₁.sub hF₂
  have htr_gu : LinearMap.trace ℝ X (fderiv ℝ (gradient u) x : X →ₗ[ℝ] X) = Δ u x := by
    simpa [X] using (TauCeti.laplacian_eq_trace_iteratedGradientChain_one u x).symm
  have htr_gv : LinearMap.trace ℝ X (fderiv ℝ (gradient v) x : X →ₗ[ℝ] X) = Δ v x := by
    simpa [X] using (TauCeti.laplacian_eq_trace_iteratedGradientChain_one v x).symm
  have htr_F₀ : LinearMap.trace ℝ X (fderiv ℝ F₀ x : X →ₗ[ℝ] X) =
      u x * Δ v x - v x * Δ u x := by
    have hsub : fderiv ℝ F₀ x =
        fderiv ℝ (fun y ↦ u y • gradient v y) x - fderiv ℝ (fun y ↦ v y • gradient u y) x :=
      fderiv_sub hF₁ hF₂
    change LinearMap.trace ℝ X (fderiv ℝ F₀ x : X →ₗ[ℝ] X) = _
    rw [hsub]
    change LinearMap.trace ℝ X
      ((fderiv ℝ (fun y ↦ u y • gradient v y) x : X →ₗ[ℝ] X) -
        (fderiv ℝ (fun y ↦ v y • gradient u y) x : X →ₗ[ℝ] X)) = _
    rw [map_sub, trace_fderiv_smul_field hu1 hgv, trace_fderiv_smul_field hv1 hgu, htr_gv, htr_gu,
      ← inner_gradient_left, ← inner_gradient_left, real_inner_comm (gradient v x)]
    ring
  have hw := hasFDerivAt_weight_rpow α hx
  have htr_W := trace_fderiv_smul_field hw.differentiableAt hF₀
  change LinearMap.trace ℝ X (fderiv ℝ (fun y ↦ (1 - ‖y‖ ^ 2) ^ (-α) • F₀ y) x : X →ₗ[ℝ] X) = _
  rw [htr_W, hw.fderiv, htr_F₀]
  have hinner_F₀ : ⟪x, F₀ x⟫_ℝ = u x * radialDeriv v x - v x * radialDeriv u x := by
    simp only [F₀, inner_sub_right, real_inner_smul_right, radialDeriv]
  have hrpow : (1 - ‖x‖ ^ 2) ^ (-α) = (1 - ‖x‖ ^ 2) * (1 - ‖x‖ ^ 2) ^ (-α - 1) := by
    calc (1 - ‖x‖ ^ 2) ^ (-α)
        = (1 - ‖x‖ ^ 2) ^ ((-α - 1) + 1) := by ring_nf
      _ = (1 - ‖x‖ ^ 2) ^ (-α - 1) * (1 - ‖x‖ ^ 2) := Real.rpow_add_one hpos.ne' (-α - 1)
      _ = (1 - ‖x‖ ^ 2) * (1 - ‖x‖ ^ 2) ^ (-α - 1) := mul_comm _ _
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, hinner_F₀, hrpow, tAlphaOp_apply]
  ring

/-- Unit-sphere evaluation of the boundary flux $\int_{\partial B_s} \langle W_\alpha(u, v)(y),
s^{-1} y\rangle\,d\mu_{\mathrm{HE}}[n - 1]$ for $2 \le n$ and $0 < s$. -/
private lemma setIntegral_sphere_greenVectorField (hn : 2 ≤ n) (α : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ y in sphere (0 : EuclideanSpace ℝ (Fin n)) s,
        ⟪greenVectorField α u v y, s⁻¹ • y⟫_ℝ ∂μHE[n - 1] =
      s ^ (n - 2) * (1 - s ^ 2) ^ (-α) *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (u (s • ζ.1) * radialDeriv v (s • ζ.1) - v (s • ζ.1) * radialDeriv u (s • ζ.1))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let X := EuclideanSpace ℝ (Fin n)
  rw [TauCeti.setIntegral_sphere_eq_smul_setIntegral_sphere_zero_one (n - 1) (0 : X) hs,
    show n - 1 = finrank ℝ X - 1 by simp [X],
    TauCeti.euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map,
    finrank_euclideanSpace_fin, smul_eq_mul]
  have hpt : ∀ ζ : sphere (0 : X) 1,
      ⟪greenVectorField α u v (0 + s • ζ.1), s⁻¹ • (0 + s • ζ.1)⟫_ℝ =
        ((1 - s ^ 2) ^ (-α) * s⁻¹) *
          (u (s • ζ.1) * radialDeriv v (s • ζ.1) - v (s • ζ.1) * radialDeriv u (s • ζ.1)) := by
    intro ζ
    have hnorms : ‖s • ζ.1‖ = s := by
      rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hs.le]
    have hunit : s⁻¹ • (s • ζ.1) = ζ.1 := inv_smul_smul₀ hs.ne' ζ.1
    have hrad_v : ⟪gradient v (s • ζ.1), ζ.1⟫_ℝ = s⁻¹ * radialDeriv v (s • ζ.1) :=
      calc ⟪gradient v (s • ζ.1), ζ.1⟫_ℝ
          = ⟪gradient v (s • ζ.1), s⁻¹ • (s • ζ.1)⟫_ℝ := by rw [hunit]
        _ = s⁻¹ * radialDeriv v (s • ζ.1) := by
            rw [real_inner_smul_right, real_inner_comm, radialDeriv_apply]
    have hrad_u : ⟪gradient u (s • ζ.1), ζ.1⟫_ℝ = s⁻¹ * radialDeriv u (s • ζ.1) :=
      calc ⟪gradient u (s • ζ.1), ζ.1⟫_ℝ
          = ⟪gradient u (s • ζ.1), s⁻¹ • (s • ζ.1)⟫_ℝ := by rw [hunit]
        _ = s⁻¹ * radialDeriv u (s • ζ.1) := by
            rw [real_inner_smul_right, real_inner_comm, radialDeriv_apply]
    simp only [zero_add, hunit, greenVectorField, hnorms, real_inner_smul_left, inner_sub_left,
      hrad_v, hrad_u]
    ring
  simp_rw [hpt]
  rw [integral_const_mul]
  have hpow : s ^ (n - 1) * ((1 - s ^ 2) ^ (-α) * s⁻¹) = s ^ (n - 2) * (1 - s ^ 2) ^ (-α) := by
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    rw [hn1, pow_succ]
    field_simp [hs.ne']
  rw [← mul_assoc, hpow]

/-- **Weighted Green's Second Identity for the $T_\alpha$-Laplacian.**
For $n \ge 2$, any $\alpha \in \mathbb{R}$, any $0 < r < 1$, and any $u, v \in C^2(\mathbb{B}^n)$,
$$r^{n-2}(1 - r^2)^{-\alpha} \int_{\mathbb{S}^{n-1}}
  \bigl(u(r\zeta)\,R v(r\zeta) - v(r\zeta)\,R u(r\zeta)\bigr)\,d\sigma(\zeta)
  = \int_{r\mathbb{B}^n} \bigl(u(x)\,T_\alpha v(x) - v(x)\,T_\alpha u(x)\bigr)
      (1 - \|x\|^2)^{-\alpha - 1}\,dx.$$ -/
theorem weighted_green_second_identity (hn : 2 ≤ n) (α : ℝ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball 0 1)) (hv : ContDiffOn ℝ 2 v (ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    r ^ (n - 2) * (1 - r ^ 2) ^ (-α) *
        ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (u (r • ζ.1) * radialDeriv v (r • ζ.1) - v (r • ζ.1) * radialDeriv u (r • ζ.1))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r,
        (u x * tAlphaOp α v x - v x * tAlphaOp α u x) * (1 - ‖x‖ ^ 2) ^ (-α - 1) := by
  let X := EuclideanSpace ℝ (Fin n)
  let W : X → X := greenVectorField α u v
  have hW : ContDiffOn ℝ 1 W (ball 0 1) :=
    contDiffOn_greenVectorField α isOpen_ball subset_rfl hu hv
  obtain ⟨ψ, hψ, -, hψ_one, -, hψ_tsupp⟩ :=
    (isCompact_closedBall (0 : X) r).exists_contDiff_cutoff_eventuallyEq_one
      isOpen_ball (closedBall_subset_ball hr1)
  let Φ : X → X := fun x ↦ ψ x • W x
  have hΦ : ContDiff ℝ 1 Φ :=
    hW.contDiff_smul_of_tsupport_subset isOpen_ball (hψ.of_le (by simp)).contDiffOn hψ_tsupp
  have hΦ_eq : ∀ x ∈ closedBall (0 : X) r, Φ =ᶠ[𝓝 x] W := fun x hx ↦ by
    filter_upwards [hψ_one x hx] with y hy; simp [Φ, hy]
  have hdim : 1 ≤ finrank ℝ X := by rw [finrank_euclideanSpace_fin]; omega
  have hGG := TauCeti.setIntegral_ball_trace_fderiv_eq_sphere hdim (0 : X) hr0 hΦ
  have hLHS : ∫ x in ball (0 : X) r, LinearMap.trace ℝ X (fderiv ℝ Φ x : X →ₗ[ℝ] X) =
      ∫ x in ball (0 : X) r,
        (u x * tAlphaOp α v x - v x * tAlphaOp α u x) * (1 - ‖x‖ ^ 2) ^ (-α - 1) := by
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    have hx1 : x ∈ ball (0 : X) 1 := ball_subset_ball hr1.le hx
    rw [(hΦ_eq x (ball_subset_closedBall hx)).fderiv_eq]
    exact trace_fderiv_greenVectorField α hx1
      (hu.contDiffAt (isOpen_ball.mem_nhds hx1)) (hv.contDiffAt (isOpen_ball.mem_nhds hx1))
  have hRHS : ∫ y in sphere (0 : X) r, ⟪Φ y, r⁻¹ • (y - 0)⟫_ℝ ∂μHE[finrank ℝ X - 1] =
      r ^ (n - 2) * (1 - r ^ 2) ^ (-α) *
        ∫ ζ : sphere (0 : X) 1,
          (u (r • ζ.1) * radialDeriv v (r • ζ.1) - v (r • ζ.1) * radialDeriv u (r • ζ.1))
          ∂(volume : Measure X).toSphere := by
    rw [finrank_euclideanSpace_fin, ← setIntegral_sphere_greenVectorField hn α u v hr0]
    refine setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ ?_
    rw [sub_zero, (hΦ_eq y (sphere_subset_closedBall hy)).self_of_nhds]
  rw [← hRHS, ← hGG, hLHS]

/-- Spherical Wronskian vanishing for any two $T_\alpha$-harmonic functions on $\mathbb{B}^n$. -/
theorem weighted_green_second_identity_of_isTAlphaHarmonic (hn : 2 ≤ n) {α : ℝ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsTAlphaHarmonic α u) (hv : IsTAlphaHarmonic α v)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (u (r • ζ.1) * radialDeriv v (r • ζ.1) - v (r • ζ.1) * radialDeriv u (r • ζ.1))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere = 0 := by
  rw [isTAlphaHarmonic_iff] at hu hv
  have hid := weighted_green_second_identity hn α hu.1 hv.1 hr0 hr1
  have hzero : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r,
      (u x * tAlphaOp α v x - v x * tAlphaOp α u x) * (1 - ‖x‖ ^ 2) ^ (-α - 1) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hx1 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := ball_subset_ball hr1.le hx
    simp [hu.2 x hx1, hv.2 x hx1]
  rw [hzero] at hid
  have hr_pow : r ^ (n - 2) ≠ 0 := pow_ne_zero _ hr0.ne'
  have hrpow_ne : (1 - r ^ 2) ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos (by nlinarith) (-α)).ne'
  exact (mul_eq_zero.mp hid).resolve_left (mul_ne_zero hr_pow hrpow_ne)

/-- **Punctured-ball / Annular Weighted Green Identity** for
$u, v \in C^2(\mathbb{B}^n \setminus \{0\})$ and $0 < \varepsilon < r < 1$. -/
theorem weighted_green_annulus_identity_punctured (hn : 2 ≤ n) (α : ℝ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball 0 1 \ {0})) (hv : ContDiffOn ℝ 2 v (ball 0 1 \ {0}))
    {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) (hr1 : r < 1) :
    r ^ (n - 2) * (1 - r ^ 2) ^ (-α) *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (u (r • ζ.1) * radialDeriv v (r • ζ.1) - v (r • ζ.1) * radialDeriv u (r • ζ.1))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere -
        ε ^ (n - 2) * (1 - ε ^ 2) ^ (-α) *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (u (ε • ζ.1) * radialDeriv v (ε • ζ.1) - v (ε • ζ.1) * radialDeriv u (ε • ζ.1))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r \ ball (0 : EuclideanSpace ℝ (Fin n)) ε,
        (u x * tAlphaOp α v x - v x * tAlphaOp α u x) * (1 - ‖x‖ ^ 2) ^ (-α - 1) := by
  let X := EuclideanSpace ℝ (Fin n)
  let U : Set X := ball 0 1 \ {0}
  let K : Set X := closedBall 0 r \ ball 0 ε
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : X) r).of_isClosed_subset
      (isClosed_closedBall.sdiff isOpen_ball) sdiff_subset
  have hKU : K ⊆ U := fun x hx ↦
    ⟨closedBall_subset_ball hr1 hx.1, fun hx0 ↦ hx.2 (by simpa [mem_singleton_iff.mp hx0] using hε)⟩
  let W : X → X := greenVectorField α u v
  have hW : ContDiffOn ℝ 1 W U := contDiffOn_greenVectorField α hU sdiff_subset hu hv
  obtain ⟨ψ, hψ, -, hψ_one, -, hψ_tsupp⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hU hKU
  let Φ : X → X := fun x ↦ ψ x • W x
  have hΦ : ContDiff ℝ 1 Φ :=
    hW.contDiff_smul_of_tsupport_subset hU (hψ.of_le (by simp)).contDiffOn hψ_tsupp
  have hΦ_eq : ∀ x ∈ K, Φ =ᶠ[𝓝 x] W := fun x hx ↦ by
    filter_upwards [hψ_one x hx] with y hy; simp [Φ, hy]
  have hdim : 1 ≤ finrank ℝ X := by rw [finrank_euclideanSpace_fin]; omega
  have hr0 : 0 < r := hε.trans hεr
  have hGG_r := TauCeti.setIntegral_ball_trace_fderiv_eq_sphere hdim (0 : X) hr0 hΦ
  have hGG_ε := TauCeti.setIntegral_ball_trace_fderiv_eq_sphere hdim (0 : X) hε hΦ
  have hsph_r : sphere (0 : X) r ⊆ K := fun y hy ↦
    ⟨sphere_subset_closedBall hy, fun hyε ↦ by
      linarith [mem_ball_zero_iff.mp hyε, mem_sphere_zero_iff_norm.mp hy]⟩
  have hsph_ε : sphere (0 : X) ε ⊆ K := fun y hy ↦
    ⟨mem_closedBall_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hy).le.trans hεr.le),
      fun hyε ↦ (mem_ball_zero_iff.mp hyε).ne (mem_sphere_zero_iff_norm.mp hy)⟩
  have hRHS_r : ∫ y in sphere (0 : X) r, ⟪Φ y, r⁻¹ • (y - 0)⟫_ℝ ∂μHE[finrank ℝ X - 1] =
      r ^ (n - 2) * (1 - r ^ 2) ^ (-α) *
        ∫ ζ : sphere (0 : X) 1,
          (u (r • ζ.1) * radialDeriv v (r • ζ.1) - v (r • ζ.1) * radialDeriv u (r • ζ.1))
          ∂(volume : Measure X).toSphere := by
    rw [finrank_euclideanSpace_fin, ← setIntegral_sphere_greenVectorField hn α u v hr0]
    exact setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
      rw [sub_zero, (hΦ_eq y (hsph_r hy)).self_of_nhds]
  have hRHS_ε : ∫ y in sphere (0 : X) ε, ⟪Φ y, ε⁻¹ • (y - 0)⟫_ℝ ∂μHE[finrank ℝ X - 1] =
      ε ^ (n - 2) * (1 - ε ^ 2) ^ (-α) *
        ∫ ζ : sphere (0 : X) 1,
          (u (ε • ζ.1) * radialDeriv v (ε • ζ.1) - v (ε • ζ.1) * radialDeriv u (ε • ζ.1))
          ∂(volume : Measure X).toSphere := by
    rw [finrank_euclideanSpace_fin, ← setIntegral_sphere_greenVectorField hn α u v hε]
    exact setIntegral_congr_fun isClosed_sphere.measurableSet fun y hy ↦ by
      rw [sub_zero, (hΦ_eq y (hsph_ε hy)).self_of_nhds]
  have htr_cont : Continuous fun x : X ↦ LinearMap.trace ℝ X (fderiv ℝ Φ x : X →ₗ[ℝ] X) := by
    simp_rw [fun x ↦ LinearMap.trace_eq_sum_inner (fderiv ℝ Φ x : X →ₗ[ℝ] X)
      (stdOrthonormalBasis ℝ X)]
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.inner ((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have htr_int : IntegrableOn
      (fun x : X ↦ LinearMap.trace ℝ X (fderiv ℝ Φ x : X →ₗ[ℝ] X)) (ball (0 : X) r) :=
    (htr_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  rw [← hRHS_r, ← hRHS_ε, ← hGG_r, ← hGG_ε,
    ← setIntegral_sdiff measurableSet_ball htr_int (ball_subset_ball hεr.le)]
  refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
  have hxK : x ∈ K := ⟨ball_subset_closedBall hx.1, hx.2⟩
  have hxU : x ∈ U := hKU hxK
  rw [(hΦ_eq x hxK).fderiv_eq]
  exact trace_fderiv_greenVectorField α hxU.1
    (hu.contDiffAt (hU.mem_nhds hxU)) (hv.contDiffAt (hU.mem_nhds hxU))

/-- **Annular Weighted Green Identity** for $u \in C^2(\mathbb{B}^n)$ and
$v \in C^2(\mathbb{B}^n \setminus \{0\})$ on $r\mathbb{B}^n \setminus \varepsilon\mathbb{B}^n$
($0 < \varepsilon < r < 1$). -/
theorem weighted_green_annulus_identity (hn : 2 ≤ n) (α : ℝ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball 0 1)) (hv : ContDiffOn ℝ 2 v (ball 0 1 \ {0}))
    {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) (hr1 : r < 1) :
    r ^ (n - 2) * (1 - r ^ 2) ^ (-α) *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (u (r • ζ.1) * radialDeriv v (r • ζ.1) - v (r • ζ.1) * radialDeriv u (r • ζ.1))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere -
        ε ^ (n - 2) * (1 - ε ^ 2) ^ (-α) *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (u (ε • ζ.1) * radialDeriv v (ε • ζ.1) - v (ε • ζ.1) * radialDeriv u (ε • ζ.1))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r \ ball (0 : EuclideanSpace ℝ (Fin n)) ε,
        (u x * tAlphaOp α v x - v x * tAlphaOp α u x) * (1 - ‖x‖ ^ 2) ^ (-α - 1) :=
  weighted_green_annulus_identity_punctured hn α (hu.mono sdiff_subset) hv hε hεr hr1

/-- Annular weighted Green identity written over `ball 0 r \ closedBall 0 ε` (differing from
`ball 0 r \ ball 0 ε` by the Lebesgue-null sphere `sphere 0 ε`). -/
theorem weighted_green_annulus_identity_closedBall (hn : 2 ≤ n) (α : ℝ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball 0 1)) (hv : ContDiffOn ℝ 2 v (ball 0 1 \ {0}))
    {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) (hr1 : r < 1) :
    r ^ (n - 2) * (1 - r ^ 2) ^ (-α) *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (u (r • ζ.1) * radialDeriv v (r • ζ.1) - v (r • ζ.1) * radialDeriv u (r • ζ.1))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere -
        ε ^ (n - 2) * (1 - ε ^ 2) ^ (-α) *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (u (ε • ζ.1) * radialDeriv v (ε • ζ.1) - v (ε • ζ.1) * radialDeriv u (ε • ζ.1))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r \ closedBall (0 : EuclideanSpace ℝ (Fin n)) ε,
        (u x * tAlphaOp α v x - v x * tAlphaOp α u x) * (1 - ‖x‖ ^ 2) ^ (-α - 1) := by
  let X := EuclideanSpace ℝ (Fin n)
  have hnt : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [X]; omega)
  rw [weighted_green_annulus_identity hn α hu hv hε hεr hr1]
  refine setIntegral_congr_set ?_
  rw [ae_eq_set]
  have hsub2 : (ball (0 : X) r \ closedBall (0 : X) ε) \
      (ball (0 : X) r \ ball (0 : X) ε) = ∅ := by
    ext x
    simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact h2 h1.1 (fun hb ↦ h1.2 (ball_subset_closedBall hb))
  refine ⟨?_, by rw [hsub2, measure_empty]⟩
  refine measure_mono_null (fun x hx ↦ ?_) (Measure.addHaar_sphere (volume : Measure X) (0 : X) ε)
  have hle : ‖x‖ ≤ ε := by
    by_contra hgt; exact hx.2 ⟨hx.1.1, mem_closedBall_zero_iff.not.mpr hgt⟩
  have hge : ε ≤ ‖x‖ := not_lt.mp (mem_ball_zero_iff.not.mp hx.1.2)
  exact mem_sphere_zero_iff_norm.mpr (le_antisymm hle hge)

/-- Specialization of the annular Green formula when $T_\alpha v = 0$ on
$\mathbb{B}^n \setminus \{0\}$ (such as the Green function $v = G_\alpha$): the volume integral
carries a minus sign $-\int_{r\mathbb{B}^n \setminus \varepsilon\mathbb{B}^n}
(T_\alpha u(x))\,v(x)(1-\|x\|^2)^{-\alpha-1}\,dx$. -/
theorem weighted_green_annulus_of_tAlphaOp_right_eq_zero (hn : 2 ≤ n) (α : ℝ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 2 u (ball 0 1)) (hv : ContDiffOn ℝ 2 v (ball 0 1 \ {0}))
    (hv_harm : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0}, tAlphaOp α v x = 0)
    {ε r : ℝ} (hε : 0 < ε) (hεr : ε < r) (hr1 : r < 1) :
    r ^ (n - 2) * (1 - r ^ 2) ^ (-α) *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (u (r • ζ.1) * radialDeriv v (r • ζ.1) - v (r • ζ.1) * radialDeriv u (r • ζ.1))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere -
        ε ^ (n - 2) * (1 - ε ^ 2) ^ (-α) *
          ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            (u (ε • ζ.1) * radialDeriv v (ε • ζ.1) - v (ε • ζ.1) * radialDeriv u (ε • ζ.1))
            ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      -∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r \ ball (0 : EuclideanSpace ℝ (Fin n)) ε,
        tAlphaOp α u x * v x * (1 - ‖x‖ ^ 2) ^ (-α - 1) := by
  rw [weighted_green_annulus_identity hn α hu hv hε hεr hr1, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
  have hx_punc : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 \ {0} :=
    ⟨ball_subset_ball hr1.le hx.1, fun hx0 ↦ hx.2 (by simpa [mem_singleton_iff.mp hx0] using hε)⟩
  rw [hv_harm x hx_punc]; ring

/-- Concrete counterexample on $n = 3$, $\alpha = 0$, $u(x) = \|x\|^2 \in C^2(\mathbb{B}^3)$,
$v \equiv 1$ ($T_0 v = 0$ on $\mathbb{B}^3 \setminus \{0\}$), $\varepsilon = 1/4$, $r = 1/2$
showing that omitting the minus sign in the annular Green identity fails strictly. -/
theorem weighted_green_annulus_sign_counterexample :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖ ^ 2
    let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let r : ℝ := 1 / 2
    let ε : ℝ := 1 / 4
    ContDiffOn ℝ 2 u (ball 0 1) ∧
      ContDiffOn ℝ 2 v (ball 0 1 \ {0}) ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 \ {0}, tAlphaOp 0 v x = 0) ∧
      r ^ (3 - 2) * (1 - r ^ 2) ^ (-(0 : ℝ)) *
            ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
              (u (r • ζ.1) * radialDeriv v (r • ζ.1) - v (r • ζ.1) * radialDeriv u (r • ζ.1))
              ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere -
          ε ^ (3 - 2) * (1 - ε ^ 2) ^ (-(0 : ℝ)) *
            ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
              (u (ε • ζ.1) * radialDeriv v (ε • ζ.1) - v (ε • ζ.1) * radialDeriv u (ε • ζ.1))
              ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere ≠
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin 3)) r \ ball (0 : EuclideanSpace ℝ (Fin 3)) ε,
          tAlphaOp 0 u x * v x * (1 - ‖x‖ ^ 2) ^ (-(0 : ℝ) - 1) := by
  dsimp only
  let X := EuclideanSpace ℝ (Fin 3)
  let u : X → ℝ := fun x ↦ ‖x‖ ^ 2
  let v : X → ℝ := fun _ ↦ 1
  have hu : ContDiffOn ℝ 2 u (ball 0 1) := (contDiff_norm_sq ℝ).contDiffOn
  have hv : ContDiffOn ℝ 2 v (ball 0 1 \ {0}) := contDiffOn_const
  have hv_harm : ∀ x ∈ ball (0 : X) 1 \ {0}, tAlphaOp 0 v x = 0 := fun x _ ↦ by
    simp [v]
  refine ⟨hu, hv, hv_harm, ?_⟩
  rw [weighted_green_annulus_of_tAlphaOp_right_eq_zero (by decide) 0 hu hv hv_harm
    (by norm_num) (by norm_num) (by norm_num)]
  have hint_eq : ∫ x in ball (0 : X) (1 / 2) \ ball (0 : X) (1 / 4),
        tAlphaOp 0 u x * v x * (1 - ‖x‖ ^ 2) ^ (-(0 : ℝ) - 1) =
      ∫ _ in ball (0 : X) (1 / 2) \ ball (0 : X) (1 / 4), (6 : ℝ) := by
    refine setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
    have hx1 : x ∈ ball (0 : X) 1 := ball_subset_ball (by norm_num) hx.1
    have hpos : 0 < 1 - ‖x‖ ^ 2 := one_sub_norm_sq_pos_of_mem_ball hx1
    have hΔu : Δ u x = 6 := by
      rw [show u = fun y : X ↦ ‖y‖ ^ 2 from rfl, TauCeti.laplacian_norm_sq,
        show finrank ℝ X = 3 from finrank_euclideanSpace_fin]
      norm_num
    rw [tAlphaOp_zero_param, hΔu, show v x = 1 from rfl, mul_one,
      show -(0 : ℝ) - 1 = -1 by ring, Real.rpow_neg_one]
    field_simp [hpos.ne']
  rw [hint_eq, setIntegral_const, smul_eq_mul]
  have hvol_pos : 0 < volume.real (ball (0 : X) (1 / 2) \ ball (0 : X) (1 / 4)) := by
    let p : X := WithLp.toLp 2 fun _ ↦ (1 / 5 : ℝ)
    have hp_norm : ‖p‖ ^ 2 = 3 / 25 := by
      rw [EuclideanSpace.real_norm_sq_eq]; norm_num [p]
    have hp_in : p ∈ ball (0 : X) (1 / 2) \ closedBall (0 : X) (1 / 4) := by
      refine ⟨mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg p]),
        mem_closedBall_zero_iff.not.mpr ?_⟩
      push Not; nlinarith [norm_nonneg p]
    have hopen : IsOpen (ball (0 : X) (1 / 2) \ closedBall (0 : X) (1 / 4)) :=
      isOpen_ball.sdiff isClosed_closedBall
    have hmeas_pos : 0 < volume (ball (0 : X) (1 / 2) \ ball (0 : X) (1 / 4)) :=
      (hopen.measure_pos volume ⟨p, hp_in⟩).trans_le
        (measure_mono (sdiff_subset_sdiff_right ball_subset_closedBall))
    have hmeas_lt : volume (ball (0 : X) (1 / 2) \ ball (0 : X) (1 / 4)) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt measure_ball_lt_top
    exact ENNReal.toReal_pos hmeas_pos.ne' hmeas_lt.ne
  linarith

private lemma hasDerivAt_sphericalMean {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u (ball 0 1)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t ↦ ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (t • ζ.1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
      (s⁻¹ * ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, radialDeriv u (s • ζ.1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) s := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  let W : Set (ℝ × X) := {p : ℝ × X | p.1 • p.2 ∈ ball (0 : X) 1}
  have hW_open : IsOpen W := isOpen_ball.preimage (continuous_fst.smul continuous_snd)
  have hF_cd : ContDiffOn ℝ 1 (fun p : ℝ × X ↦ u (p.1 • p.2)) W :=
    (hu_cd.of_le (by norm_num)).comp (contDiff_fst.smul contDiff_snd).contDiffOn fun _ hp ↦ hp
  have hsW : ∀ ζ : sphere (0 : X) 1, (s, ζ.1) ∈ W := fun ζ ↦ by
    change s • ζ.1 ∈ ball (0 : X) 1
    rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ζ, mul_one,
      Real.norm_of_nonneg hs.1.le]
    exact hs.2
  have hfd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := μS)
    (g := fun _ : sphere (0 : X) 1 ↦ (1 : ℝ)) (ι := Subtype.val)
    (integrable_const (1 : ℝ)) continuous_subtype_val hW_open hF_cd hsW
  simp only [one_smul] at hfd
  refine hfd.hasDerivAt.congr_deriv ?_
  set D : ℝ × X → ℝ →L[ℝ] ℝ := fun p ↦ fderiv ℝ (fun t : ℝ ↦ u (t • p.2)) p.1
  have hD_cont : ContinuousOn D W := by
    let inl : ℝ →L[ℝ] ℝ × X := ContinuousLinearMap.inl ℝ ℝ X
    have hD_eq : ∀ p ∈ W, D p = (fderiv ℝ (fun q : ℝ × X ↦ u (q.1 • q.2)) p).comp inl :=
      fun p hp ↦ by
        have hFp : DifferentiableAt ℝ (fun q : ℝ × X ↦ u (q.1 • q.2)) p :=
          (hF_cd.contDiffAt (hW_open.mem_nhds hp)).differentiableAt one_ne_zero
        have harg : HasFDerivAt (fun t : ℝ ↦ (t, p.2)) inl p.1 :=
          ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).congr_fderiv
            (by ext <;> simp [inl])
        exact (hFp.hasFDerivAt.comp p.1 harg).fderiv
    exact ((hF_cd.continuousOn_fderiv_of_isOpen hW_open le_rfl).clm_comp
      continuousOn_const).congr hD_eq
  have hint_D : Integrable (fun ζ : sphere (0 : X) 1 ↦ D (s, ζ.1)) μS := by
    simpa using TauCeti.integrable_smul_of_continuousOn (μ := μS)
      (g := fun _ : sphere (0 : X) 1 ↦ (1 : ℝ)) (integrable_const (1 : ℝ))
      continuous_subtype_val hD_cont hsW
  rw [ContinuousLinearMap.integral_apply hint_D, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
  have hu_at : DifferentiableAt ℝ u (s • ζ.1) :=
    (hu_cd.contDiffAt (isOpen_ball.mem_nhds (hsW ζ))).differentiableAt (by norm_num)
  have hray : HasFDerivAt (fun t : ℝ ↦ u (t • ζ.1))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (fderiv ℝ u (s • ζ.1) ζ.1)) s :=
    (hu_at.hasFDerivAt.comp s ((hasFDerivAt_id s).smul_const ζ.1)).congr_fderiv (by ext; simp)
  change fderiv ℝ (fun t : ℝ ↦ u (t • ζ.1)) s 1 = s⁻¹ * radialDeriv u (s • ζ.1)
  rw [hray.fderiv, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    radialDeriv_eq_fderiv_self, map_smul, smul_eq_mul, inv_mul_cancel_left₀ hs.1.ne']

/-- **Spherical-Mean Wronskian Identity for $T_\alpha$-Harmonic Functions.**
If $u$ is $T_\alpha$-harmonic on $\mathbb{B}^n$ ($n \ge 2$) and $\varphi$ defines a radial
$T_\alpha$-harmonic map $x \mapsto \varphi(\|x\|^2)$ with $\varphi(0) = 1$ and $\varphi(t) \ne 0$
on $[0, 1)$, then for every $r \in [0, 1)$,
$$\int_{\mathbb{S}^{n-1}} u(r\zeta)\,d\sigma(\zeta)
  = \varphi(r^2) \int_{\mathbb{S}^{n-1}} u(0)\,d\sigma(\zeta).$$ -/
theorem sphericalMean_eq_mul_of_isTAlphaHarmonic_radial (hn : 2 ≤ n) {α : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsTAlphaHarmonic α u)
    {φ : ℝ → ℝ} (hφ_harm : IsTAlphaHarmonic α (fun x : EuclideanSpace ℝ (Fin n) ↦ φ (‖x‖ ^ 2)))
    (hφ_diff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ φ t)
    (hφ_cont : ContinuousOn φ (Ico 0 1)) (hφ0 : φ 0 = 1)
    (hφ_ne : ∀ t ∈ Ico (0 : ℝ) 1, φ t ≠ 0)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (r • ζ.1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      φ (r ^ 2) * ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u 0
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let X := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure X).toSphere
  have hu_cd : ContDiffOn ℝ 2 u (ball 0 1) := ((isTAlphaHarmonic_iff α u).mp hu).1
  let M : ℝ → ℝ := fun s ↦ ∫ ζ : sphere (0 : X) 1, u (s • ζ.1) ∂μS
  have hM_cont : ContinuousOn M (Ico 0 1) := by
    intro s hs
    let R : ℝ := (s + 1) / 2
    have hsR : s < R := by dsimp [R]; linarith [hs.2]
    have hu_cb : ContinuousOn u (closedBall (0 : X) R) :=
      hu_cd.continuousOn.mono (closedBall_subset_ball (by dsimp [R]; linarith [hs.2]))
    exact (hu_cb.integral_toSphere_smul s ⟨hs.1, hsR.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio R, Iio_mem_nhds hsR, fun t ht ↦ ⟨ht.2.1, le_of_lt ht.1⟩⟩)
  have hode : ∀ s ∈ Ioo (0 : ℝ) 1,
      2 * s * deriv φ (s ^ 2) * M s = φ (s ^ 2) * deriv M s := by
    intro s hs
    have hs2 : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
    have hwron := weighted_green_second_identity_of_isTAlphaHarmonic hn hu hφ_harm hs.1 hs.2
    have hpt : ∀ ζ : sphere (0 : X) 1,
        u (s • ζ.1) * radialDeriv (fun x : X ↦ φ (‖x‖ ^ 2)) (s • ζ.1) -
            (fun x : X ↦ φ (‖x‖ ^ 2)) (s • ζ.1) * radialDeriv u (s • ζ.1) =
          (2 * s ^ 2 * deriv φ (s ^ 2)) * u (s • ζ.1) -
            φ (s ^ 2) * radialDeriv u (s • ζ.1) := fun ζ ↦ by
      have hnorms : ‖s • ζ.1‖ ^ 2 = s ^ 2 := by
        rw [norm_smul, norm_eq_of_mem_sphere ζ, mul_one, Real.norm_of_nonneg hs.1.le]
      dsimp only
      rw [radialDeriv_comp_norm_sq (hnorms ▸ hφ_diff (s ^ 2) hs2), hnorms]; ring
    have hwron' : ∫ ζ : sphere (0 : X) 1,
        ((2 * s ^ 2 * deriv φ (s ^ 2)) * u (s • ζ.1) -
          φ (s ^ 2) * radialDeriv u (s • ζ.1)) ∂μS = 0 :=
      (integral_congr_ae (ae_of_all _ hpt)).symm.trans hwron
    let W : Set (ℝ × X) := {p : ℝ × X | p.1 • p.2 ∈ ball (0 : X) 1}
    have hsW : ∀ ζ : sphere (0 : X) 1, (s, ζ.1) ∈ W := fun ζ ↦ by
      change s • ζ.1 ∈ ball (0 : X) 1
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere ζ, mul_one,
        Real.norm_of_nonneg hs.1.le]
      exact hs.2
    have hu_int : Integrable (fun ζ : sphere (0 : X) 1 ↦ u (s • ζ.1)) μS := by
      have hc : ContinuousOn (fun p : ℝ × X ↦ u (p.1 • p.2)) W :=
        hu_cd.continuousOn.comp (continuous_fst.smul continuous_snd).continuousOn fun _ hp ↦ hp
      simpa using TauCeti.integrable_smul_of_continuousOn (μ := μS)
        (g := fun _ : sphere (0 : X) 1 ↦ (1 : ℝ)) (integrable_const 1)
        continuous_subtype_val hc hsW
    have hRu_int : Integrable (fun ζ : sphere (0 : X) 1 ↦ radialDeriv u (s • ζ.1)) μS := by
      have hc : ContinuousOn (fun p : ℝ × X ↦ radialDeriv u (p.1 • p.2)) W :=
        (continuousOn_radialDeriv (hu_cd.of_le (by norm_num)) isOpen_ball).comp
          (continuous_fst.smul continuous_snd).continuousOn fun _ hp ↦ hp
      simpa using TauCeti.integrable_smul_of_continuousOn (μ := μS)
        (g := fun _ : sphere (0 : X) 1 ↦ (1 : ℝ)) (integrable_const 1)
        continuous_subtype_val hc hsW
    rw [integral_sub (hu_int.const_mul _) (hRu_int.const_mul _),
      integral_const_mul, integral_const_mul, sub_eq_zero] at hwron'
    rw [(hasDerivAt_sphericalMean hu_cd hs).deriv]
    calc 2 * s * deriv φ (s ^ 2) * M s
        = s⁻¹ * (2 * s ^ 2 * deriv φ (s ^ 2) * M s) := by field_simp [hs.1.ne']
      _ = s⁻¹ * (φ (s ^ 2) * ∫ ζ : sphere (0 : X) 1, radialDeriv u (s • ζ.1) ∂μS) := by rw [hwron']
      _ = φ (s ^ 2) * (s⁻¹ * ∫ ζ : sphere (0 : X) 1, radialDeriv u (s • ζ.1) ∂μS) := by ring
  let Q : ℝ → ℝ := fun s ↦ M s / φ (s ^ 2)
  have hsq_maps : MapsTo (fun s : ℝ ↦ s ^ 2) (Ico 0 1) (Ico 0 1) := fun s hs ↦
    ⟨sq_nonneg s, by nlinarith [hs.1, hs.2]⟩
  have hQ_cont : ContinuousOn Q (Ico 0 1) :=
    hM_cont.div (hφ_cont.comp (continuous_pow 2).continuousOn hsq_maps)
      fun s hs ↦ hφ_ne (s ^ 2) (hsq_maps hs)
  have hQ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt Q 0 s := by
    intro s hs
    have hs2 : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
    have hpow2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hφ_sq : HasDerivAt (fun t : ℝ ↦ φ (t ^ 2)) (deriv φ (s ^ 2) * (2 * s)) s :=
      HasDerivAt.comp (h₂ := φ) (h := fun t : ℝ ↦ t ^ 2) s (hφ_diff (s ^ 2) hs2).hasDerivAt hpow2
    have hdM := hasDerivAt_sphericalMean hu_cd hs
    refine (hdM.div hφ_sq (hφ_ne (s ^ 2) ⟨hs2.1.le, hs2.2⟩)).congr_deriv ?_
    rw [← hdM.deriv]
    have h0 : deriv M s * φ (s ^ 2) - M s * (deriv φ (s ^ 2) * (2 * s)) = 0 := by
      linarith [hode s hs]
    rw [h0, zero_div]
  have hint_eq : interior (Ico (0 : ℝ) 1) = Ioo 0 1 := interior_Ico
  have hQ_diff : DifferentiableOn ℝ Q (interior (Ico 0 1)) := by
    rw [hint_eq]; exact fun s hs ↦ (hQ_deriv s hs).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn Q (Ico 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ico 0 1) hQ_cont hQ_diff fun s hs ↦ by
      rw [hint_eq] at hs; rw [(hQ_deriv s hs).deriv]
  have hanti : AntitoneOn Q (Ico 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ico 0 1) hQ_cont hQ_diff fun s hs ↦ by
      rw [hint_eq] at hs; rw [(hQ_deriv s hs).deriv]
  have h0_mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hQ_eq : Q r = Q 0 := le_antisymm (hanti h0_mem hr hr.1) (hmono h0_mem hr hr.1)
  have hQ0 : Q 0 = M 0 := by simp [Q, hφ0]
  have hMr : M r = φ (r ^ 2) * M 0 := by
    rw [hQ0] at hQ_eq
    exact (div_eq_iff (hφ_ne (r ^ 2) (hsq_maps hr))).mp hQ_eq |>.trans (mul_comm _ _)
  dsimp only [M, μS, X] at hMr
  simpa only [zero_smul] using hMr

/-- Mean value property on spheres for $T_\alpha$-harmonic functions when $\alpha = 0$ (Euclidean
harmonic) or $\alpha = n - 2$ (hyperbolic harmonic). -/
theorem sphericalMean_eq_const_of_isTAlphaHarmonic (hn : 2 ≤ n) {α : ℝ}
    (hα : α = 0 ∨ α = (n : ℝ) - 2)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsTAlphaHarmonic α u)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫ ζ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u (r • ζ.1)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, u 0
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have h1_harm : IsTAlphaHarmonic α (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) :=
    (isTAlphaHarmonic_const_one_iff α).mpr hα
  simpa using sphericalMean_eq_mul_of_isTAlphaHarmonic_radial hn hu
    (φ := fun _ ↦ (1 : ℝ)) h1_harm (fun _ _ ↦ differentiableAt_const 1) continuousOn_const rfl
    (fun _ _ ↦ one_ne_zero) hr

end GreenIdentity

end Papers.arxiv_2410_01271
