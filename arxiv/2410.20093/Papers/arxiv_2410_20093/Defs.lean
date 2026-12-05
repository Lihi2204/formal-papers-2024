module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Existence of a
   solution to the scattering problem for the ultrahyperbolic equation", arXiv:2410.20093 (v1),
   https://arxiv.org/abs/2410.20093. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Foundational Definitions for Ultrahyperbolic Scattering

Foundational analytic and geometric carriers, operators, and bridge theorems in Lean with standard
axioms for Maxim N. Demchenko, *Existence of a solution to the scattering problem for the
ultrahyperbolic equation*, `arXiv:2410.20093v1`:
* ultrahyperbolic operator `(Δ_y - Δ_x) u`, smooth solutions, and ray scattering asymptotics;
* homogeneous degree-`0` sphere continuations, multi-index partial derivatives, and Fréchet bounds;
* 1D Fourier/inverse Fourier transforms, regular distributional inverse, and Hilbert iterates;
* spacetime Fourier transforms, cone pairing/solution, and cone scattering spectrum/amplitude.

## Main declarations

* `Papers.«arxiv-2410.20093».ultrahyperbolicOp`, `IsSmoothUltrahyperbolicSolution`,
  `HasScatteringAsymptotics`, `HasScatteringAsymptotics.unique`
* `Papers.«arxiv-2410.20093».sphereHomogExt`, `twoSphereHomogExt`, `twoSphereParamExt`,
  `euclidPartialDeriv`, `prodEuclidPartialDeriv`, `spherePartialDeriv`, `twoSpherePartialDeriv`
* `Papers.«arxiv-2410.20093».fourierLine`, `invFourierLine`, `fourierLineSchwartz`,
  `invFourierLineSchwartz`, `IsRegularInvFourier`, `hilbertTransformIter`
* `Papers.«arxiv-2410.20093».spacetimeFourier`, `spacetimeInvFourier`, `coneFourierPairing`,
  `coneSolution`, `antipodalRadialExt`, `heavisideStep`, `coneScatteringSpectrum`,
  `coneScatteringAmplitude`, `coneScatteringAmplitude_eq_setIntegral_Ioi`

## Source correspondence

Sections 1–2 of `main.tex` (`arXiv:2410.20093v1`):
* Section 1 (`\label{eqn}`, `\label{scat-data}`): `ultrahyperbolicOp`, `HasScatteringAsymptotics`,
  `sphereHomogExt`, `twoSphereHomogExt`, `spherePartialDeriv`, `twoSpherePartialDeriv`,
  `hilbertTransformIter`.
* Section 2 (`\label{sec-family}`, `\label{hatu-f}`, `\label{fUR}`, `\label{U-line}`,
  `\label{u-simple}`, `\label{fU}`, line 525): `fourierLine`, `invFourierLine`,
  `IsRegularInvFourier`, `spacetimeFourier`, `spacetimeInvFourier`, `coneFourierPairing`,
  `coneSolution`, `antipodalRadialExt`, `heavisideStep`, `coneScatteringSpectrum`,
  `coneScatteringAmplitude`, `coneScatteringAmplitude_eq_setIntegral_Ioi`.

## Formalization notes

None in the definitions of Sections 1–2.
-/

public section

open Asymptotics Filter InnerProductSpace Laplacian LineDeriv MeasureTheory Metric Set Topology
open scoped FourierTransform Real RealInnerProductSpace SchwartzMap

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "𝕊[" d "]" => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

namespace Papers.arxiv_2410_20093

/-! ### Ultrahyperbolic Operator and Scattering Asymptotics -/

/-- The ultrahyperbolic differential operator `(Δ_y - Δ_x) u` on `ℝ^d × ℝ^n`. -/
noncomputable def ultrahyperbolicOp {d n : ℕ} (u : 𝔼[d] × 𝔼[n] → ℂ) (xy : 𝔼[d] × 𝔼[n]) : ℂ :=
  Δ (fun y ↦ u (xy.1, y)) xy.2 - Δ (fun x ↦ u (x, xy.2)) xy.1

/-- Definitional formula for `ultrahyperbolicOp`. -/
theorem ultrahyperbolicOp_def {d n : ℕ} (u : 𝔼[d] × 𝔼[n] → ℂ) (xy : 𝔼[d] × 𝔼[n]) :
    ultrahyperbolicOp u xy = Δ (fun y ↦ u (xy.1, y)) xy.2 - Δ (fun x ↦ u (x, xy.2)) xy.1 := by rfl

/-- Pointwise evaluation of `ultrahyperbolicOp` on `(x, y)`. -/
@[simp, grind =] theorem ultrahyperbolicOp_mk {d n : ℕ} (u : 𝔼[d] × 𝔼[n] → ℂ)
    (x : 𝔼[d]) (y : 𝔼[n]) :
    ultrahyperbolicOp u (x, y) = Δ (fun y' ↦ u (x, y')) y - Δ (fun x' ↦ u (x', y)) x := by rfl

/-- The ultrahyperbolic operator vanishes on `0`. -/
@[simp, grind =] theorem ultrahyperbolicOp_zero {d n : ℕ} (xy : 𝔼[d] × 𝔼[n]) :
    ultrahyperbolicOp (0 : 𝔼[d] × 𝔼[n] → ℂ) xy = 0 := by simp [ultrahyperbolicOp_def]

/-- Negation equivariance of `ultrahyperbolicOp`. -/
@[simp, grind =] theorem ultrahyperbolicOp_neg {d n : ℕ} (u : 𝔼[d] × 𝔼[n] → ℂ)
    (xy : 𝔼[d] × 𝔼[n]) : ultrahyperbolicOp (-u) xy = -ultrahyperbolicOp u xy := by
  change Δ (-(fun y ↦ u (xy.1, y))) xy.2 - Δ (-(fun x ↦ u (x, xy.2))) xy.1 = _
  rw [InnerProductSpace.laplacian_neg, InnerProductSpace.laplacian_neg, ultrahyperbolicOp_def]
  simp only [Pi.neg_apply]; ring

/-- Additivity of `ultrahyperbolicOp` at a `C²` point. -/
theorem ultrahyperbolicOp_add {d n : ℕ} {u v : 𝔼[d] × 𝔼[n] → ℂ} {xy : 𝔼[d] × 𝔼[n]}
    (hu : ContDiffAt ℝ 2 u xy) (hv : ContDiffAt ℝ 2 v xy) :
    ultrahyperbolicOp (u + v) xy = ultrahyperbolicOp u xy + ultrahyperbolicOp v xy := by
  have huy : ContDiffAt ℝ 2 (fun y ↦ u (xy.1, y)) xy.2 :=
    hu.comp xy.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hvy : ContDiffAt ℝ 2 (fun y ↦ v (xy.1, y)) xy.2 :=
    hv.comp xy.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hux : ContDiffAt ℝ 2 (fun x ↦ u (x, xy.2)) xy.1 :=
    hu.comp xy.1 (contDiffAt_id.prodMk contDiffAt_const)
  have hvx : ContDiffAt ℝ 2 (fun x ↦ v (x, xy.2)) xy.1 :=
    hv.comp xy.1 (contDiffAt_id.prodMk contDiffAt_const)
  change Δ ((fun y ↦ u (xy.1, y)) + (fun y ↦ v (xy.1, y))) xy.2 -
      Δ ((fun x ↦ u (x, xy.2)) + (fun x ↦ v (x, xy.2))) xy.1 = _
  rw [huy.laplacian_add hvy, hux.laplacian_add hvx, ultrahyperbolicOp_def, ultrahyperbolicOp_def]
  ring

/-- Complex scalar homogeneity of `ultrahyperbolicOp` at a `C²` point. -/
theorem ultrahyperbolicOp_const_smul {d n : ℕ} (c : ℂ) {u : 𝔼[d] × 𝔼[n] → ℂ}
    {xy : 𝔼[d] × 𝔼[n]} (hu : ContDiffAt ℝ 2 u xy) :
    ultrahyperbolicOp (c • u) xy = c * ultrahyperbolicOp u xy := by
  have huy : ContDiffAt ℝ 2 (fun y ↦ u (xy.1, y)) xy.2 :=
    hu.comp xy.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hux : ContDiffAt ℝ 2 (fun x ↦ u (x, xy.2)) xy.1 :=
    hu.comp xy.1 (contDiffAt_id.prodMk contDiffAt_const)
  change Δ (c • fun y ↦ u (xy.1, y)) xy.2 - Δ (c • fun x ↦ u (x, xy.2)) xy.1 = _
  rw [InnerProductSpace.laplacian_smul c huy, InnerProductSpace.laplacian_smul c hux,
    ultrahyperbolicOp_def, smul_eq_mul, smul_eq_mul, mul_sub]

private lemma laplacian_eq_sum_second_lineDeriv {m : ℕ} {g : 𝔼[m] → ℂ} {z : 𝔼[m]}
    (hg : ContDiffAt ℝ 2 g z) :
    Δ g z = ∑ k : Fin m, lineDeriv ℝ (fun w ↦ lineDeriv ℝ g w (EuclideanSpace.single k 1))
      z (EuclideanSpace.single k 1) := by
  have hd1 : ContDiffAt ℝ 1 (fderiv ℝ g) z := hg.fderiv_right (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin m) ℝ)
    (hd1.differentiableAt one_ne_zero)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [EuclideanSpace.basisFun_apply]
  set ek : 𝔼[m] := EuclideanSpace.single k 1
  have hev : (fun w ↦ fderiv ℝ g w ek) =ᶠ[𝓝 z] fun w ↦ lineDeriv ℝ g w ek := by
    filter_upwards [(hg.eventually (by simp)).mono fun w hw ↦
      hw.differentiableAt (by norm_num)] with w hw using hw.lineDeriv_eq_fderiv.symm
  have hdiff : DifferentiableAt ℝ (fun w ↦ fderiv ℝ g w ek) z :=
    (hd1.clm_apply (contDiffAt_const (c := ek))).differentiableAt one_ne_zero
  rw [← hdiff.lineDeriv_eq_fderiv, hev.lineDeriv_eq]

/-- Coordinate sum expansion of `ultrahyperbolicOp` in second directional derivatives. -/
theorem ultrahyperbolicOp_eq_sum_lineDeriv {d n : ℕ} {u : 𝔼[d] × 𝔼[n] → ℂ}
    {xy : 𝔼[d] × 𝔼[n]} (hu : ContDiffAt ℝ 2 u xy) :
    ultrahyperbolicOp u xy =
      (∑ j : Fin n, lineDeriv ℝ (fun pq ↦ lineDeriv ℝ u pq (0, EuclideanSpace.single j 1))
        xy (0, EuclideanSpace.single j 1)) -
      (∑ i : Fin d, lineDeriv ℝ (fun pq ↦ lineDeriv ℝ u pq (EuclideanSpace.single i 1, 0))
        xy (EuclideanSpace.single i 1, 0)) := by
  have huy : ContDiffAt ℝ 2 (fun y ↦ u (xy.1, y)) xy.2 :=
    hu.comp xy.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hux : ContDiffAt ℝ 2 (fun x ↦ u (x, xy.2)) xy.1 :=
    hu.comp xy.1 (contDiffAt_id.prodMk contDiffAt_const)
  rw [ultrahyperbolicOp_def, laplacian_eq_sum_second_lineDeriv huy,
    laplacian_eq_sum_second_lineDeriv hux]
  rcases xy with ⟨x, y⟩
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;>
    (simp only [lineDeriv]; congr 2 with t; congr 2 with s; simp)

/-- Coordinate sum expansion of `ultrahyperbolicOp` on Schwartz functions via `lineDerivOp`. -/
theorem ultrahyperbolicOp_schwartz_eq_lineDerivOp {d n : ℕ}
    (ψ : 𝓢(𝔼[d] × 𝔼[n], ℂ)) (xy : 𝔼[d] × 𝔼[n]) :
    ultrahyperbolicOp ψ xy =
      (∑ j : Fin n, (∂_{((0 : 𝔼[d]), EuclideanSpace.single j (1 : ℝ))}
        (∂_{((0 : 𝔼[d]), EuclideanSpace.single j (1 : ℝ))} ψ)) xy) -
      (∑ i : Fin d, (∂_{(EuclideanSpace.single i (1 : ℝ), (0 : 𝔼[n]))}
        (∂_{(EuclideanSpace.single i (1 : ℝ), (0 : 𝔼[n]))} ψ)) xy) := by
  rw [ultrahyperbolicOp_eq_sum_lineDeriv ((ψ.smooth ⊤).contDiffAt.of_le (by norm_num))]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;>
    (rw [SchwartzMap.lineDerivOp_apply]; congr 1; ext pq;
      exact (SchwartzMap.lineDerivOp_apply _ ψ pq).symm)

/-- Predicate that `u : ℝ^d × ℝ^n → ℂ` is a `C^∞`-smooth solution to `(Δ_y - Δ_x) u = 0`. -/
def IsSmoothUltrahyperbolicSolution {d n : ℕ} (u : 𝔼[d] × 𝔼[n] → ℂ) : Prop :=
  ContDiff ℝ ∞ u ∧ ∀ x y, ultrahyperbolicOp u (x, y) = 0

/-- Unfolding equivalence for `IsSmoothUltrahyperbolicSolution`. -/
@[simp, grind =] theorem isSmoothUltrahyperbolicSolution_iff {d n : ℕ} (u : 𝔼[d] × 𝔼[n] → ℂ) :
    IsSmoothUltrahyperbolicSolution u ↔ ContDiff ℝ ∞ u ∧ ∀ x y, ultrahyperbolicOp u (x, y) = 0 := by
  rfl

/-- The zero function is a smooth solution to the ultrahyperbolic equation. -/
theorem isSmoothUltrahyperbolicSolution_zero {d n : ℕ} :
    IsSmoothUltrahyperbolicSolution (0 : 𝔼[d] × 𝔼[n] → ℂ) :=
  ⟨contDiff_const, fun x y ↦ ultrahyperbolicOp_zero (x, y)⟩

/-- Far-field scattering asymptotics along lightlike rays `(s θ, (s + p) ω)` as `s → +∞`. -/
def HasScatteringAsymptotics {d n : ℕ} (ε : ℝ) (u : 𝔼[d] × 𝔼[n] → ℂ)
    (f : 𝕊[d] → 𝕊[n] → ℝ → ℂ) : Prop :=
  ∀ (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ),
    (fun s : ℝ ↦ u (s • (θ : 𝔼[d]), (s + p) • (ω : 𝔼[n])) -
      ((s ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * f θ ω p) =O[Filter.atTop]
      (fun s : ℝ ↦ s ^ (-((d + n : ℝ) / 2) + 1 - ε))

/-- Definitional unfolding of `HasScatteringAsymptotics`. -/
theorem hasScatteringAsymptotics_def {d n : ℕ} (ε : ℝ) (u : 𝔼[d] × 𝔼[n] → ℂ)
    (f : 𝕊[d] → 𝕊[n] → ℝ → ℂ) :
    HasScatteringAsymptotics ε u f ↔ ∀ (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ),
      (fun s : ℝ ↦ u (s • (θ : 𝔼[d]), (s + p) • (ω : 𝔼[n])) -
        ((s ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * f θ ω p) =O[Filter.atTop]
        (fun s : ℝ ↦ s ^ (-((d + n : ℝ) / 2) + 1 - ε)) := by rfl

/-- Rescaled ray limit recovering `f(θ, ω, p)` as `s → +∞` when `0 < ε`. -/
theorem HasScatteringAsymptotics.tendsto_amplitude {d n : ℕ} {ε : ℝ}
    {u : 𝔼[d] × 𝔼[n] → ℂ} {f : 𝕊[d] → 𝕊[n] → ℝ → ℂ}
    (hε : 0 < ε) (hu : HasScatteringAsymptotics ε u f) (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ) :
    Tendsto (fun s : ℝ ↦ ((s ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
      u (s • (θ : 𝔼[d]), (s + p) • (ω : 𝔼[n]))) Filter.atTop (𝓝 (f θ ω p)) := by
  obtain ⟨C, hC⟩ := (hu θ ω p).bound
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ (by simpa using (tendsto_rpow_neg_atTop hε).const_mul (max C 0))
  filter_upwards [hC, Ici_mem_atTop (1 : ℝ)] with s hs hs1
  have hspos : 0 < s := zero_lt_one.trans_le hs1
  have hmul : s ^ (((d + n : ℝ) / 2) - 1) * s ^ (-((d + n : ℝ) / 2) + 1) = 1 := by
    rw [← Real.rpow_add hspos]; ring_nf; exact Real.rpow_zero s
  have hid : ((s ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        u (s • (θ : 𝔼[d]), (s + p) • (ω : 𝔼[n])) - f θ ω p =
      ((s ^ (((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) * (u (s • (θ : 𝔼[d]), (s + p) • (ω : 𝔼[n])) -
        ((s ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * f θ ω p) := by
    rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, hmul, Complex.ofReal_one, one_mul]
  rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hspos.le _)]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hspos.le _)] at hs
  calc s ^ (((d + n : ℝ) / 2) - 1) * ‖u (s • (θ : 𝔼[d]), (s + p) • (ω : 𝔼[n])) -
        ((s ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * f θ ω p‖
      ≤ s ^ (((d + n : ℝ) / 2) - 1) * (max C 0 * s ^ (-((d + n : ℝ) / 2) + 1 - ε)) := by
          gcongr
          exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
            (Real.rpow_nonneg hspos.le _))
    _ = max C 0 * (s ^ (((d + n : ℝ) / 2) - 1) * s ^ (-((d + n : ℝ) / 2) + 1 - ε)) := by ring
    _ = max C 0 * s ^ (-ε) := by rw [← Real.rpow_add hspos]; congr 2; ring

/-- Uniqueness of the scattering amplitude for `0 < ε`. -/
theorem HasScatteringAsymptotics.unique {d n : ℕ} {ε : ℝ} {u : 𝔼[d] × 𝔼[n] → ℂ}
    {f₁ f₂ : 𝕊[d] → 𝕊[n] → ℝ → ℂ} (hε : 0 < ε)
    (h₁ : HasScatteringAsymptotics ε u f₁) (h₂ : HasScatteringAsymptotics ε u f₂) : f₁ = f₂ := by
  funext θ ω p
  exact tendsto_nhds_unique (h₁.tendsto_amplitude hε θ ω p) (h₂.tendsto_amplitude hε θ ω p)

/-! ### Homogeneous Degree-0 Sphere Continuations -/

private lemma norm_inv_smul_mem_sphere {d : ℕ} {x : 𝔼[d]} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ 𝕊[d] := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Homogeneous degree-`0` continuation of `g : S^{d-1} → ℂ` to `ℝ^d`, equal to `0` at `0`. -/
noncomputable def sphereHomogExt {d : ℕ} (g : 𝕊[d] → ℂ) (x : 𝔼[d]) : ℂ :=
  if hx : x = 0 then 0 else g ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere hx⟩

/-- Definitional formula for `sphereHomogExt`. -/
theorem sphereHomogExt_def {d : ℕ} (g : 𝕊[d] → ℂ) (x : 𝔼[d]) :
    sphereHomogExt g x =
      if hx : x = 0 then 0 else g ⟨‖x‖⁻¹ • x, by exact norm_inv_smul_mem_sphere hx⟩ := by rfl

/-- `sphereHomogExt g` vanishes at `0`. -/
@[simp, grind =] theorem sphereHomogExt_zero {d : ℕ} (g : 𝕊[d] → ℂ) : sphereHomogExt g 0 = 0 := by
  simp [sphereHomogExt_def]

/-- Evaluation of `sphereHomogExt` away from `0`. -/
theorem sphereHomogExt_of_ne_zero {d : ℕ} (g : 𝕊[d] → ℂ) {x : 𝔼[d]} (hx : x ≠ 0) :
    sphereHomogExt g x = g ⟨‖x‖⁻¹ • x, by exact norm_inv_smul_mem_sphere hx⟩ := by
  rw [sphereHomogExt_def]; split_ifs with h; · exact absurd h hx
  rfl

/-- `sphereHomogExt g` restricts to `g` on `S^{d-1}`. -/
@[simp, grind =] theorem sphereHomogExt_coe {d : ℕ} (g : 𝕊[d] → ℂ) (θ : 𝕊[d]) :
    sphereHomogExt g θ = g θ := by
  have hnorm : ‖(θ : 𝔼[d])‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  rw [sphereHomogExt_of_ne_zero g (norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero))]
  congr 1; apply Subtype.ext; simp [hnorm]

/-- Positive radial homogeneity of `sphereHomogExt`. -/
theorem sphereHomogExt_smul {d : ℕ} (g : 𝕊[d] → ℂ) {t : ℝ} (ht : 0 < t) (x : 𝔼[d]) :
    sphereHomogExt g (t • x) = sphereHomogExt g x := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rw [sphereHomogExt_of_ne_zero g (smul_ne_zero ht.ne' hx), sphereHomogExt_of_ne_zero g hx]
  congr 1; apply Subtype.ext; simp only
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul]; congr 1; field_simp [ht.ne']

/-- Antipodal equivariance of `sphereHomogExt`. -/
theorem sphereHomogExt_neg {d : ℕ} (g : 𝕊[d] → ℂ) (x : 𝔼[d]) :
    sphereHomogExt g (-x) = sphereHomogExt (fun θ ↦ g (-θ)) x := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rw [sphereHomogExt_of_ne_zero g (neg_ne_zero.mpr hx), sphereHomogExt_of_ne_zero _ hx]
  congr 1; apply Subtype.ext; simp [norm_neg, smul_neg]

/-- Homogeneous bidegree-`(0, 0)` continuation of `g : S^{d-1} → S^{n-1} → ℂ` to `ℝ^d × ℝ^n`. -/
noncomputable def twoSphereHomogExt {d n : ℕ} (g : 𝕊[d] → 𝕊[n] → ℂ) (xy : 𝔼[d] × 𝔼[n]) : ℂ :=
  if h : xy.1 = 0 ∨ xy.2 = 0 then 0
  else g ⟨‖xy.1‖⁻¹ • xy.1, norm_inv_smul_mem_sphere (fun h1 ↦ h (Or.inl h1))⟩
    ⟨‖xy.2‖⁻¹ • xy.2, norm_inv_smul_mem_sphere (fun h2 ↦ h (Or.inr h2))⟩

/-- Definitional formula for `twoSphereHomogExt`. -/
theorem twoSphereHomogExt_def {d n : ℕ} (g : 𝕊[d] → 𝕊[n] → ℂ) (xy : 𝔼[d] × 𝔼[n]) :
    twoSphereHomogExt g xy = if h : xy.1 = 0 ∨ xy.2 = 0 then 0
      else g ⟨‖xy.1‖⁻¹ • xy.1, by exact norm_inv_smul_mem_sphere (fun h1 ↦ h (Or.inl h1))⟩
        ⟨‖xy.2‖⁻¹ • xy.2, by exact norm_inv_smul_mem_sphere (fun h2 ↦ h (Or.inr h2))⟩ := by rfl

/-- Evaluation of `twoSphereHomogExt` when both factors are nonzero. -/
theorem twoSphereHomogExt_of_ne_zero {d n : ℕ} (g : 𝕊[d] → 𝕊[n] → ℂ) {x : 𝔼[d]} {y : 𝔼[n]}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    twoSphereHomogExt g (x, y) = g ⟨‖x‖⁻¹ • x, by exact norm_inv_smul_mem_sphere hx⟩
      ⟨‖y‖⁻¹ • y, by exact norm_inv_smul_mem_sphere hy⟩ := by
  rw [twoSphereHomogExt_def]; split_ifs with h; · exact False.elim (h.elim hx hy)
  rfl

/-- `twoSphereHomogExt g` restricts to `g` on `S^{d-1} × S^{n-1}`. -/
@[simp, grind =] theorem twoSphereHomogExt_coe {d n : ℕ} (g : 𝕊[d] → 𝕊[n] → ℂ)
    (θ : 𝕊[d]) (ω : 𝕊[n]) : twoSphereHomogExt g (θ, ω) = g θ ω := by
  have hθ : ‖(θ : 𝔼[d])‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hω : ‖(ω : 𝔼[n])‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
  rw [twoSphereHomogExt_of_ne_zero g (norm_ne_zero_iff.mp (by rw [hθ]; exact one_ne_zero))
    (norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero))]
  congr 1 <;> apply Subtype.ext <;> simp [hθ, hω]

/-- `twoSphereHomogExt g` vanishes when the first coordinate is zero. -/
@[simp, grind =] theorem twoSphereHomogExt_fst_zero {d n : ℕ} (g : 𝕊[d] → 𝕊[n] → ℂ) (y : 𝔼[n]) :
    twoSphereHomogExt g (0, y) = 0 := by simp [twoSphereHomogExt_def]

/-- `twoSphereHomogExt g` vanishes when the second coordinate is zero. -/
@[simp, grind =] theorem twoSphereHomogExt_snd_zero {d n : ℕ} (g : 𝕊[d] → 𝕊[n] → ℂ) (x : 𝔼[d]) :
    twoSphereHomogExt g (x, 0) = 0 := by simp [twoSphereHomogExt_def]

/-- Separate positive radial homogeneity of `twoSphereHomogExt` in both Euclidean factors. -/
theorem twoSphereHomogExt_smul {d n : ℕ} (g : 𝕊[d] → 𝕊[n] → ℂ) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (x : 𝔼[d]) (y : 𝔼[n]) :
    twoSphereHomogExt g (t₁ • x, t₂ • y) = twoSphereHomogExt g (x, y) := by
  rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rw [twoSphereHomogExt_of_ne_zero g (smul_ne_zero ht₁.ne' hx) (smul_ne_zero ht₂.ne' hy),
    twoSphereHomogExt_of_ne_zero g hx hy]
  congr 1 <;> apply Subtype.ext <;> simp only
  · rw [norm_smul, Real.norm_of_nonneg ht₁.le, mul_inv, smul_smul]; congr 1; field_simp [ht₁.ne']
  · rw [norm_smul, Real.norm_of_nonneg ht₂.le, mul_inv, smul_smul]; congr 1; field_simp [ht₂.ne']

/-- Antipodal equivariance of `twoSphereHomogExt`. -/
theorem twoSphereHomogExt_neg {d n : ℕ} (g : 𝕊[d] → 𝕊[n] → ℂ) (xy : 𝔼[d] × 𝔼[n]) :
    twoSphereHomogExt g (-xy) = twoSphereHomogExt (fun θ ω ↦ g (-θ) (-ω)) xy := by
  rcases xy with ⟨x, y⟩; rcases eq_or_ne x 0 with rfl | hx; · simp
  rcases eq_or_ne y 0 with rfl | hy; · simp
  change twoSphereHomogExt g (-x, -y) = _
  rw [twoSphereHomogExt_of_ne_zero g (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hy),
    twoSphereHomogExt_of_ne_zero _ hx hy]
  congr 1 <;> apply Subtype.ext <;> simp [norm_neg, smul_neg]

/-- Joint parametric homogeneous continuation on `(ℝ^d × ℝ^n) × ℝ`. -/
noncomputable def twoSphereParamExt {d n : ℕ} (f : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (xyp : (𝔼[d] × 𝔼[n]) × ℝ) : ℂ := twoSphereHomogExt (fun θ ω ↦ f θ ω xyp.2) xyp.1

/-- Definitional formula for `twoSphereParamExt`. -/
theorem twoSphereParamExt_def {d n : ℕ} (f : 𝕊[d] → 𝕊[n] → ℝ → ℂ) (xyp : (𝔼[d] × 𝔼[n]) × ℝ) :
    twoSphereParamExt f xyp = twoSphereHomogExt (fun θ ω ↦ f θ ω xyp.2) xyp.1 := by rfl

/-- Evaluation of `twoSphereParamExt` on sphere points. -/
@[simp, grind =] theorem twoSphereParamExt_coe {d n : ℕ} (f : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ) : twoSphereParamExt f ((θ, ω), p) = f θ ω p := by
  simp [twoSphereParamExt_def]

/-- Positive radial scaling invariance of `twoSphereParamExt` in the sphere variables. -/
theorem twoSphereParamExt_smul {d n : ℕ} (f : 𝕊[d] → 𝕊[n] → ℝ → ℂ) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (x : 𝔼[d]) (y : 𝔼[n]) (p : ℝ) :
    twoSphereParamExt f ((t₁ • x, t₂ • y), p) = twoSphereParamExt f ((x, y), p) :=
  twoSphereHomogExt_smul (fun θ ω ↦ f θ ω p) ht₁ ht₂ x y

/-! ### Multi-Index Partial Derivatives and Fréchet Comparison Bounds -/

/-- Multi-index partial derivative `∂^α F` on `ℝ^d` along `EuclideanSpace.single i 1`. -/
noncomputable def euclidPartialDeriv {d : ℕ} (α : Fin d → ℕ) (F : 𝔼[d] → ℂ) : 𝔼[d] → ℂ :=
  (List.finRange d).foldr
    (fun i G ↦ (fun H x ↦ lineDeriv ℝ H x (EuclideanSpace.single i 1))^[α i] G) F

/-- Definitional formula for `euclidPartialDeriv`. -/
theorem euclidPartialDeriv_def {d : ℕ} (α : Fin d → ℕ) (F : 𝔼[d] → ℂ) :
    euclidPartialDeriv α F = (List.finRange d).foldr
      (fun i G ↦ (fun H x ↦ lineDeriv ℝ H x (EuclideanSpace.single i 1))^[α i] G) F := by rfl

/-- Multi-index partial derivative `∂_{x, y}^α F` on `ℝ^d × ℝ^n`. -/
noncomputable def prodEuclidPartialDeriv {d n : ℕ} (α : (Fin d → ℕ) × (Fin n → ℕ))
    (F : 𝔼[d] × 𝔼[n] → ℂ) : 𝔼[d] × 𝔼[n] → ℂ :=
  (List.finRange d).foldr
    (fun i G ↦ (fun H xy ↦ lineDeriv ℝ H xy (EuclideanSpace.single i 1, 0))^[α.1 i] G)
    ((List.finRange n).foldr
      (fun j G ↦ (fun H xy ↦ lineDeriv ℝ H xy (0, EuclideanSpace.single j 1))^[α.2 j] G) F)

/-- Definitional formula for `prodEuclidPartialDeriv`. -/
theorem prodEuclidPartialDeriv_def {d n : ℕ} (α : (Fin d → ℕ) × (Fin n → ℕ))
    (F : 𝔼[d] × 𝔼[n] → ℂ) :
    prodEuclidPartialDeriv α F = (List.finRange d).foldr
      (fun i G ↦ (fun H xy ↦ lineDeriv ℝ H xy (EuclideanSpace.single i 1, 0))^[α.1 i] G)
      ((List.finRange n).foldr
        (fun j G ↦ (fun H xy ↦ lineDeriv ℝ H xy (0, EuclideanSpace.single j 1))^[α.2 j] G) F) := by
  rfl

/-- Multi-index derivative `∂_θ^α g` on `S^{d-1}` via `sphereHomogExt g`. -/
noncomputable def spherePartialDeriv {d : ℕ} (α : Fin d → ℕ) (g : 𝕊[d] → ℂ) (θ : 𝕊[d]) : ℂ :=
  euclidPartialDeriv α (sphereHomogExt g) θ

/-- Definitional formula for `spherePartialDeriv`. -/
theorem spherePartialDeriv_def {d : ℕ} (α : Fin d → ℕ) (g : 𝕊[d] → ℂ) (θ : 𝕊[d]) :
    spherePartialDeriv α g θ = euclidPartialDeriv α (sphereHomogExt g) θ := by rfl

/-- Multi-index derivative `∂_{θ, ω}^α g` on `S^{d-1} × S^{n-1}` via `twoSphereHomogExt g`. -/
noncomputable def twoSpherePartialDeriv {d n : ℕ} (α : (Fin d → ℕ) × (Fin n → ℕ))
    (g : 𝕊[d] → 𝕊[n] → ℂ) (θ : 𝕊[d]) (ω : 𝕊[n]) : ℂ :=
  prodEuclidPartialDeriv α (twoSphereHomogExt g) (θ, ω)

/-- Definitional formula for `twoSpherePartialDeriv`. -/
theorem twoSpherePartialDeriv_def {d n : ℕ} (α : (Fin d → ℕ) × (Fin n → ℕ))
    (g : 𝕊[d] → 𝕊[n] → ℂ) (θ : 𝕊[d]) (ω : 𝕊[n]) :
    twoSpherePartialDeriv α g θ ω = prodEuclidPartialDeriv α (twoSphereHomogExt g) (θ, ω) := by rfl

/-- Total order `|α| = ∑_i α_{1,i} + ∑_j α_{2,j}` of a product multi-index on `ℝ^d × ℝ^n`. -/
def multiIndexOrder {d n : ℕ} (α : (Fin d → ℕ) × (Fin n → ℕ)) : ℕ := (∑ i, α.1 i) + (∑ j, α.2 j)

/-- Definitional formula for `multiIndexOrder`. -/
theorem multiIndexOrder_def {d n : ℕ} (α : (Fin d → ℕ) × (Fin n → ℕ)) :
    multiIndexOrder α = (∑ i, α.1 i) + (∑ j, α.2 j) := by rfl

/-- Order of an explicit pair of multi-indices. -/
@[simp, grind =] theorem multiIndexOrder_mk {d n : ℕ} (α₁ : Fin d → ℕ) (α₂ : Fin n → ℕ) :
    multiIndexOrder (α₁, α₂) = (∑ i, α₁ i) + (∑ j, α₂ j) := by rfl

private lemma foldr_iterate_zero {ι α : Type*} (l : List ι) (step : ι → α → α) (x : α) :
    l.foldr (fun i acc ↦ (step i)^[0] acc) x = x := by
  induction l with | nil => rfl | cons _ _ ih => exact ih

/-- At multi-index `0`, `euclidPartialDeriv` is the identity. -/
@[simp, grind =] theorem euclidPartialDeriv_zero {d : ℕ} (F : 𝔼[d] → ℂ) :
    euclidPartialDeriv 0 F = F := by
  rw [euclidPartialDeriv_def]; simp only [Pi.zero_apply]; exact foldr_iterate_zero _ _ _

/-- At multi-index `(0, 0)`, `prodEuclidPartialDeriv` is the identity. -/
@[simp, grind =] theorem prodEuclidPartialDeriv_zero {d n : ℕ} (F : 𝔼[d] × 𝔼[n] → ℂ) :
    prodEuclidPartialDeriv (0, 0) F = F := by
  rw [prodEuclidPartialDeriv_def]; simp only [Pi.zero_apply]
  rw [foldr_iterate_zero, foldr_iterate_zero]

/-- At multi-index `0`, `spherePartialDeriv` recovers `g`. -/
@[simp, grind =] theorem spherePartialDeriv_zero {d : ℕ} (g : 𝕊[d] → ℂ) :
    spherePartialDeriv 0 g = g := by funext θ; simp [spherePartialDeriv_def]

/-- At multi-index `(0, 0)`, `twoSpherePartialDeriv` recovers `g`. -/
@[simp, grind =] theorem twoSpherePartialDeriv_zero {d n : ℕ} (g : 𝕊[d] → 𝕊[n] → ℂ) :
    twoSpherePartialDeriv (0, 0) g = g := by funext θ ω; simp [twoSpherePartialDeriv_def]

private noncomputable def iterLineDerivList {E : Type*} [AddCommGroup E] [Module ℝ E]
    (vs : List E) (F : E → ℂ) : E → ℂ := vs.foldr (fun v G x ↦ lineDeriv ℝ G x v) F
private lemma iterLineDerivList_append {E : Type*} [AddCommGroup E] [Module ℝ E]
    (vs ws : List E) (F : E → ℂ) :
    iterLineDerivList (vs ++ ws) F = iterLineDerivList vs (iterLineDerivList ws F) :=
  List.foldr_append
private lemma iterLineDerivList_replicate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (v : E) (F : E → ℂ) :
    iterLineDerivList (List.replicate k v) F = (fun H x ↦ lineDeriv ℝ H x v)^[k] F := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, iterLineDerivList, List.foldr_cons, ← iterLineDerivList, ih,
      Function.iterate_succ_apply']
private lemma iterLineDerivList_flatMap_replicate {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    (l : List ι) (m : ι → ℕ) (dir : ι → E) (F : E → ℂ) :
    iterLineDerivList (l.flatMap fun i ↦ List.replicate (m i) (dir i)) F =
      l.foldr (fun i G ↦ (fun H x ↦ lineDeriv ℝ H x (dir i))^[m i] G) F := by
  induction l with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, iterLineDerivList_append, ih, List.foldr_cons,
      iterLineDerivList_replicate]
private noncomputable def euclidDirList {d : ℕ} (α : Fin d → ℕ) : List 𝔼[d] :=
  ((List.finRange d).flatMap fun i ↦ List.replicate (α i) i).map (EuclideanSpace.single · 1)
private lemma length_euclidDirList {d : ℕ} (α : Fin d → ℕ) :
    (euclidDirList α).length = ∑ i : Fin d, α i := by
  rw [euclidDirList, List.length_map, List.length_flatMap,
    List.map_congr_left (fun i _ ↦ List.length_replicate), ← Fin.sum_univ_def]
private lemma euclidPartialDeriv_eq_iterLineDerivList {d : ℕ} (α : Fin d → ℕ) (F : 𝔼[d] → ℂ) :
    euclidPartialDeriv α F = iterLineDerivList (euclidDirList α) F := by
  have hmap : euclidDirList α =
      (List.finRange d).flatMap (fun i ↦ List.replicate (α i) (EuclideanSpace.single i 1)) := by
    simp [euclidDirList, List.map_flatMap]
  rw [hmap, iterLineDerivList_flatMap_replicate, euclidPartialDeriv_def]
private noncomputable def prodBasisDir {d n : ℕ} : Fin d ⊕ Fin n → 𝔼[d] × 𝔼[n]
  | Sum.inl i => (EuclideanSpace.single i 1, 0)
  | Sum.inr j => (0, EuclideanSpace.single j 1)
private lemma norm_prodBasisDir {d n : ℕ} (s : Fin d ⊕ Fin n) : ‖prodBasisDir s‖ = 1 := by
  cases s <;> simp [prodBasisDir, Prod.norm_def, PiLp.norm_single]
private noncomputable def prodDirList {d n : ℕ} (α : (Fin d → ℕ) × (Fin n → ℕ)) :
    List (𝔼[d] × 𝔼[n]) :=
  (((List.finRange d).flatMap fun i ↦ List.replicate (α.1 i) (Sum.inl i)) ++
    ((List.finRange n).flatMap fun j ↦ List.replicate (α.2 j) (Sum.inr j))).map prodBasisDir
private lemma length_prodDirList {d n : ℕ} (α : (Fin d → ℕ) × (Fin n → ℕ)) :
    (prodDirList α).length = multiIndexOrder α := by
  rw [prodDirList, List.length_map, List.length_append, List.length_flatMap, List.length_flatMap,
    multiIndexOrder_def]
  congr 1 <;> simp [← Fin.sum_univ_def]
private lemma prodEuclidPartialDeriv_eq_iterLineDerivList {d n : ℕ}
    (α : (Fin d → ℕ) × (Fin n → ℕ)) (F : 𝔼[d] × 𝔼[n] → ℂ) :
    prodEuclidPartialDeriv α F = iterLineDerivList (prodDirList α) F := by
  have hmap : prodDirList α =
      ((List.finRange d).flatMap fun i ↦
        List.replicate (α.1 i) (EuclideanSpace.single i 1, (0 : 𝔼[n]))) ++
      ((List.finRange n).flatMap fun j ↦
        List.replicate (α.2 j) ((0 : 𝔼[d]), EuclideanSpace.single j 1)) := by
    simp [prodDirList, List.map_append, List.map_flatMap, prodBasisDir]
  rw [hmap, iterLineDerivList_append, iterLineDerivList_flatMap_replicate,
    iterLineDerivList_flatMap_replicate, prodEuclidPartialDeriv_def]

private lemma iterLineDerivList_eqOn_iteratedFDerivAlong {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    {F : E → ℂ} (hF : ContDiffOn ℝ ∞ F U) (vs : List E) :
    EqOn (iterLineDerivList vs F) (TauCeti.iteratedFDerivAlong ℝ vs F) U ∧
      ContDiffOn ℝ ∞ (iterLineDerivList vs F) U := by
  induction vs with
  | nil =>
    refine ⟨fun x _ ↦ ?_, hF⟩
    rw [iterLineDerivList, List.foldr_nil, TauCeti.iteratedFDerivAlong_nil]
  | cons v vs ih =>
    obtain ⟨heq, _⟩ := ih
    have hlen_le : ∞ + (vs.length : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have hlen_lt : (vs.length : WithTop ℕ∞) < ∞ := by exact_mod_cast ENat.natCast_lt_top vs.length
    have hfderiv : ContDiffOn ℝ ∞ (fun x ↦ fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs F) x v) U :=
      ((hF.iteratedFDerivAlong hU vs hlen_le).fderiv_of_isOpen hU le_rfl).clm_apply
        contDiffOn_const
    have hstep : EqOn (iterLineDerivList (v :: vs) F)
        (TauCeti.iteratedFDerivAlong ℝ (v :: vs) F) U := by
      intro x hx
      have hev : iterLineDerivList vs F =ᶠ[𝓝 x] TauCeti.iteratedFDerivAlong ℝ vs F :=
        Filter.eventuallyEq_of_mem (hU.mem_nhds hx) heq
      have hdiff := (hF.differentiableOn_iteratedFDerivAlong hU vs hlen_lt).differentiableAt
        (hU.mem_nhds hx)
      rw [iterLineDerivList, List.foldr_cons, ← iterLineDerivList,
        TauCeti.iteratedFDerivAlong_cons_apply, hev.lineDeriv_eq, hdiff.lineDeriv_eq_fderiv]
    exact ⟨hstep, hfderiv.congr fun x hx ↦
      (hstep hx).trans (TauCeti.iteratedFDerivAlong_cons_apply v vs F x)⟩

private lemma exists_contDiff_eventuallyEq_of_isOpen {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {F : E → ℂ} (hF : ContDiffOn ℝ ∞ F U) {x : E} (hx : x ∈ U) :
    ∃ G : E → ℂ, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 x] F := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx
  let χ : ContDiffBump x := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hrOut : χ.rOut = r / 2 := rfl
  refine ⟨fun y ↦ χ y • F y, contDiff_iff_contDiffAt.mpr fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ U
    · exact χ.contDiffAt.smul (hF.contDiffAt (hU.mem_nhds hy))
    · have hy_out : y ∉ tsupport χ := by
        rw [χ.tsupport_eq, hrOut]
        exact fun hmem ↦ hy (hrU (Metric.closedBall_subset_ball (by linarith) hmem))
      have hev0 : (fun z ↦ χ z • F z) =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy_out] with z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  · filter_upwards [χ.eventuallyEq_one] with y hy; simp [hy]

private lemma iterLineDerivList_eq_iteratedFDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {F : E → ℂ} (hF : ContDiffOn ℝ ∞ F U)
    {x : E} (hx : x ∈ U) (vs : List E) :
    iterLineDerivList vs F x =
      iteratedFDeriv ℝ vs.length F x (fun k : Fin vs.length ↦ vs.get k) := by
  obtain ⟨G, hG, hev⟩ := exists_contDiff_eventuallyEq_of_isOpen hU hF hx
  rw [(iterLineDerivList_eqOn_iteratedFDerivAlong hU hF vs).1 hx,
    ← (hev.iteratedFDerivAlong (𝕜 := ℝ) vs).eq_of_nhds,
    ← (hev.iteratedFDeriv ℝ vs.length).eq_of_nhds]
  simpa [List.ofFn_get] using TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
    (hG.of_le (by exact_mod_cast le_top)) (fun k : Fin vs.length ↦ vs.get k) x

private lemma norm_iteratedFDeriv_cast {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m₁ m₂ : ℕ} (hm : m₁ = m₂) (F : E → ℂ) (x : E) :
    ‖iteratedFDeriv ℝ m₁ F x‖ = ‖iteratedFDeriv ℝ m₂ F x‖ := by subst hm; rfl

/-- Smoothness preservation of `euclidPartialDeriv` on open subsets of `ℝ^d`. -/
theorem ContDiffOn.euclidPartialDeriv {d : ℕ} {U : Set 𝔼[d]} (hU : IsOpen U)
    {F : 𝔼[d] → ℂ} (hF : ContDiffOn ℝ ∞ F U) (α : Fin d → ℕ) :
    ContDiffOn ℝ ∞ (euclidPartialDeriv α F) U := by
  rw [euclidPartialDeriv_eq_iterLineDerivList]
  exact (iterLineDerivList_eqOn_iteratedFDerivAlong hU hF _).2

/-- Smoothness preservation of `prodEuclidPartialDeriv` on open subsets of `ℝ^d × ℝ^n`. -/
theorem ContDiffOn.prodEuclidPartialDeriv {d n : ℕ} {U : Set (𝔼[d] × 𝔼[n])} (hU : IsOpen U)
    {F : 𝔼[d] × 𝔼[n] → ℂ} (hF : ContDiffOn ℝ ∞ F U) (α : (Fin d → ℕ) × (Fin n → ℕ)) :
    ContDiffOn ℝ ∞ (prodEuclidPartialDeriv α F) U := by
  rw [prodEuclidPartialDeriv_eq_iterLineDerivList]
  exact (iterLineDerivList_eqOn_iteratedFDerivAlong hU hF _).2

/-- Forward Fréchet bound on `ℝ^d`: `‖euclidPartialDeriv α F x‖ ≤ ‖iteratedFDeriv ℝ (∑ α) F x‖`. -/
theorem norm_euclidPartialDeriv_le_iteratedFDeriv {d : ℕ} {U : Set 𝔼[d]} (hU : IsOpen U)
    {F : 𝔼[d] → ℂ} (hF : ContDiffOn ℝ ∞ F U) (α : Fin d → ℕ) {x : 𝔼[d]} (hx : x ∈ U) :
    ‖euclidPartialDeriv α F x‖ ≤ ‖iteratedFDeriv ℝ (∑ i, α i) F x‖ := by
  rw [euclidPartialDeriv_eq_iterLineDerivList, iterLineDerivList_eq_iteratedFDeriv hU hF hx]
  refine ((iteratedFDeriv ℝ _ F x).le_opNorm _).trans ?_
  have hprod : ((euclidDirList α).map norm).prod = 1 := List.prod_eq_one fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨v, hv, rfl⟩; rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
    simp [PiLp.norm_single]
  simp [hprod, norm_iteratedFDeriv_cast (length_euclidDirList α)]

/-- Forward Fréchet bound `‖prodEuclidPartialDeriv α F xy‖ ≤ ‖iteratedFDeriv ℝ |α| F xy‖`. -/
theorem norm_prodEuclidPartialDeriv_le_iteratedFDeriv {d n : ℕ} {U : Set (𝔼[d] × 𝔼[n])}
    (hU : IsOpen U) {F : 𝔼[d] × 𝔼[n] → ℂ} (hF : ContDiffOn ℝ ∞ F U)
    (α : (Fin d → ℕ) × (Fin n → ℕ)) {xy : 𝔼[d] × 𝔼[n]} (hxy : xy ∈ U) :
    ‖prodEuclidPartialDeriv α F xy‖ ≤ ‖iteratedFDeriv ℝ (multiIndexOrder α) F xy‖ := by
  rw [prodEuclidPartialDeriv_eq_iterLineDerivList, iterLineDerivList_eq_iteratedFDeriv hU hF hxy]
  refine ((iteratedFDeriv ℝ _ F xy).le_opNorm _).trans ?_
  have hprod : ((prodDirList α).map norm).prod = 1 := List.prod_eq_one fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨v, hv, rfl⟩; rcases List.mem_map.mp hv with ⟨s, _, rfl⟩
    exact norm_prodBasisDir s
  simp [hprod, norm_iteratedFDeriv_cast (length_prodDirList α)]

/-- Finset of all multi-indices `α : Fin d → ℕ` of exact total order `∑ i, α i = m`. -/
def euclidMultiIndices (d m : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (m + 1)).filter (fun α ↦ ∑ i, α i = m)

/-- Membership in `euclidMultiIndices d m` holds if and only if `∑ i, α i = m`. -/
@[simp, grind =] theorem mem_euclidMultiIndices {d m : ℕ} {α : Fin d → ℕ} :
    α ∈ euclidMultiIndices d m ↔ ∑ i, α i = m := by
  rw [euclidMultiIndices, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr ?_, hsum⟩⟩
  have := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega

/-- Cardinality upper bound `#(euclidMultiIndices d m) ≤ (m + 1) ^ d`. -/
theorem card_euclidMultiIndices_le (d m : ℕ) : (euclidMultiIndices d m).card ≤ (m + 1) ^ d :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- Finset of all product multi-indices `α : (Fin d → ℕ) × (Fin n → ℕ)` of total order `m`. -/
def prodMultiIndices (d n m : ℕ) : Finset ((Fin d → ℕ) × (Fin n → ℕ)) :=
  ((Fintype.piFinset fun _ : Fin d ↦ Finset.range (m + 1)) ×ˢ
    (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1))).filter (fun α ↦ multiIndexOrder α = m)

/-- Membership in `prodMultiIndices d n m` holds if and only if `multiIndexOrder α = m`. -/
@[simp, grind =] theorem mem_prodMultiIndices {d n m : ℕ} {α : (Fin d → ℕ) × (Fin n → ℕ)} :
    α ∈ prodMultiIndices d n m ↔ multiIndexOrder α = m := by
  rw [prodMultiIndices, Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hsum⟩⟩ <;>
    (refine Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr ?_;
      rw [multiIndexOrder_def] at hsum)
  · have := Finset.single_le_sum (f := α.1) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k); omega
  · have := Finset.single_le_sum (f := α.2) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k); omega

/-- Cardinality upper bound `#(prodMultiIndices d n m) ≤ (m + 1) ^ (d + n)`. -/
theorem card_prodMultiIndices_le (d n m : ℕ) : (prodMultiIndices d n m).card ≤ (m + 1) ^ (d + n) :=
  (Finset.card_filter_le _ _).trans (by simp [pow_add])

private lemma count_nodup_flatMap_replicate {ι : Type*} [BEq ι] [LawfulBEq ι]
    {l : List ι} (hl : l.Nodup) (α : ι → ℕ) {j : ι} (hj : j ∈ l) :
    (l.flatMap fun i ↦ List.replicate (α i) i).count j = α j := by
  induction l with
  | nil => cases hj
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.count_append, List.count_replicate]
    rcases List.mem_cons.mp hj with rfl | hjl
    · have h0 : (l.flatMap fun i ↦ List.replicate (α i) i).count j = 0 := by
        rw [List.count_eq_zero, List.mem_flatMap]
        rintro ⟨i, hil, hji⟩; exact hl.1 ((List.mem_replicate.mp hji).2 ▸ hil)
      simp [h0]
    · have hne : a ≠ j := fun h ↦ hl.1 (h ▸ hjl)
      simp [beq_iff_eq, hne, ih hl.2 hjl]
private lemma perm_ofFn_euclid {d m : ℕ} (r : Fin m → Fin d) :
    let α : Fin d → ℕ := fun i ↦ (List.ofFn r).count i
    (List.ofFn r).Perm ((List.finRange d).flatMap fun i ↦ List.replicate (α i) i) := by
  intro α; rw [List.perm_iff_count]
  exact fun j ↦ (count_nodup_flatMap_replicate (List.nodup_finRange d) α (List.mem_finRange j)).symm

/-- Reverse Fréchet bound on `ℝ^d`: on an open set where `F` is smooth,
`‖iteratedFDeriv ℝ m F x‖ ≤ d^m ∑_{|α|=m} ‖euclidPartialDeriv α F x‖`. -/
theorem norm_iteratedFDeriv_le_sum_euclidPartialDeriv {d : ℕ} {U : Set 𝔼[d]} (hU : IsOpen U)
    {F : 𝔼[d] → ℂ} (hF : ContDiffOn ℝ ∞ F U) (m : ℕ) {x : 𝔼[d]} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ m F x‖ ≤
      (d ^ m : ℝ) * ∑ α ∈ euclidMultiIndices d m, ‖euclidPartialDeriv α F x‖ := by
  obtain ⟨G, hG, hev⟩ := exists_contDiff_eventuallyEq_of_isOpen hU hF hx
  rw [← (hev.iteratedFDeriv ℝ m).eq_of_nhds]
  refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv
    (hG.of_le (by exact_mod_cast le_top)) x).trans ?_
  have hterm : ∀ r : Fin m → Fin d, ‖TauCeti.coordinateDeriv (List.ofFn r) G x‖ ≤
      ∑ α ∈ euclidMultiIndices d m, ‖euclidPartialDeriv α F x‖ := fun r ↦ by
    let α : Fin d → ℕ := fun i ↦ (List.ofFn r).count i
    have hperm : ((List.ofFn r).map (EuclideanSpace.single · (1 : ℝ))).Perm (euclidDirList α) :=
      (perm_ofFn_euclid r).map _
    have hlen : ∑ i, α i = m := by
      have := hperm.length_eq.symm
      rwa [List.length_map, List.length_ofFn, length_euclidDirList] at this
    have heq : TauCeti.coordinateDeriv (List.ofFn r) G x = euclidPartialDeriv α F x := by
      rw [TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
        hperm.iteratedFDerivAlong_eq hG (by exact_mod_cast le_top),
        (hev.iteratedFDerivAlong (𝕜 := ℝ) (euclidDirList α)).eq_of_nhds,
        ← (iterLineDerivList_eqOn_iteratedFDerivAlong hU hF (euclidDirList α)).1 hx,
        ← euclidPartialDeriv_eq_iterLineDerivList]
    rw [heq]
    exact Finset.single_le_sum (f := fun β ↦ ‖euclidPartialDeriv β F x‖)
      (fun _ _ ↦ norm_nonneg _) (mem_euclidMultiIndices.mpr hlen)
  refine (Finset.sum_le_sum fun r _ ↦ hterm r).trans ?_
  simp [nsmul_eq_mul]

private lemma norm_le_sum_prodBasisDir {d n m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ 𝔼[d] × 𝔼[n]) ℂ) :
    ‖M‖ ≤ ∑ r : Fin m → Fin d ⊕ Fin n, ‖M (fun k ↦ prodBasisDir (r k))‖ := by
  classical
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  let coeff : 𝔼[d] × 𝔼[n] → Fin d ⊕ Fin n → ℝ
    | (x, _), Sum.inl i => x i
    | (_, y), Sum.inr j => y j
  have hv : v = fun k ↦ ∑ s : Fin d ⊕ Fin n, coeff (v k) s • prodBasisDir s := by
    funext k; rcases v k with ⟨x, y⟩
    have hx : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x).symm
    have hy : y = ∑ j : Fin n, y j • EuclideanSpace.single j (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr y).symm
    rw [Fintype.sum_sum_type]; ext1
    · simpa [Prod.fst_sum, coeff, prodBasisDir] using hx
    · simpa [Prod.snd_sum, coeff, prodBasisDir] using hy
  have hcoeff : ∀ (w : 𝔼[d] × 𝔼[n]) (s : Fin d ⊕ Fin n), ‖coeff w s‖ ≤ ‖w‖ := by
    rintro ⟨x, y⟩ (i | j)
    · exact (PiLp.norm_apply_le x i).trans (norm_fst_le (x, y))
    · exact (PiLp.norm_apply_le y j).trans (norm_snd_le (x, y))
  conv_lhs => rw [hv]
  rw [M.map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [M.map_smul_univ, norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]; gcongr with k; exact hcoeff (v k) (r k)
private lemma perm_ofFn_prod {d n m : ℕ} (r : Fin m → Fin d ⊕ Fin n) :
    let α : (Fin d → ℕ) × (Fin n → ℕ) :=
      (fun i ↦ (List.ofFn r).count (Sum.inl i : Fin d ⊕ Fin n),
        fun j ↦ (List.ofFn r).count (Sum.inr j : Fin d ⊕ Fin n))
    ((List.ofFn r).map prodBasisDir).Perm (prodDirList α) := by
  intro α
  let lsum : List (Fin d ⊕ Fin n) := (List.finRange d).map Sum.inl ++ (List.finRange n).map Sum.inr
  have hnodup : lsum.Nodup := List.Nodup.append
    ((List.nodup_finRange d).map Sum.inl_injective)
    ((List.nodup_finRange n).map Sum.inr_injective) (by simp [List.disjoint_left])
  have hflat :
      ((List.finRange d).flatMap fun i ↦ List.replicate (α.1 i) (Sum.inl i : Fin d ⊕ Fin n)) ++
        ((List.finRange n).flatMap fun j ↦ List.replicate (α.2 j) (Sum.inr j : Fin d ⊕ Fin n)) =
      lsum.flatMap (fun s ↦ List.replicate ((List.ofFn r).count s) s) := by
    simp [lsum, List.flatMap_append, List.flatMap_map, α]
  refine List.Perm.map prodBasisDir ?_
  rw [hflat, List.perm_iff_count]
  intro s
  have hs : s ∈ lsum := by cases s <;> simp [lsum, List.mem_finRange]
  exact (count_nodup_flatMap_replicate hnodup (fun t ↦ (List.ofFn r).count t) hs).symm

/-- Reverse Fréchet bound on `ℝ^d × ℝ^n`: on an open set where `F` is smooth,
`‖iteratedFDeriv ℝ m F xy‖ ≤ (d + n)^m ∑_{|α|=m} ‖prodEuclidPartialDeriv α F xy‖`. -/
theorem norm_iteratedFDeriv_le_sum_prodEuclidPartialDeriv {d n : ℕ}
    {U : Set (𝔼[d] × 𝔼[n])} (hU : IsOpen U) {F : 𝔼[d] × 𝔼[n] → ℂ} (hF : ContDiffOn ℝ ∞ F U)
    (m : ℕ) {xy : 𝔼[d] × 𝔼[n]} (hxy : xy ∈ U) :
    ‖iteratedFDeriv ℝ m F xy‖ ≤
      ((d + n) ^ m : ℝ) * ∑ α ∈ prodMultiIndices d n m, ‖prodEuclidPartialDeriv α F xy‖ := by
  obtain ⟨G, hG, hev⟩ := exists_contDiff_eventuallyEq_of_isOpen hU hF hxy
  rw [← (hev.iteratedFDeriv ℝ m).eq_of_nhds]
  refine (norm_le_sum_prodBasisDir (iteratedFDeriv ℝ m G xy)).trans ?_
  have hterm : ∀ r : Fin m → Fin d ⊕ Fin n,
      ‖iteratedFDeriv ℝ m G xy (fun k ↦ prodBasisDir (r k))‖ ≤
        ∑ α ∈ prodMultiIndices d n m, ‖prodEuclidPartialDeriv α F xy‖ := fun r ↦ by
    let α : (Fin d → ℕ) × (Fin n → ℕ) :=
      (fun i ↦ (List.ofFn r).count (Sum.inl i : Fin d ⊕ Fin n),
        fun j ↦ (List.ofFn r).count (Sum.inr j : Fin d ⊕ Fin n))
    have hperm := perm_ofFn_prod r
    have hlen : multiIndexOrder α = m := by
      have := hperm.length_eq.symm
      rwa [List.length_map, List.length_ofFn, length_prodDirList] at this
    have heq : iteratedFDeriv ℝ m G xy (fun k ↦ prodBasisDir (r k)) =
        prodEuclidPartialDeriv α F xy := by
      rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
          (hG.of_le (by exact_mod_cast le_top)),
        show List.ofFn (fun k ↦ prodBasisDir (r k)) = (List.ofFn r).map prodBasisDir by
          rw [List.map_ofFn]; rfl,
        hperm.iteratedFDerivAlong_eq hG (by exact_mod_cast le_top),
        (hev.iteratedFDerivAlong (𝕜 := ℝ) (prodDirList α)).eq_of_nhds,
        ← (iterLineDerivList_eqOn_iteratedFDerivAlong hU hF (prodDirList α)).1 hxy,
        ← prodEuclidPartialDeriv_eq_iterLineDerivList]
    rw [heq]
    exact Finset.single_le_sum (f := fun β ↦ ‖prodEuclidPartialDeriv β F xy‖)
      (fun _ _ ↦ norm_nonneg _) (mem_prodMultiIndices.mpr hlen)
  refine (Finset.sum_le_sum fun r _ ↦ hterm r).trans ?_
  simp [nsmul_eq_mul]

/-! #### Homogeneous Scaling Bounds for Sphere Continuations -/

private lemma norm_iteratedFDeriv_of_comp_cle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℂ) (e : E ≃L[ℝ] E) (hcomp : F = F ∘ e) {c : ℝ}
    (he : ‖(e : E →L[ℝ] E)‖ ≤ c) (m : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ m F z‖ ≤ ‖iteratedFDeriv ℝ m F (e z)‖ * c ^ m := by
  have h := e.iteratedFDerivWithin_comp_right F uniqueDiffOn_univ (x := z) (mem_univ z) m
  rw [Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, ← hcomp] at h
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  gcongr; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) he m

/-- Explicit dimensional scaling constant `d^m (m + 1)^d r₀^{-m}` for `sphereHomogExt`. -/
noncomputable def sphereHomogBoundConst (d m : ℕ) (r₀ : ℝ) : ℝ :=
  ((d ^ m * (m + 1) ^ d : ℕ) : ℝ) * (r₀⁻¹) ^ m

/-- Nonnegativity of `sphereHomogBoundConst` for `0 ≤ r₀`. -/
theorem sphereHomogBoundConst_nonneg (d m : ℕ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    0 ≤ sphereHomogBoundConst d m r₀ :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr hr₀) m)

/-- Homogeneous scaling bound on `ℝ^d` for `sphereHomogExt g` on `{r₀ ≤ ‖x‖}`. -/
theorem norm_iteratedFDeriv_sphereHomogExt_le {d M m : ℕ} {g : 𝕊[d] → ℂ}
    (hg : ContDiffOn ℝ ∞ (sphereHomogExt g) ({0}ᶜ))
    {B : ℝ} (hB : ∀ α : Fin d → ℕ, ∑ i, α i ≤ M → ∀ θ : 𝕊[d], ‖spherePartialDeriv α g θ‖ ≤ B)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {x : 𝔼[d]} (hx : r₀ ≤ ‖x‖) (hm : m ≤ M) :
    ‖iteratedFDeriv ℝ m (sphereHomogExt g) x‖ ≤ sphereHomogBoundConst d m r₀ * B := by
  have hxpos : 0 < ‖x‖ := hr₀.trans_le hx
  let θ : 𝕊[d] := ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere (norm_ne_zero_iff.mp hxpos.ne')⟩
  let e : 𝔼[d] ≃L[ℝ] 𝔼[d] :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 ‖x‖⁻¹ (inv_ne_zero hxpos.ne'))
  have hcomp : sphereHomogExt g = (sphereHomogExt g) ∘ e :=
    funext fun z ↦ (sphereHomogExt_smul g (inv_pos.mpr hxpos) z).symm
  have he_norm : ‖(e : 𝔼[d] →L[ℝ] 𝔼[d])‖ ≤ r₀⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr₀.le) fun v ↦ ?_
    change ‖‖x‖⁻¹ • v‖ ≤ r₀⁻¹ * ‖v‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hr₀ hx) (norm_nonneg v)
  have hθmem : (θ : 𝔼[d]) ∈ ({0} : Set 𝔼[d])ᶜ :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp θ.2]; exact one_ne_zero)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp) θ)
  have hsum : ∑ α ∈ euclidMultiIndices d m, ‖spherePartialDeriv α g θ‖ ≤ ((m + 1) ^ d : ℝ) * B := by
    refine (Finset.sum_le_sum fun α hα ↦
      hB α ((mem_euclidMultiIndices.mp hα).le.trans hm) θ).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_euclidMultiIndices_le d m) hB0
  refine (norm_iteratedFDeriv_of_comp_cle _ e hcomp he_norm m x).trans ?_
  change ‖iteratedFDeriv ℝ m (sphereHomogExt g) (θ : 𝔼[d])‖ * (r₀⁻¹) ^ m ≤ _
  calc
    ‖iteratedFDeriv ℝ m (sphereHomogExt g) (θ : 𝔼[d])‖ * (r₀⁻¹) ^ m
      ≤ ((d ^ m : ℝ) * (((m + 1) ^ d : ℝ) * B)) * (r₀⁻¹) ^ m := by
          gcongr
          exact (norm_iteratedFDeriv_le_sum_euclidPartialDeriv
            isOpen_compl_singleton hg m hθmem).trans
            (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = sphereHomogBoundConst d m r₀ * B := by rw [sphereHomogBoundConst]; push_cast; ring

/-- Explicit dimensional scaling constant `(d + n)^m (m + 1)^{d + n} r₀^{-m}`. -/
noncomputable def twoSphereHomogBoundConst (d n m : ℕ) (r₀ : ℝ) : ℝ :=
  (((d + n) ^ m * (m + 1) ^ (d + n) : ℕ) : ℝ) * (r₀⁻¹) ^ m

/-- Nonnegativity of `twoSphereHomogBoundConst` for `0 ≤ r₀`. -/
theorem twoSphereHomogBoundConst_nonneg (d n m : ℕ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    0 ≤ twoSphereHomogBoundConst d n m r₀ :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.mpr hr₀) m)

/-- Homogeneous scaling bound on `ℝ^d × ℝ^n` for `twoSphereHomogExt g` on `{r₀ ≤ ‖x‖, r₀ ≤ ‖y‖}`. -/
theorem norm_iteratedFDeriv_twoSphereHomogExt_le {d n M m : ℕ} {g : 𝕊[d] → 𝕊[n] → ℂ}
    (hg : ContDiffOn ℝ ∞ (twoSphereHomogExt g) (({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ))
    {B : ℝ} (hB : ∀ α : (Fin d → ℕ) × (Fin n → ℕ), multiIndexOrder α ≤ M →
      ∀ (θ : 𝕊[d]) (ω : 𝕊[n]), ‖twoSpherePartialDeriv α g θ ω‖ ≤ B)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {x : 𝔼[d]} {y : 𝔼[n]}
    (hx : r₀ ≤ ‖x‖) (hy : r₀ ≤ ‖y‖) (hm : m ≤ M) :
    ‖iteratedFDeriv ℝ m (twoSphereHomogExt g) (x, y)‖ ≤
      twoSphereHomogBoundConst d n m r₀ * B := by
  have hxpos : 0 < ‖x‖ := hr₀.trans_le hx
  have hypos : 0 < ‖y‖ := hr₀.trans_le hy
  let θ : 𝕊[d] := ⟨‖x‖⁻¹ • x, norm_inv_smul_mem_sphere (norm_ne_zero_iff.mp hxpos.ne')⟩
  let ω : 𝕊[n] := ⟨‖y‖⁻¹ • y, norm_inv_smul_mem_sphere (norm_ne_zero_iff.mp hypos.ne')⟩
  let ex : 𝔼[d] ≃L[ℝ] 𝔼[d] :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 ‖x‖⁻¹ (inv_ne_zero hxpos.ne'))
  let ey : 𝔼[n] ≃L[ℝ] 𝔼[n] :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 ‖y‖⁻¹ (inv_ne_zero hypos.ne'))
  let e := ex.prodCongr ey
  have hcomp : twoSphereHomogExt g = (twoSphereHomogExt g) ∘ e := funext fun ⟨x', y'⟩ ↦
    (twoSphereHomogExt_smul g (inv_pos.mpr hxpos) (inv_pos.mpr hypos) x' y').symm
  have he_norm : ‖(e : (𝔼[d] × 𝔼[n]) →L[ℝ] (𝔼[d] × 𝔼[n]))‖ ≤ r₀⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr₀.le) fun ⟨u, v⟩ ↦ ?_
    change max ‖‖x‖⁻¹ • u‖ ‖‖y‖⁻¹ • v‖ ≤ r₀⁻¹ * max ‖u‖ ‖v‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hypos.le)]
    exact max_le
      ((mul_le_mul_of_nonneg_right (inv_anti₀ hr₀ hx) (norm_nonneg u)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (inv_nonneg.mpr hr₀.le)))
      ((mul_le_mul_of_nonneg_right (inv_anti₀ hr₀ hy) (norm_nonneg v)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (inv_nonneg.mpr hr₀.le)))
  have hθωmem : ((θ : 𝔼[d]), (ω : 𝔼[n])) ∈ ({0} : Set 𝔼[d])ᶜ ×ˢ ({0} : Set 𝔼[n])ᶜ :=
    ⟨norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp θ.2]; exact one_ne_zero),
      norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp ω.2]; exact one_ne_zero)⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (0, 0) (by simp) θ ω)
  have hsum : ∑ α ∈ prodMultiIndices d n m, ‖twoSpherePartialDeriv α g θ ω‖ ≤
      ((m + 1) ^ (d + n) : ℝ) * B := by
    refine (Finset.sum_le_sum fun α hα ↦
      hB α ((mem_prodMultiIndices.mp hα).le.trans hm) θ ω).trans ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_prodMultiIndices_le d n m) hB0
  refine (norm_iteratedFDeriv_of_comp_cle _ e hcomp he_norm m (x, y)).trans ?_
  change ‖iteratedFDeriv ℝ m (twoSphereHomogExt g) ((θ : 𝔼[d]), (ω : 𝔼[n]))‖ * (r₀⁻¹) ^ m ≤ _
  calc
    ‖iteratedFDeriv ℝ m (twoSphereHomogExt g) ((θ : 𝔼[d]), (ω : 𝔼[n]))‖ * (r₀⁻¹) ^ m
      ≤ (((d + n) ^ m : ℝ) * (((m + 1) ^ (d + n) : ℝ) * B)) * (r₀⁻¹) ^ m := by
          gcongr
          exact (norm_iteratedFDeriv_le_sum_prodEuclidPartialDeriv
            (isOpen_compl_singleton.prod isOpen_compl_singleton) hg m hθωmem).trans
            (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = twoSphereHomogBoundConst d n m r₀ * B := by rw [twoSphereHomogBoundConst]; push_cast; ring

/-! ### 1D Fourier Transform, Regular Distributional Inverse, and Hilbert Iterates -/

/-- One-dimensional Fourier transform `v̂(ξ) = ∫_{ℝ} e^{-i x ξ} v(x) dx`. -/
noncomputable def fourierLine (v : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * v x

/-- Definitional formula for `fourierLine`. -/
theorem fourierLine_def (v : ℝ → ℂ) (ξ : ℝ) :
    fourierLine v ξ = ∫ x : ℝ, Complex.exp (-Complex.I * (x : ℂ) * (ξ : ℂ)) * v x := by rfl

/-- One-dimensional inverse Fourier transform `v̌(r) = (2π)⁻¹ ∫_{ℝ} e^{i p r} v(p) dp`. -/
noncomputable def invFourierLine (v : ℝ → ℂ) (r : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * v p

/-- Definitional formula for `invFourierLine`. -/
theorem invFourierLine_def (v : ℝ → ℂ) (r : ℝ) : invFourierLine v r =
    (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * v p := by rfl

/-- Bridge from `fourierLine` to Mathlib's `𝓕`: `fourierLine v ξ = 𝓕 v (ξ / (2π))`. -/
theorem fourierLine_eq_fourier (v : ℝ → ℂ) (ξ : ℝ) :
    fourierLine v ξ = 𝓕 v (ξ / (2 * Real.pi)) := by
  rw [fourierLine_def, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul]; congr 2
  have hreal : -2 * Real.pi * x * (ξ / (2 * Real.pi)) = -(x * ξ) := by
    field_simp [Real.two_pi_pos.ne']
  rw [hreal]; push_cast; ring

/-- Bridge from `invFourierLine` to Mathlib's `𝓕⁻`. -/
theorem invFourierLine_eq_fourierInv (v : ℝ → ℂ) (r : ℝ) :
    invFourierLine v r = (2 * Real.pi : ℂ)⁻¹ * 𝓕⁻ v (r / (2 * Real.pi)) := by
  rw [invFourierLine_def, Real.fourierInv_eq']; congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only; rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]; congr 2
  have hreal : 2 * Real.pi * ((r / (2 * Real.pi)) * p) = p * r := by
    field_simp [Real.two_pi_pos.ne']
  rw [hreal]; push_cast; ring

/-- Unconditional composition bridge `invFourierLine (fourierLine v) = 𝓕⁻ (𝓕 v)`. -/
theorem invFourierLine_fourierLine_eq_fourierInv_fourier (v : ℝ → ℂ) (r : ℝ) :
    invFourierLine (fourierLine v) r = 𝓕⁻ (𝓕 v) r := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
  let G : ℝ → ℂ := fun w ↦ Complex.exp (↑(2 * Real.pi * ⟪w, r⟫_ℝ) * Complex.I) • 𝓕 v w
  rw [invFourierLine_def, Real.fourierInv_eq']
  have hfun : (fun p : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * (r : ℂ)) * fourierLine v p) =
      fun p : ℝ ↦ G ((2 * Real.pi)⁻¹ * p) := by
    funext p; dsimp only [G]
    rw [fourierLine_eq_fourier, smul_eq_mul, RCLike.inner_apply, conj_trivial, div_eq_inv_mul]
    congr 2; have hreal : 2 * Real.pi * (r * ((2 * Real.pi)⁻¹ * p)) = p * r := by field_simp [hpi]
    rw [hreal]; push_cast; ring
  rw [hfun, Measure.integral_comp_mul_left G (2 * Real.pi)⁻¹, inv_inv, abs_of_pos hpi_pos,
    Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact inv_mul_cancel_left₀ hpiC (∫ y : ℝ, G y)

/-- Unconditional composition bridge `fourierLine (invFourierLine v) = 𝓕 (𝓕⁻ v)`. -/
theorem fourierLine_invFourierLine_eq_fourier_fourierInv (v : ℝ → ℂ) (ξ : ℝ) :
    fourierLine (invFourierLine v) ξ = 𝓕 (𝓕⁻ v) ξ := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := hpi_pos.ne'
  have hpiC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
  let G : ℝ → ℂ := fun w ↦ Complex.exp (↑(-2 * Real.pi * w * ξ) * Complex.I) • 𝓕⁻ v w
  rw [fourierLine_def, Real.fourier_real_eq_integral_exp_smul]
  have hfun : (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ) * (ξ : ℂ)) * invFourierLine v r) =
      fun r : ℝ ↦ (2 * Real.pi : ℂ)⁻¹ * G ((2 * Real.pi)⁻¹ * r) := by
    funext r; dsimp only [G]
    have hreal : -2 * Real.pi * ((2 * Real.pi)⁻¹ * r) * ξ = -(r * ξ) := by field_simp [hpi]
    have hexp : -Complex.I * (r : ℂ) * (ξ : ℂ) =
        ↑(-2 * Real.pi * ((2 * Real.pi)⁻¹ * r) * ξ) * Complex.I := by rw [hreal]; push_cast; ring
    rw [invFourierLine_eq_fourierInv, smul_eq_mul, div_eq_inv_mul, hexp, mul_left_comm]
  rw [hfun, integral_const_mul, Measure.integral_comp_mul_left G (2 * Real.pi)⁻¹, inv_inv,
    abs_of_pos hpi_pos, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  exact inv_mul_cancel_left₀ hpiC (∫ y : ℝ, G y)

private noncomputable def scaleDivTwoPiCLE : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))

/-- `fourierLine` as a continuous linear map on `𝓢(ℝ, ℂ)`. -/
noncomputable def fourierLineSchwartz : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleDivTwoPiCLE ∘L SchwartzMap.fourierTransformCLM ℂ

/-- Pointwise evaluation of `fourierLineSchwartz`. -/
@[simp, grind =] theorem fourierLineSchwartz_apply (φ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    fourierLineSchwartz φ ξ = fourierLine φ ξ := by rw [fourierLine_eq_fourier, div_eq_inv_mul]; rfl

/-- Coercion of `fourierLineSchwartz φ` to `ℝ → ℂ`. -/
theorem coe_fourierLineSchwartz (φ : 𝓢(ℝ, ℂ)) :
    (fourierLineSchwartz φ : ℝ → ℂ) = fourierLine φ := funext (fourierLineSchwartz_apply φ)

/-- `invFourierLine` as a continuous linear map on `𝓢(ℝ, ℂ)`. -/
noncomputable def invFourierLineSchwartz : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (2 * Real.pi : ℂ)⁻¹ • (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ scaleDivTwoPiCLE ∘L
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ℝ)) ∘L
      SchwartzMap.fourierTransformCLM ℂ))

/-- Pointwise evaluation of `invFourierLineSchwartz`. -/
@[simp, grind =] theorem invFourierLineSchwartz_apply (φ : 𝓢(ℝ, ℂ)) (r : ℝ) :
    invFourierLineSchwartz φ r = invFourierLine φ r := by
  rw [invFourierLine_eq_fourierInv, ← SchwartzMap.fourierInv_coe, div_eq_inv_mul]; rfl

/-- Coercion of `invFourierLineSchwartz φ` to `ℝ → ℂ`. -/
theorem coe_invFourierLineSchwartz (φ : 𝓢(ℝ, ℂ)) :
    (invFourierLineSchwartz φ : ℝ → ℂ) = invFourierLine φ := funext (invFourierLineSchwartz_apply φ)

/-- Fourier inversion `fourierLine (invFourierLine φ) = φ` on `𝓢(ℝ, ℂ)`. -/
@[simp, grind =] theorem fourierLine_invFourierLine_schwartz (φ : 𝓢(ℝ, ℂ)) :
    fourierLine (invFourierLine φ) = φ := by
  funext ξ; rw [fourierLine_invFourierLine_eq_fourier_fourierInv,
    φ.continuous.fourier_fourierInv_eq φ.integrable (𝓕 φ).integrable]

/-- Inverse Fourier inversion `invFourierLine (fourierLine φ) = φ` on `𝓢(ℝ, ℂ)`. -/
@[simp, grind =] theorem invFourierLine_fourierLine_schwartz (φ : 𝓢(ℝ, ℂ)) :
    invFourierLine (fourierLine φ) = φ := by
  funext r; rw [invFourierLine_fourierLine_eq_fourierInv_fourier,
    φ.continuous.fourierInv_fourier_eq φ.integrable (𝓕 φ).integrable]

/-- Schwartz isomorphism identity `fourierLineSchwartz (invFourierLineSchwartz φ) = φ`. -/
@[simp, grind =] theorem fourierLineSchwartz_invFourierLineSchwartz (φ : 𝓢(ℝ, ℂ)) :
    fourierLineSchwartz (invFourierLineSchwartz φ) = φ := by
  ext ξ; rw [fourierLineSchwartz_apply, coe_invFourierLineSchwartz,
    fourierLine_invFourierLine_schwartz]

/-- Schwartz isomorphism identity `invFourierLineSchwartz (fourierLineSchwartz φ) = φ`. -/
@[simp, grind =] theorem invFourierLineSchwartz_fourierLineSchwartz (φ : 𝓢(ℝ, ℂ)) :
    invFourierLineSchwartz (fourierLineSchwartz φ) = φ := by
  ext r; rw [invFourierLineSchwartz_apply, coe_fourierLineSchwartz,
    invFourierLine_fourierLine_schwartz]

/-- Continuity of `invFourierLine f` for `f ∈ L¹(ℝ)`. -/
theorem Continuous.invFourierLine_of_integrable {f : ℝ → ℂ} (hf : Integrable f volume) :
    Continuous (invFourierLine f) := by
  have hcont : Continuous (𝓕⁻ f) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf.comp_neg
  rw [funext (invFourierLine_eq_fourierInv f)]
  exact continuous_const.mul (hcont.comp (continuous_id.div_const _))

/-- Uniform `L^∞` bound `‖invFourierLine f r‖ ≤ (2π)⁻¹ ∫ ‖f‖`. -/
theorem norm_invFourierLine_le {f : ℝ → ℂ} (r : ℝ) :
    ‖invFourierLine f r‖ ≤ (2 * Real.pi)⁻¹ * ∫ p : ℝ, ‖f p‖ := by
  have hnorm_pi : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.norm_of_nonneg Real.two_pi_pos.le]
  rw [invFourierLine_def, norm_mul, hnorm_pi]; gcongr
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  have hexp : Complex.I * (p : ℂ) * (r : ℂ) = ((p * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Pointwise `L¹` Fourier inversion at continuity points of `V`. -/
theorem invFourierLine_fourierLine_eq_of_continuousAt {V : ℝ → ℂ}
    (hV : Integrable V volume) (hg : Integrable (fourierLine V) volume) {r : ℝ}
    (hr : ContinuousAt V r) : invFourierLine (fourierLine V) r = V r := by
  have hFV : Integrable (𝓕 V) volume := by
    have hcomp : (fun w : ℝ ↦ fourierLine V (2 * Real.pi * w)) = 𝓕 V := by
      funext w; rw [fourierLine_eq_fourier, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    rw [← hcomp]; exact hg.comp_mul_left' Real.two_pi_pos.ne'
  rw [invFourierLine_fourierLine_eq_fourierInv_fourier]
  exact hV.fourierInv_fourier_eq hFV hr

/-- Distributional characterization of the regular locally integrable inverse Fourier transform. -/
def IsRegularInvFourier (f V : ℝ → ℂ) : Prop :=
  LocallyIntegrable V volume ∧ (∀ φ : 𝓢(ℝ, ℂ), Integrable (fun r : ℝ ↦ V r * φ r) volume) ∧
    ∀ φ : 𝓢(ℝ, ℂ), ∫ r : ℝ, V r * φ r = ∫ p : ℝ, f p * invFourierLine φ p

/-- Unfolding equivalence for `IsRegularInvFourier`. -/
@[simp, grind =] theorem isRegularInvFourier_iff (f V : ℝ → ℂ) :
    IsRegularInvFourier f V ↔ LocallyIntegrable V volume ∧
      (∀ φ : 𝓢(ℝ, ℂ), Integrable (fun r : ℝ ↦ V r * φ r) volume) ∧
      ∀ φ : 𝓢(ℝ, ℂ), ∫ r : ℝ, V r * φ r = ∫ p : ℝ, f p * invFourierLine φ p := by rfl

private lemma integral_oscillatory_swap (sgn : ℝ) {f g : ℝ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ r : ℝ, (∫ p : ℝ, Complex.exp (((sgn * p * r : ℝ) : ℂ) * Complex.I) * f p) * g r) =
      ∫ p : ℝ, f p * ∫ r : ℝ, Complex.exp (((sgn * p * r : ℝ) : ℂ) * Complex.I) * g r := by
  have hint : Integrable (fun rp : ℝ × ℝ ↦
      Complex.exp (((sgn * rp.2 * rp.1 : ℝ) : ℂ) * Complex.I) * f rp.2 * g rp.1)
      (volume.prod volume) := by
    refine (hg.norm.mul_prod hf.norm).mono' ?_ ?_
    · have hc : Continuous (fun rp : ℝ × ℝ ↦
          Complex.exp (((sgn * rp.2 * rp.1 : ℝ) : ℂ) * Complex.I)) := by fun_prop
      exact (hc.aestronglyMeasurable.mul hf.1.comp_snd).mul hg.1.comp_fst
    · filter_upwards with ⟨r, p⟩
      dsimp only; rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_comm]
  calc (∫ r : ℝ, (∫ p : ℝ, Complex.exp (((sgn * p * r : ℝ) : ℂ) * Complex.I) * f p) * g r)
      = ∫ r : ℝ, ∫ p : ℝ, Complex.exp (((sgn * p * r : ℝ) : ℂ) * Complex.I) * f p * g r := by
        refine integral_congr_ae (.of_forall fun r ↦ ?_); dsimp only; rw [← integral_mul_const]
    _ = ∫ p : ℝ, ∫ r : ℝ, Complex.exp (((sgn * p * r : ℝ) : ℂ) * Complex.I) * f p * g r :=
        integral_integral_swap hint
    _ = ∫ p : ℝ, f p * ∫ r : ℝ, Complex.exp (((sgn * p * r : ℝ) : ℂ) * Complex.I) * g r := by
        refine integral_congr_ae (.of_forall fun p ↦ ?_); dsimp only; rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun r ↦ by dsimp only; ring)

/-- Every `f ∈ L¹(ℝ)` has regular distributional inverse Fourier transform `invFourierLine f`. -/
theorem isRegularInvFourier_invFourierLine_of_integrable {f : ℝ → ℂ}
    (hf : Integrable f volume) : IsRegularInvFourier f (invFourierLine f) := by
  have hcont : Continuous (invFourierLine f) := Continuous.invFourierLine_of_integrable hf
  refine ⟨hcont.locallyIntegrable, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · refine (φ.integrable.norm.const_mul ((2 * Real.pi)⁻¹ * ∫ p : ℝ, ‖f p‖)).mono'
      (hcont.aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable) ?_
    filter_upwards with r; rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_invFourierLine_le r) (norm_nonneg _)
  · have hswap := integral_oscillatory_swap 1 hf φ.integrable
    have hexp (a b : ℝ) : Complex.I * (a : ℂ) * (b : ℂ) = ((1 * a * b : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hexp' (a b : ℝ) : Complex.I * (b : ℂ) * (a : ℂ) = ((1 * a * b : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    calc (∫ r : ℝ, invFourierLine f r * φ r)
        = (2 * Real.pi : ℂ)⁻¹ * ∫ r : ℝ,
            (∫ p : ℝ, Complex.exp (((1 * p * r : ℝ) : ℂ) * Complex.I) * f p) * φ r := by
          simp_rw [invFourierLine_def, hexp, mul_assoc, integral_const_mul]
      _ = (2 * Real.pi : ℂ)⁻¹ * ∫ p : ℝ,
            f p * ∫ r : ℝ, Complex.exp (((1 * p * r : ℝ) : ℂ) * Complex.I) * φ r := by rw [hswap]
      _ = ∫ p : ℝ, f p * invFourierLine φ p := by
          rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only; simp_rw [invFourierLine_def, hexp']; ring

/-- Almost-everywhere uniqueness of regular distributional inverse Fourier transforms on `ℝ`. -/
theorem IsRegularInvFourier.ae_eq {f V₁ V₂ : ℝ → ℂ}
    (h₁ : IsRegularInvFourier f V₁) (h₂ : IsRegularInvFourier f V₂) : V₁ =ᵐ[volume] V₂ := by
  refine ae_eq_of_integral_contDiff_smul_eq h₁.1 h₂.1 fun g hg_diff hg_supp ↦ ?_
  let φ : 𝓢(ℝ, ℂ) := (hg_supp.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg_diff)
  have hφ : ∀ r : ℝ, φ r = (g r : ℂ) := HasCompactSupport.toSchwartzMap_toFun _ _
  have hsmul (V : ℝ → ℂ) : (fun r : ℝ ↦ g r • V r) = fun r : ℝ ↦ V r * φ r := by
    funext r; rw [hφ, Complex.real_smul, mul_comm]
  rw [hsmul V₁, hsmul V₂, h₁.2.2 φ, h₂.2.2 φ]

/-- Pointwise uniqueness on `ℝ \ {0}` for continuous regular inverse Fourier transforms. -/
theorem IsRegularInvFourier.eq_on_compl_zero {f V₁ V₂ : ℝ → ℂ}
    (h₁ : IsRegularInvFourier f V₁) (h₂ : IsRegularInvFourier f V₂)
    (hc₁ : ContinuousOn V₁ ({0}ᶜ)) (hc₂ : ContinuousOn V₂ ({0}ᶜ)) : ∀ r ≠ 0, V₁ r = V₂ r := by
  intro r hr; by_contra hne
  have hopen : IsOpen (({0} : Set ℝ)ᶜ ∩ (fun x ↦ V₁ x - V₂ x) ⁻¹' ({0} : Set ℂ)ᶜ) :=
    (hc₁.sub hc₂).isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
  have hpos := hopen.measure_ne_zero volume ⟨r, hr, sub_ne_zero.mpr hne⟩
  have hsub : ({0} : Set ℝ)ᶜ ∩ (fun x ↦ V₁ x - V₂ x) ⁻¹' ({0} : Set ℂ)ᶜ ⊆
      {x : ℝ | ¬V₁ x = V₂ x} := fun x hx hEq ↦ hx.2 (sub_eq_zero.mpr hEq)
  exact hpos (measure_mono_null hsub (ae_iff.mp (h₁.ae_eq h₂)))

/-- Almost-everywhere `L¹` Fourier inversion when `V` and `fourierLine V` are integrable. -/
theorem invFourierLine_fourierLine_ae_eq {V : ℝ → ℂ}
    (hV : Integrable V volume) (hg : Integrable (fourierLine V) volume) :
    invFourierLine (fourierLine V) =ᵐ[volume] V := by
  refine (isRegularInvFourier_invFourierLine_of_integrable hg).ae_eq ?_
  refine ⟨hV.locallyIntegrable, fun φ ↦ ?_, fun φ ↦ ?_⟩
  · refine (hV.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
      (hV.1.mul φ.continuous.aestronglyMeasurable) ?_
    filter_upwards with r; rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ r) (norm_nonneg _)
  · let ψ : 𝓢(ℝ, ℂ) := invFourierLineSchwartz φ
    calc (∫ r : ℝ, V r * φ r) = ∫ r : ℝ, V r * fourierLine ψ r := by
          refine integral_congr_ae (.of_forall fun r ↦ ?_)
          dsimp only; rw [coe_invFourierLineSchwartz, fourierLine_invFourierLine_schwartz]
      _ = ∫ r : ℝ, V r * ∫ p : ℝ, Complex.exp (((-1 * r * p : ℝ) : ℂ) * Complex.I) * ψ p := by
          refine integral_congr_ae (.of_forall fun r ↦ ?_); dsimp only; rw [fourierLine_def]
          congr 1; refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only; congr 2; push_cast; ring
      _ = ∫ p : ℝ, (∫ r : ℝ, Complex.exp (((-1 * r * p : ℝ) : ℂ) * Complex.I) * V r) * ψ p :=
          (integral_oscillatory_swap (-1) hV ψ.integrable).symm
      _ = ∫ p : ℝ, fourierLine V p * invFourierLine φ p := by
          refine integral_congr_ae (.of_forall fun p ↦ ?_)
          dsimp only [ψ]; rw [invFourierLineSchwartz_apply, fourierLine_def]
          congr 1; refine integral_congr_ae (.of_forall fun r ↦ ?_)
          dsimp only; congr 2; push_cast; ring

/-- Integer iterate `H^m` of the Cauchy principal-value Hilbert transform on `ℝ`. -/
noncomputable def hilbertTransformIter (m : ℤ) (g : ℝ → ℂ) : ℝ → ℂ :=
  match m with
  | Int.ofNat k => (Complex.hilbertTransformPV)^[k] g
  | Int.negSucc k => (fun h p ↦ -Complex.hilbertTransformPV h p)^[k + 1] g

/-- Definitional formula for `hilbertTransformIter`. -/
theorem hilbertTransformIter_def (m : ℤ) (g : ℝ → ℂ) :
    hilbertTransformIter m g = match m with
      | Int.ofNat k => (Complex.hilbertTransformPV)^[k] g
      | Int.negSucc k => (fun h p ↦ -Complex.hilbertTransformPV h p)^[k + 1] g := by rfl

/-- Zero-th iterate of the Hilbert transform is the identity. -/
@[simp, grind =] theorem hilbertTransformIter_zero (g : ℝ → ℂ) : hilbertTransformIter 0 g = g := by
  rfl

/-- First iterate of the Hilbert transform is `Complex.hilbertTransformPV`. -/
@[simp, grind =] theorem hilbertTransformIter_one (g : ℝ → ℂ) :
    hilbertTransformIter 1 g = Complex.hilbertTransformPV g := by rfl

/-- Minus-first iterate of the Hilbert transform is `-Complex.hilbertTransformPV`. -/
@[simp, grind =] theorem hilbertTransformIter_neg_one (g : ℝ → ℂ) :
    hilbertTransformIter (-1) g = fun p ↦ -Complex.hilbertTransformPV g p := by rfl

/-- Nonnegative integer power `H^k` of the Hilbert transform. -/
theorem hilbertTransformIter_natCast (k : ℕ) (g : ℝ → ℂ) :
    hilbertTransformIter (k : ℤ) g = (Complex.hilbertTransformPV)^[k] g := by rfl

/-- Nonpositive integer power `H^{-k}` of the Hilbert transform. -/
theorem hilbertTransformIter_neg_natCast (k : ℕ) (g : ℝ → ℂ) :
    hilbertTransformIter (-(k : ℤ)) g = (fun h p ↦ -Complex.hilbertTransformPV h p)^[k] g := by
  cases k <;> rfl

/-! ### Spacetime Fourier Transform and Cone Family Definitions -/

/-- Spacetime Fourier transform on `ℝ^d × ℝ^n` with phase `e^{i (-⟨x, ξ⟩ + ⟨y, η⟩)}`. -/
noncomputable def spacetimeFourier {d n : ℕ} (v : 𝔼[d] × 𝔼[n] → ℂ) (ξη : 𝔼[d] × 𝔼[n]) : ℂ :=
  ∫ xy : 𝔼[d] × 𝔼[n], Complex.exp (Complex.I * ((-⟪xy.1, ξη.1⟫_ℝ + ⟪xy.2, ξη.2⟫_ℝ : ℝ) : ℂ)) * v xy

/-- Definitional formula for `spacetimeFourier`. -/
theorem spacetimeFourier_def {d n : ℕ} (v : 𝔼[d] × 𝔼[n] → ℂ) (ξη : 𝔼[d] × 𝔼[n]) :
    spacetimeFourier v ξη = ∫ xy : 𝔼[d] × 𝔼[n],
      Complex.exp (Complex.I * ((-⟪xy.1, ξη.1⟫_ℝ + ⟪xy.2, ξη.2⟫_ℝ : ℝ) : ℂ)) * v xy := by rfl

/-- Spacetime inverse Fourier transform on `ℝ^d × ℝ^n` with normalization `(2π)^{-(d+n)}`. -/
noncomputable def spacetimeInvFourier {d n : ℕ} (w : 𝔼[d] × 𝔼[n] → ℂ) (xy : 𝔼[d] × 𝔼[n]) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ *
    ∫ ξη : 𝔼[d] × 𝔼[n], Complex.exp (Complex.I * ((⟪xy.1, ξη.1⟫_ℝ - ⟪xy.2, ξη.2⟫_ℝ : ℝ) : ℂ)) * w ξη

/-- Definitional formula for `spacetimeInvFourier`. -/
theorem spacetimeInvFourier_def {d n : ℕ} (w : 𝔼[d] × 𝔼[n] → ℂ) (xy : 𝔼[d] × 𝔼[n]) :
    spacetimeInvFourier w xy = ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ *
      ∫ ξη : 𝔼[d] × 𝔼[n],
        Complex.exp (Complex.I * ((⟪xy.1, ξη.1⟫_ℝ - ⟪xy.2, ξη.2⟫_ℝ : ℝ) : ℂ)) * w ξη := by rfl

/-- Distributional pairing `⟨û, φ⟩` of a cone-supported Fourier profile `A(ζ, σ, r)`. -/
noncomputable def coneFourierPairing {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (φ : 𝓢(𝔼[d] × 𝔼[n], ℂ)) : ℂ :=
  ∫ ζ : 𝕊[d], (∫ σ : 𝕊[n], (∫ r in Set.Ioi (0 : ℝ), A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n])))
    ∂volume.toSphere) ∂volume.toSphere

/-- Definitional formula for `coneFourierPairing`. -/
theorem coneFourierPairing_def {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ) (φ : 𝓢(𝔼[d] × 𝔼[n], ℂ)) :
    coneFourierPairing A φ = ∫ ζ : 𝕊[d], (∫ σ : 𝕊[n],
      (∫ r in Set.Ioi (0 : ℝ), A ζ σ r * φ (r • (ζ : 𝔼[d]), r • (σ : 𝔼[n])))
      ∂volume.toSphere) ∂volume.toSphere := by rfl

/-- Explicit cone-family solution representation on `ℝ^d × ℝ^n`. -/
noncomputable def coneSolution {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ) (xy : 𝔼[d] × 𝔼[n]) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ * ∫ r in Set.Ioi (0 : ℝ), (∫ ζ : 𝕊[d], (∫ σ : 𝕊[n],
    Complex.exp (Complex.I * (r : ℂ) * ((⟪xy.1, (ζ : 𝔼[d])⟫_ℝ - ⟪xy.2, (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) *
      A ζ σ r ∂volume.toSphere) ∂volume.toSphere)

/-- Definitional formula for `coneSolution`. -/
theorem coneSolution_def {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ) (xy : 𝔼[d] × 𝔼[n]) :
    coneSolution A xy = ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ *
      ∫ r in Set.Ioi (0 : ℝ), (∫ ζ : 𝕊[d], (∫ σ : 𝕊[n],
        Complex.exp (Complex.I * (r : ℂ) *
          ((⟪xy.1, (ζ : 𝔼[d])⟫_ℝ - ⟪xy.2, (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) * A ζ σ r
        ∂volume.toSphere) ∂volume.toSphere) := by rfl

/-- Evaluation of `coneSolution` along lightlike rays `(s θ, (s + p) ω)`. -/
theorem coneSolution_ray {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (θ : 𝕊[d]) (ω : 𝕊[n]) (s p : ℝ) :
    coneSolution A (s • (θ : 𝔼[d]), (s + p) • (ω : 𝔼[n])) = ((2 * Real.pi : ℂ) ^ (d + n))⁻¹ *
      ∫ r in Set.Ioi (0 : ℝ), (∫ ζ : 𝕊[d], (∫ σ : 𝕊[n],
        Complex.exp (Complex.I * (r : ℂ) * (s : ℂ) *
          ((⟪(θ : 𝔼[d]), (ζ : 𝔼[d])⟫_ℝ - ⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ) * (⟪(ω : 𝔼[n]), (σ : 𝔼[n])⟫_ℝ : ℂ)) * A ζ σ r
        ∂volume.toSphere) ∂volume.toSphere) := by
  rw [coneSolution_def]; congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  refine integral_congr_ae (.of_forall fun ζ ↦ integral_congr_ae (.of_forall fun σ ↦ ?_))
  dsimp only; rw [← Complex.exp_add]; congr 2; simp only [inner_smul_left, conj_trivial]
  push_cast; ring

/-- Antipodal continuation of `A(ζ, σ, r)` to `r ∈ ℝ` by `A(ζ, σ, -r) = A(-ζ, -σ, r)`. -/
noncomputable def antipodalRadialExt {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (ζ : 𝕊[d]) (σ : 𝕊[n]) (r : ℝ) : ℂ := if 0 ≤ r then A ζ σ r else A (-ζ) (-σ) (-r)

/-- Definitional formula for `antipodalRadialExt`. -/
theorem antipodalRadialExt_def {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ) (ζ : 𝕊[d]) (σ : 𝕊[n]) (r : ℝ) :
    antipodalRadialExt A ζ σ r = if 0 ≤ r then A ζ σ r else A (-ζ) (-σ) (-r) := by rfl

/-- On `(0, ∞)`, `antipodalRadialExt A` simplifies to `A`. -/
@[simp, grind =] theorem antipodalRadialExt_of_pos {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (ζ : 𝕊[d]) (σ : 𝕊[n]) {r : ℝ} (hr : 0 < r) : antipodalRadialExt A ζ σ r = A ζ σ r := by
  rw [antipodalRadialExt_def, ite_eq_left_iff.mpr fun h ↦ absurd hr.le h]

/-- On `(-∞, 0)`, `antipodalRadialExt A ζ σ r` simplifies to `A (-ζ) (-σ) (-r)`. -/
@[simp, grind =] theorem antipodalRadialExt_of_neg {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (ζ : 𝕊[d]) (σ : 𝕊[n]) {r : ℝ} (hr : r < 0) : antipodalRadialExt A ζ σ r = A (-ζ) (-σ) (-r) := by
  rw [antipodalRadialExt_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr)]

/-- Antipodal reflection identity `A(ζ, σ, -r) = A(-ζ, -σ, r)` for all `r ≠ 0`. -/
theorem antipodalRadialExt_neg_eq {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (ζ : 𝕊[d]) (σ : 𝕊[n]) {r : ℝ} (hr : r ≠ 0) :
    antipodalRadialExt A ζ σ (-r) = antipodalRadialExt A (-ζ) (-σ) r := by
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · rw [antipodalRadialExt_of_pos A ζ σ (neg_pos.mpr hneg),
      antipodalRadialExt_of_neg A (-ζ) (-σ) hneg, neg_neg, neg_neg]
  · rw [antipodalRadialExt_of_neg A ζ σ (neg_lt_zero.mpr hpos),
      antipodalRadialExt_of_pos A (-ζ) (-σ) hpos, neg_neg]

/-- Heaviside unit step function `Θ(r)` taking value `1` for `r > 0` and `0` for `r ≤ 0`. -/
noncomputable def heavisideStep (r : ℝ) : ℝ := if 0 < r then 1 else 0

/-- Definitional formula for `heavisideStep`. -/
theorem heavisideStep_def (r : ℝ) : heavisideStep r = if 0 < r then 1 else 0 := by rfl

/-- `heavisideStep r = 1` for `0 < r`. -/
@[simp, grind =] theorem heavisideStep_of_pos {r : ℝ} (hr : 0 < r) : heavisideStep r = 1 := by
  rw [heavisideStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

/-- `heavisideStep r = 0` for `r ≤ 0`. -/
@[simp, grind =] theorem heavisideStep_of_nonpos {r : ℝ} (hr : r ≤ 0) : heavisideStep r = 0 := by
  rw [heavisideStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr)]

/-- Spectral density `f̌(θ, ω, r)` of the scattering data associated with a cone profile `A`. -/
noncomputable def coneScatteringSpectrum {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (θ : 𝕊[d]) (ω : 𝕊[n]) (r : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
    (Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
        (heavisideStep r : ℂ) +
      Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
        (heavisideStep (-r) : ℂ)) *
    ((|r| ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * antipodalRadialExt A θ ω r

/-- Definitional formula for `coneScatteringSpectrum`. -/
theorem coneScatteringSpectrum_def {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (θ : 𝕊[d]) (ω : 𝕊[n]) (r : ℝ) :
    coneScatteringSpectrum A θ ω r =
      (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
            (heavisideStep r : ℂ) +
          Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
            (heavisideStep (-r) : ℂ)) *
        ((|r| ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * antipodalRadialExt A θ ω r := by rfl

/-- Evaluation of `coneScatteringSpectrum` for `r > 0`. -/
theorem coneScatteringSpectrum_of_pos {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (θ : 𝕊[d]) (ω : 𝕊[n]) {r : ℝ} (hr : 0 < r) :
    coneScatteringSpectrum A θ ω r =
      (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
        ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * A θ ω r := by
  rw [coneScatteringSpectrum_def, heavisideStep_of_pos hr,
    heavisideStep_of_nonpos (neg_nonpos.mpr hr.le), abs_of_pos hr,
    antipodalRadialExt_of_pos A θ ω hr]; simp [mul_assoc]

/-- Evaluation of `coneScatteringSpectrum` for `r < 0`. -/
theorem coneScatteringSpectrum_of_neg {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (θ : 𝕊[d]) (ω : 𝕊[n]) {r : ℝ} (hr : r < 0) :
    coneScatteringSpectrum A θ ω r =
      (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
        (((-r) ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * A (-θ) (-ω) (-r) := by
  rw [coneScatteringSpectrum_def, heavisideStep_of_nonpos hr.le,
    heavisideStep_of_pos (neg_pos.mpr hr), abs_of_neg hr, antipodalRadialExt_of_neg A θ ω hr]
  simp [mul_assoc]

/-- Scattering amplitude `f(θ, ω, p)` associated with a cone profile `A`. -/
noncomputable def coneScatteringAmplitude {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ) : ℂ :=
  (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
    ∫ r : ℝ, Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) *
      ((Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
          (heavisideStep r : ℂ) +
        Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
          (heavisideStep (-r) : ℂ)) *
        ((|r| ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * antipodalRadialExt A θ ω r)

/-- Definitional formula for `coneScatteringAmplitude`. -/
theorem coneScatteringAmplitude_def {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ) :
    coneScatteringAmplitude A θ ω p =
      (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
        ∫ r : ℝ, Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) *
          ((Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
              (heavisideStep r : ℂ) +
            Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) *
              (heavisideStep (-r) : ℂ)) *
            ((|r| ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * antipodalRadialExt A θ ω r) := by rfl

/-- Exact 1D Fourier bridge for `coneScatteringAmplitude`. -/
theorem coneScatteringAmplitude_eq_fourierLine {d n : ℕ} (A : 𝕊[d] → 𝕊[n] → ℝ → ℂ)
    (θ : 𝕊[d]) (ω : 𝕊[n]) (p : ℝ) :
    coneScatteringAmplitude A θ ω p = fourierLine (coneScatteringSpectrum A θ ω) p := by
  rw [coneScatteringAmplitude_def, fourierLine_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun r ↦ by dsimp only; rw [coneScatteringSpectrum_def]; ring)

private lemma cexp_quarter_turn_zpow (d n : ℕ) :
    Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
        Complex.I ^ ((d : ℤ) - (n : ℤ)) := by
  have hI : Complex.I = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hzpow : Complex.I ^ ((d : ℤ) - (n : ℤ)) =
      Complex.exp ((((d : ℤ) - (n : ℤ) : ℤ) : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
    conv_lhs => rw [hI]; exact (Complex.exp_int_mul _ _).symm
  rw [hzpow, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Integrability criterion for `coneScatteringSpectrum A θ ω` from `(0, ∞)` integrability. -/
theorem integrable_coneScatteringSpectrum_of_integrableOn {d n : ℕ}
    {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ} {θ : 𝕊[d]} {ω : 𝕊[n]}
    (hpos : IntegrableOn
      (fun r : ℝ ↦ ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * A θ ω r) (Set.Ioi 0) volume)
    (hneg : IntegrableOn
      (fun r : ℝ ↦ ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * A (-θ) (-ω) r) (Set.Ioi 0) volume) :
    Integrable (coneScatteringSpectrum A θ ω) volume := by
  let cPos : ℂ := (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ))
  let cNeg : ℂ := (((2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((Real.pi * ((d : ℝ) - (n : ℝ)) / 4 : ℝ) : ℂ))
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · rw [integrableOn_Iic_iff_integrableOn_Iio]
    have hind := (integrable_indicator_iff measurableSet_Ioi).mpr hneg
    have hneg_iio : IntegrableOn
        (fun r : ℝ ↦ (((-r) ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * A (-θ) (-ω) (-r))
        (Set.Iio (0 : ℝ)) volume := by
      rw [← integrable_indicator_iff measurableSet_Iio]
      refine hind.comp_neg.congr (.of_forall fun r ↦ ?_)
      dsimp only
      by_cases hr : r < 0
      · rw [indicator_of_mem (neg_pos.mpr hr), indicator_of_mem hr]
      · rw [indicator_of_notMem (by simp [not_lt.mp hr]), indicator_of_notMem hr]
    have hcomp : IntegrableOn
        (fun r : ℝ ↦ cNeg * ((((-r) ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * A (-θ) (-ω) (-r)))
        (Set.Iio (0 : ℝ)) volume := Integrable.const_mul hneg_iio cNeg
    exact hcomp.congr_fun (fun r hr ↦ by
      dsimp only [cNeg]; rw [coneScatteringSpectrum_of_neg A θ ω hr]; ring) measurableSet_Iio
  · have hmul : IntegrableOn
        (fun r : ℝ ↦ cPos * (((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) * A θ ω r))
        (Set.Ioi (0 : ℝ)) volume := Integrable.const_mul hpos cPos
    exact hmul.congr_fun (fun r hr ↦ by
      dsimp only [cPos]; rw [coneScatteringSpectrum_of_pos A θ ω hr]; ring) measurableSet_Ioi

/-- Folded `(0, ∞)` integral representation of `coneScatteringAmplitude`. -/
theorem coneScatteringAmplitude_eq_setIntegral_Ioi {d n : ℕ}
    {A : 𝕊[d] → 𝕊[n] → ℝ → ℂ} {θ : 𝕊[d]} {ω : 𝕊[n]}
    (hint : Integrable (coneScatteringSpectrum A θ ω) volume) (p : ℝ) :
    coneScatteringAmplitude A θ ω p =
      (Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) /
          (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ)) *
        ∫ r in Set.Ioi (0 : ℝ), ((r ^ (-((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * A θ ω r +
            Complex.I ^ ((d : ℤ) - (n : ℤ)) *
              Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) * A (-θ) (-ω) r) := by
  let G : ℝ → ℂ := fun r ↦
    Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ)) * coneScatteringSpectrum A θ ω r
  have hG_int : Integrable G volume := by
    refine hint.norm.mono' ?_ ?_
    · have hexp : Continuous (fun r : ℝ ↦ Complex.exp (-Complex.I * (r : ℂ) * (p : ℂ))) := by
        fun_prop
      exact hexp.aestronglyMeasurable.mul hint.1
    · filter_upwards with r; dsimp only [G]
      have hexp : -Complex.I * (r : ℂ) * (p : ℂ) = (-(r * p) : ℝ) * Complex.I := by
        push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [coneScatteringAmplitude_eq_fourierLine, fourierLine_def]
  change ∫ r : ℝ, G r = _
  have hcompl : (∫ r in (Set.Ioi (0 : ℝ))ᶜ, G r) = ∫ r in Set.Iio (0 : ℝ), G r := by
    rw [compl_Ioi]; exact setIntegral_congr_set Iio_ae_eq_Iic.symm
  rw [← integral_add_compl measurableSet_Ioi hG_int, hcompl]
  have hneg_fold : (∫ r in Set.Iio (0 : ℝ), G r) = ∫ r in Set.Ioi (0 : ℝ), G (-r) := by
    let H : ℝ → ℂ := (Set.Iio (0 : ℝ)).indicator G
    have hmul := Measure.integral_comp_mul_left H (-1 : ℝ)
    rw [inv_neg, inv_one, abs_neg, abs_one, one_smul] at hmul
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi, ← hmul]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    dsimp only [H]; rw [neg_one_mul]
    by_cases hr : 0 < r
    · rw [indicator_of_mem (neg_lt_zero.mpr hr), indicator_of_mem hr]
    · rw [indicator_of_notMem (by simp [not_lt.mp hr]), indicator_of_notMem hr]
  rw [hneg_fold, ← integral_add hG_int.integrableOn hG_int.comp_neg.integrableOn]
  set cR : ℝ := (2 * Real.pi : ℝ) ^ (-((d + n : ℝ) / 2) - 1)
  set cPhase : ℂ := Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ))
  have hcR : (cR : ℂ) * cPhase =
      cPhase / (((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ) := by
    have hrpow : cR = ((2 * Real.pi : ℝ) ^ (((d + n : ℝ) / 2) + 1))⁻¹ := by
      simp only [cR, show -((d + n : ℝ) / 2) - 1 = -(((d + n : ℝ) / 2) + 1) by ring,
        Real.rpow_neg Real.two_pi_pos.le]
    rw [hrpow, Complex.ofReal_inv, inv_mul_eq_div]
  rw [← hcR, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  dsimp only [G]
  rw [coneScatteringSpectrum_of_pos A θ ω hr,
    coneScatteringSpectrum_of_neg A θ ω (neg_lt_zero.mpr hr), cexp_quarter_turn_zpow d n, neg_neg]
  have hexp_neg : Complex.exp (-Complex.I * ((-r : ℝ) : ℂ) * (p : ℂ)) =
      Complex.exp (Complex.I * (r : ℂ) * (p : ℂ)) := by congr 1; push_cast; ring
  rw [hexp_neg]; dsimp only [cR, cPhase]; ring

end Papers.arxiv_2410_20093
