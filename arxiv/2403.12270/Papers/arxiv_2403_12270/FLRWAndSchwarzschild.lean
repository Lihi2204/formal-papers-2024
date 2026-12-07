module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v2), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12270.DeSitterBalanceLaws

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Basic

/-!
# Symmetric Relativistic Diffusion in Flat FLRW and Exterior Schwarzschild Spacetimes

This module formalizes Sections 4.1 and 4.2 (Eqs. (22) and (23)) of Basquens, Lasanta,
Mompó, Varo, and Villaseñor (`arXiv:2403.12270v2`, *Spacetime symmetries and geometric diffusion*):

1. **Flat Friedmann–Lemaître–Robertson–Walker (FLRW) cosmologies (Section 4.1)**:
   - Metric `ds² = -(dx⁰)² + a(x⁰)² δ_{ij} dx^i dx^j`, mass-shell velocity `v⁰ = √(m² + a² v²)`,
     geodesic spray `flrwGeodesicSprayOf`, vertical Laplacian `flrwVerticalLaplacianOf`, and full
     FLRW Fokker–Planck equation (Eq. (22), `SatisfiesFLRWFokkerPlanckOf`) defined via
     actual Fréchet/coordinate derivatives `fderiv`/`deriv`.
   - `E(3)` rotation invariance of `v²` (`flrwRotationLift_spatialNormSq`), geodesic conservation of
     the squared momentum norm `p² = a(x⁰)⁴ ∑_k (v^k)²` (`flrwGeodesicSpray_momentumNormSq`),
     and chain-rule derivations of both the intermediate `(x⁰, v)` PDE
     (`flrw_symmetric_fp_v_reduction`, lines 897–899) and the reduced `(x⁰, p)` PDE
     (`flrw_symmetric_fp_p_reduction`, lines 908–910).
   - Particle and entropy currents `𝒥^0, 𝒥^i, 𝒮^0, 𝒮^i`, vanishing of `𝒥^i` and `𝒮^i` for
     reflection-invariant distributions (`flrwCurrentJi_eq_zero_of_even`,
     `flrwEntropySi_eq_zero_of_even`), 3D spherical radial reduction
     `flrwCurrentJ0_eq_flrwSymmetricJ0Radial` (`flrwCurrentJ0 = flrwSymmetricJ0Radial`),
     total trajectory count `𝓝(Σ_t)` (`flrwTotalTrajectories`), renormalized number density
     `n(Σ_t) = a(t)³ 𝒥⁰(t)` (`flrwRenormalizedNumberDensity`), radial Fokker–Planck flux identity
     `hasDerivAt_flrwRadialMomentumFlux`, and genuine PDE-derived conservation
     `a(t₁)³ 𝒥⁰(t₁) = a(t₂)³ 𝒥⁰(t₂)` (`flrw_conserved_number_density`).
2. **Exterior Schwarzschild spacetime (Section 4.2)**:
   - Metric `ds² = -(1 - r_s/r) dt² + (1 - r_s/r)⁻¹ dr² + r²(dθ² + sin²θ dφ²)`, mass-shell velocity
     `v^t`, geodesic spray `schwarzschildGeodesicSprayOf`, vertical Laplacian
     `schwarzschildVerticalLaplacianOf`, and full Fokker–Planck equation
     `SatisfiesSchwarzschildFokkerPlanckOf` using `deriv`.
   - Angular momentum squared `ℓ² = δ_{ij} C^{ξ_i} C^{ξ_j} = r⁴((v^θ)² + sin²θ(v^φ)²)`,
     invariance `𝓛_{ξ^{ct}_k} ℓ² = 0` (`schwarzschildRotationLift_angMomSq`) and
     `𝓛_{L_m} ℓ² = 0` (`schwarzschildGeodesicSpray_angMomSq`) via `deriv`, and the chain-rule
     derivation `schwarzschild_symmetric_fp_reduction` of the reduced Fokker–Planck PDE
     Eq. (23) (`SatisfiesSchwarzschildReducedFPOf`).

## Main declarations

* `Papers.«arxiv-2403.12270».flrwSpatialNorm`,
  `Papers.«arxiv-2403.12270».flrwTimeVel`,
  `Papers.«arxiv-2403.12270».flrwTimeVel_sq_sub`,
  `Papers.«arxiv-2403.12270».flrwGeodesicSprayOf`,
  `Papers.«arxiv-2403.12270».flrwVerticalLaplacianOf`,
  `Papers.«arxiv-2403.12270».SatisfiesFLRWFokkerPlanckOf`,
  `Papers.«arxiv-2403.12270».SatisfiesFLRWReducedVelocityFPOf`,
  `Papers.«arxiv-2403.12270».flrw_symmetric_fp_v_reduction`,
  `Papers.«arxiv-2403.12270».SatisfiesFLRWReducedMomentumFPOf`,
  `Papers.«arxiv-2403.12270».flrw_symmetric_fp_p_reduction`,
  `Papers.«arxiv-2403.12270».flrwCurrentJ0`,
  `Papers.«arxiv-2403.12270».flrwCurrentJi`,
  `Papers.«arxiv-2403.12270».flrwEntropyS0`,
  `Papers.«arxiv-2403.12270».flrwEntropySi`,
  `Papers.«arxiv-2403.12270».flrwSymmetricJ0Radial`,
  `Papers.«arxiv-2403.12270».flrwCurrentJ0_eq_flrwSymmetricJ0Radial`,
  `Papers.«arxiv-2403.12270».flrwRenormalizedNumberDensity`,
  `Papers.«arxiv-2403.12270».flrwRadialMomentumFlux`,
  `Papers.«arxiv-2403.12270».flrwRadialMomentumFlux_eq_v0_form`,
  `Papers.«arxiv-2403.12270».hasDerivAt_flrwRadialMomentumFlux`,
  `Papers.«arxiv-2403.12270».flrw_conserved_number_density`
* `Papers.«arxiv-2403.12270».schwarzschildSpatialNormSq`,
  `Papers.«arxiv-2403.12270».schwarzschildTimeVel`,
  `Papers.«arxiv-2403.12270».schwarzschild_mass_shell_constraint`,
  `Papers.«arxiv-2403.12270».schwarzschildAngMomSq`,
  `Papers.«arxiv-2403.12270».schwarzschildAngMomSq_eq_killing_sum`,
  `Papers.«arxiv-2403.12270».schwarzschildRotationLift_angMomSq`,
  `Papers.«arxiv-2403.12270».schwarzschildGeodesicSpray_angMomSq`,
  `Papers.«arxiv-2403.12270».SatisfiesSchwarzschildReducedFPOf`,
  `Papers.«arxiv-2403.12270».schwarzschild_symmetric_fp_reduction`

## Source correspondence

* `main.tex` (`arXiv:2403.12270v2`, Sections 4.1 & 4.2):
  - Flat FLRW `L_m`, `Δ^{ver}_m`, Eq. (22), `(x⁰, v)` and `(x⁰, p)` reductions,
    currents `𝒥^0, 𝒥^i, 𝒮^0, 𝒮^i`, radial integral, `n(Σ_t)`, and conservation:
    `flrwGeodesicSprayOf`, `flrwVerticalLaplacianOf`, `SatisfiesFLRWFokkerPlanckOf`,
    `flrw_symmetric_fp_v_reduction`, `flrw_symmetric_fp_p_reduction`, `flrwEntropyS0`,
    `flrwEntropySi`, `flrwSymmetricJ0Radial`, `flrwRenormalizedNumberDensity`,
    `flrw_conserved_number_density`.
  - Exterior Schwarzschild `L_m`, `ℝ ⊕ 𝔰𝔬(3)` lifts, `ℓ² = δ_{ij} C^{ξ_i} C^{ξ_j}`, and reduced
    FP equation Eq. (23): `schwarzschild_mass_shell_constraint`,
    `schwarzschildAngMomSq_eq_killing_sum`, `schwarzschildGeodesicSpray_angMomSq`,
    `SatisfiesSchwarzschildReducedFPOf`, `schwarzschild_symmetric_fp_reduction`.
-/

public section

noncomputable section

open MeasureTheory Topology
open scoped BigOperators ContDiff

namespace Papers.arxiv_2403_12270

/-! ### 1. Flat Friedmann–Lemaître–Robertson–Walker (FLRW) Cosmologies (Section 4.1) -/

section FLRWSpacetime

/-- Euclidean spatial velocity norm `v = √(δ_{ij} v^i v^j)` on `ℝ³` (Section 4.1, line 873). -/
@[expose] def flrwSpatialNorm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin 3, (v i) ^ 2)

/-- Mass-shell temporal velocity `v⁰(x⁰, v^i) = √(m² + a(x⁰)² v²)` on `U^m M` (line 872). -/
@[expose] def flrwTimeVel (m a : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (m ^ 2 + a ^ 2 * ∑ i : Fin 3, (v i) ^ 2)

/-- Mass-shell normalization `-(v⁰)² + a² δ_{ij} v^i v^j = -m²` for the flat FLRW metric
`ds² = -(dx⁰)² + a(x⁰)² δ_{ij} dx^i dx^j`. -/
theorem flrwTimeVel_sq_sub (m a : ℝ) (v : Fin 3 → ℝ) :
    -(flrwTimeVel m a v) ^ 2 + a ^ 2 * ∑ i : Fin 3, (v i) ^ 2 = -(m ^ 2) := by
  have hnonneg : 0 ≤ m ^ 2 + a ^ 2 * ∑ i : Fin 3, (v i) ^ 2 :=
    add_nonneg (sq_nonneg m)
      (mul_nonneg (sq_nonneg a) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)))
  simp only [flrwTimeVel, Real.sq_sqrt hnonneg]
  ring

/-- Geodesic spray `(L_m f)(t, x, v) = v⁰ (∂_{x⁰} f - 2 a' a⁻¹ v^i ∂_{v^i} f) + v^i ∂_{x^i} f`
in flat FLRW coordinates using actual coordinate derivatives `deriv`/`fderiv` (line 869). -/
@[expose] def flrwGeodesicSprayOf (m : ℝ) (a : ℝ → ℝ)
    (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x v : Fin 3 → ℝ) : ℝ :=
  flrwTimeVel m (a t) v *
      (deriv (fun s ↦ f s x v) t -
        2 * deriv a t * (a t)⁻¹ *
          ∑ i : Fin 3, v i * fderiv ℝ (fun w ↦ f t x w) v (Pi.single i 1)) +
    ∑ i : Fin 3, v i * fderiv ℝ (fun y ↦ f t y v) x (Pi.single i 1)

/-- Vertical Laplacian `(Δ^{\mathrm{ver}}_m f)(t, x, v)` in flat FLRW coordinates using actual
coordinate derivatives `fderiv` (line 870). -/
@[expose] def flrwVerticalLaplacianOf (m : ℝ) (a : ℝ → ℝ)
    (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (x v : Fin 3 → ℝ) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3,
      ((if i = j then (1 : ℝ) else 0) / (a t) ^ 2 + v i * v j / m ^ 2) *
        fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ f t x w) u (Pi.single j 1)) v (Pi.single i 1)) +
    ∑ i : Fin 3, (3 * v i / m ^ 2) * fderiv ℝ (fun w ↦ f t x w) v (Pi.single i 1)

/-- Full flat FLRW Fokker–Planck equation (Eq. (22), `main.tex:875`) for a smooth distribution
`f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ` (lines 876–879). -/
@[expose] def SatisfiesFLRWFokkerPlanckOf (m σ : ℝ) (a : ℝ → ℝ)
    (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ (t : ℝ) (x v : Fin 3 → ℝ),
    flrwGeodesicSprayOf m a f t x v =
      (σ ^ 2 / 2) * flrwVerticalLaplacianOf m a f t x v

private lemma hasFDerivAt_coord (v : Fin 3 → ℝ) (k : Fin 3) :
    HasFDerivAt (fun w : Fin 3 → ℝ ↦ w k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) v :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ y * y) (1 * x + x * 1) x :=
    (hasDerivAt_id x).mul (hasDerivAt_id x)
  convert h using 1
  · ext y; ring
  · ring

private lemma hasDerivAt_pow4 (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 4) (4 * x ^ 3) x := by
  have h : HasDerivAt (fun y : ℝ ↦ y ^ 2 * y ^ 2) (2 * x * x ^ 2 + x ^ 2 * (2 * x)) x :=
    (hasDerivAt_sq x).mul (hasDerivAt_sq x)
  convert h using 1
  · ext y; ring
  · ring

private lemma hasDerivAt_prodMk {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ (f y, g y)) (f', g') x := by
  rw [hasDerivAt_iff_hasFDerivAt]
  convert hf.hasFDerivAt.prodMk hg.hasFDerivAt using 1
  ext <;> simp

/-- Rotation lifts `ξ^{\mathrm{ct}}_{ij} = x^i ∂_{x^j} - x^j ∂_{x^i} + v^i ∂_{v^j} - v^j ∂_{v^i}`
annihilate `v² = ∑_k (v^k)²` (`𝓛_{ξ^{\mathrm{ct}}_{ij}} v² = 0`, line 895). -/
theorem flrwRotationLift_spatialNormSq (i j : Fin 3) (v : Fin 3 → ℝ) :
    v i * fderiv ℝ (fun w : Fin 3 → ℝ ↦ ∑ k : Fin 3, (w k) ^ 2) v (Pi.single j 1) -
      v j * fderiv ℝ (fun w : Fin 3 → ℝ ↦ ∑ k : Fin 3, (w k) ^ 2) v (Pi.single i 1) = 0 := by
  have hderiv : ∀ m₀ : Fin 3,
      fderiv ℝ (fun w : Fin 3 → ℝ ↦ ∑ k : Fin 3, (w k) ^ 2) v (Pi.single m₀ 1) = 2 * v m₀ := by
    intro m₀
    have hd : HasFDerivAt (fun w : Fin 3 → ℝ ↦ ∑ k : Fin 3, (w k) ^ 2)
        (∑ k : Fin 3, (2 * v k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k)
        v := by
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      simpa [Function.comp_def] using
        (hasDerivAt_sq (v k)).comp_hasFDerivAt v (hasFDerivAt_coord v k)
    rw [hd.fderiv]
    simp [Pi.single_apply]
  rw [hderiv j, hderiv i]
  ring

/-- Along the geodesic spray `L_m`, the squared linear momentum norm
`p²(t, x, v) = δ_{ij} C^{ξ_i} C^{ξ_j} = a(x⁰)⁴ ∑_k (v^k)²` (`p = a² v`, line 901) is conserved
(`𝓛_{L_m} p² = 0`, line 904). -/
theorem flrwGeodesicSpray_momentumNormSq (m : ℝ) (a : ℝ → ℝ)
    (ha_diff : Differentiable ℝ a) (t : ℝ) (x v : Fin 3 → ℝ) (ha : a t ≠ 0) :
    flrwGeodesicSprayOf m a (fun s _ w ↦ (a s) ^ 4 * ∑ k : Fin 3, (w k) ^ 2) t x v = 0 := by
  have hdt : deriv (fun s ↦ (a s) ^ 4 * ∑ k : Fin 3, (v k) ^ 2) t =
      4 * (a t) ^ 3 * deriv a t * ∑ k : Fin 3, (v k) ^ 2 := by
    have h1 : HasDerivAt (fun s ↦ (a s) ^ 4 * ∑ k : Fin 3, (v k) ^ 2)
        ((4 * (a t) ^ 3 * deriv a t) * ∑ k : Fin 3, (v k) ^ 2) t := by
      simpa [Function.comp_def] using
        ((hasDerivAt_pow4 (a t)).comp t (ha_diff t).hasDerivAt).mul_const (∑ k : Fin 3, (v k) ^ 2)
    exact h1.deriv
  have hdx : ∀ i : Fin 3,
      fderiv ℝ (fun _ : Fin 3 → ℝ ↦ (a t) ^ 4 * ∑ k : Fin 3, (v k) ^ 2) x (Pi.single i 1) = 0 := by
    intro i; simp
  have hdv : ∀ i : Fin 3,
      fderiv ℝ (fun w : Fin 3 → ℝ ↦ (a t) ^ 4 * ∑ k : Fin 3, (w k) ^ 2) v (Pi.single i 1) =
        (a t) ^ 4 * (2 * v i) := by
    intro i
    have hd : HasFDerivAt (fun w : Fin 3 → ℝ ↦ (a t) ^ 4 * ∑ k : Fin 3, (w k) ^ 2)
        ((a t) ^ 4 • ∑ k : Fin 3,
          (2 * v k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) v := by
      refine HasFDerivAt.const_mul ?_ ((a t) ^ 4)
      refine HasFDerivAt.fun_sum fun k _ ↦ ?_
      simpa [Function.comp_def] using
        (hasDerivAt_sq (v k)).comp_hasFDerivAt v (hasFDerivAt_coord v k)
    rw [hd.fderiv]
    simp [Pi.single_apply]
  simp only [flrwGeodesicSprayOf, hdt, hdx, hdv, mul_zero, Finset.sum_const_zero, add_zero]
  have hsum : ∑ i : Fin 3, v i * ((a t) ^ 4 * (2 * v i)) =
      2 * (a t) ^ 4 * ∑ i : Fin 3, (v i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  have hinv : (a t)⁻¹ * (a t) ^ 4 = (a t) ^ 3 := by
    calc (a t)⁻¹ * (a t) ^ 4 = ((a t)⁻¹ * a t) * (a t) ^ 3 := by ring
      _ = 1 * (a t) ^ 3 := by rw [inv_mul_cancel₀ ha]
      _ = (a t) ^ 3 := one_mul _
  suffices hinner :
      4 * (a t) ^ 3 * deriv a t * ∑ k : Fin 3, (v k) ^ 2 -
        2 * deriv a t * (a t)⁻¹ * (2 * (a t) ^ 4 * ∑ i : Fin 3, (v i) ^ 2) = 0 by
    rw [hinner, mul_zero]
  calc 4 * (a t) ^ 3 * deriv a t * ∑ k : Fin 3, (v k) ^ 2 -
        2 * deriv a t * (a t)⁻¹ * (2 * (a t) ^ 4 * ∑ i : Fin 3, (v i) ^ 2)
      = 4 * (a t) ^ 3 * deriv a t * ∑ k : Fin 3, (v k) ^ 2 -
          4 * deriv a t * ((a t)⁻¹ * (a t) ^ 4) * ∑ k : Fin 3, (v k) ^ 2 := by ring
    _ = 0 := by rw [hinv]; ring

/-- Intermediate symmetry-reduced FLRW Fokker–Planck PDE in `(x⁰, v)` coordinates for
`E(3)`-invariant distributions `f(x⁰, x^i, v^i) = F(x⁰, v)` (Section 4.1, lines 897–899):
`∂_{x⁰} F - 2 a' a⁻¹ v ∂_v F =
(σ² / (2 v⁰)) ((1/a² + v²/m²) ∂²_v F + (2/(a² v) + 3 v/m²) ∂_v F)`. -/
def SatisfiesFLRWReducedVelocityFPOf (m σ : ℝ) (a : ℝ → ℝ)
    (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ (t v_norm : ℝ), 0 < v_norm →
    deriv (fun s ↦ F s v_norm) t -
        2 * deriv a t * (a t)⁻¹ * v_norm * deriv (F t) v_norm =
      (σ ^ 2 / (2 * Real.sqrt (m ^ 2 + (a t) ^ 2 * v_norm ^ 2))) *
        (((1 / (a t) ^ 2 + v_norm ^ 2 / m ^ 2) * deriv (deriv (F t)) v_norm) +
          (2 / ((a t) ^ 2 * v_norm) + 3 * v_norm / m ^ 2) * deriv (F t) v_norm)

private theorem hasFDerivAt_flrwSpatialNorm {v : Fin 3 → ℝ} (hv : flrwSpatialNorm v ≠ 0) :
    HasFDerivAt flrwSpatialNorm
      (∑ k : Fin 3,
        (v k / flrwSpatialNorm v) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) v := by
  have hsum_pos : 0 < ∑ k : Fin 3, (v k) ^ 2 := by
    have hnonneg : 0 ≤ ∑ k : Fin 3, (v k) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (v k)
    refine lt_of_le_of_ne hnonneg ?_
    intro h0
    apply hv
    simp [flrwSpatialNorm, ← h0]
  have hsum_fderiv :
      HasFDerivAt (fun w : Fin 3 → ℝ ↦ ∑ k : Fin 3, (w k) ^ 2)
        (∑ k : Fin 3,
          (2 * v k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) v := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    simpa [Function.comp_def] using
      (hasDerivAt_sq (v k)).comp_hasFDerivAt v (hasFDerivAt_coord v k)
  have hsqrt : HasDerivAt Real.sqrt (2 * flrwSpatialNorm v)⁻¹ (∑ k : Fin 3, (v k) ^ 2) := by
    convert Real.hasDerivAt_sqrt hsum_pos.ne' using 1
    simp [flrwSpatialNorm]
  have hcomp := hsqrt.comp_hasFDerivAt v hsum_fderiv
  convert hcomp using 1
  · ext w; rfl
  · ext w
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_inv_rev]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hv]

/-- **FLRW `(x⁰, v)` symmetry reduction (Section 4.1, lines 897–899)**:
If an `E(3)`-symmetric function `f(t, x, v) = F(t, ‖v‖)` (`F(t, ·)` twice continuously
differentiable and `F(·, v)` differentiable) solves the full FLRW Fokker–Planck equation
`SatisfiesFLRWFokkerPlanckOf m σ a f`, then `F` solves the intermediate `(x⁰, v)` PDE
`SatisfiesFLRWReducedVelocityFPOf m σ a F`. -/
theorem flrw_symmetric_fp_v_reduction
    {m σ : ℝ} (hm : 0 < m) (a : ℝ → ℝ) (ha : ∀ t, 0 < a t)
    (F : ℝ → ℝ → ℝ) (hF_v : ∀ t : ℝ, ContDiff ℝ 2 (F t))
    (hfp : SatisfiesFLRWFokkerPlanckOf m σ a (fun t _ w ↦ F t (flrwSpatialNorm w))) :
    SatisfiesFLRWReducedVelocityFPOf m σ a F := by
  intro t v_norm hv_pos
  let v : Fin 3 → ℝ := ![v_norm, 0, 0]
  have hv_norm : flrwSpatialNorm v = v_norm := by
    simp [flrwSpatialNorm, v, Fin.sum_univ_three, Real.sqrt_sq hv_pos.le]
  have hv_ne : flrwSpatialNorm v ≠ 0 := by rw [hv_norm]; exact hv_pos.ne'
  have hat : a t ≠ 0 := (ha t).ne'
  have hm_ne : m ≠ 0 := hm.ne'
  have hdt : deriv (fun s ↦ F s (flrwSpatialNorm v)) t = deriv (fun s ↦ F s v_norm) t := by
    rw [hv_norm]
  have hdx : ∀ i : Fin 3,
      fderiv ℝ (fun _ : Fin 3 → ℝ ↦ F t (flrwSpatialNorm v)) 0 (Pi.single i 1) = 0 := by
    intro i; simp
  have hdv : ∀ w : Fin 3 → ℝ, flrwSpatialNorm w ≠ 0 → ∀ i : Fin 3,
      fderiv ℝ (fun z ↦ F t (flrwSpatialNorm z)) w (Pi.single i 1) =
        (w i / flrwSpatialNorm w) * deriv (F t) (flrwSpatialNorm w) := by
    intro w hw i
    have hcomp :=
      ((hF_v t).differentiable (by decide) (flrwSpatialNorm w)).hasDerivAt.comp_hasFDerivAt
        w (hasFDerivAt_flrwSpatialNorm hw)
    have hf : fderiv ℝ (fun z ↦ F t (flrwSpatialNorm z)) w =
        deriv (F t) (flrwSpatialNorm w) •
          ∑ k : Fin 3, (w k / flrwSpatialNorm w) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k := by
      simpa [Function.comp_def] using hcomp.fderiv
    rw [hf]
    simp [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ]
    ring
  have hd2v : ∀ i j : Fin 3,
      fderiv ℝ (fun u ↦ fderiv ℝ (fun z ↦ F t (flrwSpatialNorm z)) u (Pi.single j 1)) v
          (Pi.single i 1) =
        (v i / flrwSpatialNorm v) * (v j / flrwSpatialNorm v) *
            deriv (deriv (F t)) (flrwSpatialNorm v) +
          (((if i = j then (1 : ℝ) else 0) * flrwSpatialNorm v ^ 2 - v i * v j) /
            flrwSpatialNorm v ^ 3) * deriv (F t) (flrwSpatialNorm v) := by
    intro i j
    have hopen : IsOpen {u : Fin 3 → ℝ | flrwSpatialNorm u ≠ 0} :=
      isOpen_ne.preimage (Continuous.sqrt (by fun_prop))
    have hcongr :
        (fun u ↦ fderiv ℝ (fun z ↦ F t (flrwSpatialNorm z)) u (Pi.single j 1)) =ᶠ[𝓝 v]
          fun u ↦ (u j / flrwSpatialNorm u) * deriv (F t) (flrwSpatialNorm u) := by
      filter_upwards [hopen.mem_nhds hv_ne] with u hu
      exact hdv u hu j
    rw [hcongr.fderiv_eq]
    have h_norm := hasFDerivAt_flrwSpatialNorm hv_ne
    have h_coord : HasFDerivAt (fun u : Fin 3 → ℝ ↦ u j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) v :=
      hasFDerivAt_coord v j
    have h_inv : HasFDerivAt (fun u : Fin 3 → ℝ ↦ (flrwSpatialNorm u)⁻¹)
        (-((flrwSpatialNorm v ^ 2)⁻¹ •
          (∑ k : Fin 3, (v k / flrwSpatialNorm v) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k))) v := by
      simpa [Function.comp_def] using (hasDerivAt_inv hv_ne).comp_hasFDerivAt v h_norm
    have hmul := h_coord.mul h_inv
    have h_div : HasFDerivAt (fun u : Fin 3 → ℝ ↦ u j / flrwSpatialNorm u)
        ((flrwSpatialNorm v)⁻¹ •
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) +
          v j • (-((flrwSpatialNorm v ^ 2)⁻¹ •
            (∑ k : Fin 3, (v k / flrwSpatialNorm v) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k)))) v := by
      convert hmul using 1
      · ext u; exact div_eq_mul_inv _ _
      · apply add_comm
    have hdF_diff : Differentiable ℝ (deriv (F t)) :=
      ((hF_v t).deriv' (n := 1)).differentiable (by decide)
    have h_dF : HasFDerivAt (fun u : Fin 3 → ℝ ↦ deriv (F t) (flrwSpatialNorm u))
        ((deriv (deriv (F t)) (flrwSpatialNorm v)) •
          (∑ k : Fin 3, (v k / flrwSpatialNorm v) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k)) v :=
      (hdF_diff (flrwSpatialNorm v)).hasDerivAt.comp_hasFDerivAt v h_norm
    have hprod := h_div.mul h_dF
    have hprodf :
        fderiv ℝ (fun u ↦ u j / flrwSpatialNorm u * deriv (F t) (flrwSpatialNorm u)) v =
          (v j / flrwSpatialNorm v) •
              ((deriv (deriv (F t)) (flrwSpatialNorm v)) •
                ∑ k : Fin 3, (v k / flrwSpatialNorm v) •
                  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) +
            deriv (F t) (flrwSpatialNorm v) •
              ((flrwSpatialNorm v)⁻¹ •
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j) +
                v j • (-((flrwSpatialNorm v ^ 2)⁻¹ •
                  (∑ k : Fin 3, (v k / flrwSpatialNorm v) •
                    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k)))) :=
      hprod.fderiv
    rw [hprodf]
    simp [Pi.single_apply, Finset.mem_univ, eq_comm]
    split_ifs <;> · field_simp [hv_ne]; ring
  have hpe := hfp t 0 v
  simp only [flrwGeodesicSprayOf, flrwVerticalLaplacianOf, hdv v hv_ne, hd2v, hv_norm] at hpe
  have hv0 : flrwTimeVel m (a t) v = Real.sqrt (m ^ 2 + (a t) ^ 2 * v_norm ^ 2) := by
    simp [flrwTimeVel, v, Fin.sum_univ_three]
  rw [hv0] at hpe
  simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hpe
  norm_num at hpe
  have hsqrt_ne : Real.sqrt (m ^ 2 + (a t) ^ 2 * v_norm ^ 2) ≠ 0 := by
    refine (Real.sqrt_pos.mpr ?_).ne'
    positivity
  have hlhs :
      v_norm * (v_norm / v_norm * deriv (F t) v_norm) = v_norm * deriv (F t) v_norm := by
    field_simp [hv_pos.ne']
  have hrhs :
      (σ ^ 2 / 2) *
          ((((a t) ^ 2)⁻¹ + v_norm * v_norm / m ^ 2) *
              (v_norm / v_norm * (v_norm / v_norm) * deriv (deriv (F t)) v_norm +
                (v_norm ^ 2 - v_norm * v_norm) / v_norm ^ 3 * deriv (F t) v_norm) +
            ((a t) ^ 2)⁻¹ * (v_norm ^ 2 / v_norm ^ 3 * deriv (F t) v_norm) +
            ((a t) ^ 2)⁻¹ * (v_norm ^ 2 / v_norm ^ 3 * deriv (F t) v_norm) +
            3 * v_norm / m ^ 2 * (v_norm / v_norm * deriv (F t) v_norm)) =
        (σ ^ 2 / 2) *
          (((1 / (a t) ^ 2 + v_norm ^ 2 / m ^ 2) * deriv (deriv (F t)) v_norm) +
            (2 / ((a t) ^ 2 * v_norm) + 3 * v_norm / m ^ 2) * deriv (F t) v_norm) := by
    field_simp [hat, hm_ne, hv_pos.ne']
    ring
  rw [hlhs, hrhs] at hpe
  have hpe' :
      Real.sqrt (m ^ 2 + (a t) ^ 2 * v_norm ^ 2) *
          (deriv (fun s ↦ F s v_norm) t -
            2 * deriv a t * (a t)⁻¹ * v_norm * deriv (F t) v_norm) =
        (σ ^ 2 / 2) *
          (((1 / (a t) ^ 2 + v_norm ^ 2 / m ^ 2) * deriv (deriv (F t)) v_norm) +
            (2 / ((a t) ^ 2 * v_norm) + 3 * v_norm / m ^ 2) * deriv (F t) v_norm) := by
    linear_combination hpe
  calc deriv (fun s ↦ F s v_norm) t -
          2 * deriv a t * (a t)⁻¹ * v_norm * deriv (F t) v_norm
      = (Real.sqrt (m ^ 2 + (a t) ^ 2 * v_norm ^ 2))⁻¹ *
          (Real.sqrt (m ^ 2 + (a t) ^ 2 * v_norm ^ 2) *
            (deriv (fun s ↦ F s v_norm) t -
              2 * deriv a t * (a t)⁻¹ * v_norm * deriv (F t) v_norm)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
    _ = (Real.sqrt (m ^ 2 + (a t) ^ 2 * v_norm ^ 2))⁻¹ *
          ((σ ^ 2 / 2) *
            (((1 / (a t) ^ 2 + v_norm ^ 2 / m ^ 2) * deriv (deriv (F t)) v_norm) +
              (2 / ((a t) ^ 2 * v_norm) + 3 * v_norm / m ^ 2) * deriv (F t) v_norm)) := by
        rw [hpe']
    _ = (σ ^ 2 / (2 * Real.sqrt (m ^ 2 + (a t) ^ 2 * v_norm ^ 2))) *
          (((1 / (a t) ^ 2 + v_norm ^ 2 / m ^ 2) * deriv (deriv (F t)) v_norm) +
            (2 / ((a t) ^ 2 * v_norm) + 3 * v_norm / m ^ 2) * deriv (F t) v_norm) := by
        ring

/-- Symmetry-reduced flat FLRW Fokker–Planck PDE in `(x⁰, p)` coordinates for `E(3)`-invariant
distributions `f(x⁰, x^i, v^i) = F(x⁰, p)` with `p = a² v` (Section 4.1, lines 908–910):
`v⁰ ∂_{x⁰} F = (σ² / 2) ((a² + p² / m²) ∂²_p F + (2 a² / p + 3 p / m²) ∂_p F)`. -/
def SatisfiesFLRWReducedMomentumFPOf (m σ : ℝ) (a : ℝ → ℝ)
    (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ (t p : ℝ), 0 < p →
    (a t)⁻¹ * Real.sqrt (m ^ 2 * (a t) ^ 2 + p ^ 2) * deriv (fun s ↦ F s p) t =
      (σ ^ 2 / 2) *
        (((a t) ^ 2 + p ^ 2 / m ^ 2) * deriv (deriv (F t)) p +
          (2 * (a t) ^ 2 / p + 3 * p / m ^ 2) * deriv (F t) p)

/-- **FLRW `(x⁰, p)` symmetry reduction (Section 4.1, lines 897–911)**:
If an `E(3)`-symmetric function `f(t, x, v) = F(t, a(t)² ‖v‖)` (`F` twice continuously
differentiable, `a` differentiable with `a(t) > 0`) solves the full FLRW Fokker–Planck equation
`SatisfiesFLRWFokkerPlanckOf m σ a f`, then `F` solves the reduced `(x⁰, p)` PDE
`SatisfiesFLRWReducedMomentumFPOf m σ a F`. -/
theorem flrw_symmetric_fp_p_reduction
    {m σ : ℝ} (hm : 0 < m) (a : ℝ → ℝ) (ha_diff : Differentiable ℝ a) (ha : ∀ t, 0 < a t)
    (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hfp : SatisfiesFLRWFokkerPlanckOf m σ a (fun t _ w ↦ F t ((a t) ^ 2 * flrwSpatialNorm w))) :
    SatisfiesFLRWReducedMomentumFPOf m σ a F := by
  let F_v : ℝ → ℝ → ℝ := fun t v_norm ↦ F t ((a t) ^ 2 * v_norm)
  have hF_t : ∀ r : ℝ, ContDiff ℝ 2 (F r) := fun r ↦
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hF_v : ∀ r : ℝ, ContDiff ℝ 2 (F_v r) := fun r ↦
    (hF_t r).comp (contDiff_const.mul contDiff_id)
  have hv_red : SatisfiesFLRWReducedVelocityFPOf m σ a F_v :=
    flrw_symmetric_fp_v_reduction hm a ha F_v hF_v hfp
  intro t p hp_pos
  have hat : a t ≠ 0 := (ha t).ne'
  have hm_ne : m ≠ 0 := hm.ne'
  let v_norm : ℝ := p / (a t) ^ 2
  have hv_pos : 0 < v_norm := div_pos hp_pos (sq_pos_of_pos (ha t))
  have hp_eq : (a t) ^ 2 * v_norm = p := mul_div_cancel₀ p (pow_ne_zero 2 hat)
  have hdt_Fv :
      deriv (fun s ↦ F_v s v_norm) t =
        deriv (fun s ↦ F s p) t + 2 * a t * deriv a t * v_norm * deriv (F t) p := by
    have hmap : HasDerivAt (fun s ↦ (s, (a s) ^ 2 * v_norm))
        (1, (2 * a t * deriv a t) * v_norm) t :=
      hasDerivAt_prodMk (hasDerivAt_id t)
        (((hasDerivAt_sq (a t)).comp t (ha_diff t).hasDerivAt).mul_const v_norm)
    have hF_diff : DifferentiableAt ℝ (Function.uncurry F) (t, (a t) ^ 2 * v_norm) :=
      (hF.differentiable (by decide)) _
    have hcomp : HasDerivAt (fun s ↦ F_v s v_norm)
        (fderiv ℝ (Function.uncurry F) (t, (a t) ^ 2 * v_norm)
          (1, (2 * a t * deriv a t) * v_norm)) t := by
      simpa [F_v, Function.comp_def] using hF_diff.hasFDerivAt.comp_hasDerivAt t hmap
    have h1 : HasDerivAt (fun s ↦ F s ((a t) ^ 2 * v_norm))
        (fderiv ℝ (Function.uncurry F) (t, (a t) ^ 2 * v_norm) (1, 0)) t := by
      simpa [Function.comp_def] using
        hF_diff.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_prodMk (hasDerivAt_id t) (hasDerivAt_const t _))
    have h2 : HasDerivAt (F t)
        (fderiv ℝ (Function.uncurry F) (t, (a t) ^ 2 * v_norm) (0, 1)) ((a t) ^ 2 * v_norm) := by
      simpa [Function.comp_def] using
        hF_diff.hasFDerivAt.comp_hasDerivAt _
          (hasDerivAt_prodMk (hasDerivAt_const _ t) (hasDerivAt_id _))
    have hsplit : (1, (2 * a t * deriv a t) * v_norm) =
        (1, (0 : ℝ)) + ((2 * a t * deriv a t) * v_norm) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hcomp.deriv, hsplit, map_add, map_smul, smul_eq_mul, ← h1.deriv, ← h2.deriv, hp_eq]
  have hdv_Fv : deriv (F_v t) v_norm = (a t) ^ 2 * deriv (F t) p := by
    have h1 : HasDerivAt (fun v_norm' ↦ F t ((a t) ^ 2 * v_norm'))
        (deriv (F t) ((a t) ^ 2 * v_norm) * (a t) ^ 2) v_norm := by
      simpa [Function.comp_def] using
        ((hF_t t).differentiable (by decide) ((a t) ^ 2 * v_norm)).hasDerivAt.comp
          v_norm ((hasDerivAt_id v_norm).const_mul ((a t) ^ 2))
    dsimp only [F_v]
    rw [h1.deriv, hp_eq]
    ring
  have hd2v_Fv : deriv (deriv (F_v t)) v_norm = (a t) ^ 4 * deriv (deriv (F t)) p := by
    have hcongr : deriv (F_v t) = fun u ↦ (a t) ^ 2 * deriv (F t) ((a t) ^ 2 * u) := by
      ext u
      have h1 : HasDerivAt (fun v_norm' ↦ F t ((a t) ^ 2 * v_norm'))
          (deriv (F t) ((a t) ^ 2 * u) * (a t) ^ 2) u := by
        simpa [Function.comp_def] using
          ((hF_t t).differentiable (by decide) ((a t) ^ 2 * u)).hasDerivAt.comp
            u ((hasDerivAt_id u).const_mul ((a t) ^ 2))
      dsimp only [F_v]
      rw [h1.deriv]; ring
    rw [hcongr]
    have hdF_diff : Differentiable ℝ (deriv (F t)) :=
      ((hF_t t).deriv' (n := 1)).differentiable (by decide)
    have h2 : HasDerivAt (fun u ↦ (a t) ^ 2 * deriv (F t) ((a t) ^ 2 * u))
        ((a t) ^ 2 * (deriv (deriv (F t)) ((a t) ^ 2 * v_norm) * (a t) ^ 2)) v_norm := by
      simpa [Function.comp_def] using ((hdF_diff ((a t) ^ 2 * v_norm)).hasDerivAt.comp
        v_norm ((hasDerivAt_id v_norm).const_mul ((a t) ^ 2))).const_mul ((a t) ^ 2)
    rw [h2.deriv, hp_eq]
    ring
  have hvel := hv_red t v_norm hv_pos
  rw [hdt_Fv, hdv_Fv, hd2v_Fv] at hvel
  have hcancel :
      deriv (fun s ↦ F s p) t + 2 * a t * deriv a t * v_norm * deriv (F t) p -
        2 * deriv a t * (a t)⁻¹ * v_norm * ((a t) ^ 2 * deriv (F t) p) =
      deriv (fun s ↦ F s p) t := by
    field_simp [hat]
    ring
  rw [hcancel] at hvel
  have hv0 : Real.sqrt (m ^ 2 + (a t) ^ 2 * v_norm ^ 2) =
      (a t)⁻¹ * Real.sqrt (m ^ 2 * (a t) ^ 2 + p ^ 2) := by
    have harg : m ^ 2 * (a t) ^ 2 + p ^ 2 = (a t) ^ 2 * (m ^ 2 + (a t) ^ 2 * v_norm ^ 2) := by
      dsimp only [v_norm]
      field_simp [hat]
    rw [harg, Real.sqrt_mul (sq_nonneg (a t)), Real.sqrt_sq (le_of_lt (ha t))]
    field_simp [hat]
  have hv0_ne : Real.sqrt (m ^ 2 + (a t) ^ 2 * v_norm ^ 2) ≠ 0 := by
    refine (Real.sqrt_pos.mpr ?_).ne'
    positivity
  have hrhs_eq :
      (σ ^ 2 / (2 * Real.sqrt (m ^ 2 + (a t) ^ 2 * v_norm ^ 2))) *
          ((1 / (a t) ^ 2 + v_norm ^ 2 / m ^ 2) * ((a t) ^ 4 * deriv (deriv (F t)) p) +
            (2 / ((a t) ^ 2 * v_norm) + 3 * v_norm / m ^ 2) * ((a t) ^ 2 * deriv (F t) p)) =
        ((a t)⁻¹ * Real.sqrt (m ^ 2 * (a t) ^ 2 + p ^ 2))⁻¹ *
          ((σ ^ 2 / 2) *
            (((a t) ^ 2 + p ^ 2 / m ^ 2) * deriv (deriv (F t)) p +
              (2 * (a t) ^ 2 / p + 3 * p / m ^ 2) * deriv (F t) p)) := by
    rw [← hv0]
    dsimp only [v_norm]
    field_simp [hat, hm_ne, hp_pos.ne', hv0_ne]
  rw [hrhs_eq] at hvel
  have hpref_ne : (a t)⁻¹ * Real.sqrt (m ^ 2 * (a t) ^ 2 + p ^ 2) ≠ 0 := by
    rw [← hv0]; exact hv0_ne
  calc (a t)⁻¹ * Real.sqrt (m ^ 2 * (a t) ^ 2 + p ^ 2) * deriv (fun s ↦ F s p) t
      = ((a t)⁻¹ * Real.sqrt (m ^ 2 * (a t) ^ 2 + p ^ 2)) *
          (((a t)⁻¹ * Real.sqrt (m ^ 2 * (a t) ^ 2 + p ^ 2))⁻¹ *
            ((σ ^ 2 / 2) *
              (((a t) ^ 2 + p ^ 2 / m ^ 2) * deriv (deriv (F t)) p +
                (2 * (a t) ^ 2 / p + 3 * p / m ^ 2) * deriv (F t) p))) := by
        rw [hvel]
    _ = (σ ^ 2 / 2) *
          (((a t) ^ 2 + p ^ 2 / m ^ 2) * deriv (deriv (F t)) p +
            (2 * (a t) ^ 2 / p + 3 * p / m ^ 2) * deriv (F t) p) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpref_ne, one_mul]

/-- FLRW particle current temporal component `𝒥⁰(x⁰, x) = a(x⁰)³ ∫_{ℝ³} f(x⁰, x, v) d³v`
(Section 4.1, line 920). -/
def flrwCurrentJ0 (a : ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ)
    (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : ℝ :=
  (a t) ^ 3 * ∫ v : Fin 3 → ℝ, f t x v

/-- FLRW particle current spatial components `𝒥^i(x⁰, x) = a(x⁰)³ ∫_{ℝ³} (v^i / v⁰) f(x⁰, x, v) d³v`
(line 921). -/
def flrwCurrentJi (m : ℝ) (a : ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ)
    (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (i : Fin 3) : ℝ :=
  (a t) ^ 3 * ∫ v : Fin 3 → ℝ, (v i / flrwTimeVel m (a t) v) * f t x v

/-- FLRW entropy current temporal component
`𝒮⁰(x⁰, x) = -(k_B a(x⁰)³ / m) ∫_{ℝ³} f(x⁰, x, v) log(f(x⁰, x, v)) d³v` (`m > 0`, line 922). -/
def flrwEntropyS0 (k_B m : ℝ) (_hm : 0 < m) (a : ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ)
    (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : ℝ :=
  -(k_B * (a t) ^ 3 / m) * ∫ v : Fin 3 → ℝ, f t x v * Real.log (f t x v)

/-- FLRW entropy current spatial components
`𝒮^i(x⁰, x) = -(k_B a(x⁰)³ / m) ∫_{ℝ³} (v^i / v⁰) f(x⁰, x, v) log(f(x⁰, x, v)) d³v`
(`m > 0`, line 923). -/
def flrwEntropySi (k_B m : ℝ) (_hm : 0 < m) (a : ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ)
    (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (i : Fin 3) : ℝ :=
  -(k_B * (a t) ^ 3 / m) *
    ∫ v : Fin 3 → ℝ, (v i / flrwTimeVel m (a t) v) * (f t x v * Real.log (f t x v))

/-- For any reflection-invariant distribution `f(t, x, -v) = f(t, x, v)` (in particular any
`SO(3)`-isotropic distribution `f(t, x, v) = F(t, ‖v‖)`), the spatial particle current vanishes
identically: `𝒥^i(t, x) = 0` (Section 4.1, line 931). -/
theorem flrwCurrentJi_eq_zero_of_even (m : ℝ) (a : ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ)
    (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (heven : ∀ v : Fin 3 → ℝ, f t x (-v) = f t x v) (i : Fin 3) :
    flrwCurrentJi m a t x f i = 0 := by
  simp only [flrwCurrentJi]
  have hodd : ∀ v : Fin 3 → ℝ,
      ((-v) i / flrwTimeVel m (a t) (-v)) * f t x (-v) =
        -((v i / flrwTimeVel m (a t) v) * f t x v) := by
    intro v
    have hnorm : flrwTimeVel m (a t) (-v) = flrwTimeVel m (a t) v := by
      simp [flrwTimeVel]
    rw [hnorm, heven v, Pi.neg_apply]
    ring
  have hint_neg : ∫ v : Fin 3 → ℝ, ((-v) i / flrwTimeVel m (a t) (-v)) * f t x (-v) =
      ∫ v : Fin 3 → ℝ, (v i / flrwTimeVel m (a t) v) * f t x v :=
    MeasureTheory.integral_neg_eq_self
      (fun v ↦ (v i / flrwTimeVel m (a t) v) * f t x v) volume
  simp_rw [hodd, integral_neg] at hint_neg
  have hzero : ∫ v : Fin 3 → ℝ, (v i / flrwTimeVel m (a t) v) * f t x v = 0 := by linarith
  rw [hzero, mul_zero]

/-- For any reflection-invariant distribution `f(t, x, -v) = f(t, x, v)`, the spatial entropy
current vanishes identically: `𝒮^i(t, x) = 0` (Section 4.1, line 923). -/
theorem flrwEntropySi_eq_zero_of_even (k_B m : ℝ) (hm : 0 < m) (a : ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ)
    (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ)
    (heven : ∀ v : Fin 3 → ℝ, f t x (-v) = f t x v) (i : Fin 3) :
    flrwEntropySi k_B m hm a t x f i = 0 := by
  simp only [flrwEntropySi]
  have hodd : ∀ v : Fin 3 → ℝ,
      ((-v) i / flrwTimeVel m (a t) (-v)) * (f t x (-v) * Real.log (f t x (-v))) =
        -((v i / flrwTimeVel m (a t) v) * (f t x v * Real.log (f t x v))) := by
    intro v
    have hnorm : flrwTimeVel m (a t) (-v) = flrwTimeVel m (a t) v := by
      simp [flrwTimeVel]
    rw [hnorm, heven v, Pi.neg_apply]
    ring
  have hint_neg : ∫ v : Fin 3 → ℝ,
      ((-v) i / flrwTimeVel m (a t) (-v)) * (f t x (-v) * Real.log (f t x (-v))) =
      ∫ v : Fin 3 → ℝ, (v i / flrwTimeVel m (a t) v) * (f t x v * Real.log (f t x v)) :=
    MeasureTheory.integral_neg_eq_self
      (fun v ↦ (v i / flrwTimeVel m (a t) v) * (f t x v * Real.log (f t x v))) volume
  simp_rw [hodd, integral_neg] at hint_neg
  have hzero :
      ∫ v : Fin 3 → ℝ, (v i / flrwTimeVel m (a t) v) * (f t x v * Real.log (f t x v)) = 0 := by
    linarith
  rw [hzero, mul_zero]

/-- Spherical radial integral formula `𝒥⁰(x⁰) = (4π / a³(x⁰)) ∫_0^∞ F(x⁰, p) p² dp` for
`E(3)`-symmetric distributions `F(x⁰, p)` (Section 4.1, line 931). -/
def flrwSymmetricJ0Radial (a : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (4 * Real.pi / (a t) ^ 3) * ∫ p in Set.Ioi (0 : ℝ), F t p * p ^ 2

/-- **3D Spherical Coordinate Reduction of `𝒥⁰` (Section 4.1, lines 920 & 931)**:
For `a(t) > 0` and any `E(3)`-symmetric distribution `f(t, x, v) = F(t, a(t)² ‖v‖)`, the full
3D momentum integral `flrwCurrentJ0 a t x f = a(t)³ ∫_{ℝ³} F(t, a(t)² ‖v‖) d³v` equals the
1D radial momentum integral `flrwSymmetricJ0Radial a F t = (4π / a(t)³) ∫_0^∞ F(t, p) p² dp`. -/
theorem flrwCurrentJ0_eq_flrwSymmetricJ0Radial (a : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (t : ℝ) (ha : 0 < a t) (x : Fin 3 → ℝ) :
    flrwCurrentJ0 a t x (fun s _ v ↦ F s ((a s) ^ 2 * flrwSpatialNorm v)) =
      flrwSymmetricJ0Radial a F t := by
  unfold flrwCurrentJ0 flrwSymmetricJ0Radial
  have hnorm : ∀ v : Fin 3 → ℝ,
      flrwSpatialNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ := fun v ↦ by
    simp [flrwSpatialNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  have htrans := (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    (fun u : EuclideanSpace ℝ (Fin 3) ↦ F t ((a t) ^ 2 * ‖u‖))
  rw [htrans, MeasureTheory.integral_fun_norm_addHaar
    (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun r ↦ F t ((a t) ^ 2 * r)),
    finrank_euclideanSpace_fin]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = Real.pi * 4 / 3 := by
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_three,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [hvol, nsmul_eq_mul, smul_eq_mul]
  let b : ℝ := (a t) ^ 2
  have hb : 0 < b := sq_pos_of_pos ha
  have hb_ne : b ≠ 0 := hb.ne'
  have hrad_congr :
      (∫ r in Set.Ioi (0 : ℝ), r ^ (3 - 1) • F t ((a t) ^ 2 * r)) =
        (b ^ 2)⁻¹ * ∫ r in Set.Ioi (0 : ℝ), F t (b * r) * (b * r) ^ 2 := by
    have hpt : (fun r : ℝ ↦ r ^ (3 - 1) • F t ((a t) ^ 2 * r)) =
        fun r ↦ (b ^ 2)⁻¹ * (F t (b * r) * (b * r) ^ 2) := by
      ext r
      dsimp only [b]
      rw [smul_eq_mul]
      field_simp [ha.ne']
    rw [hpt, MeasureTheory.integral_const_mul]
  rw [hrad_congr, MeasureTheory.integral_comp_mul_left_Ioi (fun p : ℝ ↦ F t p * p ^ 2) 0 hb,
    mul_zero, smul_eq_mul]
  dsimp only [b]
  field_simp [ha.ne']
  ring

/-- Total average number of occupied trajectories `𝓝(Σ_t) = a(t)³ ∫_{ℝ³} 𝒥⁰(t, x) d³x` on a
cosmological time slice `Σ_t = {x⁰ = t}` (Section 4.1, line 927). -/
def flrwTotalTrajectories (a : ℝ → ℝ) (t : ℝ)
    (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) : ℝ :=
  (a t) ^ 3 * ∫ x : Fin 3 → ℝ, flrwCurrentJ0 a t x f

/-- Renormalized comoving particle number density `n(Σ_t) := a(t)³ 𝒥⁰(t)` on non-compact spatial
slices `Σ_t` (Section 4.1, line 947). -/
def flrwRenormalizedNumberDensity (a J0 : ℝ → ℝ) (t : ℝ) : ℝ :=
  (a t) ^ 3 * J0 t

/-- For `E(3)`-symmetric solutions, `n(Σ_t) = a(t)³ 𝒥⁰(t) = 4π ∫_0^∞ p² F(t, p) dp`
(Section 4.1, line 947). -/
theorem flrwRenormalizedNumberDensity_eq_radial_integral (a : ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (t : ℝ) (ha : a t ≠ 0) :
    flrwRenormalizedNumberDensity a (flrwSymmetricJ0Radial a F) t =
      4 * Real.pi * ∫ p in Set.Ioi (0 : ℝ), p ^ 2 * F t p := by
  simp only [flrwRenormalizedNumberDensity, flrwSymmetricJ0Radial]
  have ha3 : (a t) ^ 3 ≠ 0 := pow_ne_zero 3 ha
  have hmul : (a t) ^ 3 * (4 * Real.pi / (a t) ^ 3) = 4 * Real.pi := by
    field_simp [ha3]
  have hint :
      (∫ p in Set.Ioi (0 : ℝ), F t p * p ^ 2) = ∫ p in Set.Ioi (0 : ℝ), p ^ 2 * F t p := by
    refine setIntegral_congr_fun measurableSet_Ioi fun p _ ↦ mul_comm _ _
  rw [← mul_assoc, hmul, hint]

/-- Radial momentum-space Fokker–Planck flux
`Ψ(t, p) = (σ² a(t) / (2 m²)) p² √(m² a(t)² + p²) ∂_p F(t, p)`
whose `p`-derivative equals `p² ∂_t F(t, p)` along solutions of `SatisfiesFLRWReducedMomentumFPOf`
(Section 4.1, lines 908–949). -/
def flrwRadialMomentumFlux (m σ : ℝ) (a : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (t p : ℝ) : ℝ :=
  (σ ^ 2 * a t / (2 * m ^ 2)) *
    (p ^ 2 * Real.sqrt (m ^ 2 * (a t) ^ 2 + p ^ 2) * deriv (F t) p)

/-- Equivalence of `flrwRadialMomentumFlux` with the divergence form
`(σ² / 2) (p² / v⁰(t, p)) (a(t)² + p² / m²) ∂_p F(t, p)` where `v⁰ = a⁻¹ √(m² a² + p²)`
(Section 4.1, lines 908–912). -/
theorem flrwRadialMomentumFlux_eq_v0_form {m : ℝ} (hm : 0 < m) (σ : ℝ) (a : ℝ → ℝ)
    (F : ℝ → ℝ → ℝ) (t p : ℝ) (ha : 0 < a t) :
    flrwRadialMomentumFlux m σ a F t p =
      (σ ^ 2 / 2) *
        ((p ^ 2 / ((a t)⁻¹ * Real.sqrt (m ^ 2 * (a t) ^ 2 + p ^ 2))) *
          ((a t) ^ 2 + p ^ 2 / m ^ 2) * deriv (F t) p) := by
  unfold flrwRadialMomentumFlux
  have harg_pos : 0 < m ^ 2 * (a t) ^ 2 + p ^ 2 := by positivity
  set E : ℝ := Real.sqrt (m ^ 2 * (a t) ^ 2 + p ^ 2)
  have hE_ne : E ≠ 0 := (Real.sqrt_pos.mpr harg_pos).ne'
  have hE_sq : E ^ 2 = m ^ 2 * (a t) ^ 2 + p ^ 2 := Real.sq_sqrt harg_pos.le
  field_simp [hm.ne', ha.ne', hE_ne]
  rw [hE_sq]
  ring

/-- **Radial Divergence Identity for the Reduced FLRW Fokker–Planck PDE (lines 908–949)**:
For any solution `F` of `SatisfiesFLRWReducedMomentumFPOf m σ a F` (`m > 0`, `a(t) > 0`,
`F(t, ·) ∈ C²`), the `p`-derivative of `flrwRadialMomentumFlux m σ a F t` on `(0, ∞)` equals
`p² ∂_t F(t, p)`. -/
theorem hasDerivAt_flrwRadialMomentumFlux {m σ : ℝ} (hm : 0 < m) {a : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {t p : ℝ} (ha : 0 < a t) (hFt : ContDiff ℝ 2 (F t))
    (hfp : SatisfiesFLRWReducedMomentumFPOf m σ a F) (hp : 0 < p) :
    HasDerivAt (flrwRadialMomentumFlux m σ a F t) (p ^ 2 * deriv (fun s ↦ F s p) t) p := by
  unfold flrwRadialMomentumFlux
  have harg_pos : 0 < m ^ 2 * (a t) ^ 2 + p ^ 2 := by positivity
  have hsq_d : HasDerivAt (fun q : ℝ ↦ m ^ 2 * (a t) ^ 2 + q ^ 2) (0 + 2 * p) p :=
    (hasDerivAt_const p (m ^ 2 * (a t) ^ 2)).add (hasDerivAt_sq p)
  have hE_d := (Real.hasDerivAt_sqrt harg_pos.ne').comp p hsq_d
  have hp2E_d := (hasDerivAt_sq p).mul hE_d
  have hdF_diff : DifferentiableAt ℝ (deriv (F t)) p :=
    ((hFt.deriv' (n := 1)).differentiable (by decide)) p
  have hprod_d := (hp2E_d.mul hdF_diff.hasDerivAt).const_mul (σ ^ 2 * a t / (2 * m ^ 2))
  refine hprod_d.congr_deriv ?_
  dsimp only [Function.comp_def, Pi.mul_apply]
  set E : ℝ := Real.sqrt (m ^ 2 * (a t) ^ 2 + p ^ 2)
  have hE_ne : E ≠ 0 := (Real.sqrt_pos.mpr harg_pos).ne'
  have hE_sq : E ^ 2 = m ^ 2 * (a t) ^ 2 + p ^ 2 := Real.sq_sqrt harg_pos.le
  have hpde := hfp t p hp
  change (a t)⁻¹ * E * deriv (fun s ↦ F s p) t = _ at hpde
  have hdt_eq : deriv (fun s ↦ F s p) t =
      (a t / E) * ((σ ^ 2 / 2) *
        (((a t) ^ 2 + p ^ 2 / m ^ 2) * deriv (deriv (F t)) p +
          (2 * (a t) ^ 2 / p + 3 * p / m ^ 2) * deriv (F t) p)) := by
    calc deriv (fun s ↦ F s p) t
        = ((a t)⁻¹ * E)⁻¹ * ((a t)⁻¹ * E * deriv (fun s ↦ F s p) t) := by
            field_simp [ha.ne', hE_ne]
      _ = (a t / E) * ((σ ^ 2 / 2) *
            (((a t) ^ 2 + p ^ 2 / m ^ 2) * deriv (deriv (F t)) p +
              (2 * (a t) ^ 2 / p + 3 * p / m ^ 2) * deriv (F t) p)) := by
            rw [hpde]; field_simp [ha.ne', hE_ne]
  rw [hdt_eq]
  field_simp [hm.ne', ha.ne', hp.ne', hE_ne]
  rw [hE_sq]
  ring

/-- **FLRW cosmological particle-number conservation (Section 4.1, lines 908–949)**:
Let `F : ℝ → ℝ → ℝ` be a `C²` solution of the reduced `(x⁰, p)` FLRW Fokker–Planck PDE
`SatisfiesFLRWReducedMomentumFPOf m σ a F` (`m > 0`, `a(t) > 0`) with integrable second radial
moment `p² F(t, p)` on `(0, ∞)`, locally integrable time-derivative domination, and vanishing
radial diffusive flux `p² √(m² a(t)² + p²) ∂_p F(t, p) → 0` as `p → ∞`. Then:
1. The cosmological current divergence vanishes identically:
   `a(t)⁻³ ∂_t (a(t)³ 𝒥⁰(t)) = 0` (`main.tex:935`),
2. The radial renormalized number density `n(Σ_t) = a(t)³ flrwSymmetricJ0Radial a F t` is
   conserved across all cosmic times `t₁, t₂`, and
3. For the `E(3)`-symmetric 3D distribution `f(t, x, v) = F(t, a(t)² ‖v‖)`,
   `a(t₁)³ 𝒥⁰(t₁, x₀) = a(t₂)³ 𝒥⁰(t₂, x₀)` (`main.tex:939, 947`). -/
theorem flrw_conserved_number_density {m σ : ℝ} (hm : 0 < m) (a : ℝ → ℝ) (ha : ∀ t : ℝ, 0 < a t)
    (F : ℝ → ℝ → ℝ) (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hfp : SatisfiesFLRWReducedMomentumFPOf m σ a F)
    (hF_int : ∀ t : ℝ, IntegrableOn (fun p ↦ p ^ 2 * F t p) (Set.Ioi 0))
    (hdom : ∀ t₀ : ℝ, ∃ ε > 0, ∃ bound : ℝ → ℝ, IntegrableOn bound (Set.Ioi 0) ∧
      ∀ t ∈ Metric.ball t₀ ε, ∀ p ∈ Set.Ioi (0 : ℝ),
        |p ^ 2 * deriv (fun s ↦ F s p) t| ≤ bound p)
    (hdecay : ∀ t : ℝ, Filter.Tendsto
      (fun p ↦ p ^ 2 * Real.sqrt (m ^ 2 * (a t) ^ 2 + p ^ 2) * deriv (F t) p)
      Filter.atTop (𝓝 0))
    (x₀ : Fin 3 → ℝ) (t₁ t₂ : ℝ) :
    let f_sym : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ :=
      fun s _ v ↦ F s ((a s) ^ 2 * flrwSpatialNorm v)
    (∀ t : ℝ,
      (a t)⁻¹ ^ 3 *
        deriv (fun s ↦ flrwRenormalizedNumberDensity a (fun r ↦ flrwCurrentJ0 a r x₀ f_sym) s) t =
          0) ∧
      flrwRenormalizedNumberDensity a (flrwSymmetricJ0Radial a F) t₁ =
        flrwRenormalizedNumberDensity a (flrwSymmetricJ0Radial a F) t₂ ∧
      flrwRenormalizedNumberDensity a (fun s ↦ flrwCurrentJ0 a s x₀ f_sym) t₁ =
        flrwRenormalizedNumberDensity a (fun s ↦ flrwCurrentJ0 a s x₀ f_sym) t₂ := by
  intro f_sym
  have hF_t : ∀ t : ℝ, ContDiff ℝ 2 (F t) := fun t ↦
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hI_deriv0 : ∀ t₀ : ℝ, HasDerivAt (fun s ↦ ∫ p in Set.Ioi (0 : ℝ), p ^ 2 * F s p) 0 t₀ := by
    intro t₀
    obtain ⟨ε, hε, bound, hbound_int, hbound⟩ := hdom t₀
    let μ := (volume : Measure ℝ).restrict (Set.Ioi 0)
    have hdt_cont : Continuous (fun p : ℝ ↦ p ^ 2 * deriv (fun r ↦ F r p) t₀) := by
      have heq : ∀ p : ℝ, deriv (fun r ↦ F r p) t₀ =
          fderiv ℝ (Function.uncurry F) (t₀, p) ((1 : ℝ), (0 : ℝ)) := fun p ↦ by
        have h1 := (hF.differentiable (by decide) (t₀, p)).hasFDerivAt.comp_hasDerivAt t₀
          (hasDerivAt_prodMk (hasDerivAt_id t₀) (hasDerivAt_const t₀ p))
        exact h1.deriv
      simp_rw [heq]
      exact (continuous_id.pow 2).mul
        ((((hF.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous).comp
          (continuous_const.prodMk continuous_id))
    have hdom_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun s p ↦ p ^ 2 * F s p)
      (F' := fun s p ↦ p ^ 2 * deriv (fun r ↦ F r p) s)
      (Metric.ball_mem_nhds t₀ hε)
      (Filter.Eventually.of_forall fun s ↦ (hF_int s).aestronglyMeasurable)
      (hF_int t₀)
      hdt_cont.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun p hp s hs ↦ by
        rw [Real.norm_eq_abs]; exact hbound s hs p hp)
      hbound_int
      (Filter.Eventually.of_forall fun p s _ ↦ by
        have hdf : DifferentiableAt ℝ (fun r ↦ F r p) s := by
          change DifferentiableAt ℝ ((Function.uncurry F) ∘ fun r ↦ (r, p)) s
          exact (hF.differentiable (by decide) (s, p)).comp s
            (differentiableAt_id.prodMk (differentiableAt_const p))
        exact hdf.hasDerivAt.const_mul (p ^ 2))
    have hflux_cont : Continuous (flrwRadialMomentumFlux m σ a F t₀) := by
      unfold flrwRadialMomentumFlux
      exact continuous_const.mul
        (((continuous_id.pow 2).mul
            (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))).mul
          ((hF_t t₀).deriv' (n := 1)).continuous)
    have hflux_tendsto :
        Filter.Tendsto (flrwRadialMomentumFlux m σ a F t₀) Filter.atTop (𝓝 0) := by
      unfold flrwRadialMomentumFlux
      simpa only [mul_zero] using tendsto_const_nhds.mul (hdecay t₀)
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
      hflux_cont.continuousAt.continuousWithinAt
      (fun p hp ↦ hasDerivAt_flrwRadialMomentumFlux hm (ha t₀) (hF_t t₀) hfp hp)
      hdom_res.1 hflux_tendsto
    have hflux0 : flrwRadialMomentumFlux m σ a F t₀ 0 = 0 := by
      simp [flrwRadialMomentumFlux]
    rw [hflux0, sub_zero] at hftc
    have hd := hdom_res.2
    dsimp only [μ] at hd
    rwa [hftc] at hd
  have hn_eq_rad : flrwRenormalizedNumberDensity a (flrwSymmetricJ0Radial a F) =
      fun s ↦ 4 * Real.pi * ∫ p in Set.Ioi (0 : ℝ), p ^ 2 * F s p :=
    funext fun s ↦ flrwRenormalizedNumberDensity_eq_radial_integral a F s (ha s).ne'
  have hn_eq_cur :
      (fun s ↦ flrwRenormalizedNumberDensity a (fun r ↦ flrwCurrentJ0 a r x₀ f_sym) s) =
        flrwRenormalizedNumberDensity a (flrwSymmetricJ0Radial a F) :=
    funext fun s ↦ congrArg ((a s) ^ 3 * ·)
      (flrwCurrentJ0_eq_flrwSymmetricJ0Radial a F s (ha s) x₀)
  have hn_deriv0 : ∀ t : ℝ,
      HasDerivAt (flrwRenormalizedNumberDensity a (flrwSymmetricJ0Radial a F)) 0 t := fun t ↦ by
    rw [hn_eq_rad]
    simpa only [mul_zero] using (hI_deriv0 t).const_mul (4 * Real.pi)
  have hn_const :
      flrwRenormalizedNumberDensity a (flrwSymmetricJ0Radial a F) t₁ =
        flrwRenormalizedNumberDensity a (flrwSymmetricJ0Radial a F) t₂ :=
    is_const_of_deriv_eq_zero
      (fun t ↦ (hn_deriv0 t).differentiableAt)
      (fun t ↦ (hn_deriv0 t).deriv) t₁ t₂
  refine ⟨fun t ↦ ?_, hn_const, ?_⟩
  · rw [hn_eq_cur, (hn_deriv0 t).deriv, mul_zero]
  · simp_rw [congrFun hn_eq_cur, hn_const]

end FLRWSpacetime

/-! ### 2. Exterior Schwarzschild Spacetime (Section 4.2) -/

section SchwarzschildSpacetime

/-- Spatial squared norm `v² = (r / (r - r_s)) (v^r)² + r² ((v^θ)² + sin²θ (v^φ)²)` on the
exterior Schwarzschild spacetime `M = ℝ × (r_s, ∞) × 𝕊²` (Section 4.2, line 968). -/
@[expose] def schwarzschildSpatialNormSq (r_s r θ vr vθ vφ : ℝ) : ℝ :=
  (r / (r - r_s)) * vr ^ 2 + r ^ 2 * (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2)

/-- Mass-shell temporal velocity `v^t = √((r / (r - r_s)) (m² + v²))` on `U^m M` (line 963). -/
@[expose] def schwarzschildTimeVel (m r_s r θ vr vθ vφ : ℝ) : ℝ :=
  Real.sqrt ((r / (r - r_s)) * (m ^ 2 + schwarzschildSpatialNormSq r_s r θ vr vθ vφ))

/-- Mass-shell constraint `-(1 - r_s / r) (v^t)² + (1 - r_s / r)⁻¹ (v^r)² + r²((v^θ)² + sin²θ(v^φ)²)
= -m²` for `r > r_s` and `r ≠ 0`. -/
theorem schwarzschild_mass_shell_constraint
    {m r_s r θ vr vθ vφ : ℝ} (hr_pos : 0 < r) (hr_gt : r_s < r) :
    -(1 - r_s / r) * (schwarzschildTimeVel m r_s r θ vr vθ vφ) ^ 2 +
        (1 - r_s / r)⁻¹ * vr ^ 2 + r ^ 2 * (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) =
      -(m ^ 2) := by
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hdiff_pos : 0 < r - r_s := sub_pos.mpr hr_gt
  have hdiff_ne : r - r_s ≠ 0 := hdiff_pos.ne'
  have hrad_nonneg : 0 ≤ (r / (r - r_s)) *
      (m ^ 2 + schwarzschildSpatialNormSq r_s r θ vr vθ vφ) := by
    apply mul_nonneg (div_nonneg hr_pos.le hdiff_pos.le)
    refine add_nonneg (sq_nonneg m) ?_
    unfold schwarzschildSpatialNormSq
    exact add_nonneg
      (mul_nonneg (div_nonneg hr_pos.le hdiff_pos.le) (sq_nonneg vr))
      (mul_nonneg (sq_nonneg r) (add_nonneg (sq_nonneg vθ)
        (mul_nonneg (sq_nonneg (Real.sin θ)) (sq_nonneg vφ))))
  simp only [schwarzschildTimeVel]
  rw [Real.sq_sqrt hrad_nonneg]
  simp only [schwarzschildSpatialNormSq]
  field_simp [hr_ne, hdiff_ne]
  ring

/-- Angular momentum norm `ℓ = r² √((v^θ)² + sin²θ (v^φ)²)` on `U^m M` (line 998). -/
def schwarzschildAngMom (r θ vθ vφ : ℝ) : ℝ :=
  r ^ 2 * Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2)

/-- Angular momentum squared `ℓ² = r⁴ ((v^θ)² + sin²θ (v^φ)²)` on `U^m M` (line 998). -/
def schwarzschildAngMomSq (r θ vθ vφ : ℝ) : ℝ :=
  r ^ 4 * (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2)

/-- Killing conserved quantity `C^{ξ_1}` for the `𝔰𝔬(3)` rotational Killing field
`ξ_1 = sin φ ∂_θ + cot θ cos φ ∂_φ` (Section 4.2, line 972). -/
def schwarzschildKillingConserved1 (r θ φ vθ vφ : ℝ) : ℝ :=
  r ^ 2 * Real.sin φ * vθ + r ^ 2 * Real.sin θ * Real.cos θ * Real.cos φ * vφ

/-- Killing conserved quantity `C^{ξ_2}` for the `𝔰𝔬(3)` rotational Killing field
`ξ_2 = cos φ ∂_θ - cot θ sin φ ∂_φ` (Section 4.2, line 973). -/
def schwarzschildKillingConserved2 (r θ φ vθ vφ : ℝ) : ℝ :=
  r ^ 2 * Real.cos φ * vθ - r ^ 2 * Real.sin θ * Real.cos θ * Real.sin φ * vφ

/-- Killing conserved quantity `C^{ξ_3} = r² sin²θ v^φ` for the `𝔰𝔬(3)` rotational Killing field
`ξ_3 = ∂_φ` (Section 4.2, line 975). -/
def schwarzschildKillingConserved3 (r θ vφ : ℝ) : ℝ :=
  r ^ 2 * Real.sin θ ^ 2 * vφ

/-- **Identity `ℓ² = δ_{ij} C^{ξ_i} C^{ξ_j}` (Section 4.2, line 1001)**:
The sum of squares of the three `𝔰𝔬(3)` Killing conserved quantities equals
`ℓ² = r⁴ ((v^θ)² + sin²θ (v^φ)²)`. -/
theorem schwarzschildAngMomSq_eq_killing_sum (r θ φ vθ vφ : ℝ) :
    (schwarzschildKillingConserved1 r θ φ vθ vφ) ^ 2 +
        (schwarzschildKillingConserved2 r θ φ vθ vφ) ^ 2 +
        (schwarzschildKillingConserved3 r θ vφ) ^ 2 =
      schwarzschildAngMomSq r θ vθ vφ := by
  simp only [schwarzschildKillingConserved1, schwarzschildKillingConserved2,
    schwarzschildKillingConserved3, schwarzschildAngMomSq]
  have htrig1 : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  have htrig2 : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  linear_combination
    (r ^ 4 * vθ ^ 2 + r ^ 4 * Real.sin θ ^ 2 * Real.cos θ ^ 2 * vφ ^ 2) * htrig1 +
      r ^ 4 * Real.sin θ ^ 2 * vφ ^ 2 * htrig2

/-- Complete lifts `ξ^{\mathrm{ct}}_1, ξ^{\mathrm{ct}}_2` annihilate `ℓ²`
(`𝓛_{ξ^{\mathrm{ct}}_k} ℓ² = 0`, line 1003) using actual `deriv` partial derivatives. -/
theorem schwarzschildRotationLift_angMomSq (r θ φ vθ vφ : ℝ) (hsin : Real.sin θ ≠ 0) :
    let cotθ := Real.cos θ / Real.sin θ
    (Real.sin φ * deriv (fun θ' ↦ schwarzschildAngMomSq r θ' vθ vφ) θ +
        (vφ * Real.cos φ) * deriv (fun vθ' ↦ schwarzschildAngMomSq r θ vθ' vφ) vθ -
        (vθ * (1 + cotθ ^ 2) * Real.cos φ + vφ * cotθ * Real.sin φ) *
          deriv (fun vφ' ↦ schwarzschildAngMomSq r θ vθ vφ') vφ = 0) ∧
      (Real.cos φ * deriv (fun θ' ↦ schwarzschildAngMomSq r θ' vθ vφ) θ +
        (-vφ * Real.sin φ) * deriv (fun vθ' ↦ schwarzschildAngMomSq r θ vθ' vφ) vθ +
        (vθ * (1 + cotθ ^ 2) * Real.sin φ - vφ * cotθ * Real.cos φ) *
          deriv (fun vφ' ↦ schwarzschildAngMomSq r θ vθ vφ') vφ = 0) := by
  intro cotθ
  have hdθ : deriv (fun θ' ↦ schwarzschildAngMomSq r θ' vθ vφ) θ =
      2 * r ^ 4 * Real.sin θ * Real.cos θ * vφ ^ 2 := by
    have h1 : HasDerivAt (fun θ' ↦ schwarzschildAngMomSq r θ' vθ vφ)
        (r ^ 4 * (0 + (2 * Real.sin θ * Real.cos θ) * vφ ^ 2)) θ := by
      unfold schwarzschildAngMomSq
      convert (((hasDerivAt_const θ (vθ ^ 2)).add
        (((Real.hasDerivAt_sin θ).pow 2).mul_const (vφ ^ 2)))).const_mul (r ^ 4) using 1
      norm_num
    rw [h1.deriv]; ring
  have hdvθ : deriv (fun vθ' ↦ schwarzschildAngMomSq r θ vθ' vφ) vθ = 2 * r ^ 4 * vθ := by
    have h1 : HasDerivAt (fun vθ' ↦ schwarzschildAngMomSq r θ vθ' vφ)
        (r ^ 4 * ((2 * vθ) + 0)) vθ := by
      unfold schwarzschildAngMomSq
      convert ((hasDerivAt_sq vθ).add
        (hasDerivAt_const vθ (Real.sin θ ^ 2 * vφ ^ 2))).const_mul (r ^ 4) using 1
    rw [h1.deriv]; ring
  have hdvφ : deriv (fun vφ' ↦ schwarzschildAngMomSq r θ vθ vφ') vφ =
      2 * r ^ 4 * Real.sin θ ^ 2 * vφ := by
    have h1 : HasDerivAt (fun vφ' ↦ schwarzschildAngMomSq r θ vθ vφ')
        (r ^ 4 * (0 + Real.sin θ ^ 2 * (2 * vφ))) vφ := by
      unfold schwarzschildAngMomSq
      convert ((hasDerivAt_const vφ (vθ ^ 2)).add
        ((hasDerivAt_sq vφ).const_mul (Real.sin θ ^ 2))).const_mul (r ^ 4) using 1
    rw [h1.deriv]; ring
  rw [hdθ, hdvθ, hdvφ]
  have hcot : 1 + cotθ ^ 2 = (Real.sin θ ^ 2)⁻¹ := by
    dsimp only [cotθ]
    have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    field_simp [hsin]
    linarith
  refine ⟨?_, ?_⟩
  · rw [hcot]; dsimp only [cotθ]; field_simp [hsin]; ring
  · rw [hcot]; dsimp only [cotθ]; field_simp [hsin]; ring

/-- Exterior Schwarzschild geodesic spray `(L_m f)(t, r, θ, φ, vr, vθ, vφ)` on `U^m M`
using actual `deriv` partial derivatives (Section 4.2, lines 963–965). -/
@[expose] def schwarzschildGeodesicSprayOf (m r_s : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t r θ φ vr vθ vφ : ℝ) : ℝ :=
  schwarzschildTimeVel m r_s r θ vr vθ vφ * deriv (fun s ↦ f s r θ φ vr vθ vφ) t +
    vr * deriv (fun r' ↦ f t r' θ φ vr vθ vφ) r +
    vθ * deriv (fun θ' ↦ f t r θ' φ vr vθ vφ) θ +
    vφ * deriv (fun φ' ↦ f t r θ φ' vr vθ vφ) φ -
    (1 / (2 * r ^ 2)) *
      (r_s * m ^ 2 + (3 * r_s - 2 * r) * r ^ 2 * (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2)) *
      deriv (fun vr' ↦ f t r θ φ vr' vθ vφ) vr -
    (1 / r) * (2 * vr * vθ - r * Real.sin θ * Real.cos θ * vφ ^ 2) *
      deriv (fun vθ' ↦ f t r θ φ vr vθ' vφ) vθ -
    (1 / r) * (2 * vr * vφ + 2 * r * vθ * vφ * (Real.cos θ / Real.sin θ)) *
      deriv (fun vφ' ↦ f t r θ φ vr vθ vφ') vφ

/-- Exterior Schwarzschild vertical Laplacian `(Δ^{\mathrm{ver}}_m f)(t, r, θ, φ, vr, vθ, vφ)` on
`U^m M` (`h_{ab} = diag((1 - r_s/r)⁻¹, r², r² sin²θ)`) using actual `deriv` partial derivatives. -/
@[expose] def schwarzschildVerticalLaplacianOf (m r_s : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t r θ φ vr vθ vφ : ℝ) : ℝ :=
  (1 - r_s / r + vr ^ 2 / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t r θ φ w vθ vφ) u) vr +
    (1 / r ^ 2 + vθ ^ 2 / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t r θ φ vr w vφ) u) vθ +
    (1 / (r ^ 2 * Real.sin θ ^ 2) + vφ ^ 2 / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t r θ φ vr vθ w) u) vφ +
    (2 * vr * vθ / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t r θ φ u w vφ) vθ) vr +
    (2 * vr * vφ / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t r θ φ u vθ w) vφ) vr +
    (2 * vθ * vφ / m ^ 2) *
      deriv (fun u ↦ deriv (fun w ↦ f t r θ φ vr u w) vφ) vθ +
    (3 * vr / m ^ 2) * deriv (fun w ↦ f t r θ φ w vθ vφ) vr +
    (3 * vθ / m ^ 2) * deriv (fun w ↦ f t r θ φ vr w vφ) vθ +
    (3 * vφ / m ^ 2) * deriv (fun w ↦ f t r θ φ vr vθ w) vφ

/-- Full exterior Schwarzschild Fokker–Planck equation `L_m f = (σ² / 2) Δ^{\mathrm{ver}}_m f`. -/
@[expose] def SatisfiesSchwarzschildFokkerPlanckOf (m σ r_s : ℝ)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (t r θ φ vr vθ vφ : ℝ), r_s < r → Real.sin θ ≠ 0 →
    schwarzschildGeodesicSprayOf m r_s f t r θ φ vr vθ vφ =
      (σ ^ 2 / 2) * schwarzschildVerticalLaplacianOf m r_s f t r θ φ vr vθ vφ

/-- Along the exterior Schwarzschild geodesic spray `L_m` (lines 963–965), `ℓ²` is conserved
(`𝓛_{L_m} ℓ² = 0`, line 1003) using actual `deriv` partial derivatives. -/
theorem schwarzschildGeodesicSpray_angMomSq (m r_s t r θ φ vr vθ vφ : ℝ)
    (hr : r ≠ 0) (hsin : Real.sin θ ≠ 0) :
    schwarzschildGeodesicSprayOf m r_s
      (fun _ r' θ' _ _ vθ' vφ' ↦ schwarzschildAngMomSq r' θ' vθ' vφ') t r θ φ vr vθ vφ = 0 := by
  have hdt : deriv (fun _ : ℝ ↦ schwarzschildAngMomSq r θ vθ vφ) t = 0 := deriv_const t _
  have hdφ : deriv (fun _ : ℝ ↦ schwarzschildAngMomSq r θ vθ vφ) φ = 0 := deriv_const φ _
  have hdvr : deriv (fun _ : ℝ ↦ schwarzschildAngMomSq r θ vθ vφ) vr = 0 := deriv_const vr _
  have hdr : deriv (fun r' ↦ schwarzschildAngMomSq r' θ vθ vφ) r =
      4 * r ^ 3 * (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) := by
    have h1 : HasDerivAt (fun r' ↦ schwarzschildAngMomSq r' θ vθ vφ)
        ((4 * r ^ 3) * (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2)) r := by
      unfold schwarzschildAngMomSq
      exact (hasDerivAt_pow4 r).mul_const (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2)
    rw [h1.deriv]
  have hdθ : deriv (fun θ' ↦ schwarzschildAngMomSq r θ' vθ vφ) θ =
      2 * r ^ 4 * Real.sin θ * Real.cos θ * vφ ^ 2 := by
    have h1 : HasDerivAt (fun θ' ↦ schwarzschildAngMomSq r θ' vθ vφ)
        (r ^ 4 * (0 + (2 * Real.sin θ * Real.cos θ) * vφ ^ 2)) θ := by
      unfold schwarzschildAngMomSq
      convert ((hasDerivAt_const θ (vθ ^ 2)).add
        (((Real.hasDerivAt_sin θ).pow 2).mul_const (vφ ^ 2))).const_mul (r ^ 4) using 1
      norm_num
    rw [h1.deriv]; ring
  have hdvθ : deriv (fun vθ' ↦ schwarzschildAngMomSq r θ vθ' vφ) vθ = 2 * r ^ 4 * vθ := by
    have h1 : HasDerivAt (fun vθ' ↦ schwarzschildAngMomSq r θ vθ' vφ)
        (r ^ 4 * ((2 * vθ) + 0)) vθ := by
      unfold schwarzschildAngMomSq
      convert ((hasDerivAt_sq vθ).add
        (hasDerivAt_const vθ (Real.sin θ ^ 2 * vφ ^ 2))).const_mul (r ^ 4) using 1
    rw [h1.deriv]; ring
  have hdvφ : deriv (fun vφ' ↦ schwarzschildAngMomSq r θ vθ vφ') vφ =
      2 * r ^ 4 * Real.sin θ ^ 2 * vφ := by
    have h1 : HasDerivAt (fun vφ' ↦ schwarzschildAngMomSq r θ vθ vφ')
        (r ^ 4 * (0 + Real.sin θ ^ 2 * (2 * vφ))) vφ := by
      unfold schwarzschildAngMomSq
      convert ((hasDerivAt_const vφ (vθ ^ 2)).add
        ((hasDerivAt_sq vφ).const_mul (Real.sin θ ^ 2))).const_mul (r ^ 4) using 1
    rw [h1.deriv]; ring
  simp only [schwarzschildGeodesicSprayOf, hdt, hdφ, hdvr, hdr, hdθ, hdvθ, hdvφ,
    mul_zero, add_zero, sub_zero]
  have hr4 : (1 / r) * r ^ 4 = r ^ 3 := by
    calc (1 / r) * r ^ 4 = (r⁻¹ * r) * r ^ 3 := by ring
      _ = 1 * r ^ 3 := by rw [inv_mul_cancel₀ hr]
      _ = r ^ 3 := one_mul _
  have hsin_inv : (Real.cos θ / Real.sin θ) * Real.sin θ ^ 2 =
      Real.cos θ * Real.sin θ := by
    calc (Real.cos θ / Real.sin θ) * Real.sin θ ^ 2
        = Real.cos θ * ((Real.sin θ)⁻¹ * Real.sin θ) * Real.sin θ := by ring
      _ = Real.cos θ * 1 * Real.sin θ := by rw [inv_mul_cancel₀ hsin]
      _ = Real.cos θ * Real.sin θ := by ring
  linear_combination
    -(2 * (2 * vr * vθ - r * Real.sin θ * Real.cos θ * vφ ^ 2) * vθ +
        2 * (2 * vr * vφ + 2 * r * vθ * vφ * (Real.cos θ / Real.sin θ)) *
          Real.sin θ ^ 2 * vφ) * hr4 -
      4 * r ^ 4 * vθ * vφ ^ 2 * hsin_inv

/-- Symmetry-reduced exterior Schwarzschild Fokker–Planck PDE (Eq. (23), `main.tex:1008`) for
`(ℝ ⊕ 𝔰𝔬(3))`-invariant functions `F(r, v^r, ℓ)` using actual `deriv` partial derivatives
(Section 4.2, lines 1008–1014). -/
def SatisfiesSchwarzschildReducedFPOf (m σ r_s : ℝ)
    (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (r vr l : ℝ), 0 < r → r_s < r → 0 < l →
    vr * deriv (fun r' ↦ F r' vr l) r +
        ((2 * r - 3 * r_s) * l ^ 2 - m ^ 2 * r_s * r ^ 2) / (2 * r ^ 4) *
          deriv (fun vr' ↦ F r vr' l) vr =
      (σ ^ 2 / 2) *
        ((r ^ 2 + l ^ 2 / m ^ 2) * deriv (fun u ↦ deriv (fun w ↦ F r vr w) u) l +
          (r ^ 2 / l + 3 * l / m ^ 2) * deriv (fun w ↦ F r vr w) l +
          (1 - r_s / r + vr ^ 2 / m ^ 2) * deriv (fun u ↦ deriv (fun w ↦ F r w l) u) vr +
          (2 * l * vr / m ^ 2) * deriv (fun u ↦ deriv (fun w ↦ F r u w) l) vr +
          (3 * vr / m ^ 2) * deriv (fun w ↦ F r w l) vr)

private lemma differentiable_partial_snd {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G) (y : ℝ) :
    Differentiable ℝ (fun x ↦ deriv (fun y' ↦ G (x, y')) y) := by
  have heq : (fun x ↦ deriv (fun y' ↦ G (x, y')) y) =
      fun x ↦ fderiv ℝ G (x, y) ((0 : ℝ), (1 : ℝ)) := by
    ext x
    have h1 := (hG.differentiable (by decide) (x, y)).hasFDerivAt.comp_hasDerivAt y
      (hasDerivAt_prodMk (hasDerivAt_const y x) (hasDerivAt_id y))
    exact h1.deriv
  rw [heq]
  exact (((hG.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable
    (by decide)).comp (differentiable_id.prodMk (differentiable_const y))

/-- **Exterior Schwarzschild symmetry reduction (Eq. (23), Section 4.2, lines 1008–1014)**:
If an `(ℝ ⊕ 𝔰𝔬(3))`-invariant function `f(t, r, θ, φ, vr, vθ, vφ) = F(r, vr, ℓ)` (`F` twice
continuously differentiable, `ℓ = r² √((v^θ)² + sin²θ (v^φ)²)`) solves the exterior Schwarzschild
Fokker–Planck equation `SatisfiesSchwarzschildFokkerPlanckOf m σ r_s f`, then `F` solves the
reduced PDE Eq. (23) (`SatisfiesSchwarzschildReducedFPOf m σ r_s F`). -/
theorem schwarzschild_symmetric_fp_reduction
    {m σ r_s : ℝ} (hm : 0 < m)
    (F : ℝ → ℝ → ℝ → ℝ)
    (hF : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2))
    (hfp : SatisfiesSchwarzschildFokkerPlanckOf m σ r_s
      (fun _ r θ _ vr vθ vφ ↦ F r vr (schwarzschildAngMom r θ vθ vφ))) :
    SatisfiesSchwarzschildReducedFPOf m σ r_s F := by
  intro r vr l hr_pos hr_gt hl_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hm_ne : m ≠ 0 := hm.ne'
  let θ : ℝ := Real.pi / 2
  have hsin_θ : Real.sin θ = 1 := Real.sin_pi_div_two
  have hcos_θ : Real.cos θ = 0 := Real.cos_pi_div_two
  have hsin_ne : Real.sin θ ≠ 0 := by rw [hsin_θ]; exact one_ne_zero
  let vθ : ℝ := l / r ^ 2
  let vφ : ℝ := 0
  have hvθ_pos : 0 < vθ := div_pos hl_pos (sq_pos_of_pos hr_pos)
  have hl_eq : schwarzschildAngMom r θ vθ vφ = l := by
    simp only [schwarzschildAngMom, vθ, vφ, hsin_θ]
    norm_num
    rw [Real.sqrt_sq hvθ_pos.le]
    dsimp only [vθ]
    field_simp [hr_ne]
  have hF_l : ∀ r' vr' : ℝ, ContDiff ℝ 2 (fun l' ↦ F r' vr' l') := fun r' vr' ↦
    hF.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hF_vr_l : ∀ r' : ℝ, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ F r' p.1 p.2) := fun r' ↦
    hF.comp (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd))
  have hF_r_l : ∀ vr' : ℝ, ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ F p.1 vr' p.2) := fun vr' ↦
    hF.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  -- Compute coordinate derivatives of `f` at `(0, r, π/2, 0, vr, l/r², 0)` via chain rule:
  have hdt : deriv (fun _ : ℝ ↦ F r vr (schwarzschildAngMom r θ vθ vφ)) 0 = 0 := deriv_const 0 _
  have hdφ : deriv (fun _ : ℝ ↦ F r vr (schwarzschildAngMom r θ vθ vφ)) 0 = 0 := deriv_const 0 _
  have hdr :
      deriv (fun r' ↦ F r' vr (schwarzschildAngMom r' θ vθ vφ)) r =
        deriv (fun r' ↦ F r' vr l) r + (2 * l / r) * deriv (fun l' ↦ F r vr l') l := by
    have hρ : Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) = vθ := by
      simp [vφ, Real.sqrt_sq hvθ_pos.le]
    have hL_r : HasDerivAt (fun r' ↦ schwarzschildAngMom r' θ vθ vφ) (2 * r * vθ) r := by
      unfold schwarzschildAngMom
      rw [hρ]
      convert ((hasDerivAt_sq r).mul_const vθ) using 1
    have hF_diff := ((hF_r_l vr).differentiable (by decide) (r, l)).hasFDerivAt
    have hF_diff0 :=
      ((hF_r_l vr).differentiable (by decide) (r, schwarzschildAngMom r θ vθ vφ)).hasFDerivAt
    have hidr : HasDerivAt (fun r' : ℝ ↦ r') 1 r := hasDerivAt_id r
    have hidl : HasDerivAt (fun l' : ℝ ↦ l') 1 l := hasDerivAt_id l
    have hpair := hasDerivAt_prodMk hidr hL_r
    have hcomp := hF_diff0.comp_hasDerivAt r hpair
    rw [hl_eq] at hcomp
    have hcomp_d : deriv (fun r' ↦ F r' vr (schwarzschildAngMom r' θ vθ vφ)) r =
        (fderiv ℝ (fun p ↦ F p.1 vr p.2) (r, l)) (1, 2 * r * vθ) := by
      simpa [Function.comp_def] using hcomp.deriv
    have h1 := hF_diff.comp_hasDerivAt r (hasDerivAt_prodMk hidr (hasDerivAt_const r l))
    have h2 := hF_diff.comp_hasDerivAt l (hasDerivAt_prodMk (hasDerivAt_const l r) hidl)
    have hsplit : ((1 : ℝ), 2 * r * vθ) = (1, (0 : ℝ)) + (2 * r * vθ) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hcomp_d, hsplit, map_add, map_smul, smul_eq_mul, ← h1.deriv, ← h2.deriv]
    dsimp only [vθ, Function.comp_def]
    field_simp [hr_ne]
  have hdθ :
      deriv (fun θ' ↦ F r vr (schwarzschildAngMom r θ' vθ vφ)) θ = 0 := by
    have hL_θ : HasDerivAt (fun θ' ↦ schwarzschildAngMom r θ' vθ vφ) 0 θ := by
      have hconst : (fun θ' ↦ schwarzschildAngMom r θ' vθ vφ) = fun _ ↦ r ^ 2 * vθ := by
        ext θ'; simp [schwarzschildAngMom, vφ, Real.sqrt_sq hvθ_pos.le]
      rw [hconst]; exact hasDerivAt_const θ _
    have hcomp :
        HasDerivAt (fun θ' ↦ F r vr (schwarzschildAngMom r θ' vθ vφ))
          (deriv (fun l' ↦ F r vr l') (schwarzschildAngMom r θ vθ vφ) * 0) θ :=
      ((hF_l r vr).differentiable (by decide)
        (schwarzschildAngMom r θ vθ vφ)).hasDerivAt.comp θ hL_θ
    rw [hcomp.deriv]; ring
  have hdvr :
      deriv (fun vr' ↦ F r vr' (schwarzschildAngMom r θ vθ vφ)) vr =
        deriv (fun vr' ↦ F r vr' l) vr := by
    rw [hl_eq]
  have hdvθ : ∀ u : ℝ, 0 < u →
      deriv (fun w ↦ F r vr (schwarzschildAngMom r θ w vφ)) u =
        r ^ 2 * deriv (fun l' ↦ F r vr l') (r ^ 2 * u) := by
    intro u hu
    have hL : (fun w ↦ schwarzschildAngMom r θ w vφ) =ᶠ[𝓝 u] fun w ↦ r ^ 2 * w := by
      filter_upwards [lt_mem_nhds hu] with w hw
      simp [schwarzschildAngMom, vφ, Real.sqrt_sq hw.le]
    have hcongr : (fun w ↦ F r vr (schwarzschildAngMom r θ w vφ)) =ᶠ[𝓝 u]
        fun w ↦ F r vr (r ^ 2 * w) := hL.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw]
    rw [hcongr.deriv_eq]
    have h1 := ((hF_l r vr).differentiable (by decide) (r ^ 2 * u)).hasDerivAt.comp
      u ((hasDerivAt_id u).const_mul (r ^ 2))
    simpa [Function.comp_def, mul_comm] using h1.deriv
  have hd2vθ :
      deriv (fun u ↦ deriv (fun w ↦ F r vr (schwarzschildAngMom r θ w vφ)) u) vθ =
        r ^ 4 * deriv (fun u ↦ deriv (fun l' ↦ F r vr l') u) l := by
    have hcongr : (fun u ↦ deriv (fun w ↦ F r vr (schwarzschildAngMom r θ w vφ)) u) =ᶠ[𝓝 vθ]
        fun u ↦ r ^ 2 * deriv (fun l' ↦ F r vr l') (r ^ 2 * u) := by
      filter_upwards [lt_mem_nhds hvθ_pos] with u hu
      exact hdvθ u hu
    rw [hcongr.deriv_eq]
    have hdF_diff := ((hF_l r vr).deriv' (n := 1)).differentiable (by decide)
    have h1 := ((hdF_diff (r ^ 2 * vθ)).hasDerivAt.comp
      vθ ((hasDerivAt_id vθ).const_mul (r ^ 2))).const_mul (r ^ 2)
    have hr2v : r ^ 2 * vθ = l := by dsimp only [vθ]; field_simp [hr_ne]
    have h1d : deriv (fun u ↦ r ^ 2 * deriv (fun l' ↦ F r vr l') (r ^ 2 * u)) vθ =
        r ^ 2 * (deriv (deriv fun l' ↦ F r vr l') (r ^ 2 * vθ) * (r ^ 2 * 1)) := by
      simpa [Function.comp_def] using h1.deriv
    rw [h1d, hr2v]; ring
  have hdvφ :
      deriv (fun w ↦ F r vr (schwarzschildAngMom r θ vθ w)) vφ = 0 := by
    have hL : HasDerivAt (fun w ↦ schwarzschildAngMom r θ vθ w) 0 vφ := by
      have hsq : HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2) 0 vφ := by
        have hadd :
            HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2)
              (0 + Real.sin θ ^ 2 * (2 * vφ ^ (2 - 1) * 1)) vφ :=
          (hasDerivAt_const vφ (vθ ^ 2)).add
            (((hasDerivAt_id vφ).pow 2).const_mul (Real.sin θ ^ 2))
        convert hadd using 1; simp [vφ]
      have hpos : vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2 ≠ 0 := by
        simp [vφ, hvθ_pos.ne']
      simpa [schwarzschildAngMom] using ((Real.hasDerivAt_sqrt hpos).comp vφ hsq).const_mul (r ^ 2)
    have hcomp :
        HasDerivAt (fun w ↦ F r vr (schwarzschildAngMom r θ vθ w))
          (deriv (fun l' ↦ F r vr l') (schwarzschildAngMom r θ vθ vφ) * 0) vφ :=
      ((hF_l r vr).differentiable (by decide)
        (schwarzschildAngMom r θ vθ vφ)).hasDerivAt.comp vφ hL
    rw [hcomp.deriv]; ring
  have hd2vφ :
      deriv (fun u ↦ deriv (fun w ↦ F r vr (schwarzschildAngMom r θ vθ w)) u) vφ =
        (r ^ 4 / l) * deriv (fun l' ↦ F r vr l') l := by
    have hcongr : (fun u ↦ deriv (fun w ↦ F r vr (schwarzschildAngMom r θ vθ w)) u) =
        fun u ↦ deriv (fun l' ↦ F r vr l') (schwarzschildAngMom r θ vθ u) *
          (r ^ 2 * (Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2))) := by
      ext u
      have hpos : vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2 ≠ 0 := by
        have : 0 < vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2 := by positivity
        exact this.ne'
      have hsq : HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2)
          (Real.sin θ ^ 2 * (2 * u)) u := by
        have hadd :
            HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2)
              (0 + Real.sin θ ^ 2 * (2 * u ^ (2 - 1) * 1)) u :=
          (hasDerivAt_const u (vθ ^ 2)).add (((hasDerivAt_id u).pow 2).const_mul (Real.sin θ ^ 2))
        convert hadd using 1; simp
      have hL : HasDerivAt (fun w ↦ schwarzschildAngMom r θ vθ w)
          (r ^ 2 * (Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2))) u := by
        unfold schwarzschildAngMom
        have h1 := ((Real.hasDerivAt_sqrt hpos).comp u hsq).const_mul (r ^ 2)
        have hsqrt_ne : Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2) ≠ 0 :=
          Real.sqrt_ne_zero'.mpr (by positivity)
        convert h1 using 1
        · rfl
        · field_simp [hsqrt_ne]
      have hcomp := ((hF_l r vr).differentiable (by decide)
        (schwarzschildAngMom r θ vθ u)).hasDerivAt.comp u hL
      exact hcomp.deriv
    rw [hcongr]
    have hpos0 : vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2 ≠ 0 := by simp [vφ, hvθ_pos.ne']
    have hsq0 : HasDerivAt (fun u ↦ vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2) 0 vφ := by
      have hadd :
          HasDerivAt (fun u ↦ vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2)
            (0 + Real.sin θ ^ 2 * (2 * vφ ^ (2 - 1) * 1)) vφ :=
        (hasDerivAt_const vφ (vθ ^ 2)).add
          (((hasDerivAt_id vφ).pow 2).const_mul (Real.sin θ ^ 2))
      convert hadd using 1; simp [vφ]
    have hL0 : HasDerivAt (fun u ↦ schwarzschildAngMom r θ vθ u) 0 vφ := by
      simpa [schwarzschildAngMom] using
        ((Real.hasDerivAt_sqrt hpos0).comp vφ hsq0).const_mul (r ^ 2)
    have hdF_diff := ((hF_l r vr).deriv' (n := 1)).differentiable (by decide)
    have hfac1 : HasDerivAt
        (fun u ↦ deriv (fun l' ↦ F r vr l') (schwarzschildAngMom r θ vθ u)) 0 vφ := by
      simpa [Function.comp_def] using
        (hdF_diff (schwarzschildAngMom r θ vθ vφ)).hasDerivAt.comp vφ hL0
    have hdenom : HasDerivAt (fun u ↦ Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2)) 0 vφ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sqrt hpos0).comp vφ hsq0
    have hquot : HasDerivAt
        (fun u ↦ Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2))
        ((Real.sin θ ^ 2 * 1 * Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) -
            Real.sin θ ^ 2 * vφ * 0) /
          Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) ^ 2) vφ :=
      ((hasDerivAt_id vφ).const_mul (Real.sin θ ^ 2)).div hdenom
        (Real.sqrt_ne_zero'.mpr (by positivity))
    have hfac2 : HasDerivAt
        (fun u ↦ r ^ 2 * (Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2)))
        (r ^ 2 * ((Real.sin θ ^ 2 * 1 * Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) -
            Real.sin θ ^ 2 * vφ * 0) /
          Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) ^ 2)) vφ :=
      hquot.const_mul (r ^ 2)
    have hprod := hfac1.mul hfac2
    have hprodd :
        deriv (fun u ↦ deriv (fun l' ↦ F r vr l') (schwarzschildAngMom r θ vθ u) *
          (r ^ 2 * (Real.sin θ ^ 2 * u / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * u ^ 2)))) vφ =
        0 * (r ^ 2 * (Real.sin θ ^ 2 * vφ / Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2))) +
          deriv (fun l' ↦ F r vr l') (schwarzschildAngMom r θ vθ vφ) *
            (r ^ 2 * ((Real.sin θ ^ 2 * 1 * Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) -
                Real.sin θ ^ 2 * vφ * 0) /
              Real.sqrt (vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2) ^ 2)) := by
      simpa [Pi.mul_def] using hprod.deriv
    rw [hprodd, hl_eq]
    simp only [vφ, hsin_θ, sq, zero_mul, add_zero, sub_zero, mul_zero, zero_add,
      Real.sqrt_mul_self hvθ_pos.le]
    dsimp only [vθ]
    field_simp [hr_ne, hl_pos.ne']
  have hd2vr :
      deriv (fun u ↦ deriv (fun w ↦ F r w (schwarzschildAngMom r θ vθ vφ)) u) vr =
        deriv (fun u ↦ deriv (fun w ↦ F r w l) u) vr := by
    simp only [hl_eq]
  have hdvr_vθ :
      deriv (fun u ↦ deriv (fun w ↦ F r u (schwarzschildAngMom r θ w vφ)) vθ) vr =
        r ^ 2 * deriv (fun u ↦ deriv (fun w ↦ F r u w) l) vr := by
    have hcongr :
        (fun u ↦ deriv (fun w ↦ F r u (schwarzschildAngMom r θ w vφ)) vθ) =
          fun u ↦ r ^ 2 * deriv (fun l' ↦ F r u l') l := by
      ext u
      have hL : (fun w ↦ schwarzschildAngMom r θ w vφ) =ᶠ[𝓝 vθ] fun w ↦ r ^ 2 * w := by
        filter_upwards [lt_mem_nhds hvθ_pos] with w hw
        simp [schwarzschildAngMom, vφ, Real.sqrt_sq hw.le]
      have hcongr' : (fun w ↦ F r u (schwarzschildAngMom r θ w vφ)) =ᶠ[𝓝 vθ]
          fun w ↦ F r u (r ^ 2 * w) := hL.mono fun w hw ↦ by dsimp only at hw ⊢; rw [hw]
      rw [hcongr'.deriv_eq]
      have h1 := ((hF_l r u).differentiable (by decide) (r ^ 2 * vθ)).hasDerivAt.comp
        vθ ((hasDerivAt_id vθ).const_mul (r ^ 2))
      have hr2v : r ^ 2 * vθ = l := by dsimp only [vθ]; field_simp [hr_ne]
      have h1d : deriv (fun w ↦ F r u (r ^ 2 * w)) vθ =
          deriv (fun l' ↦ F r u l') (r ^ 2 * vθ) * (r ^ 2 * 1) := by
        simpa [Function.comp_def] using h1.deriv
      rw [h1d, hr2v]; ring
    have hd_vr : DifferentiableAt ℝ (fun u ↦ deriv (fun l' ↦ F r u l') l) vr :=
      differentiable_partial_snd (hF_vr_l r) l vr
    rw [hcongr, deriv_const_mul _ hd_vr]
  have hdvr_vφ :
      deriv (fun u ↦ deriv (fun w ↦ F r u (schwarzschildAngMom r θ vθ w)) vφ) vr = 0 := by
    have hcongr :
        (fun u ↦ deriv (fun w ↦ F r u (schwarzschildAngMom r θ vθ w)) vφ) = fun _ ↦ 0 := by
      ext u
      have hL : HasDerivAt (fun w ↦ schwarzschildAngMom r θ vθ w) 0 vφ := by
        have hsq : HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2) 0 vφ := by
          have hadd :
              HasDerivAt (fun w ↦ vθ ^ 2 + Real.sin θ ^ 2 * w ^ 2)
                (0 + Real.sin θ ^ 2 * (2 * vφ ^ (2 - 1) * 1)) vφ :=
            (hasDerivAt_const vφ (vθ ^ 2)).add
              (((hasDerivAt_id vφ).pow 2).const_mul (Real.sin θ ^ 2))
          convert hadd using 1; simp [vφ]
        have hpos : vθ ^ 2 + Real.sin θ ^ 2 * vφ ^ 2 ≠ 0 := by simp [vφ, hvθ_pos.ne']
        simpa [schwarzschildAngMom] using
          ((Real.hasDerivAt_sqrt hpos).comp vφ hsq).const_mul (r ^ 2)
      have hcomp :
          HasDerivAt (fun w ↦ F r u (schwarzschildAngMom r θ vθ w))
            (deriv (fun l' ↦ F r u l') (schwarzschildAngMom r θ vθ vφ) * 0) vφ :=
        ((hF_l r u).differentiable (by decide)
          (schwarzschildAngMom r θ vθ vφ)).hasDerivAt.comp vφ hL
      simpa [Function.comp_def] using hcomp.deriv
    rw [hcongr, deriv_const]
  have hdvθ_vφ :
      deriv (fun u ↦ deriv (fun w ↦ F r vr (schwarzschildAngMom r θ u w)) vφ) vθ = 0 := by
    have hcongr :
        (fun u ↦ deriv (fun w ↦ F r vr (schwarzschildAngMom r θ u w)) vφ) =ᶠ[𝓝 vθ] fun _ ↦ 0 := by
      filter_upwards [lt_mem_nhds hvθ_pos] with u hu
      have hL : HasDerivAt (fun w ↦ schwarzschildAngMom r θ u w) 0 vφ := by
        have hsq : HasDerivAt (fun w ↦ u ^ 2 + Real.sin θ ^ 2 * w ^ 2) 0 vφ := by
          have hadd :
              HasDerivAt (fun w ↦ u ^ 2 + Real.sin θ ^ 2 * w ^ 2)
                (0 + Real.sin θ ^ 2 * (2 * vφ ^ (2 - 1) * 1)) vφ :=
            (hasDerivAt_const vφ (u ^ 2)).add
              (((hasDerivAt_id vφ).pow 2).const_mul (Real.sin θ ^ 2))
          convert hadd using 1; simp [vφ]
        have hpos : u ^ 2 + Real.sin θ ^ 2 * vφ ^ 2 ≠ 0 := by simp [vφ, hu.ne']
        simpa [schwarzschildAngMom] using
          ((Real.hasDerivAt_sqrt hpos).comp vφ hsq).const_mul (r ^ 2)
      have hcomp := ((hF_l r vr).differentiable (by decide)
        (schwarzschildAngMom r θ u vφ)).hasDerivAt.comp vφ hL
      simpa [Function.comp_def] using hcomp.deriv
    rw [hcongr.deriv_eq, deriv_const]
  have hpe := hfp 0 r θ 0 vr vθ vφ hr_gt hsin_ne
  simp only [schwarzschildGeodesicSprayOf, schwarzschildVerticalLaplacianOf,
    hdt, hdr, hdθ, hdvr, hdvθ vθ hvθ_pos, hd2vθ, hdvφ, hd2vφ,
    hd2vr, hdvr_vθ, hdvr_vφ, hdvθ_vφ] at hpe
  have hr2v : r ^ 2 * vθ = l := by dsimp only [vθ]; field_simp [hr_ne]
  rw [hr2v] at hpe
  simp only [vφ, hsin_θ, hcos_θ] at hpe
  dsimp only [vθ] at hpe
  convert hpe using 1 <;>
    · field_simp [hr_ne, hm_ne, hl_pos.ne']
      ring

end SchwarzschildSpacetime

end Papers.arxiv_2403_12270
