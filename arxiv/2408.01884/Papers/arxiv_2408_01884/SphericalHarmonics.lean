module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Michael M. H. Pang,
   "Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and
   annuli", arXiv:2408.01884, https://arxiv.org/abs/2408.01884, DOI:
   https://doi.org/10.1112/blms.70063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Papers.arxiv_2408_01884.AnnulusHardy

import PaperLib.Analysis.MvPolynomial.ReflectionSubspace
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Spherical Harmonics and Radial Mode Projections on Multi-Dimensional Annuli

This module formalizes the spherical harmonic eigenvalues, multiplicities, normalized continuous
eigenbasis on `S^{n-1}`, radial spherical-harmonic projections `sphericalMode`, and ambient mode
functions `sphericalHarmonicModeFun` from Section 4 of Fritz Gesztesy and Michael M. H. Pang,
*Optimal Power-Weighted Birman--Hardy--Rellich-type Inequalities on Finite Intervals and Annuli*
(`arXiv:2408.01884`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.01884».sphereLaplacePosEig`,
  `Papers.«arxiv-2408.01884».sphericalHarmonicMultiplicity`,
  `Papers.«arxiv-2408.01884».sphericalHarmonicMultiplicity_mul_eq`,
  `Papers.«arxiv-2408.01884».sphericalHarmonicBasisFun`: eigenvalues `j (j + n - 2)`,
  multiplicities, combinatorial identity, and continuous `L²` eigenbasis.
* `Papers.«arxiv-2408.01884».sphericalMode`,
  `Papers.«arxiv-2408.01884».sphericalHarmonicModeFun`,
  `Papers.«arxiv-2408.01884».contDiff_sphericalMode`,
  `Papers.«arxiv-2408.01884».tsupport_sphericalMode_subset_Ioi`,
  `Papers.«arxiv-2408.01884».tsupport_sphericalMode_subset_Ioo`,
  `Papers.«arxiv-2408.01884».hasCompactSupport_sphericalMode_of_annulus`,
  `Papers.«arxiv-2408.01884».exists_tsupport_subset_annulusSet`: radial projections over
  `[RCLike 𝕜]`, ambient mode functions, smoothness, and compact support.

## Source correspondence

Formalizes lines 958--986 of `main.tex` (`arXiv:2408.01884`):
* Unnumbered displays (lines 960, 964, 968) and `\lb{4.9}`: `sphereLaplacePosEig`,
  `sphericalHarmonicMultiplicity`, `sphericalHarmonicMultiplicity_mul_eq`,
  `sphericalHarmonicBasisFun`, `sphericalMode`, `sphericalHarmonicModeFun`.
* Lemma 4.2 `(i)` (`\lb{l4.2}`): `contDiff_sphericalMode`, `tsupport_sphericalMode_subset_Ioi`,
  `tsupport_sphericalMode_subset_Ioo`, `hasCompactSupport_sphericalMode_of_annulus`,
  `exists_tsupport_subset_annulusSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01884

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### Spherical harmonic eigenvalues, multiplicities, and orthonormal basis -/

/-- The `j`-th eigenvalue `j * (j + n - 2)` of minus the Laplace--Beltrami operator on `S^{n-1}`. -/
def sphereLaplacePosEig (n j : ℕ) : ℝ := (j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)

/-- Definitional unfolding of `sphereLaplacePosEig`. -/
theorem sphereLaplacePosEig_def (n j : ℕ) :
    sphereLaplacePosEig n j = (j : ℝ) * ((j : ℝ) + (n : ℝ) - 2) := by rw [sphereLaplacePosEig]

/-- At degree `j = 0`, `sphereLaplacePosEig n 0 = 0`. -/
@[simp]
theorem sphereLaplacePosEig_zero (n : ℕ) : sphereLaplacePosEig n 0 = 0 := by
  simp [sphereLaplacePosEig_def]

/-- For `2 ≤ n`, every spherical eigenvalue `sphereLaplacePosEig n j` is nonnegative. -/
theorem sphereLaplacePosEig_nonneg {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    0 ≤ sphereLaplacePosEig n j := by
  rw [sphereLaplacePosEig_def]
  have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact mul_nonneg (Nat.cast_nonneg j) (by linarith)

/-- Multiplicity of the degree-`j` spherical harmonic eigenspace on the unit sphere in `ℝ^n`. -/
noncomputable abbrev sphericalHarmonicMultiplicity (n j : ℕ) : ℕ :=
  Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) j)

/-- Definitional unfolding of `sphericalHarmonicMultiplicity`. -/
theorem sphericalHarmonicMultiplicity_def (n j : ℕ) :
    sphericalHarmonicMultiplicity n j =
      Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) j) := rfl

/-- Linear equivalence between degree-`j` continuous spherical harmonics on `S^{n-1}` and their
embedded image in `L²(volume.toSphere)`. -/
noncomputable def sphericalHarmonicToSphereEquiv (n j : ℕ) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin n) j ≃ₗ[ℝ]
      MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) j :=
  Submodule.equivMapOfInjective
    (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ).toLinearMap
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
    (MvPolynomial.sphericalHarmonicSubmodule (Fin n) j)

@[simp]
private lemma coe_sphericalHarmonicToSphereEquiv_apply (n j : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin n) j) :
    (sphericalHarmonicToSphereEquiv n j Y :
        Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ
        (Y : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) := by
  rw [sphericalHarmonicToSphereEquiv]; rfl

/-- On `ℝ^n` (`n ≠ 0`), `sphericalHarmonicMultiplicity n j` equals the dimension of homogeneous
harmonic polynomials of degree `j` in `n` variables. -/
theorem sphericalHarmonicMultiplicity_eq_finrank_harmonic (n : ℕ) [NeZero n] (j : ℕ) :
    sphericalHarmonicMultiplicity n j =
      Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ j) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [sphericalHarmonicMultiplicity_def, ← (sphericalHarmonicToSphereEquiv n j).finrank_eq,
    MvPolynomial.finrank_sphericalHarmonicSubmodule]

/-- At degree `j = 0` in nonzero dimension `n`, the spherical harmonic multiplicity is `1`. -/
@[simp]
theorem sphericalHarmonicMultiplicity_zero (n : ℕ) [NeZero n] :
    sphericalHarmonicMultiplicity n 0 = 1 := by
  rw [sphericalHarmonicMultiplicity_eq_finrank_harmonic,
    MvPolynomial.finrank_harmonicSubmodule_of_le_one (Nat.zero_le 1)]; simp

/-- Combinatorial identity `(j + n - 2) * m(λ_j) = (2 j + n - 2) * C(j + n - 2, n - 2)`
for `2 ≤ n` and all `j : ℕ`. -/
theorem sphericalHarmonicMultiplicity_mul_eq {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    (j + n - 2) * sphericalHarmonicMultiplicity n j =
      (2 * j + n - 2) * Nat.choose (j + n - 2) (n - 2) := by
  have : NeZero n := ⟨by omega⟩
  rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
  · simp
  · rw [sphericalHarmonicMultiplicity_eq_finrank_harmonic]
    have h := MvPolynomial.finrank_harmonicSubmodule_mul_eq (σ := Fin n) (k := j)
      (by simpa using hn) hj
    simp only [Fintype.card_fin] at h
    rwa [show n - 2 + j = j + n - 2 by omega, show n - 2 + 2 * j = 2 * j + n - 2 by omega,
      show n + j - 2 = j + n - 2 by omega] at h

/-- Continuous normalized spherical harmonic basis function `φ_{j,ℓ}` on `S^{n-1}` whose
`L²(volume.toSphere)` class is `MvPolynomial.sphericalHarmonicToSphereHilbertBasis ⟨j, ℓ⟩`. -/
noncomputable def sphericalHarmonicBasisFun (n : ℕ) [NeZero n] (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  ((sphericalHarmonicToSphereEquiv n j).symm
    ⟨MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin n) ⟨j, ℓ⟩,
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem ⟨j, ℓ⟩⟩ :
    MvPolynomial.sphericalHarmonicSubmodule (Fin n) j)

/-- Definitional unfolding of `sphericalHarmonicBasisFun`. -/
theorem sphericalHarmonicBasisFun_def (n : ℕ) [NeZero n] (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    sphericalHarmonicBasisFun n j ℓ =
      (have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
      (((sphericalHarmonicToSphereEquiv n j).symm
        ⟨MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin n) ⟨j, ℓ⟩,
          MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem ⟨j, ℓ⟩⟩ :
        MvPolynomial.sphericalHarmonicSubmodule (Fin n) j) :
        C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ))) := by rw [sphericalHarmonicBasisFun]

/-- Every `sphericalHarmonicBasisFun n j ℓ` lies in `MvPolynomial.sphericalHarmonicSubmodule`. -/
theorem sphericalHarmonicBasisFun_mem (n : ℕ) [NeZero n] (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    sphericalHarmonicBasisFun n j ℓ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) j := by
  rw [sphericalHarmonicBasisFun_def]; exact Subtype.prop _

/-- Embedding `sphericalHarmonicBasisFun n j ℓ` into `L²(volume.toSphere)` recovers the canonical
pure-degree `HilbertBasis` element. -/
@[simp]
theorem toLp_sphericalHarmonicBasisFun (n : ℕ) [NeZero n] (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ
        (sphericalHarmonicBasisFun n j ℓ) =
      (have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin n) ⟨j, ℓ⟩) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [sphericalHarmonicBasisFun_def, ← coe_sphericalHarmonicToSphereEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- Inner product in `L²(volume.toSphere)` of continuous functions equals the sphere integral of
their pointwise product. -/
theorem inner_toSphere_toLp_eq_integral {n : ℕ}
    (f g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ f,
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ g⟫_ℝ =
      ∫ θ, f θ * g θ ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
    g.coeFn_toAEEqFun (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere] with θ h₁ h₂
  simp [h₁, h₂, mul_comm]

/-- Each `sphericalHarmonicBasisFun n j ℓ` has unit norm in `L²(volume.toSphere)`. -/
theorem norm_toLp_sphericalHarmonicBasisFun (n : ℕ) [NeZero n] (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    ‖ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ
        (sphericalHarmonicBasisFun n j ℓ)‖ = 1 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [toLp_sphericalHarmonicBasisFun]
  exact (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin n)).orthonormal.1 ⟨j, ℓ⟩

/-- Orthonormality of `sphericalHarmonicBasisFun` with respect to surface measure on `S^{n-1}`. -/
theorem integral_sphericalHarmonicBasisFun_mul (n : ℕ) [NeZero n] (j₁ j₂ : ℕ)
    (ℓ₁ : Fin (sphericalHarmonicMultiplicity n j₁))
    (ℓ₂ : Fin (sphericalHarmonicMultiplicity n j₂)) :
    (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        sphericalHarmonicBasisFun n j₁ ℓ₁ θ * sphericalHarmonicBasisFun n j₂ ℓ₂ θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      if (⟨j₁, ℓ₁⟩ : Σ j, Fin (sphericalHarmonicMultiplicity n j)) = ⟨j₂, ℓ₂⟩ then 1 else 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [← inner_toSphere_toLp_eq_integral, toLp_sphericalHarmonicBasisFun,
    toLp_sphericalHarmonicBasisFun]
  exact orthonormal_iff_ite.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin n)).orthonormal
    ⟨j₁, ℓ₁⟩ ⟨j₂, ℓ₂⟩

/-- Unit `L²(volume.toSphere)` integral of `(sphericalHarmonicBasisFun n j ℓ)^2`. -/
@[simp]
theorem integral_sphericalHarmonicBasisFun_sq (n : ℕ) [NeZero n] (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (sphericalHarmonicBasisFun n j ℓ θ) ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) = 1 := by
  simpa [sq] using integral_sphericalHarmonicBasisFun_mul n j j ℓ ℓ

/-! ### Radial spherical-harmonic projections and ambient mode functions -/

/-- Radial spherical-harmonic projection of `f : ℝ^n → 𝕜` (`[RCLike 𝕜]`) onto
`sphericalHarmonicBasisFun n j ℓ` at radius `0 < r`, extended by `0` for `r ≤ 0`. -/
noncomputable def sphericalMode {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j))
    (r : ℝ) : 𝕜 :=
  if 0 < r then
    ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      (sphericalHarmonicBasisFun n j ℓ θ : ℝ) • f (r • (θ : EuclideanSpace ℝ (Fin n)))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  else 0

/-- Definitional unfolding of `sphericalMode`. -/
theorem sphericalMode_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j))
    (r : ℝ) :
    sphericalMode f j ℓ r =
      if 0 < r then
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (sphericalHarmonicBasisFun n j ℓ θ : ℝ) • f (r • (θ : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      else 0 := by rw [sphericalMode]

/-- Evaluation of `sphericalMode` at positive radius `0 < r`. -/
@[simp]
theorem sphericalMode_of_pos {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j))
    {r : ℝ} (hr : 0 < r) :
    sphericalMode f j ℓ r =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (sphericalHarmonicBasisFun n j ℓ θ : ℝ) • f (r • (θ : EuclideanSpace ℝ (Fin n)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [sphericalMode_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

/-- Evaluation of `sphericalMode` at nonpositive radius `r ≤ 0`. -/
@[simp]
theorem sphericalMode_of_nonpos {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j))
    {r : ℝ} (hr : r ≤ 0) : sphericalMode f j ℓ r = 0 := by
  rw [sphericalMode_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr)]

/-- Evaluation of real-valued `sphericalMode` at positive radius `0 < r`. -/
theorem sphericalMode_of_pos_real {n : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin n) → ℝ) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) {r : ℝ} (hr : 0 < r) :
    sphericalMode f j ℓ r =
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        sphericalHarmonicBasisFun n j ℓ θ * f (r • (θ : EuclideanSpace ℝ (Fin n)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by simp [hr]

@[simp]
private lemma sphericalMode_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n] (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    sphericalMode (0 : EuclideanSpace ℝ (Fin n) → 𝕜) j ℓ = 0 := by
  ext r; by_cases hr : 0 < r <;> simp [hr, le_of_not_gt]

/-- Continuous functions on the compact unit sphere `S^{n-1}` are integrable with respect to
`volume.toSphere`. -/
theorem integrable_toSphere_of_continuous {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    {g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → E} (hg : Continuous g) :
    Integrable g (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- Continuity of the radial scaling map `θ ↦ r • θ` on the unit sphere `S^{n-1}`. -/
theorem continuous_ray_sphere {n : ℕ} (r : ℝ) :
    Continuous (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      r • (θ : EuclideanSpace ℝ (Fin n))) :=
  (continuous_const : Continuous fun _ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ r).smul
    continuous_subtype_val

/-- Any continuous `ℝ`-linear map between `RCLike` scalars commutes with `sphericalMode` on
continuous functions on the sphere of radius `r`. -/
theorem clm_comp_sphericalMode {𝕜₁ 𝕜₂ : Type*} [RCLike 𝕜₁] [RCLike 𝕜₂] (L : 𝕜₁ →L[ℝ] 𝕜₂)
    {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → 𝕜₁} {r : ℝ}
    (hf : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f (r • (θ : EuclideanSpace ℝ (Fin n))))
    (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    L (sphericalMode f j ℓ r) = sphericalMode (fun x ↦ L (f x)) j ℓ r := by
  by_cases hr : 0 < r
  · simp only [sphericalMode_of_pos _ _ _ hr]
    have hint : Integrable (fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (sphericalHarmonicBasisFun n j ℓ θ : ℝ) • f (r • (θ : EuclideanSpace ℝ (Fin n))))
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
      integrable_toSphere_of_continuous ((sphericalHarmonicBasisFun n j ℓ).continuous.smul hf)
    rw [← L.integral_comp_comm hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ L.map_smul _ _)
  · simp [le_of_not_gt hr]

/-- Real part of `sphericalMode f j ℓ r` when `θ ↦ f (r • θ)` is continuous on `S^{n-1}`. -/
theorem re_sphericalMode {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} {r : ℝ}
    (hf : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f (r • (θ : EuclideanSpace ℝ (Fin n)))) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    RCLike.re (sphericalMode f j ℓ r) = sphericalMode (fun x ↦ RCLike.re (f x)) j ℓ r :=
  clm_comp_sphericalMode RCLike.reCLM hf j ℓ

/-- Imaginary part of `sphericalMode f j ℓ r` when `θ ↦ f (r • θ)` is continuous on `S^{n-1}`. -/
theorem im_sphericalMode {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} {r : ℝ}
    (hf : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f (r • (θ : EuclideanSpace ℝ (Fin n)))) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    RCLike.im (sphericalMode f j ℓ r) = sphericalMode (fun x ↦ RCLike.im (f x)) j ℓ r :=
  clm_comp_sphericalMode RCLike.imCLM hf j ℓ

/-- Decomposition of `‖sphericalMode f j ℓ r‖ ^ 2` into real and imaginary radial modes. -/
theorem norm_sphericalMode_sq_eq_re_add_im {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} {r : ℝ}
    (hf : Continuous fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f (r • (θ : EuclideanSpace ℝ (Fin n)))) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    ‖sphericalMode f j ℓ r‖ ^ 2 = (sphericalMode (fun x ↦ RCLike.re (f x)) j ℓ r) ^ 2 +
      (sphericalMode (fun x ↦ RCLike.im (f x)) j ℓ r) ^ 2 := by
  rw [RCLike.norm_sq_eq_def, re_sphericalMode hf, im_sphericalMode hf, sq, sq]

/-- Ambient radial-times-spherical-harmonic mode function `φ_{j,ℓ}(x / ‖x‖) • R(‖x‖)` on `ℝ^n`,
equal to `0` at the origin. -/
noncomputable def sphericalHarmonicModeFun {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n] (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (R : ℝ → 𝕜)
    (x : EuclideanSpace ℝ (Fin n)) : 𝕜 :=
  if hx : x = 0 then 0
  else (sphericalHarmonicBasisFun n j ℓ
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ : ℝ) • R ‖x‖

/-- Definitional unfolding of `sphericalHarmonicModeFun`. -/
theorem sphericalHarmonicModeFun_def {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n] (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (R : ℝ → 𝕜) (x : EuclideanSpace ℝ (Fin n)) :
    sphericalHarmonicModeFun j ℓ R x =
      if hx : x = 0 then 0
      else (sphericalHarmonicBasisFun n j ℓ
        ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ : ℝ) • R ‖x‖ := by
  rw [sphericalHarmonicModeFun]

/-- At the origin, `sphericalHarmonicModeFun` vanishes. -/
@[simp]
theorem sphericalHarmonicModeFun_zero {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n] (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (R : ℝ → 𝕜) :
    sphericalHarmonicModeFun j ℓ R (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [sphericalHarmonicModeFun_def]

private lemma norm_smul_sphere_pos {n : ℕ} {r : ℝ} (hr : 0 < r)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ = r := by
  rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.le]

/-- Evaluation of `sphericalHarmonicModeFun` in polar coordinates `r • θ` for `0 < r`. -/
@[simp]
theorem sphericalHarmonicModeFun_smul_sphere {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n] (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (R : ℝ → 𝕜) {r : ℝ} (hr : 0 < r)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphericalHarmonicModeFun j ℓ R (r • (θ : EuclideanSpace ℝ (Fin n))) =
      (sphericalHarmonicBasisFun n j ℓ θ : ℝ) • R r := by
  have hnorm := norm_smul_sphere_pos hr θ
  have hx : r • (θ : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦ by
    linarith [show r = 0 by simpa [h0] using hnorm.symm]
  rw [sphericalHarmonicModeFun_def]; split_ifs with h0
  · exact absurd h0 hx
  · have hθ : (⟨‖r • (θ : EuclideanSpace ℝ (Fin n))‖⁻¹ • (r • (θ : EuclideanSpace ℝ (Fin n))),
        mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hx)⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = θ := by
      ext; simp [hnorm, smul_smul, inv_mul_cancel₀ hr.ne']
    rw [hθ, hnorm]

/-! ### Smoothness and compact support of radial spherical-harmonic projections -/

/-- Every multivariate polynomial evaluated on `EuclideanSpace ℝ (Fin n)` is `C^∞`. -/
theorem contDiff_eval_euclidean {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq => simpa [MvPolynomial.eval_add] using hp.add hq
  | mul_X p i hp =>
    simpa [MvPolynomial.eval_mul, MvPolynomial.eval_X] using
      hp.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

private lemma continuous_sum_univ {X E ι : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] [Fintype ι] {f : ι → X → E}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  suffices ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

/-- Bochner integral commutes with finite sums over a `Fintype`. -/
theorem integral_sum_univ {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {μ : Measure α} {f : ι → α → E}
    (hf : ∀ i, Integrable (f i) μ) : (∫ x, ∑ i : ι, f i x ∂μ) = ∑ i : ι, ∫ x, f i x ∂μ := by
  classical
  suffices ∀ s : Finset ι, Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ from (this Finset.univ).2
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ⟨(hf a).add ih.1, by rw [integral_add (hf a) ih.1, ih.2]⟩

/-- Parametric spherical average `r ↦ ∫ θ, φ(θ) • g(r • θ) dω` preserves `ContDiff ℝ k`
for all `k : ℕ`. -/
theorem contDiff_parametric_toSphere {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    ∀ (k : ℕ) (φ : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ))
      {g : EuclideanSpace ℝ (Fin n) → 𝕜}, ContDiff ℝ k g →
      ContDiff ℝ k (fun r : ℝ ↦
        ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          (φ θ : ℝ) • g (r • (θ : EuclideanSpace ℝ (Fin n)))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere)
  | 0, φ, g, hg => contDiff_zero.mpr (by
      simpa [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
        ((φ.continuous.comp continuous_snd).smul
          (hg.continuous.comp (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))))
        isCompact_univ)
  | k + 1, φ, g, hg => by
    let μs := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let φi : Fin n → C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) := fun i ↦
      ⟨fun θ ↦ φ θ * ⟪b i, (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ,
        φ.continuous.mul (continuous_const.inner continuous_subtype_val)⟩
    let gi : Fin n → EuclideanSpace ℝ (Fin n) → 𝕜 := fun i x ↦ fderiv ℝ g x (b i)
    have hgi_cd : ∀ i : Fin n, ContDiff ℝ k (gi i) := fun i ↦
      (ContinuousLinearMap.apply ℝ 𝕜 (b i)).contDiff.comp
        (hg.fderiv_right (m := k) (by exact_mod_cast le_rfl))
    let F : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → 𝕜 := fun r θ ↦
      (φ θ : ℝ) • g (r • (θ : EuclideanSpace ℝ (Fin n)))
    let F' : ℝ → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → 𝕜 := fun r θ ↦
      ∑ i : Fin n, (φi i θ : ℝ) • gi i (r • (θ : EuclideanSpace ℝ (Fin n)))
    have hF'_eq : ∀ r θ, F' r θ = (φ θ : ℝ) • fderiv ℝ g (r • (θ : EuclideanSpace ℝ (Fin n)))
        (θ : EuclideanSpace ℝ (Fin n)) := fun r θ ↦ by
      calc ∑ i : Fin n, (φ θ * ⟪b i, (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ) •
            fderiv ℝ g (r • (θ : EuclideanSpace ℝ (Fin n))) (b i)
        _ = (φ θ : ℝ) • ∑ i : Fin n, fderiv ℝ g (r • (θ : EuclideanSpace ℝ (Fin n)))
              (⟪b i, (θ : EuclideanSpace ℝ (Fin n))⟫_ℝ • b i) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [ContinuousLinearMap.map_smul, smul_smul]
        _ = (φ θ : ℝ) • fderiv ℝ g (r • (θ : EuclideanSpace ℝ (Fin n)))
            (θ : EuclideanSpace ℝ (Fin n)) := by rw [← map_sum, b.sum_repr']
    have hF'_cont : Continuous (fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ‖F' p.1 p.2‖) := Continuous.norm (continuous_sum_univ fun i ↦
      ((φi i).continuous.comp continuous_snd).smul ((hgi_cd i).continuous.comp
        (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))))
    have hderiv : ∀ r₀ : ℝ, HasDerivAt (fun r ↦ ∫ θ, F r θ ∂μs) (∫ θ, F' r₀ θ ∂μs) r₀ := fun r₀ ↦ by
      obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ :
        IsCompact (Set.univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1))) :
        IsCompact (Set.Icc (r₀ - 1) (r₀ + 1) ×ˢ Set.univ)).exists_bound_of_continuousOn
        hF'_cont.continuousOn
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
        (s := Set.Ioo (r₀ - 1) (r₀ + 1)) (Ioo_mem_nhds (by linarith) (by linarith))
        (Filter.Eventually.of_forall fun r ↦
          (φ.continuous.smul (hg.continuous.comp (continuous_ray_sphere r))).aestronglyMeasurable)
        (integrable_toSphere_of_continuous
          (φ.continuous.smul (hg.continuous.comp (continuous_ray_sphere r₀))))
        (continuous_sum_univ fun i ↦ (φi i).continuous.smul
          ((hgi_cd i).continuous.comp (continuous_ray_sphere r₀))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ r hr ↦ by
          simpa using hM (r, θ) ⟨⟨hr.1.le, hr.2.le⟩, trivial⟩)
        (integrable_const M)
        (Filter.Eventually.of_forall fun θ r _ ↦ by
          rw [hF'_eq]
          have hray : HasDerivAt (fun s : ℝ ↦ s • (θ : EuclideanSpace ℝ (Fin n)))
              (θ : EuclideanSpace ℝ (Fin n)) r := by
            simpa using (hasDerivAt_id r).smul_const (θ : EuclideanSpace ℝ (Fin n))
          exact (((hg.differentiable (by positivity) _).hasFDerivAt.comp_hasDerivAt r
            hray).const_smul (φ θ : ℝ)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun _ ↦ rfl))).2
    rw [show (↑(k + 1) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast, contDiff_succ_iff_deriv]
    refine ⟨fun r ↦ (hderiv r).differentiableAt, fun hk ↦ by simp at hk, ?_⟩
    rw [show deriv (fun r ↦ ∫ θ, F r θ ∂μs) = fun r ↦ ∑ i : Fin n,
        ∫ θ, (φi i θ : ℝ) • gi i (r • (θ : EuclideanSpace ℝ (Fin n))) ∂μs from funext fun r ↦ by
      rw [(hderiv r).deriv]
      exact integral_sum_univ fun i ↦ integrable_toSphere_of_continuous
        ((φi i).continuous.smul ((hgi_cd i).continuous.comp (continuous_ray_sphere r)))]
    exact ContDiff.sum fun i _ ↦ contDiff_parametric_toSphere k (φi i) (hgi_cd i)

/-- If `0 ∉ tsupport f` and `f` is `C^m` on `ℝ^n`, then `sphericalMode f j ℓ` is `C^m` on `ℝ`. -/
theorem contDiff_sphericalMode {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n] {m : WithTop ℕ∞}
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ m f) (h0 : 0 ∉ tsupport f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) : ContDiff ℝ m (sphericalMode f j ℓ) := by
  cases m with
  | top =>
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
    have hfz₀ : f =ᶠ[𝓝 0] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds h0] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    rw [show f = 0 from funext fun _ ↦
      (hf.analyticOnNhd (s := Set.univ)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ trivial hfz₀ trivial, sphericalMode_zero]
    exact contDiff_const
  | coe m₀ =>
    rw [contDiff_iff_forall_nat_le]; intro k hk
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport f).isOpen_compl 0 h0
    have hH := contDiff_parametric_toSphere k (sphericalHarmonicBasisFun n j ℓ)
      (hf.of_le (by exact_mod_cast hk))
    rw [contDiff_iff_contDiffAt]; intro r
    rcases lt_or_ge r δ with hlt | hge
    · refine (contDiffAt_const (c := (0 : 𝕜))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with s hs
      by_cases hspos : 0 < s
      · rw [sphericalMode_of_pos _ _ _ hspos]
        simp [fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          image_eq_zero_of_notMem_tsupport (hball (by
            rw [Metric.mem_ball, dist_zero_right, norm_smul_sphere_pos hspos θ]; exact hs))]
      · exact sphericalMode_of_nonpos f j ℓ (le_of_not_gt hspos)
    · exact hH.contDiffAt.congr_of_eventuallyEq
        (by filter_upwards [Ioi_mem_nhds (hδpos.trans_le hge)] with s hs
            exact sphericalMode_of_pos f j ℓ hs)

/-- If `0 ∉ tsupport f`, then `tsupport (sphericalMode f j ℓ)` is contained in `(0, ∞)`. -/
theorem tsupport_sphericalMode_subset_Ioi {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (h0 : 0 ∉ tsupport f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    tsupport (sphericalMode f j ℓ) ⊆ Set.Ioi 0 := by
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport f).isOpen_compl 0 h0
  refine (closure_minimal (t := Set.Ici δ) (fun r hr ↦ ?_) isClosed_Ici).trans
    fun _ hr ↦ hδpos.trans_le hr
  by_contra hlt; rw [Set.mem_Ici, not_le] at hlt; apply hr
  by_cases hrpos : 0 < r
  · rw [sphericalMode_of_pos _ _ _ hrpos]
    simp [fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      image_eq_zero_of_notMem_tsupport (hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul_sphere_pos hrpos θ]; exact hlt))]
  · exact sphericalMode_of_nonpos _ _ _ (le_of_not_gt hrpos)

/-- Compact support on `ℝ^n` passes to `sphericalMode f j ℓ` on `ℝ`. -/
theorem hasCompactSupport_sphericalMode {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hsupp : HasCompactSupport f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) : HasCompactSupport (sphericalMode f j ℓ) := by
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := 0) (b := max R 0)) ?_
  intro r hr
  have hrpos : 0 < r :=
    Classical.byContradiction fun hnp ↦ hr (sphericalMode_of_nonpos _ _ _ (le_of_not_gt hnp))
  refine ⟨hrpos.le, Classical.byContradiction fun hgt ↦ hr ?_⟩
  have hRlt : R < r := (le_max_left R 0).trans_lt (not_le.mp hgt)
  have hzero : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      f (r • (θ : EuclideanSpace ℝ (Fin n))) = 0 := fun θ ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ by
      have hm := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul_sphere_pos hrpos θ] at hm
      linarith
  rw [sphericalMode_of_pos _ _ _ hrpos]
  simp [hzero]

/-- Any function whose topological support lies in `annulusSet n r₁ r₂` (`0 ≤ r₁`) vanishes
near `0` (`0 ∉ tsupport f`). -/
theorem zero_notMem_tsupport_of_annulus {α : Type*} [Zero α] {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    {f : EuclideanSpace ℝ (Fin n) → α} (hts : tsupport f ⊆ annulusSet n r₁ r₂) :
    0 ∉ tsupport f := fun h0 ↦ by
  have h := (mem_annulusSet.mp (hts h0)).1; simp only [norm_zero] at h; linarith

/-- Any function whose topological support lies in `annulusSet n r₁ r₂` has compact support. -/
theorem hasCompactSupport_of_annulus {α : Type*} [Zero α] {n : ℕ} {r₁ r₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → α} (hts : tsupport f ⊆ annulusSet n r₁ r₂) :
    HasCompactSupport f :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂).of_isClosed_subset
    (isClosed_tsupport f) (hts.trans fun _ hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (mem_annulusSet.mp hx).2.le)

/-- If `tsupport f ⊆ annulusSet n r₁ r₂`, then `tsupport (sphericalMode f j ℓ)` is contained in
the open interval `(r₁, r₂)`. -/
theorem tsupport_sphericalMode_subset_Ioo {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n] {r₁ r₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hts : tsupport f ⊆ annulusSet n r₁ r₂) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    tsupport (sphericalMode f j ℓ) ⊆ Set.Ioo r₁ r₂ := by
  have hcomp : IsCompact (tsupport f) := hasCompactSupport_of_annulus hts
  rcases (tsupport f).eq_empty_or_nonempty with hemp | hne
  · simp [show f = 0 from funext fun x ↦ image_eq_zero_of_notMem_tsupport (by simp [hemp])]
  · obtain ⟨x₁, hx₁, hmin⟩ := hcomp.exists_isMinOn hne continuous_norm.continuousOn
    obtain ⟨x₂, hx₂, hmax⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
    have hsupp : Function.support (sphericalMode f j ℓ) ⊆ Set.Icc ‖x₁‖ ‖x₂‖ := fun r hr ↦ by
      have hrpos : 0 < r :=
        Classical.byContradiction fun hnp ↦ hr (sphericalMode_of_nonpos _ _ _ (le_of_not_gt hnp))
      refine Classical.byContradiction fun hnot ↦ hr ?_
      rw [sphericalMode_of_pos _ _ _ hrpos]
      simp [fun θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hnot
          ⟨norm_smul_sphere_pos hrpos θ ▸ isMinOn_iff.mp hmin _ hmem,
            norm_smul_sphere_pos hrpos θ ▸ isMaxOn_iff.mp hmax _ hmem⟩]
    exact (closure_minimal hsupp isClosed_Icc).trans fun _ hr ↦
      ⟨(mem_annulusSet.mp (hts hx₁)).1.trans_le hr.1,
        hr.2.trans_lt (mem_annulusSet.mp (hts hx₂)).2⟩

/-- If `tsupport f ⊆ annulusSet n r₁ r₂`, then `sphericalMode f j ℓ` has compact support. -/
theorem hasCompactSupport_sphericalMode_of_annulus {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} [NeZero n]
    {r₁ r₂ : ℝ} {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hts : tsupport f ⊆ annulusSet n r₁ r₂) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) : HasCompactSupport (sphericalMode f j ℓ) :=
  hasCompactSupport_sphericalMode (hasCompactSupport_of_annulus hts) j ℓ

/-- Every compactly supported function on `ℝ^n` whose topological support avoids the origin is
supported in an open annulus `annulusSet n r₁ r₂` with `0 < r₁ < r₂`. -/
theorem exists_tsupport_subset_annulusSet {α : Type*} [Zero α] {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → α} (hsupp : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ tsupport f ⊆ annulusSet n r₁ r₂ := by
  rcases (tsupport f).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, 2, zero_lt_one, one_lt_two, by simp [hemp]⟩
  · obtain ⟨x₁, hx₁, hmin⟩ := hsupp.exists_isMinOn hne continuous_norm.continuousOn
    obtain ⟨x₂, hx₂, hmax⟩ := hsupp.exists_isMaxOn hne continuous_norm.continuousOn
    have hmin' : ∀ x ∈ tsupport f, ‖x₁‖ ≤ ‖x‖ := fun x hx ↦ isMinOn_iff.mp hmin x hx
    have hmax' : ∀ x ∈ tsupport f, ‖x‖ ≤ ‖x₂‖ := fun x hx ↦ isMaxOn_iff.mp hmax x hx
    have hx₁_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr fun h ↦ h0 (h ▸ hx₁)
    refine ⟨‖x₁‖ / 2, ‖x₂‖ + 1, half_pos hx₁_pos, by linarith [hmin' x₂ hx₂, hx₁_pos],
      fun x hx ↦ mem_annulusSet.mpr ⟨by linarith [hmin' x hx, hx₁_pos],
        by linarith [hmax' x hx]⟩⟩

end Papers.arxiv_2408_01884
