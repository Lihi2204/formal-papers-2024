module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirong Chen, Yi C. Huang, Jian-Yang Zhang,
   "On a pointwise inequality for even Legendre polynomials in high dimensional spheres",
   arXiv:2410.20209v1, https://arxiv.org/abs/2410.20209v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
public import PaperLib.Geometry.Hyperbolic.SphericalHarmonic

import PaperLib.Analysis.Sobolev.SharpSobolev.SphereVolume
import PaperLib.Geometry.Riemannian.SphereLaplacian
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Spherical Harmonics, Axial Uniqueness, and the Spherical Boltzmann Operator

On the Euclidean unit sphere $\mathbb{S}^{d-1} = \mathrm{Metric.sphere}\,(0 : \mathbb{R}^d)\,1$ in
ambient dimension $d \ge 2$ (`EuclideanSpace ℝ (Fin d)`), we establish the geometric and spectral
foundations for spherical harmonics, normalized Legendre (spherical Gegenbauer) polynomials
$P_\ell$, and the spherical Boltzmann collision operator $\mathcal{B}_b$:

1. **Intrinsic spherical Laplace–Beltrami eigenvalues and surface measure on $\mathbb{S}^{d-1}$**:
   identification of `TauCeti.riemannianVolume` with `(volume : Measure (ℝ^d)).toSphere`,
   smoothness of spherical harmonics on `Fin d`, and the eigenvalue identity
   $-\Delta_{\mathbb{S}^{d-1}} Y = \ell(\ell + d - 2)\,Y$ for every
   $Y \in \mathcal{Y}_\ell(\mathbb{S}^{d-1})$.
2. **Existence and uniqueness of axially symmetric spherical harmonics**: axial symmetry
   `MvPolynomial.IsAxiallySymmetric` with respect to any pole $e \in \mathbb{S}^{d-1}$,
   construction of `MvPolynomial.axialSphericalHarmonic` satisfying
   $Y_\ell(\sigma) = P_\ell(e \cdot \sigma)$ and $Y_\ell(e) = 1$, and unique characterization
   `MvPolynomial.existsUnique_axialSphericalHarmonic` (plus specialization to $e_1$).
3. **Unified Funk–Hecke ($d \ge 2$), spherical Boltzmann operator $\mathcal{B}_b$, explicit
   Poincaré constant $C_P(d, b)$, and modal Parseval identities**: Riesz–Householder proof of
   `MvPolynomial.integral_toSphere_mul_zonal_eq` valid uniformly for all $d \ge 2$, the Boltzmann
   eigenvalue theorem $-\mathcal{B}_b(Y) = \widetilde{\lambda}_\ell\,Y$, the explicit formula for
   $C_P(d, b) = \frac{1}{2}\frac{\lambda_2}{\widetilde{\lambda}_2}$, vanishing of odd modes for
   antipodally even functions, and unconditional modal `HasSum` Parseval expansions for
   $-\Delta_{\mathbb{S}^{d-1}}$ and $-\mathcal{B}_b$ together with the symmetric jump identity.

## Main declarations

* **Sphere Laplacian & volume on `Fin d`**:
  `MvPolynomial.finrank_euclideanSpace_fin_sub_one_fact`,
  `MvPolynomial.sphereEigenvalue_sub_one_eq`,
  `MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule_fin`,
  `MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule_fin`,
  `MvPolynomial.neg_laplaceBeltrami_of_mem_sphericalHarmonicSubmodule_fin`,
  `MvPolynomial.riemannianVolume_sphere_fin_eq_toSphere`.
* **Axial symmetry & unique normalized axial spherical harmonics**:
  `MvPolynomial.IsAxiallySymmetric`, `MvPolynomial.isAxiallySymmetric_def`,
  `MvPolynomial.isAxiallySymmetric_iff`, `MvPolynomial.IsAxiallySymmetric.apply_eq_of_inner_eq`,
  `MvPolynomial.stdBasisSphere`, `MvPolynomial.stdBasisSphere_def`,
  `MvPolynomial.coe_stdBasisSphere`, `MvPolynomial.finrank_harmonicSubmodule_fin_pos`,
  `MvPolynomial.axialSphericalHarmonic`, `MvPolynomial.axialSphericalHarmonic_def`,
  `MvPolynomial.axialSphericalHarmonic_eq_inv_finrank_smul_zonalHarmonic`,
  `MvPolynomial.axialSphericalHarmonic_apply`, `MvPolynomial.axialSphericalHarmonic_apply_self`,
  `MvPolynomial.isAxiallySymmetric_axialSphericalHarmonic`,
  `MvPolynomial.eq_smul_axialSphericalHarmonic_of_isAxiallySymmetric`,
  `MvPolynomial.existsUnique_axialSphericalHarmonic`,
  `MvPolynomial.existsUnique_axialSphericalHarmonic_stdBasisSphere`.
* **Unified Funk–Hecke & modal basis on `Fin d`**:
  `MvPolynomial.integral_toSphere_mul_zonal_eq`,
  `MvPolynomial.SphereHarmonicFinIdx`, `MvPolynomial.sphereHarmonicFinBasis`,
  `MvPolynomial.sphereHarmonicFinBasis_def`, `MvPolynomial.sphereHarmonicFinBasis_mem`,
  `MvPolynomial.toLp_sphereHarmonicFinBasis`, `MvPolynomial.integral_sphereHarmonicFinBasis_mul`,
  `MvPolynomial.apply_neg_of_mem_sphericalHarmonicSubmodule`,
  `MvPolynomial.sphereFourierFinCoeff`, `MvPolynomial.sphereFourierFinCoeff_def`,
  `MvPolynomial.sphereFourierFinCoeff_eq_zero_of_even_of_odd`,
  `MvPolynomial.hasSum_sphereFourierFinCoeff_mul`, `MvPolynomial.hasSum_sphereFourierFinCoeff_sq`,
  `MvPolynomial.integral_neg_laplaceBeltrami_mul_eq_integral_norm_mgradient_sq`,
  `MvPolynomial.sphereFourierFinCoeff_neg_laplaceBeltrami`,
  `MvPolynomial.hasSum_sphereEigenvalue_mul_sq_eq_integral_neg_laplaceBeltrami_mul`,
  `MvPolynomial.hasSum_sphereEigenvalue_mul_sq_eq_integral_norm_mgradient_fin_sq`.
* **Spherical Boltzmann operator, eigenvalues, Poincaré constant & jump/Parseval identities**:
  `MeasureTheory.boltzmannSphereOp`, `MeasureTheory.boltzmannSphereOp_def`,
  `MeasureTheory.boltzmannSphereOp_apply`, `MeasureTheory.boltzmannSphereEigenvalue`,
  `MeasureTheory.boltzmannSphereEigenvalue_def`, `MeasureTheory.boltzmannSphereEigenvalue_zero`,
  `MeasureTheory.boltzmannSphereEigenvalue_eq_integral`,
  `MeasureTheory.boltzmannSphereOp_of_mem_sphericalHarmonicSubmodule`,
  `MeasureTheory.neg_boltzmannSphereOp_of_mem_sphericalHarmonicSubmodule`,
  `MeasureTheory.boltzmannPoincareConst`, `MeasureTheory.boltzmannPoincareConst_def`,
  `MeasureTheory.boltzmannPoincareConst_eq`,
  `MeasureTheory.integrable_prod_boltzmannKernel`,
  `MeasureTheory.integral_neg_boltzmannSphereOp_mul_eq`,
  `MeasureTheory.integral_neg_boltzmannSphereOp_mul_self_eq`,
  `MeasureTheory.memLp_boltzmannSphereOp`,
  `MeasureTheory.sphereFourierFinCoeff_neg_boltzmannSphereOp`,
  `MeasureTheory.hasSum_boltzmannSphereEigenvalue_mul_sq_eq_integral_neg_boltzmannSphereOp_mul`,
  `MeasureTheory.hasSum_boltzmannSphereEigenvalue_mul_sq_eq_half_integral_jump_sq`.

## Source correspondence

* `main.tex` (`arXiv:2410.20209v1`, Section 1, Introduction,
  lines 71–94):
  * Spherical Boltzmann operator $\mathcal{B}_b(f)(\sigma)$ (display following line 72):
    `MeasureTheory.boltzmannSphereOp`.
  * Spherical Laplacian eigenvalue $\lambda_\ell = \ell(\ell + d - 2)$ and unique axially symmetric
    spherical harmonic $Y_\ell(\sigma) = P_\ell(e_1 \cdot \sigma)$ with $Y_\ell(e_1) = 1$
    (`\label{prop:Imb}`, lines 80–82):
    `MvPolynomial.sphereEigenvalue_sub_one_eq`,
    `MvPolynomial.neg_laplaceBeltrami_of_mem_sphericalHarmonicSubmodule_fin`,
    `MvPolynomial.axialSphericalHarmonic`,
    `MvPolynomial.existsUnique_axialSphericalHarmonic`,
    `MvPolynomial.existsUnique_axialSphericalHarmonic_stdBasisSphere`.
  * Boltzmann operator eigenvalues $\widetilde{\lambda}_\ell$ and modal quadratic-form identities
    on antipodally even functions (lines 86–92):
    `MvPolynomial.integral_toSphere_mul_zonal_eq`,
    `MeasureTheory.boltzmannSphereEigenvalue`,
    `MeasureTheory.neg_boltzmannSphereOp_of_mem_sphericalHarmonicSubmodule`,
    `MvPolynomial.sphereFourierFinCoeff_eq_zero_of_even_of_odd`,
    `MvPolynomial.hasSum_sphereEigenvalue_mul_sq_eq_integral_neg_laplaceBeltrami_mul`,
    `MeasureTheory.hasSum_boltzmannSphereEigenvalue_mul_sq_eq_integral_neg_boltzmannSphereOp_mul`,
    `MeasureTheory.integral_neg_boltzmannSphereOp_mul_self_eq`.
  * Explicit Poincaré constant formula
    $C_P(d, b) = \frac{1}{2}\frac{\lambda_2}{\widetilde{\lambda}_2}
    = \frac{d - 1}{\int_{\mathbb{S}^{d-1}} (1 - (e \cdot \sigma)^2) b(e \cdot \sigma)\,d\sigma}$
    (line 93): `MeasureTheory.boltzmannPoincareConst`, `MeasureTheory.boltzmannPoincareConst_eq`.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Module Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Probability
open scoped ContDiff ENNReal InnerProductSpace Manifold Polynomial RealInnerProductSpace

local notation "EuclFin " d:arg => EuclideanSpace ℝ (Fin d)
local notation "SphereFin " d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
local notation "sphereVol " d:arg =>
  MeasureTheory.Measure.toSphere
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))

namespace Papers.arxiv_2410_20209

section PrivateSphereTransport

private def unitSphereHomeomorph {d : ℕ} (U : EuclFin d ≃ₗᵢ[ℝ] EuclFin d) :
    SphereFin d ≃ₜ SphereFin d where
  toFun := U.unitSphereEquiv
  invFun := U.symm.unitSphereEquiv
  left_inv σ := by simp [← LinearIsometryEquiv.unitSphereEquiv_symm]
  right_inv σ := by simp [← LinearIsometryEquiv.unitSphereEquiv_symm]
  continuous_toFun := U.isometry_unitSphereEquiv.continuous
  continuous_invFun := U.symm.isometry_unitSphereEquiv.continuous

private lemma measurePreserving_unitSphereEquiv_toSphere {d : ℕ} (U : EuclFin d ≃ₗᵢ[ℝ] EuclFin d) :
    MeasurePreserving U.unitSphereEquiv (sphereVol d) (sphereVol d) where
  measurable := U.isometry_unitSphereEquiv.continuous.measurable
  map_eq := by
    have hfun : (U.unitSphereEquiv : SphereFin d → SphereFin d) =
        Subtype.map U fun x hx ↦ by simpa using hx := funext fun _ ↦ Subtype.ext (by simp)
    rw [hfun, U.map_toSphere, U.measurePreserving.map_eq]

private lemma integral_unitSphereEquiv_toSphere {d : ℕ} (U : EuclFin d ≃ₗᵢ[ℝ] EuclFin d)
    (g : SphereFin d → ℝ) :
    ∫ σ : SphereFin d, g (U.unitSphereEquiv σ) ∂sphereVol d = ∫ σ : SphereFin d, g σ ∂sphereVol d :=
  (measurePreserving_unitSphereEquiv_toSphere U).integral_comp
    (unitSphereHomeomorph U).toMeasurableEquiv.measurableEmbedding g

private lemma integrable_unitSphereEquiv_toSphere_iff {d : ℕ} (U : EuclFin d ≃ₗᵢ[ℝ] EuclFin d)
    (g : SphereFin d → ℝ) :
    Integrable (fun σ ↦ g (U.unitSphereEquiv σ)) (sphereVol d) ↔ Integrable g (sphereVol d) :=
  (measurePreserving_unitSphereEquiv_toSphere U).integrable_comp_emb
    (unitSphereHomeomorph U).toMeasurableEquiv.measurableEmbedding

private lemma integrable_zonal_pole_transfer {d : ℕ} (e σ : SphereFin d) {b : ℝ → ℝ}
    (hb : Integrable (fun σ' : SphereFin d ↦ b ⟪(e : EuclFin d), (σ' : EuclFin d)⟫) (sphereVol d)) :
    Integrable (fun σ' : SphereFin d ↦ b ⟪(σ' : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d) := by
  let R := (ℝ ∙ (e.1 - σ.1))ᗮ.reflection
  have hRe : R e.1 = σ.1 :=
    Submodule.reflection_sub ((norm_eq_of_mem_sphere e).trans (norm_eq_of_mem_sphere σ).symm)
  rw [← integrable_unitSphereEquiv_toSphere_iff R]
  refine hb.congr (Filter.Eventually.of_forall fun σ' ↦ ?_)
  dsimp only
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, ← hRe, R.inner_map_map, real_inner_comm]

private lemma integral_zonal_pole_transfer {d : ℕ} (e₁ e₂ : SphereFin d) (K : ℝ → ℝ) :
    ∫ σ' : SphereFin d, K ⟪e₁.1, σ'.1⟫ ∂sphereVol d =
      ∫ σ' : SphereFin d, K ⟪e₂.1, σ'.1⟫ ∂sphereVol d := by
  let R := (ℝ ∙ (e₂.1 - e₁.1))ᗮ.reflection
  have hRe : R e₂.1 = e₁.1 :=
    Submodule.reflection_sub ((norm_eq_of_mem_sphere e₂).trans (norm_eq_of_mem_sphere e₁).symm)
  rw [← integral_unitSphereEquiv_toSphere R]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ' ↦ ?_)
  dsimp only
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, ← hRe, R.inner_map_map]

end PrivateSphereTransport

namespace MvPolynomial

open _root_.MvPolynomial

/-! ### Section 1: Intrinsic Spherical Laplace–Beltrami Eigenvalue and Volume on `Fin d` -/

section SphereLaplacianFin

/-- Dimension witness equipping `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` (`1 ≤ d`) with its
`(d - 1)`-dimensional round Riemannian manifold structure. -/
theorem finrank_euclideanSpace_fin_sub_one_fact {d : ℕ} (hd : 1 ≤ d) :
    Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]; omega⟩

/-- On the `(d - 1)`-dimensional unit sphere $\mathbb{S}^{d-1} \subset \mathbb{R}^d$ (`2 ≤ d`), the
degree-`ℓ` Laplace–Beltrami eigenvalue `TauCeti.Mostow.sphereEigenvalue (d - 1) ℓ` equals
$\ell(\ell + d - 2)$. -/
theorem sphereEigenvalue_sub_one_eq {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) :
    TauCeti.Mostow.sphereEigenvalue (d - 1) ℓ = (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 2) := by
  rw [TauCeti.Mostow.sphereEigenvalue_def, Nat.cast_sub (by omega : 1 ≤ d)]; ring

/-- Every spherical harmonic `Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ` is smooth
(`C^∞`) on the unit round sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
theorem contMDiff_of_mem_sphericalHarmonicSubmodule_fin {d ℓ : ℕ}
    [hdim : Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1)] {Y : C(SphereFin d, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ) :
    ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ (Y : SphereFin d → ℝ) := by
  have hd : 1 ≤ d := by have h := hdim.out; rw [finrank_euclideanSpace_fin] at h; omega
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  generalize hk : m + 1 - 1 = k at *
  obtain rfl : m = k := by omega
  exact MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hY

/-- **Spherical harmonic Laplace–Beltrami eigenvalue equation on `Fin d` (`1 ≤ d`).** Every
`Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ` satisfies
`Δ_{S^{d-1}} Y = -sphereEigenvalue (d - 1) ℓ · Y`. -/
theorem laplaceBeltrami_of_mem_sphericalHarmonicSubmodule_fin {d ℓ : ℕ} (hd : 1 ≤ d)
    [Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1)] {Y : C(SphereFin d, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ) (σ : SphereFin d) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) (Y : _ → ℝ) σ =
      -TauCeti.Mostow.sphereEigenvalue (d - 1) ℓ * Y σ := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  generalize hk : m + 1 - 1 = k at *
  obtain rfl : m = k := by omega
  rw [MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY σ,
    TauCeti.Mostow.sphereEigenvalue_def]

/-- **Minus spherical Laplace–Beltrami eigenvalue theorem on $\mathbb{S}^{d-1}$ (`2 ≤ d`).** Every
`Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ` satisfies
$-\Delta_{\mathbb{S}^{d-1}} Y(\sigma) = \ell(\ell + d - 2)\,Y(\sigma)$. -/
theorem neg_laplaceBeltrami_of_mem_sphericalHarmonicSubmodule_fin {d ℓ : ℕ} (hd : 2 ≤ d)
    [Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1)] {Y : C(SphereFin d, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ) (σ : SphereFin d) :
    -TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) (Y : _ → ℝ) σ =
      (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 2) * Y σ := by
  rw [laplaceBeltrami_of_mem_sphericalHarmonicSubmodule_fin (by omega) hY σ,
    sphereEigenvalue_sub_one_eq hd ℓ]; ring

/-- On the unit round sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` (`1 ≤ d`), the
intrinsic Riemannian volume measure agrees with Euclidean polar surface measure
`(MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))).toSphere`. -/
theorem riemannianVolume_sphere_fin_eq_toSphere {d : ℕ} (hd : 1 ≤ d)
    [Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1)] :
    TauCeti.riemannianVolume (𝓡 (d - 1)) (SphereFin d) = sphereVol d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  generalize hk : m + 1 - 1 = k at *
  obtain rfl : m = k := by omega
  exact TauCeti.Mostow.riemannianVolume_sphere_eq_toSphere m

end SphereLaplacianFin

/-! ### Section 2: Axial Symmetry and Unique Normalized Axial Spherical Harmonics -/

section AxialSphericalHarmonic

/-- Axial symmetry of a continuous function `Y` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`
with respect to a pole `e`: every ambient linear isometry fixing `e` preserves `Y`. -/
def IsAxiallySymmetric {d : ℕ} (e : SphereFin d) (Y : C(SphereFin d, ℝ)) : Prop :=
  ∀ U : EuclFin d ≃ₗᵢ[ℝ] EuclFin d, U (e : EuclFin d) = (e : EuclFin d) →
    ∀ σ : SphereFin d, Y (U.unitSphereEquiv σ) = Y σ

/-- Definitional unfolding of `MvPolynomial.IsAxiallySymmetric`. -/
theorem isAxiallySymmetric_def {d : ℕ} (e : SphereFin d) (Y : C(SphereFin d, ℝ)) :
    IsAxiallySymmetric e Y =
      (∀ U : EuclFin d ≃ₗᵢ[ℝ] EuclFin d, U (e : EuclFin d) = (e : EuclFin d) →
        ∀ σ : SphereFin d, Y (U.unitSphereEquiv σ) = Y σ) := by
  rfl

@[simp, grind =]
theorem isAxiallySymmetric_iff {d : ℕ} {e : SphereFin d} {Y : C(SphereFin d, ℝ)} :
    IsAxiallySymmetric e Y ↔
      ∀ U : EuclFin d ≃ₗᵢ[ℝ] EuclFin d, U (e : EuclFin d) = (e : EuclFin d) →
        ∀ σ : SphereFin d, Y (U.unitSphereEquiv σ) = Y σ := by
  rfl

/-- An axially symmetric function with respect to `e` takes equal values at any two sphere points
having the same inner product with `e`. -/
theorem IsAxiallySymmetric.apply_eq_of_inner_eq {d : ℕ} {e u v : SphereFin d}
    {Y : C(SphereFin d, ℝ)} (hY : IsAxiallySymmetric e Y)
    (huv : ⟪(e : EuclFin d), (u : EuclFin d)⟫ = ⟪(e : EuclFin d), (v : EuclFin d)⟫) :
    Y u = Y v := by
  set t : ℝ := ⟪e.1, u.1⟫
  set u' : EuclFin d := u.1 - t • e.1
  set v' : EuclFin d := v.1 - t • e.1
  have horth (x : SphereFin d) (hx : ⟪e.1, x.1⟫ = t) : ⟪e.1, x.1 - t • e.1⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere e, one_pow, mul_one, hx, sub_self]
  have hnorm_eq : ‖u'‖ = ‖v'‖ := by
    have hsq (x : SphereFin d) (hx : ⟪e.1, x.1⟫ = t) : ‖x.1 - t • e.1‖ ^ 2 = 1 - t ^ 2 := by
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, one_pow, inner_smul_right, real_inner_comm, hx,
        norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere e, mul_one, sq_abs]; ring
    nlinarith [norm_nonneg u', norm_nonneg v', hsq u rfl, hsq v huv.symm]
  let U := (ℝ ∙ (u' - v'))ᗮ.reflection
  have hUe : U e.1 = e.1 := Submodule.reflection_mem_subspace_eq_self <|
    Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      (by rw [inner_sub_left, real_inner_comm, horth u rfl, real_inner_comm, horth v huv.symm,
        sub_zero])
  have hUu : U u.1 = v.1 := by
    rw [show u.1 = t • e.1 + u' by dsimp only [u']; abel, map_add, map_smul, hUe,
      Submodule.reflection_sub hnorm_eq]
    dsimp only [v']; abel
  have hinv := hY U hUe u
  rw [show U.unitSphereEquiv u = v from Subtype.ext (by simpa using hUu)] at hinv
  exact hinv.symm

/-- The first standard coordinate unit vector $e_1 \in \mathbb{S}^{d-1} \subset \mathbb{R}^d$ for
`1 ≤ d`. -/
def stdBasisSphere {d : ℕ} (hd : 1 ≤ d) : SphereFin d :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩

/-- Definitional unfolding of `MvPolynomial.stdBasisSphere`. -/
theorem stdBasisSphere_def {d : ℕ} (hd : 1 ≤ d) :
    stdBasisSphere hd = ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩ := by
  rfl

@[simp, grind =]
theorem coe_stdBasisSphere {d : ℕ} (hd : 1 ≤ d) :
    (stdBasisSphere hd : EuclFin d) = EuclideanSpace.single ⟨0, by omega⟩ 1 := by
  rfl

/-- In ambient dimension `2 ≤ d`, the space of degree-`ℓ` homogeneous harmonic polynomials
`MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ` has strictly positive dimension. -/
theorem finrank_harmonicSubmodule_fin_pos {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) :
    0 < Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rcases ℓ with _ | _ | e
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (Nat.zero_le 1), Fintype.card_fin]; simp
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one le_rfl, Fintype.card_fin,
      Nat.multichoose_eq, Nat.add_sub_cancel, Nat.choose_one_right]; omega
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin,
      Nat.multichoose_eq, Nat.multichoose_eq]
    have h1 : d + (e + 2) - 1 = (d + e - 1 + 1) + 1 := by omega
    rw [h1, Nat.choose_succ_succ' (d + e - 1 + 1) (e + 1), Nat.choose_succ_succ' (d + e - 1) e]
    have hpos : 0 < (d + e - 1).choose (e + 1) := Nat.choose_pos (by omega)
    omega

/-- The normalized axially symmetric spherical harmonic in $\mathcal{Y}_\ell(\mathbb{S}^{d-1})$
centered at pole $e \in \mathbb{S}^{d-1}$ (`2 ≤ d`), constructed by normalizing
`MvPolynomial.zonalHarmonic ℓ e` by `dim H_ℓ(ℝ^d)` so that $Y_\ell(\sigma) = P_\ell(e \cdot \sigma)$
and $Y_\ell(e) = 1$. -/
def axialSphericalHarmonic {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (e : SphereFin d) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ :=
  (Units.mk0 (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ) : ℝ)
    (Nat.cast_ne_zero.mpr (finrank_harmonicSubmodule_fin_pos hd ℓ).ne'))⁻¹ •
    MvPolynomial.zonalHarmonic ℓ e

/-- Definitional unfolding of `MvPolynomial.axialSphericalHarmonic`. -/
theorem axialSphericalHarmonic_def {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (e : SphereFin d) :
    axialSphericalHarmonic hd ℓ e =
      (Units.mk0 (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ) : ℝ)
        (Nat.cast_ne_zero.mpr (finrank_harmonicSubmodule_fin_pos hd ℓ).ne'))⁻¹ •
        MvPolynomial.zonalHarmonic ℓ e := by
  rfl

/-- Representation of `axialSphericalHarmonic` as `(dim H_ℓ(ℝ^d))⁻¹ • zonalHarmonic ℓ e`. -/
theorem axialSphericalHarmonic_eq_inv_finrank_smul_zonalHarmonic {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ)
    (e : SphereFin d) :
    axialSphericalHarmonic hd ℓ e =
      ((Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ) : ℝ)⁻¹) •
        MvPolynomial.zonalHarmonic ℓ e := by
  rw [axialSphericalHarmonic_def, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]

@[simp, grind =]
theorem axialSphericalHarmonic_apply {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (e σ : SphereFin d) :
    (axialSphericalHarmonic hd ℓ e : C(SphereFin d, ℝ)) σ =
      (Polynomial.sphericalGegenbauerPoly ℝ d ℓ).eval ⟪(e : EuclFin d), (σ : EuclFin d)⟫ := by
  have hpos : (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_harmonicSubmodule_fin_pos hd ℓ).ne'
  rw [axialSphericalHarmonic_eq_inv_finrank_smul_zonalHarmonic, Submodule.coe_smul_of_tower,
    ContinuousMap.smul_apply, smul_eq_mul,
    InnerProductSpace.zonalHarmonic_apply_eq_finrank_mul_sphericalGegenbauerPoly hd ℓ e σ,
    inv_mul_cancel_left₀ hpos, real_inner_comm]

/-- Normalization at the pole: `axialSphericalHarmonic hd ℓ e` evaluates to `1` at `e`. -/
theorem axialSphericalHarmonic_apply_self {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (e : SphereFin d) :
    (axialSphericalHarmonic hd ℓ e : C(SphereFin d, ℝ)) e = 1 := by
  rw [axialSphericalHarmonic_apply, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e, one_pow,
    Polynomial.eval_one_sphericalGegenbauerPoly ℝ hd ℓ]

/-- `axialSphericalHarmonic hd ℓ e` is axially symmetric with respect to `e`. -/
theorem isAxiallySymmetric_axialSphericalHarmonic {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (e : SphereFin d) :
    IsAxiallySymmetric e (axialSphericalHarmonic hd ℓ e : C(SphereFin d, ℝ)) := by
  intro U hUe σ
  rw [axialSphericalHarmonic_apply, axialSphericalHarmonic_apply]
  congr 1
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  nth_rw 1 [← hUe]
  exact U.inner_map_map _ _

private lemma exists_poly_of_isAxiallySymmetric {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (e : SphereFin d)
    {Y : C(SphereFin d, ℝ)} (hY : Y ∈ sphericalHarmonicSubmodule (Fin d) ℓ)
    (hYax : IsAxiallySymmetric e Y) :
    ∃ Q : ℝ[X], Q.natDegree ≤ ℓ ∧ ∀ σ : SphereFin d, Y σ = Q.eval ⟪e.1, σ.1⟫ := by
  have he_ex : ∃ w : EuclFin d, ‖w‖ = 1 ∧ ⟪w, e.1⟫ = 0 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e.1)
    rw [finrank_euclideanSpace_fin,
      finrank_span_singleton (norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere e]; norm_num))]
      at hsum
    obtain ⟨⟨v, hv⟩, hvnz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℝ (ℝ ∙ e.1)ᗮ by omega)
    refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr fun h ↦ hvnz (Subtype.ext h))], ?_⟩
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm,
      (Submodule.mem_orthogonal _ v).mp hv e.1 (Submodule.mem_span_singleton_self _), mul_zero]
  obtain ⟨w, hw_norm, hw_orth⟩ := he_ex
  obtain ⟨p, hp, hpeq⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY
  have hphom : p.IsHomogeneous ℓ := (mem_harmonicSubmodule_iff.mp hp).1
  let Φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] (ℝ[X])[X] := MvPolynomial.aeval fun i : Fin d ↦
    Polynomial.C (Polynomial.C (e.1 i) * Polynomial.X) +
      Polynomial.C (Polynomial.C (w i)) * Polynomial.X
  set F : (ℝ[X])[X] := Φ p
  let hasBideg (q : (ℝ[X])[X]) (m : ℕ) : Prop :=
    ∀ k : ℕ, (m < k → q.coeff k = 0) ∧ (q.coeff k).natDegree ≤ m - k
  have hbd_add {q₁ q₂ : (ℝ[X])[X]} {m : ℕ} (h1 : hasBideg q₁ m) (h2 : hasBideg q₂ m) :
      hasBideg (q₁ + q₂) m := fun k ↦
    ⟨fun hk ↦ by rw [Polynomial.coeff_add, (h1 k).1 hk, (h2 k).1 hk, add_zero],
      by rw [Polynomial.coeff_add]
         exact (Polynomial.natDegree_add_le _ _).trans (max_le (h1 k).2 (h2 k).2)⟩
  have hbd_mul {q₁ q₂ : (ℝ[X])[X]} {d₁ d₂ : ℕ} (h1 : hasBideg q₁ d₁) (h2 : hasBideg q₂ d₂) :
      hasBideg (q₁ * q₂) (d₁ + d₂) := fun k ↦ by
    rw [Polynomial.coeff_mul]
    refine ⟨fun hk ↦ Finset.sum_eq_zero fun x hx ↦ ?_,
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun x hx ↦ ?_)⟩
    · have := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : d₁ < x.1
      · rw [(h1 x.1).1 hx1, zero_mul]
      · rw [(h2 x.2).1 (by omega), mul_zero]
    · dsimp only [Function.comp_apply]; have := Finset.mem_antidiagonal.mp hx
      by_cases hx1 : d₁ < x.1
      · rw [(h1 x.1).1 hx1, zero_mul]; simp
      · by_cases hx2 : d₂ < x.2
        · rw [(h2 x.2).1 hx2, mul_zero]; simp
        · exact Polynomial.natDegree_mul_le.trans
            (by have := (h1 x.1).2; have := (h2 x.2).2; omega)
  have hbd_C (a : ℝ) : hasBideg (Polynomial.C (Polynomial.C a)) 0 := fun k ↦ by
    rcases k with _ | k <;> [exact ⟨by omega, by simp⟩; exact ⟨fun _ ↦ by simp, by simp⟩]
  have hbd_X (i : Fin d) : hasBideg (Φ (MvPolynomial.X i)) 1 := fun k ↦ by
    rw [show Φ (MvPolynomial.X i) = Polynomial.C (Polynomial.C (e.1 i) * Polynomial.X) +
        Polynomial.C (Polynomial.C (w i)) * Polynomial.X by simp [Φ]]
    rcases k with _ | _ | k
    · exact ⟨by omega, by
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul_X,
          Nat.zero_ne_one, ↓reduceIte, add_zero, Nat.sub_zero]
        exact Polynomial.natDegree_mul_le.trans (by simp)⟩
    · exact ⟨by omega, by simp⟩
    · exact ⟨fun _ ↦ by simp, by simp⟩
  have hF_bd : hasBideg F ℓ := by
    rw [show F = ∑ s ∈ p.support, Φ (MvPolynomial.monomial s (p.coeff s)) by
      dsimp only [F]; conv_lhs => rw [p.as_sum]; rw [map_sum]]
    refine Finset.sum_induction _ (fun q ↦ hasBideg q ℓ) (fun _ _ ↦ hbd_add)
      (fun _ ↦ ⟨fun _ ↦ by simp, by simp⟩) fun s hs ↦ ?_
    have hsl : ∑ i ∈ s.support, s i = ℓ := by
      simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply, Finsupp.sum] using
        hphom (MvPolynomial.mem_support_iff.mp hs)
    have hpow {q : (ℝ[X])[X]} {m : ℕ} (hq : hasBideg q m) (n : ℕ) : hasBideg (q ^ n) (n * m) := by
      induction n with
      | zero => simpa using hbd_C 1
      | succ n ih => rw [pow_succ, Nat.succ_mul]; exact hbd_mul ih hq
    have hprod : ∀ u : Finset (Fin d),
        hasBideg (∏ i ∈ u, Φ (MvPolynomial.X i) ^ s i) (∑ i ∈ u, s i) := fun u ↦ by
      classical
      induction u using Finset.induction_on with
      | empty => simpa using hbd_C 1
      | insert a u ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        simpa [mul_one] using hbd_mul (hpow (hbd_X a) (s a)) ih
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
    have hC : algebraMap ℝ (ℝ[X])[X] (p.coeff s) = Polynomial.C (Polynomial.C (p.coeff s)) := rfl
    have hprod_l : hasBideg (s.prod fun a b ↦ Φ (MvPolynomial.X a ^ b)) ℓ := by
      simpa [Finsupp.prod, map_pow, hsl] using hprod s.support
    rw [hC]; simpa [zero_add] using hbd_mul (hbd_C (p.coeff s)) hprod_l
  have hψ_eval (t s : ℝ) :
      Polynomial.eval₂ (Polynomial.evalRingHom t) s F = MvPolynomial.eval (t • e.1 + s • w) p := by
    let ψ : (ℝ[X])[X] →+* ℝ := Polynomial.eval₂RingHom (Polynomial.evalRingHom t) s
    change (ψ.comp Φ.toRingHom) p = (MvPolynomial.eval (t • e.1 + s • w)) p
    congr 1; refine MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.eval_C,
        ψ, Φ, MvPolynomial.aeval_C]
      change Polynomial.eval₂ (Polynomial.evalRingHom t) s (Polynomial.C (Polynomial.C a)) = a; simp
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X,
        MvPolynomial.eval_X, ψ, Φ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add,
        Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.coe_evalRingHom,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]; ring
  let Q : ℝ[X] := ∑ j ∈ Finset.range (ℓ / 2 + 1),
    F.coeff (2 * j) * ((1 : ℝ[X]) - Polynomial.X ^ 2) ^ j
  refine ⟨Q, (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_), fun u ↦ ?_⟩
  · have hj1 : 2 * j ≤ ℓ := by have := Finset.mem_range.mp hj; omega
    have hdeg2 : ((1 : ℝ[X]) - Polynomial.X ^ 2).natDegree ≤ 2 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    exact Polynomial.natDegree_mul_le.trans
      ((add_le_add (hF_bd (2 * j)).2 (Polynomial.natDegree_pow_le.trans
        (Nat.mul_le_mul_left j hdeg2))).trans (by omega))
  · set t : ℝ := ⟪e.1, u.1⟫
    have ht_le : t ^ 2 ≤ 1 := by
      have habs : |t| ≤ 1 := by
        simpa [t, norm_eq_of_mem_sphere e, norm_eq_of_mem_sphere u] using
          abs_real_inner_le_norm e.1 u.1
      nlinarith [sq_abs t, abs_nonneg t]
    set s : ℝ := Real.sqrt (1 - t ^ 2)
    have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
    have hpm (ε : ℝ) (hε : ε ^ 2 = 1) : Y u = MvPolynomial.eval (t • e.1 + (ε * s) • w) p := by
      have hsq : ‖t • e.1 + (ε * s) • w‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          real_inner_comm, hw_orth, mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul,
          Real.norm_eq_abs, Real.norm_eq_abs, norm_eq_of_mem_sphere e, hw_norm, mul_one, mul_one,
          sq_abs, sq_abs, mul_pow, hε, one_mul, hs2]; ring
      let v : SphereFin d := ⟨t • e.1 + (ε * s) • w,
        mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg (t • e.1 + (ε * s) • w)])⟩
      have hinner : ⟪e.1, u.1⟫ = ⟪e.1, v.1⟫ := by
        change t = ⟪e.1, t • e.1 + (ε * s) • w⟫
        rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere e, one_pow, real_inner_comm w e.1, hw_orth]; ring
      rw [hYax.apply_eq_of_inner_eq hinner, ← hpeq, sphereEval_apply]
    have heval_sum (r : ℝ) : Polynomial.eval₂ (Polynomial.evalRingHom t) r F =
        ∑ k ∈ Finset.range (ℓ + 1), (F.coeff k).eval t * r ^ k :=
      Polynomial.eval₂_eq_sum_range' (Polynomial.evalRingHom t) (Nat.lt_succ_of_le
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ (hF_bd k).1 hk)) r
    have havg : (Polynomial.eval₂ (Polynomial.evalRingHom t) s F +
          Polynomial.eval₂ (Polynomial.evalRingHom t) (-s) F) / 2 = Q.eval t := by
      rw [heval_sum s, heval_sum (-s), ← Finset.sum_add_distrib, Finset.sum_div,
        ← Finset.sum_filter_add_sum_filter_not (Finset.range (ℓ + 1)) (fun k ↦ k % 2 = 0),
        Finset.sum_eq_zero (s := (Finset.range (ℓ + 1)).filter (fun k ↦ ¬ k % 2 = 0)) fun k hk ↦ by
          rw [(Nat.odd_iff.mpr (by have := (Finset.mem_filter.mp hk).2; omega)).neg_pow]; ring,
        add_zero, show Q.eval t =
            ∑ j ∈ Finset.range (ℓ / 2 + 1), (F.coeff (2 * j)).eval t * (1 - t ^ 2) ^ j by
          dsimp only [Q]; rw [← Polynomial.coe_evalRingHom, map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp]
      refine Finset.sum_bij (fun k _ ↦ k / 2)
        (fun k hk ↦ Finset.mem_range.mpr
          (by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by
          have := (Finset.mem_filter.mp hk₁).2; have := (Finset.mem_filter.mp hk₂).2; omega)
        (fun j hj ↦ ⟨2 * j, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by omega⟩, by omega⟩)
        (fun k hk ↦ by
          have hke : k % 2 = 0 := (Finset.mem_filter.mp hk).2
          have hk2 : 2 * (k / 2) = k := by omega
          rw [(Nat.even_iff.mpr hke).neg_pow, hk2, ← hs2, ← pow_mul, hk2]; ring)
    have hu1 := hpm 1 (by norm_num); have hu2 := hpm (-1) (by norm_num)
    simp only [one_mul, neg_one_mul] at hu1 hu2
    rw [← havg, hψ_eval t s, hψ_eval t (-s), ← hu1, ← hu2]; ring

private lemma poly_eq_sum_sphericalGegenbauerPoly_fin {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) :
    ∀ Q : ℝ[X], Q.natDegree ≤ ℓ →
      ∃ c : ℕ → ℝ, Q = ∑ k ∈ Finset.range (ℓ + 1),
        Polynomial.C (c k) * Polynomial.sphericalGegenbauerPoly ℝ d k := by
  induction ℓ with
  | zero =>
    intro Q hQ
    exact ⟨fun _ ↦ Q.coeff 0,
      by simpa using Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ)⟩
  | succ m ih =>
    intro Q hQ
    have hlead : (Polynomial.sphericalGegenbauerPoly ℝ d (m + 1)).coeff (m + 1) ≠ 0 := by
      have hne : Polynomial.sphericalGegenbauerPoly ℝ d (m + 1) ≠ 0 := fun h ↦
        (one_ne_zero : (1 : ℝ) ≠ 0) <| by
          simpa [Polynomial.eval_one_sphericalGegenbauerPoly ℝ hd] using
            congrArg (Polynomial.eval (1 : ℝ)) h
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
      rwa [Polynomial.leadingCoeff,
        Polynomial.natDegree_sphericalGegenbauerPoly ℝ hd (m + 1)] at hlc
    set α : ℝ := Q.coeff (m + 1) / (Polynomial.sphericalGegenbauerPoly ℝ d (m + 1)).coeff (m + 1)
    set R : ℝ[X] := Q - Polynomial.C α * Polynomial.sphericalGegenbauerPoly ℝ d (m + 1)
    obtain ⟨c, hc⟩ := ih R (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hkm : k = m + 1
      · subst hkm; dsimp only [α]; rw [div_mul_cancel₀ _ hlead, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ (by omega)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
            (Polynomial.natDegree_sphericalGegenbauerPoly_le ℝ d (m + 1)) (by omega)),
          mul_zero, sub_zero])
    refine ⟨fun k ↦ if k = m + 1 then α else c k, ?_⟩
    rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    rw [show ∑ k ∈ Finset.range (m + 1), Polynomial.C (if k = m + 1 then α else c k) *
          Polynomial.sphericalGegenbauerPoly ℝ d k = R by
      rw [hc]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp [show k ≠ m + 1 by have := Finset.mem_range.mp hk; omega]]
    dsimp only [R]; ring

/-- **One-dimensionality of axially symmetric spherical harmonics.** Every spherical harmonic
`Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ` (`2 ≤ d`) that is axially symmetric with
respect to `e` equals `Y e • axialSphericalHarmonic hd ℓ e`. -/
theorem eq_smul_axialSphericalHarmonic_of_isAxiallySymmetric {d : ℕ} (hd : 2 ≤ d) {ℓ : ℕ}
    {e : SphereFin d} {Y : C(SphereFin d, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ) (hYax : IsAxiallySymmetric e Y) :
    Y = Y e • (axialSphericalHarmonic hd ℓ e : C(SphereFin d, ℝ)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨Q, hQdeg, hQeval⟩ := exists_poly_of_isAxiallySymmetric hd ℓ e hY hYax
  obtain ⟨c, hQsum⟩ := poly_eq_sum_sphericalGegenbauerPoly_fin hd ℓ Q hQdeg
  let f (k : ℕ) : C(SphereFin d, ℝ) := (axialSphericalHarmonic hd k e : C(SphereFin d, ℝ))
  have hf_mem (k : ℕ) : f k ∈ sphericalHarmonicSubmodule (Fin d) k :=
    (axialSphericalHarmonic hd k e).2
  let diff : C(SphereFin d, ℝ) := Y - c ℓ • f ℓ
  have hdiff_mem : diff ∈ sphericalHarmonicSubmodule (Fin d) ℓ :=
    Submodule.sub_mem _ hY (Submodule.smul_mem _ (c ℓ) (hf_mem ℓ))
  have hdiff_eq : diff = ∑ k ∈ Finset.range ℓ, c k • f k := by
    ext σ
    simp only [diff, f, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.sum_apply,
      smul_eq_mul, hQeval σ, axialSphericalHarmonic_apply]
    rw [hQsum, Finset.sum_range_succ, ← Polynomial.coe_evalRingHom, map_add, map_sum]; simp
  let toLpMap := ContinuousMap.toLp (E := ℝ) 2 (uniformSphereMeasure (EuclFin d)) ℝ
  have hinner_zero : ⟪toLpMap diff, toLpMap diff⟫ = 0 := by
    rw [show ⟪toLpMap diff, toLpMap diff⟫ =
        ⟪toLpMap diff, toLpMap (∑ k ∈ Finset.range ℓ, c k • f k)⟫ by rw [hdiff_eq],
      map_sum, inner_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [toLpMap.map_smul, inner_smul_right]
    have h0 : ⟪toLpMap diff, toLpMap (f k)⟫ = 0 :=
      orthogonalFamily_sphericalHarmonicLpSubmodule (σ := Fin d)
        (show ℓ ≠ k by have := Finset.mem_range.mp hk; omega)
        ⟨toLpMap diff, mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨diff, hdiff_mem, rfl⟩⟩
        ⟨toLpMap (f k), mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨f k, hf_mem k, rfl⟩⟩
    rw [h0, mul_zero]
  have hsub : sphericalHarmonicEquivLp ℓ ⟨diff, hdiff_mem⟩ = sphericalHarmonicEquivLp ℓ 0 := by
    rw [LinearEquiv.map_zero]; ext1; exact inner_self_eq_zero.mp hinner_zero
  have hYeq : Y = c ℓ • f ℓ :=
    sub_eq_zero.mp (congrArg Subtype.val ((sphericalHarmonicEquivLp ℓ).injective hsub))
  have hc : c ℓ = Y e := by
    have hev := congrArg (fun g : C(SphereFin d, ℝ) ↦ g e) hYeq
    simpa [f, axialSphericalHarmonic_apply_self hd ℓ e] using hev.symm
  rwa [hc] at hYeq

/-- **Existence and uniqueness of normalized axially symmetric spherical harmonics.** For every
ambient dimension `2 ≤ d`, degree `ℓ : ℕ`, and pole `e ∈ S^{d-1}`, there exists a unique spherical
harmonic `Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ` axially symmetric with respect to
`e` satisfying `Y e = 1`, namely `axialSphericalHarmonic hd ℓ e`. -/
theorem existsUnique_axialSphericalHarmonic {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) (e : SphereFin d) :
    ∃! Y : C(SphereFin d, ℝ),
      Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ ∧
        MvPolynomial.IsAxiallySymmetric e Y ∧ Y e = 1 := by
  refine ⟨(axialSphericalHarmonic hd ℓ e : C(SphereFin d, ℝ)),
    ⟨(axialSphericalHarmonic hd ℓ e).2, isAxiallySymmetric_axialSphericalHarmonic hd ℓ e,
      axialSphericalHarmonic_apply_self hd ℓ e⟩, ?_⟩
  rintro Y ⟨hY, hYax, hYe⟩
  rw [eq_smul_axialSphericalHarmonic_of_isAxiallySymmetric hd hY hYax, hYe, one_smul]

/-- Specialization of `MvPolynomial.existsUnique_axialSphericalHarmonic` to the first standard basis
pole `stdBasisSphere` ($e_1 \in \mathbb{S}^{d-1}$). -/
theorem existsUnique_axialSphericalHarmonic_stdBasisSphere {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) :
    ∃! Y : C(SphereFin d, ℝ),
      Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ ∧
        MvPolynomial.IsAxiallySymmetric (stdBasisSphere (by omega : 1 ≤ d)) Y ∧
        Y (stdBasisSphere (by omega : 1 ≤ d)) = 1 :=
  existsUnique_axialSphericalHarmonic hd ℓ (stdBasisSphere (by omega : 1 ≤ d))

end AxialSphericalHarmonic

/-! ### Section 3: Unified Funk–Hecke Formula (`2 ≤ d`) and Modal Parseval Expansions -/

section FunkHeckeAndParseval

/-- **Unified Funk–Hecke theorem for all $d \ge 2$.** For every ambient dimension `2 ≤ d`, degree
`ℓ : ℕ`, spherical harmonic `Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ`, poles
`e, σ ∈ S^{d-1}`, and profile `b : ℝ → ℝ` with `σ' ↦ b ⟪e, σ'⟫` integrable on `volume.toSphere`,
$$\int_{\mathbb{S}^{d-1}} Y(\sigma')\,b(\sigma' \cdot \sigma)\,d\sigma'
  = Y(\sigma) \int_{\mathbb{S}^{d-1}} P_\ell^{(d)}(e \cdot \sigma')\,b(e \cdot \sigma')\,d\sigma'.$$
-/
theorem integral_toSphere_mul_zonal_eq {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ) {Y : C(SphereFin d, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ) (e σ : SphereFin d) {b : ℝ → ℝ}
    (hb : MeasureTheory.Integrable
      (fun σ' : SphereFin d ↦ b ⟪(e : EuclFin d), (σ' : EuclFin d)⟫) (sphereVol d)) :
    ∫ σ' : SphereFin d, Y σ' * b ⟪(σ' : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d =
      Y σ * ∫ σ' : SphereFin d,
        (Polynomial.sphericalGegenbauerPoly ℝ d ℓ).eval ⟪(e : EuclFin d), (σ' : EuclFin d)⟫ *
          b ⟪(e : EuclFin d), (σ' : EuclFin d)⟫ ∂sphereVol d := by
  have hb_σ := integrable_zonal_pole_transfer e σ hb
  have hint_cont (W : C(SphereFin d, ℝ)) :
      Integrable (fun σ' : SphereFin d ↦ W σ' * b ⟪σ'.1, σ.1⟫) (sphereVol d) :=
    hb_σ.bdd_mul W.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ' ↦ ContinuousMap.norm_coe_le_norm W σ')
  let L₀ : sphericalHarmonicLpSubmodule (Fin d) ℓ →ₗ[ℝ] ℝ :=
    { toFun := fun W ↦ ∫ σ', ((sphericalHarmonicEquivLp ℓ).symm W : C(_, ℝ)) σ' * b ⟪σ'.1, σ.1⟫
        ∂sphereVol d
      map_add' := fun W₁ W₂ ↦ by
        simp only [map_add, Submodule.coe_add, ContinuousMap.add_apply, add_mul]
        exact integral_add (hint_cont _) (hint_cont _)
      map_smul' := fun c W ↦ by
        simp only [map_smul, Submodule.coe_smul_of_tower, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc]
        exact integral_const_mul c _ }
  let Z₀ : sphericalHarmonicLpSubmodule (Fin d) ℓ :=
    (InnerProductSpace.toDual ℝ (sphericalHarmonicLpSubmodule (Fin d) ℓ)).symm
      L₀.toContinuousLinearMap
  let Z : sphericalHarmonicSubmodule (Fin d) ℓ := (sphericalHarmonicEquivLp ℓ).symm Z₀
  have hZ_repr (V : sphericalHarmonicSubmodule (Fin d) ℓ) :
      ⟪sphericalHarmonicEquivLp ℓ Z, sphericalHarmonicEquivLp ℓ V⟫ =
        ∫ σ', (V : C(_, ℝ)) σ' * b ⟪σ'.1, σ.1⟫ ∂sphereVol d := by
    dsimp only [Z]
    rw [LinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]
    change L₀ (sphericalHarmonicEquivLp ℓ V) = _
    simp [L₀]
  have hZ_ax : IsAxiallySymmetric σ (Z : C(_, ℝ)) := by
    intro U hUσ τ
    rw [← inner_sphericalHarmonicEquivLp_zonalHarmonic ℓ (U.unitSphereEquiv τ) Z,
      ← inner_sphericalHarmonicEquivLp_zonalHarmonic ℓ τ Z,
      real_inner_comm (sphericalHarmonicEquivLp ℓ Z)
        (sphericalHarmonicEquivLp ℓ (zonalHarmonic ℓ (U.unitSphereEquiv τ))),
      real_inner_comm (sphericalHarmonicEquivLp ℓ Z)
        (sphericalHarmonicEquivLp ℓ (zonalHarmonic ℓ τ)),
      hZ_repr, hZ_repr, ← integral_unitSphereEquiv_toSphere U]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ' ↦ ?_)
    dsimp only
    rw [zonalHarmonic_map_linearIsometryEquiv ℓ U τ σ',
      LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    congr 2
    nth_rw 1 [← hUσ]
    exact U.inner_map_map _ _
  set c : ℝ := (Z : C(_, ℝ)) σ * (Module.finrank ℝ (harmonicSubmodule (Fin d) ℝ ℓ) : ℝ)⁻¹
  have hZ_eq : Z = c • zonalHarmonic ℓ σ := by
    ext1
    have h1 := eq_smul_axialSphericalHarmonic_of_isAxiallySymmetric hd Z.2 hZ_ax
    rw [axialSphericalHarmonic_eq_inv_finrank_smul_zonalHarmonic] at h1
    simpa [c, smul_smul] using h1
  have hL_eval (V : sphericalHarmonicSubmodule (Fin d) ℓ) :
      ∫ σ', (V : C(_, ℝ)) σ' * b ⟪σ'.1, σ.1⟫ ∂sphereVol d = (V : C(_, ℝ)) σ * c := by
    rw [← hZ_repr V, hZ_eq, map_smul, inner_smul_left, RCLike.conj_to_real,
      inner_sphericalHarmonicEquivLp_zonalHarmonic, mul_comm]
  have hc_val := hL_eval (axialSphericalHarmonic hd ℓ σ)
  rw [axialSphericalHarmonic_apply_self hd ℓ σ, one_mul] at hc_val
  have hc_pole : c = ∫ σ' : SphereFin d,
      (Polynomial.sphericalGegenbauerPoly ℝ d ℓ).eval ⟪e.1, σ'.1⟫ * b ⟪e.1, σ'.1⟫ ∂sphereVol d := by
    rw [← hc_val]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun σ' ↦ ?_)).trans
      (integral_zonal_pole_transfer σ e
        (fun t ↦ (Polynomial.sphericalGegenbauerPoly ℝ d ℓ).eval t * b t))
    simp [axialSphericalHarmonic_apply hd ℓ σ σ', real_inner_comm σ'.1 σ.1]
  rw [hL_eval ⟨Y, hY⟩, hc_pole]

/-- Index type `Σ ℓ : ℕ, Fin (dim H_ℓ(S^{d-1}))` for the pure-degree orthonormal spherical harmonic
basis on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`. -/
abbrev SphereHarmonicFinIdx (d : ℕ) : Type :=
  Σ ℓ : ℕ, Fin (Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) ℓ))

/-- Canonical continuous (and smooth) pure-degree orthonormal spherical harmonic basis element on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` (`1 ≤ d`). -/
def sphereHarmonicFinBasis {d : ℕ} (hd : 1 ≤ d) (idx : SphereHarmonicFinIdx d) :
    C(SphereFin d, ℝ) :=
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin d) idx)).choose

/-- Definitional unfolding of `MvPolynomial.sphereHarmonicFinBasis`. -/
theorem sphereHarmonicFinBasis_def {d : ℕ} (hd : 1 ≤ d) (idx : SphereHarmonicFinIdx d) :
    sphereHarmonicFinBasis hd idx =
      let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
      (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
        (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin d) idx)).choose := by
  rfl

private lemma sphereHarmonicFinBasis_succ (m : ℕ) (hd : 1 ≤ m + 1)
    (idx : SphereHarmonicFinIdx (m + 1)) :
    sphereHarmonicFinBasis hd idx = TauCeti.Mostow.sphereHarmonicBasis m idx := by
  rw [sphereHarmonicFinBasis_def, TauCeti.Mostow.sphereHarmonicBasis_def]

/-- Every basis element `sphereHarmonicFinBasis hd idx` belongs to
`MvPolynomial.sphericalHarmonicSubmodule (Fin d) idx.1`. -/
theorem sphereHarmonicFinBasis_mem {d : ℕ} (hd : 1 ≤ d) (idx : SphereHarmonicFinIdx d) :
    sphereHarmonicFinBasis hd idx ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) idx.1 := by
  rw [sphereHarmonicFinBasis_def]
  exact (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
     MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin d) idx)).choose_spec.1

@[simp, grind =]
theorem toLp_sphereHarmonicFinBasis {d : ℕ} (hd : 1 ≤ d) (idx : SphereHarmonicFinIdx d) :
    ContinuousMap.toLp 2 (sphereVol d) ℝ (sphereHarmonicFinBasis hd idx) =
      (let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
       MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin d) idx) := by
  rw [sphereHarmonicFinBasis_def]
  exact (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
     MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin d) idx)).choose_spec.2

/-- Orthonormality of `sphereHarmonicFinBasis hd` in `L²(volume.toSphere)`. -/
theorem integral_sphereHarmonicFinBasis_mul {d : ℕ} (hd : 1 ≤ d) (i j : SphereHarmonicFinIdx d) :
    ∫ σ : SphereFin d, sphereHarmonicFinBasis hd i σ * sphereHarmonicFinBasis hd j σ ∂sphereVol d =
      if i = j then 1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simp_rw [sphereHarmonicFinBasis_succ m hd]
  exact TauCeti.Mostow.integral_sphereHarmonicBasis_mul m i j

/-- Antipodal parity of spherical harmonics: every `Y ∈ sphericalHarmonicSubmodule ι ℓ` satisfies
`Y (-σ) = (-1)^ℓ * Y σ`. -/
theorem apply_neg_of_mem_sphericalHarmonicSubmodule {ι : Type*} [Fintype ι] {ℓ : ℕ}
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ ι) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule ι ℓ)
    (σ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    Y (-σ) = (-1 : ℝ) ^ ℓ * Y σ := by
  obtain ⟨P, hP, rfl⟩ := mem_sphericalHarmonicSubmodule_iff.mp hY
  have hPhom : P.IsHomogeneous ℓ := (mem_harmonicSubmodule_iff.mp hP).1
  have hneg : (fun i : ι ↦ ((-σ : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
      EuclideanSpace ℝ ι) i) = (-1 : ℝ) • fun i : ι ↦ (σ : EuclideanSpace ℝ ι) i := by
    ext i; simp
  rw [sphereEval_apply, sphereEval_apply, hneg, hPhom.eval_smul]

/-- Spherical Fourier coefficient `∫_{S^{d-1}} f(σ) Y_{idx}(σ) dσ` of `f` on `Fin d` (`1 ≤ d`). -/
def sphereFourierFinCoeff {d : ℕ} (hd : 1 ≤ d) (f : SphereFin d → ℝ)
    (idx : SphereHarmonicFinIdx d) : ℝ :=
  ∫ σ : SphereFin d, f σ * sphereHarmonicFinBasis hd idx σ ∂sphereVol d

/-- Definitional unfolding of `MvPolynomial.sphereFourierFinCoeff`. -/
theorem sphereFourierFinCoeff_def {d : ℕ} (hd : 1 ≤ d) (f : SphereFin d → ℝ)
    (idx : SphereHarmonicFinIdx d) :
    sphereFourierFinCoeff hd f idx =
      ∫ σ : SphereFin d, f σ * sphereHarmonicFinBasis hd idx σ ∂sphereVol d := by
  rfl

private lemma sphereFourierFinCoeff_succ (m : ℕ) (hd : 1 ≤ m + 1) (f : SphereFin (m + 1) → ℝ)
    (idx : SphereHarmonicFinIdx (m + 1)) :
    sphereFourierFinCoeff hd f idx = TauCeti.Mostow.sphereFourierCoeff m f idx := by
  rw [sphereFourierFinCoeff_def, TauCeti.Mostow.sphereFourierCoeff_def]
  simp_rw [sphereHarmonicFinBasis_succ m hd]

/-- **Vanishing of odd spherical harmonic modes for antipodally even functions.** If `f` satisfies
`f (-σ) = f σ` for all `σ ∈ S^{d-1}`, then `sphereFourierFinCoeff hd f idx = 0` whenever `idx.1` is
odd. -/
theorem sphereFourierFinCoeff_eq_zero_of_even_of_odd {d : ℕ} (hd : 1 ≤ d) {f : SphereFin d → ℝ}
    (hf : ∀ σ : SphereFin d, f (-σ) = f σ) {idx : SphereHarmonicFinIdx d} (hodd : Odd idx.1) :
    sphereFourierFinCoeff hd f idx = 0 := by
  let U : EuclFin d ≃ₗᵢ[ℝ] EuclFin d := LinearIsometryEquiv.neg ℝ
  have hU (σ : SphereFin d) : U.unitSphereEquiv σ = -σ := Subtype.ext (by simp [U])
  have hinv := integral_unitSphereEquiv_toSphere U
    (fun σ ↦ f σ * sphereHarmonicFinBasis hd idx σ)
  have hneg : (∫ σ : SphereFin d,
        (fun τ ↦ f τ * sphereHarmonicFinBasis hd idx τ) (U.unitSphereEquiv σ) ∂sphereVol d) =
      -sphereFourierFinCoeff hd f idx := by
    rw [sphereFourierFinCoeff_def, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    dsimp only
    rw [hU σ, hf σ, apply_neg_of_mem_sphericalHarmonicSubmodule (sphereHarmonicFinBasis_mem hd idx),
      hodd.neg_one_pow]; ring
  rw [sphereFourierFinCoeff_def] at hneg ⊢; linarith

/-- **Spherical Parseval inner-product identity on `Fin d` (`1 ≤ d`).** -/
theorem hasSum_sphereFourierFinCoeff_mul {d : ℕ} (hd : 1 ≤ d) {f g : SphereFin d → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    HasSum (fun idx : SphereHarmonicFinIdx d ↦
        sphereFourierFinCoeff hd f idx * sphereFourierFinCoeff hd g idx)
      (∫ σ : SphereFin d, f σ * g σ ∂sphereVol d) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simp_rw [sphereFourierFinCoeff_succ m hd]
  exact TauCeti.Mostow.hasSum_sphereFourierCoeff_mul hf hg

/-- **Spherical Parseval $L^2$ identity on `Fin d` (`1 ≤ d`).** -/
theorem hasSum_sphereFourierFinCoeff_sq {d : ℕ} (hd : 1 ≤ d) {f : SphereFin d → ℝ}
    (hf : Continuous f) :
    HasSum (fun idx : SphereHarmonicFinIdx d ↦ sphereFourierFinCoeff hd f idx ^ 2)
      (∫ σ : SphereFin d, f σ ^ 2 ∂sphereVol d) := by
  simpa only [sq] using hasSum_sphereFourierFinCoeff_mul hd hf hf

/-- **Spherical Green's first identity on `Fin d` (`1 ≤ d`):** for every `C²` function `f`,
`∫ (-Δ_{S^{d-1}} f) f dσ = ∫ ‖∇_{S^{d-1}} f‖² dσ`. -/
theorem integral_neg_laplaceBeltrami_mul_eq_integral_norm_mgradient_sq {d : ℕ} (hd : 1 ≤ d)
    [Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1)] {f : SphereFin d → ℝ}
    (hf : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) 2 f) :
    ∫ σ : SphereFin d, (-TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) f σ) * f σ ∂sphereVol d =
      ∫ σ : SphereFin d, ‖TauCeti.Manifold.mgradient (𝓡 (d - 1)) f σ‖ ^ 2 ∂sphereVol d := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  generalize hk : m + 1 - 1 = k at *
  obtain rfl : m = k := by omega
  have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami
    (hf.of_le (by simp)) (HasCompactSupport.of_compactSpace _) hf
  rw [TauCeti.Mostow.riemannianVolume_sphere_eq_toSphere m] at hgreen
  simp_rw [real_inner_self_eq_norm_sq] at hgreen
  have hneg : ∫ σ : SphereFin (m + 1),
      (-TauCeti.Manifold.laplaceBeltrami (𝓡 m) f σ) * f σ ∂sphereVol (m + 1) =
      -∫ σ : SphereFin (m + 1),
        f σ * TauCeti.Manifold.laplaceBeltrami (𝓡 m) f σ ∂sphereVol (m + 1) := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  linarith

/-- Spherical Fourier coefficient of `-Δ_{S^{d-1}} f` on `Fin d` (`1 ≤ d`). -/
theorem sphereFourierFinCoeff_neg_laplaceBeltrami {d : ℕ} (hd : 1 ≤ d)
    [Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1)] {f : SphereFin d → ℝ}
    (hf : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) 2 f) (idx : SphereHarmonicFinIdx d) :
    sphereFourierFinCoeff hd (fun σ ↦ -TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) f σ) idx =
      TauCeti.Mostow.sphereEigenvalue (d - 1) idx.1 * sphereFourierFinCoeff hd f idx := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  generalize hk : m + 1 - 1 = k at *
  obtain rfl : m = k := by omega
  rw [sphereFourierFinCoeff_succ m hd, sphereFourierFinCoeff_succ m hd,
    TauCeti.Mostow.sphereFourierCoeff_def]
  simp_rw [neg_mul, integral_neg, ← TauCeti.Mostow.sphereFourierCoeff_def,
    TauCeti.Mostow.sphereFourierCoeff_laplaceBeltrami hf idx, neg_mul, neg_neg]

/-- **Modal Parseval expansion of `∫ (-Δ_{S^{d-1}} f) f dσ` on `Fin d` (`1 ≤ d`).** -/
theorem hasSum_sphereEigenvalue_mul_sq_eq_integral_neg_laplaceBeltrami_mul {d : ℕ} (hd : 1 ≤ d)
    [Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1)] {f : SphereFin d → ℝ}
    (hf : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) 2 f) :
    HasSum (fun idx : SphereHarmonicFinIdx d ↦
        TauCeti.Mostow.sphereEigenvalue (d - 1) idx.1 * sphereFourierFinCoeff hd f idx ^ 2)
      (∫ σ : SphereFin d,
        (-TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) f σ) * f σ ∂sphereVol d) := by
  rw [integral_neg_laplaceBeltrami_mul_eq_integral_norm_mgradient_sq hd hf]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  generalize hk : m + 1 - 1 = k at *
  obtain rfl : m = k := by omega
  simp_rw [sphereFourierFinCoeff_succ m hd]
  exact TauCeti.Mostow.hasSum_sphereEigenvalue_mul_sq_eq_integral_norm_mgradient_sq hf

/-- **Modal Parseval expansion of `∫ ‖∇_{S^{d-1}} f‖² dσ` on `Fin d` (`1 ≤ d`).** -/
theorem hasSum_sphereEigenvalue_mul_sq_eq_integral_norm_mgradient_fin_sq {d : ℕ} (hd : 1 ≤ d)
    [Fact (Module.finrank ℝ (EuclFin d) = (d - 1) + 1)] {f : SphereFin d → ℝ}
    (hf : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) 2 f) :
    HasSum (fun idx : SphereHarmonicFinIdx d ↦
        TauCeti.Mostow.sphereEigenvalue (d - 1) idx.1 * sphereFourierFinCoeff hd f idx ^ 2)
      (∫ σ : SphereFin d, ‖TauCeti.Manifold.mgradient (𝓡 (d - 1)) f σ‖ ^ 2 ∂sphereVol d) := by
  rw [← integral_neg_laplaceBeltrami_mul_eq_integral_norm_mgradient_sq hd hf]
  exact hasSum_sphereEigenvalue_mul_sq_eq_integral_neg_laplaceBeltrami_mul hd hf

end FunkHeckeAndParseval

end MvPolynomial

/-! ### Section 4: Spherical Boltzmann Operator, Eigenvalues, and Jump Parseval -/

namespace MeasureTheory

section BoltzmannOperator

/-- The **spherical Boltzmann operator** $\mathcal{B}_b(f)(\sigma)
= \int_{\mathbb{S}^{d-1}} (f(\sigma') - f(\sigma))\,b(\sigma' \cdot \sigma)\,d\sigma'$ on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` with collision kernel `b : ℝ → ℝ`. -/
def boltzmannSphereOp {d : ℕ} (b : ℝ → ℝ) (f : SphereFin d → ℝ) (σ : SphereFin d) : ℝ :=
  ∫ σ' : SphereFin d, (f σ' - f σ) * b ⟪(σ' : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d

/-- Definitional unfolding of `MeasureTheory.boltzmannSphereOp`. -/
theorem boltzmannSphereOp_def {d : ℕ} (b : ℝ → ℝ) (f : SphereFin d → ℝ) :
    boltzmannSphereOp b f = fun σ ↦
      ∫ σ' : SphereFin d, (f σ' - f σ) * b ⟪(σ' : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d := by
  rfl

@[simp, grind =]
theorem boltzmannSphereOp_apply {d : ℕ} (b : ℝ → ℝ) (f : SphereFin d → ℝ) (σ : SphereFin d) :
    boltzmannSphereOp b f σ =
      ∫ σ' : SphereFin d, (f σ' - f σ) * b ⟪(σ' : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d := by
  rfl

/-- Eigenvalue $\widetilde{\lambda}_\ell$ of the minus spherical Boltzmann operator $-\mathcal{B}_b$
on spherical harmonics of degree `ℓ` on $\mathbb{S}^{d-1}$ (`0` for `d = 0`). -/
def boltzmannSphereEigenvalue (d : ℕ) (b : ℝ → ℝ) (ℓ : ℕ) : ℝ :=
  if hd : 1 ≤ d then
    ∫ σ : SphereFin d,
      (1 - (Polynomial.sphericalGegenbauerPoly ℝ d ℓ).eval
        ⟪(MvPolynomial.stdBasisSphere hd : EuclFin d), (σ : EuclFin d)⟫) *
        b ⟪(MvPolynomial.stdBasisSphere hd : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d
  else 0

/-- Definitional unfolding of `MeasureTheory.boltzmannSphereEigenvalue`. -/
theorem boltzmannSphereEigenvalue_def (d : ℕ) (b : ℝ → ℝ) (ℓ : ℕ) :
    boltzmannSphereEigenvalue d b ℓ =
      if hd : 1 ≤ d then
        ∫ σ : SphereFin d,
          (1 - (Polynomial.sphericalGegenbauerPoly ℝ d ℓ).eval
            ⟪(MvPolynomial.stdBasisSphere hd : EuclFin d), (σ : EuclFin d)⟫) *
            b ⟪(MvPolynomial.stdBasisSphere hd : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d
      else 0 := by
  rfl

@[simp, grind =]
theorem boltzmannSphereEigenvalue_zero (d : ℕ) (b : ℝ → ℝ) :
    boltzmannSphereEigenvalue d b 0 = 0 := by
  rw [boltzmannSphereEigenvalue_def]; split_ifs <;> simp

/-- **Pole-invariance of `boltzmannSphereEigenvalue`.** For any `2 ≤ d` and any pole
`e ∈ S^{d-1}`,
$$\widetilde{\lambda}_\ell = \int_{\mathbb{S}^{d-1}} (1 - P_\ell^{(d)}(e \cdot \sigma))\,
  b(e \cdot \sigma)\,d\sigma.$$ -/
theorem boltzmannSphereEigenvalue_eq_integral {d : ℕ} (hd : 2 ≤ d) (b : ℝ → ℝ) (ℓ : ℕ)
    (e : SphereFin d) :
    boltzmannSphereEigenvalue d b ℓ =
      ∫ σ : SphereFin d,
        (1 - (Polynomial.sphericalGegenbauerPoly ℝ d ℓ).eval ⟪(e : EuclFin d), (σ : EuclFin d)⟫) *
          b ⟪(e : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d := by
  have hd1 : 1 ≤ d := by omega
  rw [boltzmannSphereEigenvalue_def]
  simp only [hd1, ↓reduceDIte]
  exact integral_zonal_pole_transfer (MvPolynomial.stdBasisSphere hd1) e
    (fun t ↦ (1 - (Polynomial.sphericalGegenbauerPoly ℝ d ℓ).eval t) * b t)

/-- **Minus spherical Boltzmann eigenvalue theorem (`2 ≤ d`).** Every spherical harmonic
`Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ` is an eigenfunction of $-\mathcal{B}_b$ with
eigenvalue `boltzmannSphereEigenvalue d b ℓ`:
$$-\mathcal{B}_b(Y)(\sigma) = \widetilde{\lambda}_\ell\,Y(\sigma).$$ -/
theorem neg_boltzmannSphereOp_of_mem_sphericalHarmonicSubmodule {d ℓ : ℕ} (hd : 2 ≤ d)
    {Y : C(SphereFin d, ℝ)} (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ)
    {b : ℝ → ℝ} (e : SphereFin d)
    (hb : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d))
    (σ : SphereFin d) :
    -MeasureTheory.boltzmannSphereOp b (Y : _ → ℝ) σ =
      MeasureTheory.boltzmannSphereEigenvalue d b ℓ * Y σ := by
  have hb_σ := integrable_zonal_pole_transfer e σ hb
  have hint1 : Integrable (fun σ' : SphereFin d ↦ Y σ' * b ⟪σ'.1, σ.1⟫) (sphereVol d) :=
    hb_σ.bdd_mul Y.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ' ↦ ContinuousMap.norm_coe_le_norm Y σ')
  have hint2 := hb_σ.const_mul (Y σ)
  have hb_int_eq : (∫ σ' : SphereFin d, b ⟪σ'.1, σ.1⟫ ∂sphereVol d) =
      ∫ σ' : SphereFin d, b ⟪e.1, σ'.1⟫ ∂sphereVol d :=
    (integral_congr_ae (Filter.Eventually.of_forall fun (σ' : SphereFin d) ↦
      congrArg b (real_inner_comm σ.1 σ'.1))).trans (integral_zonal_pole_transfer σ e b)
  let PC : C(SphereFin d, ℝ) :=
    ⟨fun σ' ↦ (Polynomial.sphericalGegenbauerPoly ℝ d ℓ).eval ⟪e.1, σ'.1⟫,
      (Polynomial.sphericalGegenbauerPoly ℝ d ℓ).continuous.comp (by fun_prop)⟩
  have hintP : Integrable
      (fun σ' : SphereFin d ↦ (Polynomial.sphericalGegenbauerPoly ℝ d ℓ).eval ⟪e.1, σ'.1⟫ *
        b ⟪e.1, σ'.1⟫) (sphereVol d) :=
    hb.bdd_mul PC.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ' ↦ ContinuousMap.norm_coe_le_norm PC σ')
  rw [boltzmannSphereOp_apply,
    show (fun σ' : SphereFin d ↦ (Y σ' - Y σ) * b ⟪σ'.1, σ.1⟫) =
      fun σ' ↦ Y σ' * b ⟪σ'.1, σ.1⟫ - Y σ * b ⟪σ'.1, σ.1⟫ by ext; ring,
    integral_sub hint1 hint2, neg_sub, integral_const_mul, hb_int_eq,
    MvPolynomial.integral_toSphere_mul_zonal_eq hd ℓ hY e σ hb, ← mul_sub,
    ← integral_sub hb hintP, boltzmannSphereEigenvalue_eq_integral hd b ℓ e, mul_comm]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Eigenvalue equation for `MeasureTheory.boltzmannSphereOp` on
`MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ`:
`boltzmannSphereOp b Y σ = -boltzmannSphereEigenvalue d b ℓ * Y σ`. -/
theorem boltzmannSphereOp_of_mem_sphericalHarmonicSubmodule {d ℓ : ℕ} (hd : 2 ≤ d)
    {Y : C(SphereFin d, ℝ)} (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) ℓ)
    {b : ℝ → ℝ} (e : SphereFin d)
    (hb : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d))
    (σ : SphereFin d) :
    MeasureTheory.boltzmannSphereOp b (Y : _ → ℝ) σ =
      -MeasureTheory.boltzmannSphereEigenvalue d b ℓ * Y σ := by
  have h := neg_boltzmannSphereOp_of_mem_sphericalHarmonicSubmodule hd hY e hb σ; linarith

/-- The dimensional and kernel-dependent Poincaré constant
$C_P(d, b) = \frac{1}{2}\,\frac{\lambda_2}{\widetilde{\lambda}_2}$ comparing
$-\Delta_{\mathbb{S}^{d-1}}$ and $-\mathcal{B}_b$ on antipodally even functions. -/
def boltzmannPoincareConst (d : ℕ) (b : ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (TauCeti.Mostow.sphereEigenvalue (d - 1) 2 /
    MeasureTheory.boltzmannSphereEigenvalue d b 2)

/-- Definitional unfolding of `MeasureTheory.boltzmannPoincareConst`. -/
theorem boltzmannPoincareConst_def (d : ℕ) (b : ℝ → ℝ) :
    boltzmannPoincareConst d b =
      (1 / 2 : ℝ) * (TauCeti.Mostow.sphereEigenvalue (d - 1) 2 /
        MeasureTheory.boltzmannSphereEigenvalue d b 2) := by
  rfl

/-- **Explicit Poincaré constant formula (`2 ≤ d`).** For every pole `e ∈ S^{d-1}`,
$$C_P(d, b) =
  \frac{d - 1}{\int_{\mathbb{S}^{d-1}} (1 - (e \cdot \sigma)^2)\,b(e \cdot \sigma)\,d\sigma}.$$ -/
theorem boltzmannPoincareConst_eq {d : ℕ} (hd : 2 ≤ d) (b : ℝ → ℝ) (e : SphereFin d) :
    MeasureTheory.boltzmannPoincareConst d b =
      ((d : ℝ) - 1) /
        ∫ σ : SphereFin d, (1 - ⟪(e : EuclFin d), (σ : EuclFin d)⟫ ^ 2) *
          b ⟪(e : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1_ne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [boltzmannPoincareConst_def, MvPolynomial.sphereEigenvalue_sub_one_eq hd 2,
    boltzmannSphereEigenvalue_eq_integral hd b 2 e]
  have hP2 (t : ℝ) : 1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval t =
      ((d : ℝ) / ((d : ℝ) - 1)) * (1 - t ^ 2) := by
    rw [Polynomial.sphericalGegenbauerPoly_two]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    field_simp [hd1_ne]; ring
  have hint_eq : (∫ σ : SphereFin d,
        (1 - (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval ⟪e.1, σ.1⟫) * b ⟪e.1, σ.1⟫
        ∂sphereVol d) =
      ((d : ℝ) / ((d : ℝ) - 1)) * ∫ σ : SphereFin d,
        (1 - ⟪e.1, σ.1⟫ ^ 2) * b ⟪e.1, σ.1⟫ ∂sphereVol d := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ by dsimp only; rw [hP2]; ring)
  rw [hint_eq]
  set I : ℝ := ∫ σ : SphereFin d, (1 - ⟪e.1, σ.1⟫ ^ 2) * b ⟪e.1, σ.1⟫ ∂sphereVol d
  by_cases hI : I = 0
  · simp [hI]
  · field_simp [hd_ne, hd1_ne, hI]; ring

/-- **Joint integrability of the spherical Boltzmann kernel on $\mathbb{S}^{d-1} \times
\mathbb{S}^{d-1}$ (`2 ≤ d`).** Whenever `σ' ↦ b ⟪e, σ'⟫` is integrable on `volume.toSphere`, the
two-point kernel `(σ, σ') ↦ b ⟪σ', σ⟫` is jointly integrable on
`volume.toSphere.prod volume.toSphere`. -/
theorem integrable_prod_boltzmannKernel {d : ℕ} (hd : 2 ≤ d) (e : SphereFin d) {b : ℝ → ℝ}
    (hb : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d)) :
    MeasureTheory.Integrable
      (fun p : SphereFin d × SphereFin d ↦ b ⟪(p.2 : EuclFin d), (p.1 : EuclFin d)⟫)
      ((sphereVol d).prod (sphereVol d)) := by
  let E := EuclFin d
  let S := SphereFin d
  let μ := sphereVol d
  have hnull : μ {e} = 0 := by
    let _ : Fact (Module.finrank ℝ E = (d - 1) + 1) :=
      MvPolynomial.finrank_euclideanSpace_fin_sub_one_fact (by omega)
    dsimp only [μ, E]
    rw [← MvPolynomial.riemannianVolume_sphere_fin_eq_toSphere (by omega : 1 ≤ d)]
    exact TauCeti.riemannianVolume_singleton_sphere (by omega : 0 < d - 1) e
  let U₀ : Set S := {e}ᶜ
  have hU₀_meas : MeasurableSet U₀ := isOpen_compl_singleton.measurableSet
  let ν : Measure U₀ := μ.comap Subtype.val
  have _ : IsFiniteMeasure ν :=
    ⟨by
      rw [Measure.comap_apply Subtype.val Subtype.coe_injective
        (fun _ hs ↦ hU₀_meas.subtype_image hs) μ MeasurableSet.univ]
      exact lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top μ univ)⟩
  let H (x : U₀) : E ≃ₗᵢ[ℝ] E := (ℝ ∙ ((e : E) - ((x : S) : E)))ᗮ.reflection
  have hH_cont : Continuous (fun q : U₀ × S ↦ (H q.1).unitSphereEquiv q.2) := by
    have hval : Continuous (fun q : U₀ × S ↦ ((H q.1).unitSphereEquiv q.2 : E)) := by
      have heq : (fun q : U₀ × S ↦ ((H q.1).unitSphereEquiv q.2 : E)) = fun q ↦
          -(2 • (⟪(e : E) - ((q.1 : S) : E), (q.2 : E)⟫ / ‖(e : E) - ((q.1 : S) : E)‖ ^ 2) •
            ((e : E) - ((q.1 : S) : E)) - (q.2 : E)) := by
        funext q
        rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]
        dsimp only [H]
        rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]; simp
      rw [heq]
      have hne : ∀ q : U₀ × S, ‖(e : E) - ((q.1 : S) : E)‖ ^ 2 ≠ 0 := fun q h0 ↦
        q.1.2 (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm)
      fun_prop (disch := exact hne _)
    exact hval.subtype_mk _
  let Φ : U₀ × S ≃ₜ U₀ × S :=
    { toFun := fun q ↦ (q.1, (H q.1).unitSphereEquiv q.2)
      invFun := fun q ↦ (q.1, (H q.1).unitSphereEquiv q.2)
      left_inv := fun q ↦ Prod.ext rfl (Subtype.ext (by simp [H]))
      right_inv := fun q ↦ Prod.ext rfl (Subtype.ext (by simp [H]))
      continuous_toFun := continuous_fst.prodMk hH_cont
      continuous_invFun := continuous_fst.prodMk hH_cont }
  have hmp_Φ : MeasurePreserving Φ (ν.prod μ) (ν.prod μ) :=
    { measurable := Φ.measurable
      map_eq := (Measure.prod_eq fun A B hA hB ↦ by
        rw [Measure.map_apply Φ.measurable (hA.prod hB),
          Measure.prod_apply (Φ.measurable (hA.prod hB))]
        have hslice (x : U₀) :
            μ (Prod.mk x ⁻¹' (Φ ⁻¹' (A ×ˢ B))) = A.indicator (fun _ ↦ μ B) x := by
          by_cases hx : x ∈ A
          · rw [indicator_of_mem hx]
            have hset : Prod.mk x ⁻¹' (Φ ⁻¹' (A ×ˢ B)) = (H x).unitSphereEquiv ⁻¹' B := by
              ext y; simp [Φ, hx]
            have hmp_x := measurePreserving_unitSphereEquiv_toSphere (H x)
            rw [hset, ← Measure.map_apply hmp_x.measurable hB, hmp_x.map_eq]
          · rw [indicator_of_notMem hx]
            have hset : Prod.mk x ⁻¹' (Φ ⁻¹' (A ×ˢ B)) = ∅ := by ext y; simp [Φ, hx]
            simp [hset]
        simp_rw [hslice]
        rw [lintegral_indicator_const hA, mul_comm]).symm }
  let ι : U₀ × S → S × S := Prod.map Subtype.val id
  have hemb_ι : MeasurableEmbedding ι :=
    (MeasurableEmbedding.subtype_coe hU₀_meas).prodMap MeasurableEmbedding.id
  have hmp_ι : MeasurePreserving ι (ν.prod μ) (μ.prod μ) :=
    { measurable := hemb_ι.measurable
      map_eq := (Measure.prod_eq fun A B hA hB ↦ by
        rw [Measure.map_apply hemb_ι.measurable (hA.prod hB),
          show ι ⁻¹' (A ×ˢ B) = (Subtype.val ⁻¹' A) ×ˢ B by ext ⟨x, y⟩; simp [ι],
          Measure.prod_prod,
          Measure.comap_apply Subtype.val Subtype.coe_injective
            (fun _ hs ↦ hU₀_meas.subtype_image hs) μ (measurable_subtype_coe hA),
          Subtype.image_preimage_coe, Set.inter_comm]
        have hdiff : A ∩ U₀ = A \ {e} := rfl
        rw [hdiff, measure_sdiff_null hnull]).symm }
  have hmp : MeasurePreserving (ι ∘ Φ) (ν.prod μ) (μ.prod μ) := hmp_ι.comp hmp_Φ
  have hemb : MeasurableEmbedding (ι ∘ Φ) :=
    hemb_ι.comp Φ.toMeasurableEquiv.measurableEmbedding
  rw [← hmp.integrable_comp_emb hemb]
  refine (hb.comp_snd ν).congr (Filter.Eventually.of_forall fun q ↦ ?_)
  change b ⟪(e : E), (q.2 : E)⟫ = b ⟪((H q.1).unitSphereEquiv q.2 : E), ((q.1 : S) : E)⟫
  have hHe : H q.1 (e : E) = ((q.1 : S) : E) :=
    Submodule.reflection_sub
      ((norm_eq_of_mem_sphere e).trans (norm_eq_of_mem_sphere (q.1 : S)).symm)
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, ← hHe, (H q.1).inner_map_map, real_inner_comm]

/-- **Bilinear jump-form identity for $-\mathcal{B}_b$ (`2 ≤ d`).** For any continuous
`f, g : S^{d-1} → ℝ` and collision kernel `b` with `σ ↦ b ⟪e, σ⟫` integrable on `volume.toSphere`,
$$\int_{\mathbb{S}^{d-1}} (-\mathcal{B}_b(f)(\sigma))\,g(\sigma)\,d\sigma
  = \frac{1}{2} \iint_{\mathbb{S}^{d-1} \times \mathbb{S}^{d-1}}
    (f(\sigma') - f(\sigma))\,(g(\sigma') - g(\sigma))\,b(\sigma' \cdot \sigma)\,
    d\sigma'\,d\sigma.$$ -/
theorem integral_neg_boltzmannSphereOp_mul_eq {d : ℕ} (hd : 2 ≤ d) {b : ℝ → ℝ} (e : SphereFin d)
    (hb : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d))
    {f g : SphereFin d → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ σ : SphereFin d, (-MeasureTheory.boltzmannSphereOp b f σ) * g σ ∂sphereVol d =
      (1 / 2 : ℝ) * ∫ σ : SphereFin d, ∫ σ' : SphereFin d,
        (f σ' - f σ) * (g σ' - g σ) * b ⟪(σ' : EuclFin d), (σ : EuclFin d)⟫
        ∂sphereVol d ∂sphereVol d := by
  let S := SphereFin d
  let μ := sphereVol d
  have hK := integrable_prod_boltzmannKernel hd e hb
  let w₁C : C(S × S, ℝ) := ⟨fun p ↦ -(f p.2 - f p.1) * g p.1, by fun_prop⟩
  let w₂C : C(S × S, ℝ) := ⟨fun p ↦ -(f p.1 - f p.2) * g p.2, by fun_prop⟩
  let wJC : C(S × S, ℝ) := ⟨fun p ↦ (f p.2 - f p.1) * (g p.2 - g p.1), by fun_prop⟩
  have hint₁ := hK.bdd_mul w₁C.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ContinuousMap.norm_coe_le_norm w₁C p)
  have hint₂ := hK.bdd_mul w₂C.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ContinuousMap.norm_coe_le_norm w₂C p)
  have hintJ := hK.bdd_mul wJC.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ContinuousMap.norm_coe_le_norm wJC p)
  have hLHS : (∫ σ : S, (-boltzmannSphereOp b f σ) * g σ ∂μ) =
      ∫ p : S × S, w₁C p * b ⟪p.2.1, p.1.1⟫ ∂(μ.prod μ) := by
    rw [integral_prod _ hint₁]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ ?_)
    dsimp only [w₁C, ContinuousMap.coe_mk]
    rw [boltzmannSphereOp_apply, ← integral_neg, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun σ' ↦ by ring)
  have hswap : (∫ p : S × S, w₁C p * b ⟪p.2.1, p.1.1⟫ ∂(μ.prod μ)) =
      ∫ p : S × S, w₂C p * b ⟪p.2.1, p.1.1⟫ ∂(μ.prod μ) := by
    rw [← Measure.measurePreserving_swap.integral_comp
      (MeasurableEquiv.prodComm (α := S) (β := S)).measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [w₁C, w₂C, ContinuousMap.coe_mk, Prod.swap]
    rw [real_inner_comm]
  have hRHS : (∫ σ : S, ∫ σ' : S, (f σ' - f σ) * (g σ' - g σ) * b ⟪σ'.1, σ.1⟫ ∂μ ∂μ) =
      ∫ p : S × S, wJC p * b ⟪p.2.1, p.1.1⟫ ∂(μ.prod μ) :=
    (integral_prod _ hintJ).symm
  have hsum : (∫ p : S × S, w₁C p * b ⟪p.2.1, p.1.1⟫ ∂(μ.prod μ)) +
        (∫ p : S × S, w₂C p * b ⟪p.2.1, p.1.1⟫ ∂(μ.prod μ)) =
      ∫ p : S × S, wJC p * b ⟪p.2.1, p.1.1⟫ ∂(μ.prod μ) := by
    rw [← integral_add hint₁ hint₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [w₁C, w₂C, wJC, ContinuousMap.coe_mk]; ring
  rw [hLHS, hRHS]; linarith

/-- **Symmetric quadratic jump identity for $-\mathcal{B}_b$ (`2 ≤ d`).** For any continuous
`f : S^{d-1} → ℝ` and collision kernel `b` with `σ ↦ b ⟪e, σ⟫` integrable on `volume.toSphere`,
$$\int_{\mathbb{S}^{d-1}} (-\mathcal{B}_b(f)(\sigma))\,f(\sigma)\,d\sigma
  = \frac{1}{2} \int_{\mathbb{S}^{d-1}} \int_{\mathbb{S}^{d-1}}
    (f(\sigma') - f(\sigma))^2\,b(\sigma' \cdot \sigma)\,d\sigma'\,d\sigma.$$ -/
theorem integral_neg_boltzmannSphereOp_mul_self_eq {d : ℕ} (hd : 2 ≤ d) {b : ℝ → ℝ}
    (e : SphereFin d)
    (hb : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d))
    {f : SphereFin d → ℝ} (hf : Continuous f) :
    ∫ σ : SphereFin d, (-MeasureTheory.boltzmannSphereOp b f σ) * f σ ∂sphereVol d =
      (1 / 2 : ℝ) * ∫ σ : SphereFin d, ∫ σ' : SphereFin d,
        (f σ' - f σ) ^ 2 * b ⟪(σ' : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d ∂sphereVol d := by
  rw [integral_neg_boltzmannSphereOp_mul_eq hd e hb hf hf]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦
    integral_congr_ae (Filter.Eventually.of_forall fun σ' ↦ ?_))
  ring

/-- For any continuous `f : S^{d-1} → ℝ` (`2 ≤ d`) and collision kernel `b` with `σ ↦ b ⟪e, σ⟫`
integrable on `volume.toSphere`, `boltzmannSphereOp b f` belongs to `L²(volume.toSphere)`. -/
theorem memLp_boltzmannSphereOp {d : ℕ} (hd : 2 ≤ d) {b : ℝ → ℝ} (e : SphereFin d)
    (hb : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d))
    {f : SphereFin d → ℝ} (hf : Continuous f) :
    MemLp (boltzmannSphereOp b f) 2 (sphereVol d) := by
  let S := SphereFin d
  let μ := sphereVol d
  let fC : C(S, ℝ) := ⟨f, hf⟩
  let diffC : C(S × S, ℝ) := ⟨fun p ↦ f p.2 - f p.1, by fun_prop⟩
  have hK := integrable_prod_boltzmannKernel hd e hb
  have hint_prod := hK.bdd_mul diffC.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ ContinuousMap.norm_coe_le_norm diffC p)
  have haesm : AEStronglyMeasurable (boltzmannSphereOp b f) μ := by
    simpa [boltzmannSphereOp_def, diffC] using hint_prod.aestronglyMeasurable.integral_prod_right'
  set C₀ : ℝ := 2 * ‖fC‖ * ∫ σ' : S, ‖b ⟪e.1, σ'.1⟫‖ ∂μ
  refine MemLp.of_bound haesm C₀ (Filter.Eventually.of_forall fun σ ↦ ?_)
  have hb_σ := integrable_zonal_pole_transfer e σ hb
  have hnorm_int : (∫ σ' : S, ‖b ⟪σ'.1, σ.1⟫‖ ∂μ) = ∫ σ' : S, ‖b ⟪e.1, σ'.1⟫‖ ∂μ :=
    (integral_congr_ae (Filter.Eventually.of_forall fun (σ' : S) ↦
      congrArg (fun t ↦ ‖b t‖) (real_inner_comm σ.1 σ'.1))).trans
      (integral_zonal_pole_transfer σ e (fun t ↦ ‖b t‖))
  calc ‖boltzmannSphereOp b f σ‖
      ≤ ∫ σ' : S, ‖(f σ' - f σ) * b ⟪σ'.1, σ.1⟫‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ σ' : S, (2 * ‖fC‖) * ‖b ⟪σ'.1, σ.1⟫‖ ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hb_σ.norm.const_mul (2 * ‖fC‖)) (Filter.Eventually.of_forall fun σ' ↦ ?_)
        dsimp only; rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖f σ' - f σ‖ ≤ ‖fC σ'‖ + ‖fC σ‖ := norm_sub_le _ _
          _ ≤ ‖fC‖ + ‖fC‖ := add_le_add (fC.norm_coe_le_norm σ') (fC.norm_coe_le_norm σ)
          _ = 2 * ‖fC‖ := by ring
    _ = C₀ := by rw [integral_const_mul, hnorm_int]

/-- Spherical Fourier coefficient of $-\mathcal{B}_b(f)$ (`2 ≤ d`) equals
`boltzmannSphereEigenvalue d b idx.1` times the Fourier coefficient of `f`. -/
theorem sphereFourierFinCoeff_neg_boltzmannSphereOp {d : ℕ} (hd : 2 ≤ d) {b : ℝ → ℝ}
    (e : SphereFin d)
    (hb : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d))
    {f : SphereFin d → ℝ} (hf : Continuous f) (idx : MvPolynomial.SphereHarmonicFinIdx d) :
    MvPolynomial.sphereFourierFinCoeff (by omega : 1 ≤ d)
        (fun σ ↦ -MeasureTheory.boltzmannSphereOp b f σ) idx =
      MeasureTheory.boltzmannSphereEigenvalue d b idx.1 *
        MvPolynomial.sphereFourierFinCoeff (by omega : 1 ≤ d) f idx := by
  have hsymm : ∫ σ : SphereFin d,
        (-MeasureTheory.boltzmannSphereOp b f σ) *
          MvPolynomial.sphereHarmonicFinBasis (by omega : 1 ≤ d) idx σ ∂sphereVol d =
      ∫ σ : SphereFin d,
        (-MeasureTheory.boltzmannSphereOp b
          (MvPolynomial.sphereHarmonicFinBasis (by omega : 1 ≤ d) idx : _ → ℝ) σ) * f σ
        ∂sphereVol d := by
    rw [integral_neg_boltzmannSphereOp_mul_eq hd e hb hf
        (MvPolynomial.sphereHarmonicFinBasis (by omega : 1 ≤ d) idx).continuous,
      integral_neg_boltzmannSphereOp_mul_eq hd e hb
        (MvPolynomial.sphereHarmonicFinBasis (by omega : 1 ≤ d) idx).continuous hf]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ ↦
      integral_congr_ae (Filter.Eventually.of_forall fun σ' ↦ ?_))
    ring
  rw [MvPolynomial.sphereFourierFinCoeff_def, hsymm]
  have heig (σ : SphereFin d) :
      (-MeasureTheory.boltzmannSphereOp b
          (MvPolynomial.sphereHarmonicFinBasis (by omega : 1 ≤ d) idx : _ → ℝ) σ) * f σ =
        MeasureTheory.boltzmannSphereEigenvalue d b idx.1 *
          (f σ * MvPolynomial.sphereHarmonicFinBasis (by omega : 1 ≤ d) idx σ) := by
    rw [neg_boltzmannSphereOp_of_mem_sphericalHarmonicSubmodule hd
      (MvPolynomial.sphereHarmonicFinBasis_mem (by omega) idx) e hb σ]; ring
  simp_rw [heig, integral_const_mul, ← MvPolynomial.sphereFourierFinCoeff_def]

/-- **Modal Parseval expansion of `∫ (-boltzmannSphereOp b f σ) * f σ dσ` (`2 ≤ d`).** For any
continuous `f : S^{d-1} → ℝ` and collision kernel `b` with `σ ↦ b ⟪e, σ⟫` integrable on
`volume.toSphere`,
$$\sum_{\mathrm{idx}} \widetilde{\lambda}_{\mathrm{idx}.1}\,c_f(\mathrm{idx})^2
  = \int_{\mathbb{S}^{d-1}} (-\mathcal{B}_b(f)(\sigma))\,f(\sigma)\,d\sigma.$$ -/
theorem hasSum_boltzmannSphereEigenvalue_mul_sq_eq_integral_neg_boltzmannSphereOp_mul
    {d : ℕ} (hd : 2 ≤ d) {b : ℝ → ℝ} (e : SphereFin d)
    (hb : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d))
    {f : SphereFin d → ℝ} (hf : Continuous f) :
    HasSum (fun idx : MvPolynomial.SphereHarmonicFinIdx d ↦
        MeasureTheory.boltzmannSphereEigenvalue d b idx.1 *
          MvPolynomial.sphereFourierFinCoeff (by omega : 1 ≤ d) f idx ^ 2)
      (∫ σ : SphereFin d, (-MeasureTheory.boltzmannSphereOp b f σ) * f σ ∂sphereVol d) := by
  let S := SphereFin d
  let μ := sphereVol d
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hmem : MemLp (fun σ : S ↦ -boltzmannSphereOp b f σ) 2 μ :=
    (memLp_boltzmannSphereOp hd e hb hf).neg
  let gL2 : Lp ℝ 2 μ := hmem.toLp (fun σ : S ↦ -boltzmannSphereOp b f σ)
  let fC : C(S, ℝ) := ⟨f, hf⟩
  let fL2 : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ fC
  have hsum := (MvPolynomial.sphericalHarmonicToSphereHilbertBasis
    (σ := Fin d)).hasSum_inner_mul_inner gL2 fL2
  have hinner_gf : ⟪gL2, fL2⟫_ℝ = ∫ σ : S, (-boltzmannSphereOp b f σ) * f σ ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp, fC.coeFn_toAEEqFun μ] with σ hg_ae hf_ae
    have hg_eq : (gL2 : S → ℝ) σ = -boltzmannSphereOp b f σ := hg_ae
    have hf_eq : (fL2 : S → ℝ) σ = f σ := hf_ae
    rw [RCLike.inner_apply, conj_trivial, hg_eq, hf_eq, mul_comm]
  rw [hinner_gf] at hsum
  refine hsum.congr_fun fun idx ↦ ?_
  let Y := MvPolynomial.sphereHarmonicFinBasis (by omega : 1 ≤ d) idx
  rw [← MvPolynomial.toLp_sphereHarmonicFinBasis (by omega : 1 ≤ d) idx]
  have h1 : ⟪gL2, ContinuousMap.toLp 2 μ ℝ Y⟫_ℝ =
      MvPolynomial.sphereFourierFinCoeff (by omega : 1 ≤ d)
        (fun σ ↦ -boltzmannSphereOp b f σ) idx := by
    rw [L2.inner_def, MvPolynomial.sphereFourierFinCoeff_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem.coeFn_toLp, Y.coeFn_toAEEqFun μ] with σ hg_ae hY_ae
    have hg_eq : (gL2 : S → ℝ) σ = -boltzmannSphereOp b f σ := hg_ae
    have hY_eq : (ContinuousMap.toLp 2 μ ℝ Y : S → ℝ) σ = Y σ := hY_ae
    rw [RCLike.inner_apply, conj_trivial, hg_eq, hY_eq, mul_comm]
  have h2 : ⟪ContinuousMap.toLp 2 μ ℝ Y, fL2⟫_ℝ =
      MvPolynomial.sphereFourierFinCoeff (by omega : 1 ≤ d) f idx := by
    rw [L2.inner_def, MvPolynomial.sphereFourierFinCoeff_def]
    refine integral_congr_ae ?_
    filter_upwards [Y.coeFn_toAEEqFun μ, fC.coeFn_toAEEqFun μ] with σ hY_ae hf_ae
    have hY_eq : (ContinuousMap.toLp 2 μ ℝ Y : S → ℝ) σ = Y σ := hY_ae
    have hf_eq : (fL2 : S → ℝ) σ = f σ := hf_ae
    rw [RCLike.inner_apply, conj_trivial, hY_eq, hf_eq]
  rw [h1, h2, sphereFourierFinCoeff_neg_boltzmannSphereOp hd e hb hf idx]; ring

/-- **Modal Parseval expansion of the symmetric Boltzmann jump form (`2 ≤ d`).** -/
theorem hasSum_boltzmannSphereEigenvalue_mul_sq_eq_half_integral_jump_sq
    {d : ℕ} (hd : 2 ≤ d) {b : ℝ → ℝ} (e : SphereFin d)
    (hb : MeasureTheory.Integrable
      (fun σ : SphereFin d ↦ b ⟪(e : EuclFin d), (σ : EuclFin d)⟫) (sphereVol d))
    {f : SphereFin d → ℝ} (hf : Continuous f) :
    HasSum (fun idx : MvPolynomial.SphereHarmonicFinIdx d ↦
        MeasureTheory.boltzmannSphereEigenvalue d b idx.1 *
          MvPolynomial.sphereFourierFinCoeff (by omega : 1 ≤ d) f idx ^ 2)
      ((1 / 2 : ℝ) * ∫ σ : SphereFin d, ∫ σ' : SphereFin d,
        (f σ' - f σ) ^ 2 * b ⟪(σ' : EuclFin d), (σ : EuclFin d)⟫ ∂sphereVol d ∂sphereVol d) := by
  rw [← integral_neg_boltzmannSphereOp_mul_self_eq hd e hb hf]
  exact hasSum_boltzmannSphereEigenvalue_mul_sq_eq_integral_neg_boltzmannSphereOp_mul hd e hb hf

end BoltzmannOperator

end MeasureTheory

end Papers.arxiv_2410_20209
