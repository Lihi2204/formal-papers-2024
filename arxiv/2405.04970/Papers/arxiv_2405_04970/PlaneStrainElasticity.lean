module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Strniša, Mitja Jančič, Gregor Kosec,
   "Numerical analysis of small-strain elasto-plastic deformation using local Radial Basis
   Function approximation with Picard iteration", arXiv:2405.04970 (v1),
   https://arxiv.org/abs/2405.04970v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Analysis.Elasticity.J2Plasticity

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Plane-Strain Linear Elasticity, Navier–Cauchy PDE, and von Mises Yield Criterion

Formalization of the continuum linear-elastic constitutive law, stationary Navier–Cauchy PDE,
two-dimensional plane-strain reduction with boundary traction formulas, and six-component
von Mises yield criterion from Strniša, Jančič, and Kosec (arXiv:2405.04970v1, Sections 2–4),
built on `PaperLib.Analysis.Elasticity.BiotPoroelasticity` and
`PaperLib.Analysis.Elasticity.J2Plasticity`:

1. **Lamé parameters and 3D Hooke constitutive law**: `bulkModulus`, positivity for
   $E > 0, \nu \in (0, 1/2)$, inversion formulas `youngModulusFromLame` and
   `poissonRatioFromLame`, bridge between `Elasticity.hookeStress` and
   `Elasticity.isotropicElasticity`, and spherical-deviatoric decomposition via `hydrostaticStress`.
2. **Stationary Navier–Cauchy PDE**: `navierCauchyOp` and
   `divMatrix_hookeStressField_eq_navierCauchyOp`, proving $\nabla \cdot \sigma = 0$ is
   equivalent to $\mathcal{N}_{\lambda,\mu}(u) = 0$ for $C^2$ fields.
3. **Plane-strain reduction and boundary tractions**: `planeStrainEmbed`, `planeStrainStress3D`
   with $\sigma_{zz} = \nu (\sigma_{xx} + \sigma_{yy})$, 2D component operators `navierCauchy2DX`
   and `navierCauchy2DY`, lifted 3D stress field `planeStrainStressField3D`, traction operators
   `tractionVector`, `traction2DX`, and `traction2DY`, and boundary predicates
   `IsEssentialDisplacementBC` and `IsTractionBC`.
4. **Six-component von Mises stress and yield criterion**: `vonMisesStress` and `vonMisesYield`
   proved equal on symmetric matrices to $\sqrt{3 J_2(\sigma)}$,
   $\sqrt{3/2} \|\mathrm{dev}(\sigma)\|_{\mathrm{F}}$, and `Elasticity.j2YieldFunction σ σy`, with
   plane-shear specialization, uniaxial normalization, invariance, convexity, and dichotomy.
5. **Steel benchmark parameters and regime witnesses**: exact moduli ($E = 210\text{ GPa}$,
   $\nu = 0.3$, $\sigma_y = 0.24\text{ GPa}$) and concrete $C^2$ planar displacement witnesses in
   both strictly elastic and plastic yielding regimes.

## Main declarations

- `bulkModulus`, `youngModulusFromLame`, `poissonRatioFromLame`, `hydrostaticStress`,
  `applyMatrix_isotropicElasticity_eq_hookeStress`.
- `navierCauchyOp`, `divMatrix_hookeStressField_eq_navierCauchyOp`,
  `divMatrix_hookeStressField_eq_zero_iff`.
- `planeStrainEmbed`, `planeStrainStress3D`,
  `planeStrainStress3D_zz_eq_poisson_mul_inPlaneTrace`, `navierCauchy2DX`, `navierCauchy2DY`,
  `planeStrainLiftDisp`, `planeStrainStressField3D`, `divMatrix_planeStrainStressField3D_eq_lift`,
  `tractionVector`, `traction2DX`, `traction2DY`, `IsEssentialDisplacementBC`, `IsTractionBC`.
- `vonMisesStress`, `three_mul_deviatoricInvariant2_eq`, `vonMisesYield`,
  `vonMisesYield_eq_j2YieldFunction`, `convexOn_vonMisesYield`, `IsElasticAdmissible`,
  `IsPlasticYielding`.
- `benchmarkYoungModulus`, `benchmarkPoissonRatio`, `benchmarkYieldStress`,
  `benchmarkShearModulus`, `benchmarkLameFirst`, `exists_benchmark_elastic_solution`,
  `exists_benchmark_plastic_yielding_trial`.

## Source correspondence

- `paper_plasticity_2d.tex`:
  - Section 2, `\label{eq: stress}` (lines 179–186) and `\label{eq: lame}` (lines 190–192; minor
    typo `e` for `E`): `bulkModulus`, `lameFirstParam_add_shearModulus`,
    `lameFirstParam_add_two_mul_shearModulus`, `youngModulusFromLame`, `poissonRatioFromLame`,
    `applyMatrix_isotropicElasticity_eq_hookeStress`, `hydrostaticStress`.
  - Section 2, `\label{eq: strain}` (lines 194–197) and `\label{eq: navier-cauchy}`
    (lines 199–204): `symmGrad_eq_half_gradMatrix_add_transpose`, `navierCauchyOp`,
    `divMatrix_hookeStressField_eq_navierCauchyOp`, `IsEssentialDisplacementBC`, `IsTractionBC`.
  - Section 2, `\label{eq: criterion}` (lines 207–226):
    `vonMisesStress`, `three_mul_deviatoricInvariant2_eq`, `vonMisesYield`,
    `vonMisesYield_eq_j2YieldFunction`, `IsElasticAdmissible`, `IsPlasticYielding`.
  - Section 3.3, `\label{eq:navier_2d}` (lines 425–426): `navierCauchy2DX`,
    `navierCauchy2DY`, `divMatrix_planeStrainStressField3D_eq_lift`.
  - Section 3.3, `\label{eq:trac2}` (lines 430–434; minor typo `n_2` for
    `n_y` on line 431 and `{t_0}_x` on line 434): `tractionVector`, `traction2DX`, `traction2DY`.
  - Section 4, lines 523, 534: `planeStrainEmbed`, `planeStrainStress3D`,
    `planeStrainStress3D_zz_eq_poisson_mul_inPlaneTrace`, `benchmark*`,
    `exists_benchmark_elastic_solution`, `exists_benchmark_plastic_yielding_trial`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_04970

open Laplacian Matrix PaperLib.Analysis.PDE
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Lamé Parameters, Elastic Moduli, and 3D Hooke Constitutive Law -/

section LameAndModuli

/-- Three-dimensional bulk modulus $K = \lambda + \frac{2}{3}\mu$. -/
def bulkModulus (lam μ : ℝ) : ℝ := lam + (2 / 3 : ℝ) * μ

theorem bulkModulus_def (lam μ : ℝ) : bulkModulus lam μ = lam + (2 / 3 : ℝ) * μ := rfl

/-- Positivity of bulk modulus when $3\lambda + 2\mu > 0$. -/
theorem bulkModulus_pos_of_three_mul_add {lam μ : ℝ} (h : 0 < 3 * lam + 2 * μ) :
    0 < bulkModulus lam μ := by rw [bulkModulus_def]; linarith

private lemma three_mul_lame_add_two_mul_shear (E ν : ℝ) (hν1 : 1 + ν ≠ 0)
    (hν2 : 1 - 2 * ν ≠ 0) :
    3 * Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν =
      E / (1 - 2 * ν) := by
  rw [Elasticity.lameFirstParam_def, Elasticity.shearModulus_def]
  have h1 : 2 * (1 + ν) ≠ 0 := mul_ne_zero two_ne_zero hν1
  have h2 : (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero hν1 hν2
  rw [mul_div_assoc', mul_div_assoc', div_add_div _ _ h2 h1, div_eq_div_iff (mul_ne_zero h2 h1) hν2]
  ring

/-- Agreement of `bulkModulus` from Lamé parameters with `Elasticity.bulkModulus`. -/
theorem bulkModulus_engineering (E ν : ℝ) (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) :
    bulkModulus (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν) =
      Elasticity.bulkModulus E ν := by
  have h3 := three_mul_lame_add_two_mul_shear E ν hν1 hν2
  rw [eq_comm, div_eq_iff hν2] at h3
  rw [bulkModulus_def, Elasticity.bulkModulus_def, eq_comm,
    div_eq_iff (mul_ne_zero three_ne_zero hν2)]
  linarith

/-- Positivity of `bulkModulus` in engineering parameters for $E > 0$ and $\nu \in (-1, 1/2)$. -/
theorem bulkModulus_engineering_pos {E ν : ℝ} (hE : 0 < E) (hν₀ : -1 < ν) (hν₁ : ν < 1 / 2) :
    0 < bulkModulus (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν) := by
  rw [bulkModulus_engineering E ν (by linarith) (by linarith)]
  exact Elasticity.bulkModulus_pos hE hν₁

/-- Combined Lamé modulus $\lambda + \mu = \frac{E}{2(1 + \nu)(1 - 2\nu)}$. -/
theorem lameFirstParam_add_shearModulus (E ν : ℝ) (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) :
    Elasticity.lameFirstParam E ν + Elasticity.shearModulus E ν =
      E / (2 * (1 + ν) * (1 - 2 * ν)) := by
  rw [Elasticity.lameFirstParam_def, Elasticity.shearModulus_def]
  have h1 : 2 * (1 + ν) ≠ 0 := mul_ne_zero two_ne_zero hν1
  have h2 : (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero hν1 hν2
  have h3 : 2 * (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero h1 hν2
  rw [div_add_div _ _ h2 h1, div_eq_div_iff (mul_ne_zero h2 h1) h3]; ring

/-- Positivity of $\lambda + \mu$ for $E > 0$ and $\nu \in (-1, 1/2)$. -/
theorem lameFirstParam_add_shearModulus_pos {E ν : ℝ} (hE : 0 < E) (hν₀ : -1 < ν)
    (hν₁ : ν < 1 / 2) : 0 < Elasticity.lameFirstParam E ν + Elasticity.shearModulus E ν := by
  rw [lameFirstParam_add_shearModulus E ν (by linarith) (by linarith)]
  exact div_pos hE (mul_pos (by linarith) (by linarith))

/-- P-wave modulus $\lambda + 2\mu = \frac{E(1 - \nu)}{(1 + \nu)(1 - 2\nu)}$. -/
theorem lameFirstParam_add_two_mul_shearModulus (E ν : ℝ) (hν1 : 1 + ν ≠ 0)
    (hν2 : 1 - 2 * ν ≠ 0) :
    Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν =
      E * (1 - ν) / ((1 + ν) * (1 - 2 * ν)) := by
  rw [Elasticity.lameFirstParam_def, Elasticity.shearModulus_def]
  have h1 : 2 * (1 + ν) ≠ 0 := mul_ne_zero two_ne_zero hν1
  have h2 : (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero hν1 hν2
  rw [mul_div_assoc', div_add_div _ _ h2 h1, div_eq_div_iff (mul_ne_zero h2 h1) h2]; ring

/-- Positivity of $\lambda + 2\mu$ for $E > 0$ and $\nu \in (-1, 1/2)$. -/
theorem lameFirstParam_add_two_mul_shearModulus_pos {E ν : ℝ} (hE : 0 < E) (hν₀ : -1 < ν)
    (hν₁ : ν < 1 / 2) : 0 < Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν := by
  rw [lameFirstParam_add_two_mul_shearModulus E ν (by linarith) (by linarith)]
  exact div_pos (mul_pos hE (by linarith)) (mul_pos (by linarith) (by linarith))

/-- Positivity of $\lambda, \mu, K, \lambda + \mu, \lambda + 2\mu$ for $E > 0, \nu \in (0, 1/2)$.
-/
theorem moduli_pos_of_engineering {E ν : ℝ} (hE : 0 < E) (hν₀ : 0 < ν) (hν₁ : ν < 1 / 2) :
    0 < Elasticity.lameFirstParam E ν ∧ 0 < Elasticity.shearModulus E ν ∧
      0 < bulkModulus (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν) ∧
      0 < Elasticity.lameFirstParam E ν + Elasticity.shearModulus E ν ∧
      0 < Elasticity.lameFirstParam E ν + 2 * Elasticity.shearModulus E ν :=
  ⟨Elasticity.lameFirstParam_pos hE hν₀ hν₁, Elasticity.shearModulus_pos hE (by linarith),
   bulkModulus_engineering_pos hE (by linarith) hν₁,
   lameFirstParam_add_shearModulus_pos hE (by linarith) hν₁,
   lameFirstParam_add_two_mul_shearModulus_pos hE (by linarith) hν₁⟩

/-- Young's modulus recovered from Lamé parameters:
$E = \frac{\mu(3\lambda + 2\mu)}{\lambda + \mu}$. -/
def youngModulusFromLame (lam μ : ℝ) : ℝ := μ * (3 * lam + 2 * μ) / (lam + μ)

theorem youngModulusFromLame_def (lam μ : ℝ) :
    youngModulusFromLame lam μ = μ * (3 * lam + 2 * μ) / (lam + μ) := rfl

/-- Poisson's ratio recovered from Lamé parameters: $\nu = \frac{\lambda}{2(\lambda + \mu)}$. -/
def poissonRatioFromLame (lam μ : ℝ) : ℝ := lam / (2 * (lam + μ))

theorem poissonRatioFromLame_def (lam μ : ℝ) :
    poissonRatioFromLame lam μ = lam / (2 * (lam + μ)) := rfl

private lemma lame_add_shear_pos {lam μ : ℝ} (hμ : 0 < μ) (hK : 0 < 3 * lam + 2 * μ) :
    0 < lam + μ := by linarith

/-- Positivity of `youngModulusFromLame` when $\mu > 0$ and $3\lambda + 2\mu > 0$. -/
theorem youngModulusFromLame_pos {lam μ : ℝ} (hμ : 0 < μ) (hK : 0 < 3 * lam + 2 * μ) :
    0 < youngModulusFromLame lam μ :=
  div_pos (mul_pos hμ hK) (lame_add_shear_pos hμ hK)

/-- Lower bound $\nu > -1$ for `poissonRatioFromLame` when $\mu > 0, 3\lambda + 2\mu > 0$. -/
theorem poissonRatioFromLame_gt_neg_one {lam μ : ℝ} (hμ : 0 < μ) (hK : 0 < 3 * lam + 2 * μ) :
    -1 < poissonRatioFromLame lam μ := by
  have hsum := lame_add_shear_pos hμ hK
  rw [poissonRatioFromLame_def, lt_div_iff₀ (by linarith)]; linarith

/-- Upper bound $\nu < 1/2$ for `poissonRatioFromLame` when $\mu > 0, 3\lambda + 2\mu > 0$. -/
theorem poissonRatioFromLame_lt_half {lam μ : ℝ} (hμ : 0 < μ) (hK : 0 < 3 * lam + 2 * μ) :
    poissonRatioFromLame lam μ < 1 / 2 := by
  have hsum := lame_add_shear_pos hμ hK
  rw [poissonRatioFromLame_def, div_lt_iff₀ (by linarith)]; linarith

/-- Positivity of `poissonRatioFromLame` when $\lambda > 0$ and $\mu > 0$. -/
theorem poissonRatioFromLame_pos {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    0 < poissonRatioFromLame lam μ := div_pos hlam (by linarith)

/-- Exact recovery of Young's modulus $E$ from $(\lambda(E, \nu), \mu(E, \nu))$. -/
theorem youngModulusFromLame_engineering {E ν : ℝ} (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0)
    (hν2 : 1 - 2 * ν ≠ 0) :
    youngModulusFromLame (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν) = E := by
  rw [youngModulusFromLame_def, three_mul_lame_add_two_mul_shear E ν hν1 hν2,
    lameFirstParam_add_shearModulus E ν hν1 hν2, Elasticity.shearModulus_def]
  have hden : E / (2 * (1 + ν) * (1 - 2 * ν)) ≠ 0 :=
    div_ne_zero hE (mul_ne_zero (mul_ne_zero two_ne_zero hν1) hν2)
  rw [div_eq_iff hden, div_mul_div_comm, mul_div_assoc']

/-- Exact recovery of Poisson's ratio $\nu$ from $(\lambda(E, \nu), \mu(E, \nu))$. -/
theorem poissonRatioFromLame_engineering {E ν : ℝ} (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0)
    (hν2 : 1 - 2 * ν ≠ 0) :
    poissonRatioFromLame (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν) = ν := by
  rw [poissonRatioFromLame_def, lameFirstParam_add_shearModulus E ν hν1 hν2,
    Elasticity.lameFirstParam_def]
  have h12 : (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero hν1 hν2
  have hden : 2 * (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hν1) hν2
  have h2 : 2 * (E / (2 * (1 + ν) * (1 - 2 * ν))) ≠ 0 :=
    mul_ne_zero two_ne_zero (div_ne_zero hE hden)
  rw [div_eq_iff h2, div_eq_iff h12]
  have hcancel : (E / (2 * (1 + ν) * (1 - 2 * ν))) * (2 * (1 + ν) * (1 - 2 * ν)) = E :=
    div_mul_cancel₀ E hden
  linear_combination -ν * hcancel

/-- Exact recovery of $\lambda$ from `youngModulusFromLame` and `poissonRatioFromLame`. -/
theorem lameFirstParam_fromLame {lam μ : ℝ} (hμ : 0 < μ) (hK : 0 < 3 * lam + 2 * μ) :
    Elasticity.lameFirstParam (youngModulusFromLame lam μ) (poissonRatioFromLame lam μ) = lam := by
  have hsum : 0 < lam + μ := lame_add_shear_pos hμ hK
  have hden : 2 * (lam + μ) ≠ 0 := by positivity
  have h1 : 1 + poissonRatioFromLame lam μ = (3 * lam + 2 * μ) / (2 * (lam + μ)) := by
    rw [poissonRatioFromLame_def, one_add_div hden]; ring
  have h2p : 2 * poissonRatioFromLame lam μ = lam / (lam + μ) := by
    rw [poissonRatioFromLame_def, eq_comm, div_eq_iff hsum.ne']
    have hc : (lam / (2 * (lam + μ))) * (2 * (lam + μ)) = lam := div_mul_cancel₀ _ hden
    linear_combination -hc
  have h2 : 1 - 2 * poissonRatioFromLame lam μ = μ / (lam + μ) := by
    rw [h2p, one_sub_div hsum.ne']; ring
  have hprod : ((3 * lam + 2 * μ) / (2 * (lam + μ))) * (μ / (lam + μ)) ≠ 0 :=
    mul_ne_zero (div_ne_zero hK.ne' hden) (div_ne_zero hμ.ne' hsum.ne')
  rw [Elasticity.lameFirstParam_def, youngModulusFromLame_def, h1, h2, poissonRatioFromLame_def,
    div_eq_iff hprod, div_mul_div_comm, div_mul_div_comm, mul_div_assoc']
  congr 1 <;> ring

/-- Exact recovery of $\mu$ from `youngModulusFromLame` and `poissonRatioFromLame`. -/
theorem shearModulus_fromLame {lam μ : ℝ} (hμ : 0 < μ) (hK : 0 < 3 * lam + 2 * μ) :
    Elasticity.shearModulus (youngModulusFromLame lam μ) (poissonRatioFromLame lam μ) = μ := by
  have hsum : 0 < lam + μ := lame_add_shear_pos hμ hK
  have hden : 2 * (lam + μ) ≠ 0 := by positivity
  have h2p : 2 * poissonRatioFromLame lam μ = lam / (lam + μ) := by
    rw [poissonRatioFromLame_def, eq_comm, div_eq_iff hsum.ne']
    have hc : (lam / (2 * (lam + μ))) * (2 * (lam + μ)) = lam := div_mul_cancel₀ _ hden
    linear_combination -hc
  have h1 : 2 * (1 + poissonRatioFromLame lam μ) = (3 * lam + 2 * μ) / (lam + μ) := by
    rw [mul_add, mul_one, h2p, add_div' _ _ _ hsum.ne']; ring
  rw [Elasticity.shearModulus_def, youngModulusFromLame_def, h1,
    div_eq_iff (div_ne_zero hK.ne' hsum.ne'), mul_div_assoc', mul_comm μ (3 * lam + 2 * μ)]

end LameAndModuli

section HookeAndSphericalDeviatoric

/-- Bridge between `Elasticity.isotropicElasticity (lam + 2/3 * μ) μ` and
`Elasticity.hookeStress lam μ` on symmetric `3 × 3` strain tensors. -/
theorem applyMatrix_isotropicElasticity_eq_hookeStress (lam μ : ℝ)
    {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    Elasticity.applyMatrix (Elasticity.isotropicElasticity (lam + (2 / 3 : ℝ) * μ) μ) ε =
      Elasticity.hookeStress lam μ ε := by
  rw [Elasticity.isotropicElasticity_apply_symm_eq (lam + (2 / 3 : ℝ) * μ) μ hε,
    Elasticity.hookeStress_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Elasticity.deviatoric_apply, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul]; ring

/-- Bridge between `Elasticity.isotropicElasticity (bulkModulus lam μ) μ` and `hookeStress`. -/
theorem applyMatrix_isotropicElasticity_bulkModulus_eq_hookeStress (lam μ : ℝ)
    {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    Elasticity.applyMatrix (Elasticity.isotropicElasticity (bulkModulus lam μ) μ) ε =
      Elasticity.hookeStress lam μ ε := by
  rw [bulkModulus_def]; exact applyMatrix_isotropicElasticity_eq_hookeStress lam μ hε

/-- Bridge between engineering `isotropicElasticity` and `hookeStress` on symmetric strains. -/
theorem applyMatrix_isotropicElasticity_engineering_eq_hookeStress (E ν : ℝ)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    Elasticity.applyMatrix
        (Elasticity.isotropicElasticity (Elasticity.bulkModulus E ν) (Elasticity.shearModulus E ν))
        ε =
      Elasticity.hookeStress (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν) ε := by
  rw [← bulkModulus_engineering E ν hν1 hν2]
  exact applyMatrix_isotropicElasticity_bulkModulus_eq_hookeStress _ _ hε

/-- Hydrostatic (mean) stress $p_{\mathrm{hyd}}(\sigma) = \frac{1}{3} \mathrm{tr}(\sigma)$. -/
def hydrostaticStress (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := (1 / 3 : ℝ) * σ.trace

theorem hydrostaticStress_def (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    hydrostaticStress σ = (1 / 3 : ℝ) * σ.trace := rfl

/-- Hydrostatic stress of any deviatoric tensor vanishes. -/
@[simp, grind =] theorem hydrostaticStress_deviatoric (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    hydrostaticStress (Elasticity.deviatoric σ) = 0 := by simp [hydrostaticStress_def]

/-- Expression of the deviatoric stress as $\sigma - p_{\mathrm{hyd}}(\sigma) I$. -/
theorem deviatoric_eq_sub_hydrostaticStress (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    Elasticity.deviatoric σ = σ - hydrostaticStress σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  simp only [Elasticity.deviatoric_apply, hydrostaticStress_def, Matrix.sub_apply,
    Matrix.smul_apply, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]; ring

/-- Spherical–deviatoric stress decomposition $\sigma = \mathrm{dev}(\sigma) + p_{\mathrm{hyd}} I$.
-/
theorem stress_eq_deviatoric_add_hydrostatic (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    σ = Elasticity.deviatoric σ + hydrostaticStress σ • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [deviatoric_eq_sub_hydrostaticStress, sub_add_cancel]

/-- Hydrostatic stress of Hooke stress equals $K\,\mathrm{tr}(\varepsilon)$. -/
theorem hydrostaticStress_hookeStress (lam μ : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    hydrostaticStress (Elasticity.hookeStress lam μ ε) = bulkModulus lam μ * ε.trace := by
  rw [hydrostaticStress_def, Elasticity.trace_hookeStress, bulkModulus_def, Fintype.card_fin,
    Nat.cast_ofNat]; ring

/-- Deviatoric part of Hooke stress equals $2\mu\,\mathrm{dev}(\varepsilon)$. -/
theorem deviatoric_hookeStress (lam μ : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    Elasticity.deviatoric (Elasticity.hookeStress lam μ ε) = (2 * μ) • Elasticity.deviatoric ε := by
  rw [Elasticity.hookeStress_def, Elasticity.deviatoric_add, Elasticity.deviatoric_smul,
    Elasticity.deviatoric_smul, Elasticity.deviatoric_one, smul_zero, add_zero]

/-- Hooke stress decomposed into deviatoric shear and volumetric bulk terms. -/
theorem hookeStress_eq_deviatoric_add_bulk (lam μ : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    Elasticity.hookeStress lam μ ε =
      (2 * μ) • Elasticity.deviatoric ε +
        (bulkModulus lam μ * ε.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  conv_lhs => rw [stress_eq_deviatoric_add_hydrostatic (Elasticity.hookeStress lam μ ε)]
  rw [deviatoric_hookeStress, hydrostaticStress_hookeStress]

end HookeAndSphericalDeviatoric

/-! ### 2. Small-Strain Kinematics and Stationary Navier–Cauchy PDE -/

section NavierCauchyContinuum

variable {d : ℕ}

/-- Small-strain tensor $\varepsilon(u) = \frac{1}{2}(\nabla u + (\nabla u)^{\top})$. -/
theorem symmGrad_eq_half_gradMatrix_add_transpose
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    symmGrad u x = (1 / 2 : ℝ) • (gradMatrix u x + (gradMatrix u x)ᵀ) := by
  rw [symmGrad_def, Matrix.infinitesimalStrain_def]

/-- Stationary Navier–Cauchy differential operator
$\mathcal{N}_{\lambda,\mu}(u) = (\lambda + \mu)\nabla(\nabla \cdot u) + \mu \Delta u$. -/
def navierCauchyOp (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (lam + μ) • spatialGrad (spatialDiv u) x + μ • Δ u x

theorem navierCauchyOp_def (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    navierCauchyOp lam μ u x = (lam + μ) • spatialGrad (spatialDiv u) x + μ • Δ u x := rfl

@[simp, grind =] theorem navierCauchyOp_apply (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    navierCauchyOp lam μ u x i =
      (lam + μ) * partialDeriv i (spatialDiv u) x + μ * (Δ u x) i := rfl

/-- The stationary Navier–Cauchy operator vanishes on the zero displacement field. -/
@[simp, grind =] theorem navierCauchyOp_zero (lam μ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    navierCauchyOp lam μ (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
  ext i; rw [navierCauchyOp_apply]
  have hdiv : (spatialDiv (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))) =
      fun _ ↦ (0 : ℝ) := by
    funext y; simp only [spatialDiv_apply]
    change ∑ k : Fin d, partialDeriv k (fun _ ↦ (0 : ℝ)) y = 0; simp
  have hlap : Δ (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = 0 := by
    change Δ (fun (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : EuclideanSpace ℝ (Fin d))) x = 0
    have hpi : ∀ k : Fin d,
        partialDeriv k (fun (_ : EuclideanSpace ℝ (Fin d)) ↦ (0 : EuclideanSpace ℝ (Fin d))) =
          fun _ ↦ 0 := fun k ↦ funext fun y ↦ by simp [partialDeriv_apply]
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt contDiffAt_const]
    simp [hpi, partialDeriv_apply]
  rw [hdiv, partialDeriv_const, hlap]; simp

/-- Matrix divergence of a constant tensor field vanishes identically. -/
theorem divMatrix_const (M : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    divMatrix (fun _ ↦ M) x = 0 := by ext i; simp [divMatrix_apply]

/-- **Continuum Navier–Cauchy bridge theorem**: for any $C^2$ displacement field `u` at `x`,
`divMatrix (Elasticity.hookeStressField lam μ u) x = navierCauchyOp lam μ u x`. -/
theorem divMatrix_hookeStressField_eq_navierCauchyOp (lam μ : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    divMatrix (Elasticity.hookeStressField lam μ u) x = navierCauchyOp lam μ u x := by
  have hdu : ∀ i j : Fin d, DifferentiableAt ℝ (partialDeriv j (fun y ↦ u y i)) x := fun i j ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x hu).partialDeriv
      (m := 1) (by norm_num) j).differentiableAt (by norm_num)
  have hsymm : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ symmGrad u y i j) x := fun i j ↦ by
    have hfun : (fun y ↦ symmGrad u y i j) = fun y ↦ (1 / 2 : ℝ) *
        (partialDeriv j (fun z ↦ u z i) y + partialDeriv i (fun z ↦ u z j) y) := by
      funext y; simp only [symmGrad_apply]
    rw [hfun]; exact ((hdu i j).fun_add (hdu j i)).const_mul (1 / 2 : ℝ)
  have hdiv : DifferentiableAt ℝ (spatialDiv u) x := by
    have hfun : spatialDiv u = fun y ↦ ∑ k : Fin d, partialDeriv k (fun z ↦ u z k) y := rfl
    rw [hfun]; exact DifferentiableAt.fun_sum fun k _ ↦ hdu k k
  have h2i : ∀ i : Fin d,
      (2 : ℝ) * ∑ j : Fin d, partialDeriv j (fun y ↦ symmGrad u y i j) x =
        (Δ u x) i + partialDeriv i (spatialDiv u) x := fun i ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (two_smul_divMatrix_symmGrad hu)
    simpa only [PiLp.smul_apply, PiLp.add_apply, divMatrix_apply, spatialGrad_apply, smul_eq_mul]
      using h
  ext i
  rw [divMatrix_apply, navierCauchyOp_apply]
  have hterm : ∀ j : Fin d,
      partialDeriv j (fun y ↦ Elasticity.hookeStressField lam μ u y i j) x =
        (2 * μ) * partialDeriv j (fun y ↦ symmGrad u y i j) x +
          if j = i then lam * partialDeriv i (spatialDiv u) x else 0 := fun j ↦ by
    have hfun : (fun y ↦ Elasticity.hookeStressField lam μ u y i j) = fun y ↦
        (2 * μ) • symmGrad u y i j +
          (lam * (1 : Matrix (Fin d) (Fin d) ℝ) i j) • spatialDiv u y := by
      funext y; simp only [Elasticity.hookeStressField_apply, smul_eq_mul]; ring
    have h1 : DifferentiableAt ℝ (fun y ↦ (2 * μ) • symmGrad u y i j) x :=
      (hsymm i j).const_mul (2 * μ)
    have h2' : DifferentiableAt ℝ
        (fun y ↦ (lam * (1 : Matrix (Fin d) (Fin d) ℝ) i j) • spatialDiv u y) x :=
      hdiv.const_mul _
    rw [hfun, partialDeriv_add j h1 h2', partialDeriv_const_smul j (2 * μ) (hsymm i j),
      partialDeriv_const_smul j _ hdiv, smul_eq_mul, smul_eq_mul]
    by_cases hji : j = i
    · subst hji; simp [mul_comm, mul_assoc]
    · simp [hji, Ne.symm hji]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.mul_sum]
  linear_combination μ * h2i i

/-- Stationary momentum balance $\nabla \cdot \sigma = 0$ is equivalent to
$\mathcal{N}_{\lambda,\mu}(u) = 0$ for $C^2$ fields. -/
theorem divMatrix_hookeStressField_eq_zero_iff (lam μ : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    divMatrix (Elasticity.hookeStressField lam μ u) x = 0 ↔ navierCauchyOp lam μ u x = 0 := by
  rw [divMatrix_hookeStressField_eq_navierCauchyOp lam μ hu]

/-- Any linear displacement field $x \mapsto A x$ satisfies $\mathcal{N}_{\lambda,\mu}(u) = 0$. -/
theorem navierCauchyOp_toEuclideanLin (lam μ : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    navierCauchyOp lam μ (fun y ↦ A.toEuclideanLin y) x = 0 := by
  have hcd : ContDiffAt ℝ 2 (fun y ↦ A.toEuclideanLin y) x :=
    A.toEuclideanLin.toContinuousLinearMap.contDiff.contDiffAt
  have hconst : Elasticity.hookeStressField lam μ (fun y ↦ A.toEuclideanLin y) =
      fun _ ↦ Elasticity.hookeStress lam μ (Matrix.infinitesimalStrain A) := by
    funext y; rw [Elasticity.hookeStressField_def, symmGrad_toEuclideanLin]
  rw [← divMatrix_hookeStressField_eq_navierCauchyOp lam μ hcd, hconst, divMatrix_const]

end NavierCauchyContinuum

/-! ### 3. Plane-Strain 2D-to-3D Embedding, 2D Operators, and Boundary Tractions -/

section PlaneStrainEmbedding

/-- Plane-strain embedding of a `2 × 2` planar tensor into $M_{3 \times 3}(\mathbb{R})$. -/
def planeStrainEmbed (ε2 : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < 2 then if hj : j.1 < 2 then ε2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0

theorem planeStrainEmbed_def (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε2 = Matrix.of fun i j ↦
      if hi : i.1 < 2 then if hj : j.1 < 2 then ε2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0 else 0 := rfl

@[simp, grind =] theorem planeStrainEmbed_00 (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε2 0 0 = ε2 0 0 := rfl
@[simp, grind =] theorem planeStrainEmbed_01 (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε2 0 1 = ε2 0 1 := rfl
@[simp, grind =] theorem planeStrainEmbed_10 (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε2 1 0 = ε2 1 0 := rfl
@[simp, grind =] theorem planeStrainEmbed_11 (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε2 1 1 = ε2 1 1 := rfl
@[simp, grind =] theorem planeStrainEmbed_22 (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε2 2 2 = 0 := rfl
@[simp, grind =] theorem planeStrainEmbed_02 (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε2 0 2 = 0 := rfl
@[simp, grind =] theorem planeStrainEmbed_12 (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε2 1 2 = 0 := rfl
@[simp, grind =] theorem planeStrainEmbed_20 (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε2 2 0 = 0 := rfl
@[simp, grind =] theorem planeStrainEmbed_21 (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε2 2 1 = 0 := rfl

/-- Plane-strain embedding of the zero `2 × 2` matrix is zero. -/
@[simp, grind =] theorem planeStrainEmbed_zero :
    planeStrainEmbed (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Additivity of `planeStrainEmbed`. -/
theorem planeStrainEmbed_add (ε₁ ε₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed (ε₁ + ε₂) = planeStrainEmbed ε₁ + planeStrainEmbed ε₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Scalar homogeneity of `planeStrainEmbed`. -/
theorem planeStrainEmbed_smul (c : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed (c • ε2) = c • planeStrainEmbed ε2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Commutativity of `planeStrainEmbed` with matrix transpose. -/
theorem planeStrainEmbed_transpose (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainEmbed ε2ᵀ = (planeStrainEmbed ε2)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Plane-strain embedding preserves matrix symmetry. -/
theorem isSymm_planeStrainEmbed {ε2 : Matrix (Fin 2) (Fin 2) ℝ} (hε : ε2.IsSymm) :
    (planeStrainEmbed ε2).IsSymm := by rw [Matrix.IsSymm, ← planeStrainEmbed_transpose, hε.eq]

/-- Plane-strain embedding is symmetric iff the planar matrix is symmetric. -/
theorem isSymm_planeStrainEmbed_iff {ε2 : Matrix (Fin 2) (Fin 2) ℝ} :
    (planeStrainEmbed ε2).IsSymm ↔ ε2.IsSymm := by
  refine ⟨fun h ↦ ?_, isSymm_planeStrainEmbed⟩
  ext i j; fin_cases i <;> fin_cases j <;> try rfl
  · exact h.apply 0 1
  · exact h.apply 1 0

/-- Trace is preserved by `planeStrainEmbed`. -/
@[simp, grind =] theorem trace_planeStrainEmbed (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    (planeStrainEmbed ε2).trace = ε2.trace := by
  rw [Matrix.trace, Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two]; simp

/-- Upper-left `2 × 2` block of `planeStrainEmbed ε2` is `ε2`. -/
@[simp, grind =] theorem planeStrainEmbed_submatrix_castSucc (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    (planeStrainEmbed ε2).submatrix Fin.castSucc Fin.castSucc = ε2 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Three-dimensional Hooke stress under the plane-strain assumption. -/
def planeStrainStress3D (lam μ : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.hookeStress lam μ (planeStrainEmbed ε2)

theorem planeStrainStress3D_def (lam μ : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainStress3D lam μ ε2 = Elasticity.hookeStress lam μ (planeStrainEmbed ε2) := rfl

/-- Symmetry of the 3D plane-strain Hooke stress for symmetric planar strain. -/
theorem isSymm_planeStrainStress3D (lam μ : ℝ) {ε2 : Matrix (Fin 2) (Fin 2) ℝ}
    (hε : ε2.IsSymm) : (planeStrainStress3D lam μ ε2).IsSymm :=
  Elasticity.isSymm_hookeStress (isSymm_planeStrainEmbed hε)

/-- Upper-left `2 × 2` block of `planeStrainStress3D` equals 2D `hookeStress`. -/
@[simp, grind =]
theorem planeStrainStress3D_submatrix_castSucc (lam μ : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    (planeStrainStress3D lam μ ε2).submatrix Fin.castSucc Fin.castSucc =
      Elasticity.hookeStress lam μ ε2 := by
  ext i j
  simp only [Matrix.submatrix_apply, planeStrainStress3D_def, Elasticity.hookeStress_apply,
    trace_planeStrainEmbed]
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem planeStrainStress3D_00 (lam μ : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainStress3D lam μ ε2 0 0 = (2 * μ + lam) * ε2 0 0 + lam * ε2 1 1 := by
  rw [planeStrainStress3D_def, Elasticity.hookeStress_apply, planeStrainEmbed_00,
    trace_planeStrainEmbed, Matrix.one_apply_eq, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply]; ring

@[simp, grind =] theorem planeStrainStress3D_01 (lam μ : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainStress3D lam μ ε2 0 1 = 2 * μ * ε2 0 1 := by
  simp [planeStrainStress3D_def, Elasticity.hookeStress_apply]

@[simp, grind =] theorem planeStrainStress3D_10 (lam μ : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainStress3D lam μ ε2 1 0 = 2 * μ * ε2 1 0 := by
  simp [planeStrainStress3D_def, Elasticity.hookeStress_apply]

@[simp, grind =] theorem planeStrainStress3D_11 (lam μ : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainStress3D lam μ ε2 1 1 = lam * ε2 0 0 + (2 * μ + lam) * ε2 1 1 := by
  rw [planeStrainStress3D_def, Elasticity.hookeStress_apply, planeStrainEmbed_11,
    trace_planeStrainEmbed, Matrix.one_apply_eq, Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply]; ring

@[simp, grind =] theorem planeStrainStress3D_02 (lam μ : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainStress3D lam μ ε2 0 2 = 0 := by
  simp [planeStrainStress3D_def, Elasticity.hookeStress_apply]

@[simp, grind =] theorem planeStrainStress3D_12 (lam μ : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainStress3D lam μ ε2 1 2 = 0 := by
  simp [planeStrainStress3D_def, Elasticity.hookeStress_apply]

@[simp, grind =] theorem planeStrainStress3D_20 (lam μ : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainStress3D lam μ ε2 2 0 = 0 := by
  simp [planeStrainStress3D_def, Elasticity.hookeStress_apply]

@[simp, grind =] theorem planeStrainStress3D_21 (lam μ : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainStress3D lam μ ε2 2 1 = 0 := by
  simp [planeStrainStress3D_def, Elasticity.hookeStress_apply]

@[simp, grind =] theorem planeStrainStress3D_22 (lam μ : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainStress3D lam μ ε2 2 2 = lam * ε2.trace := by
  simp [planeStrainStress3D_def, Elasticity.hookeStress_apply]

/-- Trace of 3D plane-strain stress equals $(2\mu + 3\lambda)\,\mathrm{tr}(\varepsilon)$. -/
@[simp, grind =] theorem trace_planeStrainStress3D (lam μ : ℝ) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    (planeStrainStress3D lam μ ε2).trace = (2 * μ + 3 * lam) * ε2.trace := by
  rw [planeStrainStress3D_def, Elasticity.trace_hookeStress, trace_planeStrainEmbed,
    Fintype.card_fin, Nat.cast_ofNat]

/-- Exact plane-strain relation $\sigma_{zz} = \nu (\sigma_{xx} + \sigma_{yy})$. -/
theorem planeStrainStress3D_zz_eq_poisson_mul_inPlaneTrace (E ν : ℝ)
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) (ε2 : Matrix (Fin 2) (Fin 2) ℝ) :
    planeStrainStress3D (Elasticity.lameFirstParam E ν) (Elasticity.shearModulus E ν) ε2 2 2 =
      ν * (planeStrainStress3D (Elasticity.lameFirstParam E ν)
        (Elasticity.shearModulus E ν) ε2 0 0 +
        planeStrainStress3D (Elasticity.lameFirstParam E ν)
          (Elasticity.shearModulus E ν) ε2 1 1) := by
  rw [planeStrainStress3D_22, planeStrainStress3D_00, planeStrainStress3D_11,
    Matrix.trace, Fin.sum_univ_two]
  simp only [Matrix.diag_apply]
  have hd : 2 * (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hν1) hν2
  have hd2 : (1 + ν) * (1 - 2 * ν) ≠ 0 := mul_ne_zero hν1 hν2
  have hlam : ν * (2 * (Elasticity.lameFirstParam E ν + Elasticity.shearModulus E ν)) =
      Elasticity.lameFirstParam E ν := by
    rw [lameFirstParam_add_shearModulus E ν hν1 hν2, Elasticity.lameFirstParam_def,
      eq_comm, div_eq_iff hd2]
    linear_combination -ν * (div_mul_cancel₀ E hd)
  linear_combination -(ε2 0 0 + ε2 1 1) * hlam

end PlaneStrainEmbedding

section PlanarNavierCauchyAndTraction

/-- First ($x$-)component of the 2D stationary Navier–Cauchy operator. -/
def navierCauchy2DX (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lam + μ) * partialDeriv 0
      (fun y ↦ partialDeriv 0 (fun z ↦ u z 0) y + partialDeriv 1 (fun z ↦ u z 1) y) x +
    μ * (partialDeriv 0 (partialDeriv 0 (fun z ↦ u z 0)) x +
      partialDeriv 1 (partialDeriv 1 (fun z ↦ u z 0)) x)

theorem navierCauchy2DX_def (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    navierCauchy2DX lam μ u x =
      (lam + μ) * partialDeriv 0
          (fun y ↦ partialDeriv 0 (fun z ↦ u z 0) y + partialDeriv 1 (fun z ↦ u z 1) y) x +
        μ * (partialDeriv 0 (partialDeriv 0 (fun z ↦ u z 0)) x +
          partialDeriv 1 (partialDeriv 1 (fun z ↦ u z 0)) x) := rfl

/-- Second ($y$-)component of the 2D stationary Navier–Cauchy operator. -/
def navierCauchy2DY (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lam + μ) * partialDeriv 1
      (fun y ↦ partialDeriv 0 (fun z ↦ u z 0) y + partialDeriv 1 (fun z ↦ u z 1) y) x +
    μ * (partialDeriv 0 (partialDeriv 0 (fun z ↦ u z 1)) x +
      partialDeriv 1 (partialDeriv 1 (fun z ↦ u z 1)) x)

theorem navierCauchy2DY_def (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    navierCauchy2DY lam μ u x =
      (lam + μ) * partialDeriv 1
          (fun y ↦ partialDeriv 0 (fun z ↦ u z 0) y + partialDeriv 1 (fun z ↦ u z 1) y) x +
        μ * (partialDeriv 0 (partialDeriv 0 (fun z ↦ u z 1)) x +
          partialDeriv 1 (partialDeriv 1 (fun z ↦ u z 1)) x) := rfl

private lemma spatialDiv_fin_two (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    spatialDiv u = fun y ↦ partialDeriv 0 (fun z ↦ u z 0) y + partialDeriv 1 (fun z ↦ u z 1) y := by
  funext y; rw [spatialDiv_apply, Fin.sum_univ_two]

/-- First component of 2D `navierCauchyOp` equals `navierCauchy2DX` for $C^2$ fields. -/
theorem navierCauchyOp_fin_two_zero (lam μ : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    navierCauchyOp lam μ u x 0 = navierCauchy2DX lam μ u x := by
  have hu0 : ContDiffAt ℝ 2 (fun y ↦ u y 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp x hu
  rw [navierCauchyOp_apply, navierCauchy2DX_def, spatialDiv_fin_two u,
    laplacian_vec_apply hu 0, laplacian_eq_sum_partialDeriv_of_contDiffAt hu0, Fin.sum_univ_two]

/-- Second component of 2D `navierCauchyOp` equals `navierCauchy2DY` for $C^2$ fields. -/
theorem navierCauchyOp_fin_two_one (lam μ : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    navierCauchyOp lam μ u x 1 = navierCauchy2DY lam μ u x := by
  have hu1 : ContDiffAt ℝ 2 (fun y ↦ u y 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp x hu
  rw [navierCauchyOp_apply, navierCauchy2DY_def, spatialDiv_fin_two u,
    laplacian_vec_apply hu 1, laplacian_eq_sum_partialDeriv_of_contDiffAt hu1, Fin.sum_univ_two]

/-- Vanishing of 2D `navierCauchyOp` iff `navierCauchy2DX` and `navierCauchy2DY` vanish. -/
theorem navierCauchyOp_fin_two_eq_zero_iff (lam μ : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    navierCauchyOp lam μ u x = 0 ↔
      navierCauchy2DX lam μ u x = 0 ∧ navierCauchy2DY lam μ u x = 0 := by
  rw [← navierCauchyOp_fin_two_zero lam μ hu, ← navierCauchyOp_fin_two_one lam μ hu]
  refine ⟨fun h ↦ by simp [h], fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Orthogonal projection $\mathbb{R}^3 \to \mathbb{R}^2$ dropping the $z$-coordinate. -/
def planeProjCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ X i.castSucc
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

@[simp, grind =] theorem planeProjCLM_apply (X : EuclideanSpace ℝ (Fin 3)) (i : Fin 2) :
    planeProjCLM X i = X i.castSucc := rfl

/-- Embedding $\mathbb{R}^2 \to \mathbb{R}^3$ with zero $z$-component. -/
def planeLiftCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun i ↦
        if hi : i.1 < 2 then v ⟨i.1, hi⟩ else 0
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

@[simp, grind =] theorem planeLiftCLM_apply_zero (v : EuclideanSpace ℝ (Fin 2)) :
    planeLiftCLM v 0 = v 0 := rfl
@[simp, grind =] theorem planeLiftCLM_apply_one (v : EuclideanSpace ℝ (Fin 2)) :
    planeLiftCLM v 1 = v 1 := rfl
@[simp, grind =] theorem planeLiftCLM_apply_two (v : EuclideanSpace ℝ (Fin 2)) :
    planeLiftCLM v 2 = 0 := rfl

/-- Plane-strain lift $U(x, y, z) = (u_x(x, y), u_y(x, y), 0)$. -/
def planeStrainLiftDisp (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  fun X ↦ planeLiftCLM (u (planeProjCLM X))

theorem planeStrainLiftDisp_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    planeStrainLiftDisp u = fun X ↦ planeLiftCLM (u (planeProjCLM X)) := rfl

/-- Three-dimensional plane-strain Hooke stress field lifted trivially in $z$. -/
def planeStrainStressField3D (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  planeStrainStress3D lam μ (symmGrad u (planeProjCLM X))

theorem planeStrainStressField3D_def (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 3)) :
    planeStrainStressField3D lam μ u X =
      planeStrainStress3D lam μ (symmGrad u (planeProjCLM X)) := rfl

private lemma partialDeriv_comp_planeProj_castSucc {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {X : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g (planeProjCLM X)) (j : Fin 2) :
    partialDeriv j.castSucc (fun Y ↦ g (planeProjCLM Y)) X = partialDeriv j g (planeProjCLM X) := by
  have hsing :
      planeProjCLM (EuclideanSpace.single j.castSucc (1 : ℝ)) = EuclideanSpace.single j 1 := by
    ext k; rw [planeProjCLM_apply]; fin_cases j <;> fin_cases k <;> simp
  have hcomp : HasFDerivAt (fun Y ↦ g (planeProjCLM Y))
      ((fderiv ℝ g (planeProjCLM X)).comp (planeProjCLM : _ →L[ℝ] _)) X :=
    hg.hasFDerivAt.comp X planeProjCLM.hasFDerivAt
  rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply, hsing, ← partialDeriv_apply]

private lemma partialDeriv_comp_planeProj_two {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {X : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g (planeProjCLM X)) :
    partialDeriv 2 (fun Y ↦ g (planeProjCLM Y)) X = 0 := by
  have hsing : planeProjCLM (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    ext k; rw [planeProjCLM_apply]; fin_cases k <;> simp
  have hcomp : HasFDerivAt (fun Y ↦ g (planeProjCLM Y))
      ((fderiv ℝ g (planeProjCLM X)).comp (planeProjCLM : _ →L[ℝ] _)) X :=
    hg.hasFDerivAt.comp X planeProjCLM.hasFDerivAt
  rw [partialDeriv_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply, hsing, map_zero]

/-- Strain of the plane-strain lifted displacement equals `planeStrainEmbed (symmGrad u)`. -/
theorem symmGrad_planeStrainLiftDisp {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {X : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u (planeProjCLM X)) :
    symmGrad (planeStrainLiftDisp u) X = planeStrainEmbed (symmGrad u (planeProjCLM X)) := by
  have hui : ∀ k : Fin 2, DifferentiableAt ℝ (fun y ↦ u y k) (planeProjCLM X) := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp _ hu
  have hcoord : ∀ r c : Fin 3, partialDeriv c (fun Y ↦ planeStrainLiftDisp u Y r) X =
      if hr : r.1 < 2 then
        if hc : c.1 < 2 then partialDeriv ⟨c.1, hc⟩ (fun y ↦ u y ⟨r.1, hr⟩) (planeProjCLM X)
        else 0
      else 0 := fun r c ↦ by
    fin_cases r <;> fin_cases c
    · exact partialDeriv_comp_planeProj_castSucc (hui 0) 0
    · exact partialDeriv_comp_planeProj_castSucc (hui 0) 1
    · exact partialDeriv_comp_planeProj_two (hui 0)
    · exact partialDeriv_comp_planeProj_castSucc (hui 1) 0
    · exact partialDeriv_comp_planeProj_castSucc (hui 1) 1
    · exact partialDeriv_comp_planeProj_two (hui 1)
    · change partialDeriv 0 (fun _ ↦ (0 : ℝ)) X = 0; simp
    · change partialDeriv 1 (fun _ ↦ (0 : ℝ)) X = 0; simp
    · change partialDeriv 2 (fun _ ↦ (0 : ℝ)) X = 0; simp
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmGrad_apply, hcoord]

/-- Hooke stress field of the lifted displacement equals `planeStrainStressField3D`. -/
theorem hookeStressField_planeStrainLiftDisp (lam μ : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {X : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u (planeProjCLM X)) :
    Elasticity.hookeStressField lam μ (planeStrainLiftDisp u) X =
      planeStrainStressField3D lam μ u X := by
  rw [Elasticity.hookeStressField_def, symmGrad_planeStrainLiftDisp hu]; rfl

/-- Three-dimensional divergence of the plane-strain lifted stress field equals the lifted 2D
Navier–Cauchy operator `(navierCauchy2DX, navierCauchy2DY, 0)`. -/
theorem divMatrix_planeStrainStressField3D_eq_lift (lam μ : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {X : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u (planeProjCLM X)) :
    divMatrix (planeStrainStressField3D lam μ u) X =
      planeLiftCLM (navierCauchyOp lam μ u (planeProjCLM X)) := by
  have hdu : ∀ i j : Fin 2,
      DifferentiableAt ℝ (partialDeriv j (fun y ↦ u y i)) (planeProjCLM X) := fun i j ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp _ hu).partialDeriv
      (m := 1) (by norm_num) j).differentiableAt (by norm_num)
  have hdiv : DifferentiableAt ℝ (spatialDiv u) (planeProjCLM X) := by
    have hfun : spatialDiv u = fun y ↦ ∑ k : Fin 2, partialDeriv k (fun z ↦ u z k) y := rfl
    rw [hfun]; exact DifferentiableAt.fun_sum fun k _ ↦ hdu k k
  have hhooke : ∀ i j : Fin 2,
      DifferentiableAt ℝ (fun y ↦ Elasticity.hookeStressField lam μ u y i j) (planeProjCLM X) :=
    fun i j ↦ by
      have hsym : DifferentiableAt ℝ (fun y ↦ symmGrad u y i j) (planeProjCLM X) := by
        have hfun : (fun y ↦ symmGrad u y i j) = fun y ↦ (1 / 2 : ℝ) *
            (partialDeriv j (fun z ↦ u z i) y + partialDeriv i (fun z ↦ u z j) y) := by
          funext y; simp only [symmGrad_apply]
        rw [hfun]; exact ((hdu i j).fun_add (hdu j i)).const_mul (1 / 2 : ℝ)
      have hfun : (fun y ↦ Elasticity.hookeStressField lam μ u y i j) = fun y ↦
          (2 * μ) * symmGrad u y i j +
            (lam * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) * spatialDiv u y := by
        funext y; simp only [Elasticity.hookeStressField_apply]; ring
      rw [hfun]; exact (hsym.const_mul _).fun_add (hdiv.const_mul _)
  have h2d := divMatrix_hookeStressField_eq_navierCauchyOp lam μ hu
  have hcomp : ∀ i j : Fin 2,
      partialDeriv j.castSucc
          (fun Y ↦ planeStrainStressField3D lam μ u Y i.castSucc j.castSucc) X =
        partialDeriv j (fun y ↦ Elasticity.hookeStressField lam μ u y i j) (planeProjCLM X) :=
    fun i j ↦ by
      have hfun : (fun Y ↦ planeStrainStressField3D lam μ u Y i.castSucc j.castSucc) =
          fun Y ↦ Elasticity.hookeStressField lam μ u (planeProjCLM Y) i j := funext fun Y ↦ by
        rw [planeStrainStressField3D_def, Elasticity.hookeStressField_def]
        exact congrFun (congrFun (planeStrainStress3D_submatrix_castSucc lam μ _) i) j
      rw [hfun]; exact partialDeriv_comp_planeProj_castSucc (hhooke i j) j
  have hzero : ∀ i j d : Fin 3, (∀ Y, planeStrainStressField3D lam μ u Y i j = 0) →
      partialDeriv d (fun Y ↦ planeStrainStressField3D lam μ u Y i j) X = 0 := fun i j d h0 ↦ by
    have hfun : (fun Y ↦ planeStrainStressField3D lam μ u Y i j) = fun _ ↦ 0 := funext h0
    rw [hfun, partialDeriv_const]
  ext k; fin_cases k
  · change divMatrix (planeStrainStressField3D lam μ u) X 0 =
        planeLiftCLM (navierCauchyOp lam μ u (planeProjCLM X)) 0
    have h2d0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h2d
    rw [divMatrix_apply, Fin.sum_univ_two] at h2d0
    rw [planeLiftCLM_apply_zero, ← h2d0, divMatrix_apply, Fin.sum_univ_three,
      hzero 0 2 2 (fun Y ↦ by simp [planeStrainStressField3D_def]), add_zero]
    exact congrArg₂ (· + ·) (hcomp 0 0) (hcomp 0 1)
  · change divMatrix (planeStrainStressField3D lam μ u) X 1 =
        planeLiftCLM (navierCauchyOp lam μ u (planeProjCLM X)) 1
    have h2d1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h2d
    rw [divMatrix_apply, Fin.sum_univ_two] at h2d1
    rw [planeLiftCLM_apply_one, ← h2d1, divMatrix_apply, Fin.sum_univ_three,
      hzero 1 2 2 (fun Y ↦ by simp [planeStrainStressField3D_def]), add_zero]
    exact congrArg₂ (· + ·) (hcomp 1 0) (hcomp 1 1)
  · change divMatrix (planeStrainStressField3D lam μ u) X 2 =
        planeLiftCLM (navierCauchyOp lam μ u (planeProjCLM X)) 2
    rw [planeLiftCLM_apply_two, divMatrix_apply, Fin.sum_univ_three,
      hzero 2 0 0 (fun Y ↦ by simp [planeStrainStressField3D_def]),
      hzero 2 1 1 (fun Y ↦ by simp [planeStrainStressField3D_def])]
    have h22 : partialDeriv 2 (fun Y ↦ planeStrainStressField3D lam μ u Y 2 2) X = 0 := by
      have hfun : (fun Y ↦ planeStrainStressField3D lam μ u Y 2 2) =
          fun Y ↦ lam * spatialDiv u (planeProjCLM Y) :=
        funext fun Y ↦ by simp [planeStrainStressField3D_def]
      rw [hfun]; exact partialDeriv_comp_planeProj_two (hdiv.const_mul lam)
    rw [h22, add_zero, add_zero]

/-- First component of `divMatrix` of `planeStrainStressField3D` equals `navierCauchy2DX`. -/
theorem divMatrix_planeStrainStressField3D_zero (lam μ : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {X : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u (planeProjCLM X)) :
    divMatrix (planeStrainStressField3D lam μ u) X 0 =
      navierCauchy2DX lam μ u (planeProjCLM X) := by
  rw [divMatrix_planeStrainStressField3D_eq_lift lam μ hu, planeLiftCLM_apply_zero,
    navierCauchyOp_fin_two_zero lam μ hu]

/-- Second component of `divMatrix` of `planeStrainStressField3D` equals `navierCauchy2DY`. -/
theorem divMatrix_planeStrainStressField3D_one (lam μ : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {X : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u (planeProjCLM X)) :
    divMatrix (planeStrainStressField3D lam μ u) X 1 =
      navierCauchy2DY lam μ u (planeProjCLM X) := by
  rw [divMatrix_planeStrainStressField3D_eq_lift lam μ hu, planeLiftCLM_apply_one,
    navierCauchyOp_fin_two_one lam μ hu]

/-- Third ($z$-)component of `divMatrix` of `planeStrainStressField3D` vanishes identically. -/
theorem divMatrix_planeStrainStressField3D_two (lam μ : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {X : EuclideanSpace ℝ (Fin 3)} (hu : ContDiffAt ℝ 2 u (planeProjCLM X)) :
    divMatrix (planeStrainStressField3D lam μ u) X 2 = 0 := by
  rw [divMatrix_planeStrainStressField3D_eq_lift lam μ hu, planeLiftCLM_apply_two]

/-- Surface traction vector $\mathbf{t} = \boldsymbol{\sigma}(u)(x) \mathbf{n}$. -/
def tractionVector (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (n x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (Elasticity.hookeStressField lam μ u x).toEuclideanLin n

theorem tractionVector_def (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (n x : EuclideanSpace ℝ (Fin 2)) :
    tractionVector lam μ u n x = (Elasticity.hookeStressField lam μ u x).toEuclideanLin n := rfl

/-- Explicit $x$-component formula for the 2D boundary traction operator. -/
def traction2DX (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (n x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  μ * n 1 * partialDeriv 1 (fun y ↦ u y 0) x + lam * n 0 * partialDeriv 1 (fun y ↦ u y 1) x +
    (2 * μ + lam) * n 0 * partialDeriv 0 (fun y ↦ u y 0) x +
    μ * n 1 * partialDeriv 0 (fun y ↦ u y 1) x

theorem traction2DX_def (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (n x : EuclideanSpace ℝ (Fin 2)) :
    traction2DX lam μ u n x =
      μ * n 1 * partialDeriv 1 (fun y ↦ u y 0) x + lam * n 0 * partialDeriv 1 (fun y ↦ u y 1) x +
        (2 * μ + lam) * n 0 * partialDeriv 0 (fun y ↦ u y 0) x +
        μ * n 1 * partialDeriv 0 (fun y ↦ u y 1) x := rfl

/-- Explicit $y$-component formula for the 2D boundary traction operator. -/
def traction2DY (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (n x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  μ * n 0 * partialDeriv 1 (fun y ↦ u y 0) x +
    (2 * μ + lam) * n 1 * partialDeriv 1 (fun y ↦ u y 1) x +
    lam * n 1 * partialDeriv 0 (fun y ↦ u y 0) x + μ * n 0 * partialDeriv 0 (fun y ↦ u y 1) x

theorem traction2DY_def (lam μ : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (n x : EuclideanSpace ℝ (Fin 2)) :
    traction2DY lam μ u n x =
      μ * n 0 * partialDeriv 1 (fun y ↦ u y 0) x +
        (2 * μ + lam) * n 1 * partialDeriv 1 (fun y ↦ u y 1) x +
        lam * n 1 * partialDeriv 0 (fun y ↦ u y 0) x +
        μ * n 0 * partialDeriv 0 (fun y ↦ u y 1) x := rfl

/-- Explicit component formula for the $x$-component of `tractionVector`. -/
theorem tractionVector_apply_zero (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (n x : EuclideanSpace ℝ (Fin 2)) :
    tractionVector lam μ u n x 0 =
      (2 * μ + lam) * n 0 * partialDeriv 0 (fun y ↦ u y 0) x +
        lam * n 0 * partialDeriv 1 (fun y ↦ u y 1) x +
        μ * n 1 * (partialDeriv 1 (fun y ↦ u y 0) x + partialDeriv 0 (fun y ↦ u y 1) x) := by
  rw [tractionVector_def]
  change ((Elasticity.hookeStressField lam μ u x).mulVec n.ofLp) 0 = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Elasticity.hookeStressField_apply, symmGrad_apply, spatialDiv_apply, Fin.sum_univ_two,
    Matrix.one_apply]; norm_num; ring

/-- The $x$-component of `tractionVector` agrees with `traction2DX`. -/
theorem tractionVector_apply_zero_eq_traction2DX (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (n x : EuclideanSpace ℝ (Fin 2)) :
    tractionVector lam μ u n x 0 = traction2DX lam μ u n x := by
  rw [tractionVector_apply_zero, traction2DX_def]; ring

/-- Explicit component formula for the $y$-component of `tractionVector`. -/
theorem tractionVector_apply_one (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (n x : EuclideanSpace ℝ (Fin 2)) :
    tractionVector lam μ u n x 1 =
      lam * n 1 * partialDeriv 0 (fun y ↦ u y 0) x +
        (2 * μ + lam) * n 1 * partialDeriv 1 (fun y ↦ u y 1) x +
        μ * n 0 * (partialDeriv 1 (fun y ↦ u y 0) x + partialDeriv 0 (fun y ↦ u y 1) x) := by
  rw [tractionVector_def]
  change ((Elasticity.hookeStressField lam μ u x).mulVec n.ofLp) 1 = _
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp only [Elasticity.hookeStressField_apply, symmGrad_apply, spatialDiv_apply, Fin.sum_univ_two,
    Matrix.one_apply]; norm_num; ring

/-- The $y$-component of `tractionVector` agrees with `traction2DY`. -/
theorem tractionVector_apply_one_eq_traction2DY (lam μ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (n x : EuclideanSpace ℝ (Fin 2)) :
    tractionVector lam μ u n x 1 = traction2DY lam μ u n x := by
  rw [tractionVector_apply_one, traction2DY_def]; ring

/-- Essential (Dirichlet) displacement boundary condition $u = u_0$ on $\Gamma$. -/
def IsEssentialDisplacementBC (u u0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop := ∀ x ∈ Γ, u x = u0 x

@[simp, grind =] theorem isEssentialDisplacementBC_iff
    {u u0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} :
    IsEssentialDisplacementBC u u0 Γ ↔ ∀ x ∈ Γ, u x = u0 x := Iff.rfl

/-- Natural surface traction boundary condition $\boldsymbol{\sigma}(u)\mathbf{n} =
\mathbf{t}_0$ on $\Gamma$. -/
def IsTractionBC (lam μ : ℝ) (u n t0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (Γ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ x ∈ Γ, tractionVector lam μ u (n x) x = t0 x

@[simp, grind =] theorem isTractionBC_iff {lam μ : ℝ}
    {u n t0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {Γ : Set (EuclideanSpace ℝ (Fin 2))} :
    IsTractionBC lam μ u n t0 Γ ↔ ∀ x ∈ Γ, tractionVector lam μ u (n x) x = t0 x := Iff.rfl

end PlanarNavierCauchyAndTraction

/-! ### 4. Six-Component von Mises Stress and Yield Criterion -/

section VonMisesCriterion

/-- Six-component von Mises equivalent stress of a 3D stress tensor $\sigma$. -/
def vonMisesStress (σ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (((σ 0 0 - σ 1 1) ^ 2 + (σ 1 1 - σ 2 2) ^ 2 + (σ 2 2 - σ 0 0) ^ 2 +
    6 * (σ 0 1 ^ 2 + σ 1 2 ^ 2 + σ 0 2 ^ 2)) / 2)

theorem vonMisesStress_def (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    vonMisesStress σ =
      Real.sqrt (((σ 0 0 - σ 1 1) ^ 2 + (σ 1 1 - σ 2 2) ^ 2 + (σ 2 2 - σ 0 0) ^ 2 +
        6 * (σ 0 1 ^ 2 + σ 1 2 ^ 2 + σ 0 2 ^ 2)) / 2) := rfl

/-- Factorized $1/\sqrt{2}$ form of the six-component von Mises stress. -/
theorem vonMisesStress_eq_inv_sqrt_two_mul (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    vonMisesStress σ = (1 / Real.sqrt 2) *
      Real.sqrt ((σ 0 0 - σ 1 1) ^ 2 + (σ 1 1 - σ 2 2) ^ 2 + (σ 2 2 - σ 0 0) ^ 2 +
        6 * (σ 0 1 ^ 2 + σ 1 2 ^ 2 + σ 0 2 ^ 2)) := by
  have hnn : 0 ≤ (σ 0 0 - σ 1 1) ^ 2 + (σ 1 1 - σ 2 2) ^ 2 + (σ 2 2 - σ 0 0) ^ 2 +
      6 * (σ 0 1 ^ 2 + σ 1 2 ^ 2 + σ 0 2 ^ 2) := by positivity
  rw [vonMisesStress_def, Real.sqrt_div hnn]; ring

/-- Nonnegativity of `vonMisesStress`. -/
theorem vonMisesStress_nonneg (σ : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ vonMisesStress σ :=
  Real.sqrt_nonneg _

/-- The von Mises stress of the zero tensor vanishes. -/
@[simp, grind =] theorem vonMisesStress_zero :
    vonMisesStress (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by simp [vonMisesStress_def]

/-- Positive homogeneity of `vonMisesStress` under scalar multiplication. -/
@[simp, grind =] theorem vonMisesStress_smul (c : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    vonMisesStress (c • σ) = |c| * vonMisesStress σ := by
  have hrad : ((c * σ 0 0 - c * σ 1 1) ^ 2 + (c * σ 1 1 - c * σ 2 2) ^ 2 +
      (c * σ 2 2 - c * σ 0 0) ^ 2 +
      6 * ((c * σ 0 1) ^ 2 + (c * σ 1 2) ^ 2 + (c * σ 0 2) ^ 2)) / 2 =
      c ^ 2 * (((σ 0 0 - σ 1 1) ^ 2 + (σ 1 1 - σ 2 2) ^ 2 + (σ 2 2 - σ 0 0) ^ 2 +
        6 * (σ 0 1 ^ 2 + σ 1 2 ^ 2 + σ 0 2 ^ 2)) / 2) := by ring
  rw [vonMisesStress_def, vonMisesStress_def]; simp only [Matrix.smul_apply, smul_eq_mul]
  rw [hrad, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Evenness of `vonMisesStress` under negation. -/
@[simp, grind =] theorem vonMisesStress_neg (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    vonMisesStress (-σ) = vonMisesStress σ := by
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using vonMisesStress_smul (-1) σ

/-- Exact algebraic identity $3 J_2(\sigma) = \frac{1}{2}[(\sigma_{xx}-\sigma_{yy})^2 + \cdots]$
for symmetric `3 × 3` matrices. -/
theorem three_mul_deviatoricInvariant2_eq {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm) :
    3 * Elasticity.deviatoricInvariant2 σ =
      ((σ 0 0 - σ 1 1) ^ 2 + (σ 1 1 - σ 2 2) ^ 2 + (σ 2 2 - σ 0 0) ^ 2 +
        6 * (σ 0 1 ^ 2 + σ 1 2 ^ 2 + σ 0 2 ^ 2)) / 2 := by
  rw [Elasticity.deviatoricInvariant2_eq_half_frobenius_norm_sq hσ, ← real_inner_self_eq_norm_sq,
    frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_three, Elasticity.deviatoric_apply, Fintype.card_fin, Nat.cast_ofNat,
    Matrix.trace, Matrix.one_apply]
  rw [hσ.apply 0 1, hσ.apply 0 2, hσ.apply 1 2]; norm_num; ring

/-- Equivalence with $\sqrt{3 J_2(\sigma)}$ on symmetric stress tensors. -/
theorem vonMisesStress_eq_sqrt_three_mul_deviatoricInvariant2 {σ : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σ.IsSymm) : vonMisesStress σ = Real.sqrt (3 * Elasticity.deviatoricInvariant2 σ) := by
  rw [vonMisesStress_def, three_mul_deviatoricInvariant2_eq hσ]

/-- Frobenius-norm form $\sigma_{\mathrm{VMS}} = \sqrt{3/2}\,\|\mathrm{dev}(\sigma)\|$. -/
theorem vonMisesStress_eq_sqrt_three_div_two_mul_norm_deviatoric {σ : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σ.IsSymm) : vonMisesStress σ = Real.sqrt (3 / 2) * ‖Elasticity.deviatoric σ‖ := by
  rw [vonMisesStress_eq_sqrt_three_mul_deviatoricInvariant2 hσ,
    Elasticity.sqrt_three_mul_deviatoricInvariant2_eq hσ]

/-- Squared von Mises stress when out-of-plane shears $\sigma_{xz}, \sigma_{yz}$ vanish. -/
theorem vonMisesStress_sq_of_planeShear_zero {σ : Matrix (Fin 3) (Fin 3) ℝ}
    (h02 : σ 0 2 = 0) (h12 : σ 1 2 = 0) :
    vonMisesStress σ ^ 2 = σ 0 0 ^ 2 + σ 1 1 ^ 2 + σ 2 2 ^ 2 -
      σ 0 0 * σ 1 1 - σ 1 1 * σ 2 2 - σ 2 2 * σ 0 0 + 3 * σ 0 1 ^ 2 := by
  have hnn : 0 ≤ ((σ 0 0 - σ 1 1) ^ 2 + (σ 1 1 - σ 2 2) ^ 2 + (σ 2 2 - σ 0 0) ^ 2 +
      6 * (σ 0 1 ^ 2 + σ 1 2 ^ 2 + σ 0 2 ^ 2)) / 2 := by positivity
  rw [vonMisesStress_def, Real.sq_sqrt hnn, h02, h12]; ring

/-- Principal-stress formula for `vonMisesStress` on diagonal tensors. -/
theorem vonMisesStress_diagonal (s₀ s₁ s₂ : ℝ) :
    vonMisesStress (Matrix.diagonal ![s₀, s₁, s₂]) =
      Real.sqrt (((s₀ - s₁) ^ 2 + (s₁ - s₂) ^ 2 + (s₂ - s₀) ^ 2) / 2) := by
  rw [vonMisesStress_def]; simp [Matrix.diagonal]

/-- Uniaxial calibration: `vonMisesStress (diag ![s, 0, 0]) = |s|`. -/
theorem vonMisesStress_uniaxial (s : ℝ) : vonMisesStress (Matrix.diagonal ![s, 0, 0]) = |s| := by
  rw [vonMisesStress_diagonal]
  have h : ((s - 0) ^ 2 + ((0 : ℝ) - 0) ^ 2 + (0 - s) ^ 2) / 2 = s ^ 2 := by ring
  rw [h, Real.sqrt_sq_eq_abs]

/-- Uniaxial tension normalization: `vonMisesStress (diag ![s, 0, 0]) = s` for $s \ge 0$. -/
theorem vonMisesStress_uniaxial_nonneg {s : ℝ} (hs : 0 ≤ s) :
    vonMisesStress (Matrix.diagonal ![s, 0, 0]) = s := by
  rw [vonMisesStress_uniaxial, abs_of_nonneg hs]

/-- Hydrostatic pressure invariance of `vonMisesStress`. -/
theorem vonMisesStress_add_smul_one (σ : Matrix (Fin 3) (Fin 3) ℝ) (p : ℝ) :
    vonMisesStress (σ + p • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = vonMisesStress σ := by
  rw [vonMisesStress_def, vonMisesStress_def]
  congr 2
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
  ring

/-- Vanishing of `vonMisesStress` on purely hydrostatic tensors $p I$. -/
@[grind =] theorem vonMisesStress_smul_one (p : ℝ) :
    vonMisesStress (p • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0 := by
  simpa using vonMisesStress_add_smul_one 0 p

/-- Characterization of zero von Mises stress as purely hydrostatic for symmetric tensors. -/
theorem vonMisesStress_eq_zero_iff {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm) :
    vonMisesStress σ = 0 ↔ ∃ p : ℝ, σ = p • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [vonMisesStress_eq_sqrt_three_mul_deviatoricInvariant2 hσ]
  have hnn : 0 ≤ 3 * Elasticity.deviatoricInvariant2 σ :=
    mul_nonneg (by norm_num) (Elasticity.deviatoricInvariant2_nonneg hσ)
  rw [Real.sqrt_eq_zero hnn, mul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, false_or]
  exact Elasticity.deviatoricInvariant2_eq_zero_iff_exists_smul_one hσ

/-- Orthogonal frame-indifference of `vonMisesStress` on symmetric tensors. -/
theorem vonMisesStress_conj_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm) :
    vonMisesStress (Q * σ * Qᵀ) = vonMisesStress σ := by
  rw [vonMisesStress_eq_sqrt_three_mul_deviatoricInvariant2 (Elasticity.isSymm_conj_orthogonal hσ),
    vonMisesStress_eq_sqrt_three_mul_deviatoricInvariant2 hσ,
    Elasticity.deviatoricInvariant2_conj_orthogonal hQ]

/-- von Mises yield function $\Phi(\sigma, \sigma_y) = \sigma_{\mathrm{VMS}}(\sigma) - \sigma_y$.
-/
def vonMisesYield (σ : Matrix (Fin 3) (Fin 3) ℝ) (σy : ℝ) : ℝ := vonMisesStress σ - σy

theorem vonMisesYield_def (σ : Matrix (Fin 3) (Fin 3) ℝ) (σy : ℝ) :
    vonMisesYield σ σy = vonMisesStress σ - σy := rfl

/-- Agreement of `vonMisesYield` with `Elasticity.j2YieldFunction` on symmetric tensors. -/
theorem vonMisesYield_eq_j2YieldFunction {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm) (σy : ℝ) :
    vonMisesYield σ σy = Elasticity.j2YieldFunction σ σy := by
  rw [vonMisesYield_def, Elasticity.j2YieldFunction_def,
    vonMisesStress_eq_sqrt_three_mul_deviatoricInvariant2 hσ]

/-- Hydrostatic pressure invariance of `vonMisesYield`. -/
theorem vonMisesYield_add_smul_one (σ : Matrix (Fin 3) (Fin 3) ℝ) (p σy : ℝ) :
    vonMisesYield (σ + p • (1 : Matrix (Fin 3) (Fin 3) ℝ)) σy = vonMisesYield σ σy := by
  rw [vonMisesYield_def, vonMisesStress_add_smul_one, ← vonMisesYield_def]

/-- Orthogonal frame-indifference of `vonMisesYield` on symmetric tensors. -/
theorem vonMisesYield_conj_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) {σ : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σ.IsSymm) (σy : ℝ) :
    vonMisesYield (Q * σ * Qᵀ) σy = vonMisesYield σ σy := by
  rw [vonMisesYield_def, vonMisesStress_conj_orthogonal hQ hσ, ← vonMisesYield_def]

/-- Convexity of `vonMisesYield` on the cone of symmetric `3 × 3` matrices. -/
theorem convexOn_vonMisesYield (σy : ℝ) :
    ConvexOn ℝ {σ : Matrix (Fin 3) (Fin 3) ℝ | σ.IsSymm} (fun σ ↦ vonMisesYield σ σy) := by
  have hJ := Elasticity.convexOn_j2YieldFunction (ι := Fin 3) σy
  refine ⟨hJ.1, fun σ₁ h₁ σ₂ h₂ a b ha hb hab ↦ ?_⟩
  have hsym : (a • σ₁ + b • σ₂).IsSymm := hJ.1 h₁ h₂ ha hb hab
  dsimp only
  rw [vonMisesYield_eq_j2YieldFunction hsym, vonMisesYield_eq_j2YieldFunction h₁,
    vonMisesYield_eq_j2YieldFunction h₂]
  exact hJ.2 h₁ h₂ ha hb hab

/-- Elastic admissibility predicate $\Phi(\sigma, \sigma_y) \le 0$. -/
def IsElasticAdmissible (σ : Matrix (Fin 3) (Fin 3) ℝ) (σy : ℝ) : Prop :=
  vonMisesYield σ σy ≤ 0

@[simp, grind =] theorem isElasticAdmissible_iff (σ : Matrix (Fin 3) (Fin 3) ℝ) (σy : ℝ) :
    IsElasticAdmissible σ σy ↔ vonMisesYield σ σy ≤ 0 := Iff.rfl

/-- Elastic admissibility iff $\sigma_{\mathrm{VMS}}(\sigma) \le \sigma_y$. -/
theorem isElasticAdmissible_iff_vonMisesStress_le (σ : Matrix (Fin 3) (Fin 3) ℝ) (σy : ℝ) :
    IsElasticAdmissible σ σy ↔ vonMisesStress σ ≤ σy := by
  rw [isElasticAdmissible_iff, vonMisesYield_def, sub_nonpos]

/-- Plastic yielding predicate $\Phi(\sigma, \sigma_y) > 0$. -/
def IsPlasticYielding (σ : Matrix (Fin 3) (Fin 3) ℝ) (σy : ℝ) : Prop :=
  0 < vonMisesYield σ σy

@[simp, grind =] theorem isPlasticYielding_iff (σ : Matrix (Fin 3) (Fin 3) ℝ) (σy : ℝ) :
    IsPlasticYielding σ σy ↔ 0 < vonMisesYield σ σy := Iff.rfl

/-- Plastic yielding iff $\sigma_y < \sigma_{\mathrm{VMS}}(\sigma)$. -/
theorem isPlasticYielding_iff_lt_vonMisesStress (σ : Matrix (Fin 3) (Fin 3) ℝ) (σy : ℝ) :
    IsPlasticYielding σ σy ↔ σy < vonMisesStress σ := by
  rw [isPlasticYielding_iff, vonMisesYield_def, sub_pos]

/-- Dichotomy between elastic admissibility and plastic yielding. -/
theorem elasticAdmissible_or_plasticYielding (σ : Matrix (Fin 3) (Fin 3) ℝ) (σy : ℝ) :
    IsElasticAdmissible σ σy ∨ IsPlasticYielding σ σy := le_or_gt (vonMisesYield σ σy) 0

/-- Negation of plastic yielding is equivalent to elastic admissibility. -/
theorem not_plasticYielding_iff_elasticAdmissible
    (σ : Matrix (Fin 3) (Fin 3) ℝ) (σy : ℝ) :
    ¬ IsPlasticYielding σ σy ↔ IsElasticAdmissible σ σy := not_lt

/-- Negation of elastic admissibility is equivalent to plastic yielding. -/
theorem not_elasticAdmissible_iff_plasticYielding
    (σ : Matrix (Fin 3) (Fin 3) ℝ) (σy : ℝ) :
    ¬ IsElasticAdmissible σ σy ↔ IsPlasticYielding σ σy := not_le

end VonMisesCriterion

/-! ### 5. Steel Benchmark Material Parameters and Planar Regime Witnesses -/

section SteelBenchmark

/-- Benchmark steel Young's modulus $E = 210\text{ GPa}$. -/
def benchmarkYoungModulus : ℝ := 210

/-- Benchmark steel Poisson's ratio $\nu = 0.3$. -/
def benchmarkPoissonRatio : ℝ := 3 / 10

/-- Benchmark steel initial yield stress $\sigma_y = 0.24\text{ GPa}$. -/
def benchmarkYieldStress : ℝ := 24 / 100

/-- Benchmark steel Lamé shear modulus $\mu = E / (2 (1 + \nu))$. -/
def benchmarkShearModulus : ℝ :=
  Elasticity.shearModulus benchmarkYoungModulus benchmarkPoissonRatio

/-- Benchmark steel Lamé first parameter $\lambda = E \nu / ((1 + \nu) (1 - 2 \nu))$. -/
def benchmarkLameFirst : ℝ :=
  Elasticity.lameFirstParam benchmarkYoungModulus benchmarkPoissonRatio

/-- Benchmark steel bulk modulus $K = \lambda + \frac{2}{3}\mu$. -/
def benchmarkBulkModulus : ℝ := bulkModulus benchmarkLameFirst benchmarkShearModulus

/-- Exact rational value of the benchmark steel shear modulus $\mu$. -/
theorem benchmarkShearModulus_eq : benchmarkShearModulus = 1050 / 13 := by
  rw [benchmarkShearModulus, Elasticity.shearModulus_def, benchmarkYoungModulus,
    benchmarkPoissonRatio]; norm_num

/-- Exact rational value of the benchmark steel Lamé first parameter $\lambda$. -/
theorem benchmarkLameFirst_eq : benchmarkLameFirst = 1575 / 13 := by
  rw [benchmarkLameFirst, Elasticity.lameFirstParam_def, benchmarkYoungModulus,
    benchmarkPoissonRatio]; norm_num

/-- Exact rational value of the benchmark steel bulk modulus $K$. -/
theorem benchmarkBulkModulus_eq : benchmarkBulkModulus = 175 := by
  rw [benchmarkBulkModulus, bulkModulus_def, benchmarkLameFirst_eq, benchmarkShearModulus_eq]
  norm_num

/-- Positivity of the benchmark steel Young's modulus. -/
theorem benchmarkYoungModulus_pos : 0 < benchmarkYoungModulus := by
  rw [benchmarkYoungModulus]; norm_num

/-- Positivity of the benchmark steel initial yield stress. -/
theorem benchmarkYieldStress_pos : 0 < benchmarkYieldStress := by
  rw [benchmarkYieldStress]; norm_num

/-- Positivity of the benchmark steel shear modulus. -/
theorem benchmarkShearModulus_pos : 0 < benchmarkShearModulus := by
  rw [benchmarkShearModulus_eq]; norm_num

/-- Positivity of the benchmark steel Lamé first parameter. -/
theorem benchmarkLameFirst_pos : 0 < benchmarkLameFirst := by
  rw [benchmarkLameFirst_eq]; norm_num

/-- Positivity of the benchmark steel bulk modulus. -/
theorem benchmarkBulkModulus_pos : 0 < benchmarkBulkModulus := by
  rw [benchmarkBulkModulus_eq]; norm_num

private lemma vonMisesStress_planeStrain_pureShear (lam μ c : ℝ) :
    vonMisesStress (planeStrainStress3D lam μ (Matrix.diagonal ![c, -c])) =
      Real.sqrt (12 * (μ * c) ^ 2) := by
  have h00 : planeStrainStress3D lam μ (Matrix.diagonal ![c, -c]) 0 0 = 2 * μ * c := by
    rw [planeStrainStress3D_00]; simp [Matrix.diagonal]; ring
  have h11 : planeStrainStress3D lam μ (Matrix.diagonal ![c, -c]) 1 1 = -(2 * μ * c) := by
    rw [planeStrainStress3D_11]; simp [Matrix.diagonal]; ring
  have h22 : planeStrainStress3D lam μ (Matrix.diagonal ![c, -c]) 2 2 = 0 := by
    rw [planeStrainStress3D_22, Matrix.trace, Fin.sum_univ_two]; simp [Matrix.diagonal]
  have h01 : planeStrainStress3D lam μ (Matrix.diagonal ![c, -c]) 0 1 = 0 := by
    rw [planeStrainStress3D_01]; simp [Matrix.diagonal]
  rw [vonMisesStress_def, h00, h11, h22, h01, planeStrainStress3D_12, planeStrainStress3D_02]
  congr 1; ring

/-- Concrete non-vacuity witness in the strictly elastic steel benchmark regime:
$u(x, y) = 10^{-4}(x, -y)$ is $C^2$, solves the stationary Navier–Cauchy equation everywhere, and
satisfies $\Phi < 0$. -/
theorem exists_benchmark_elastic_solution :
    ∃ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 2 u ∧
      (∀ x, navierCauchyOp benchmarkLameFirst benchmarkShearModulus u x = 0) ∧
      (∀ x,
        vonMisesYield
            (planeStrainStress3D benchmarkLameFirst benchmarkShearModulus (symmGrad u x))
            benchmarkYieldStress < 0 ∧
          IsElasticAdmissible
            (planeStrainStress3D benchmarkLameFirst benchmarkShearModulus (symmGrad u x))
            benchmarkYieldStress) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 10000, -(1 / 10000)]
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A.toEuclideanLin x
  refine ⟨u, (A.toEuclideanLin.toContinuousLinearMap.contDiff).of_le le_top,
    fun x ↦ navierCauchyOp_toEuclideanLin _ _ A x, fun x ↦ ?_⟩
  have hsymm : symmGrad u x = A := by
    rw [symmGrad_toEuclideanLin,
      Matrix.infinitesimalStrain_eq_self_of_isSymm (Matrix.isSymm_diagonal _)]
  have hlt :
      vonMisesYield
          (planeStrainStress3D benchmarkLameFirst benchmarkShearModulus (symmGrad u x))
          benchmarkYieldStress < 0 := by
    rw [hsymm, vonMisesYield_def, vonMisesStress_planeStrain_pureShear, sub_lt_zero,
      benchmarkShearModulus_eq, benchmarkYieldStress, Real.sqrt_lt' (by norm_num)]
    norm_num
  exact ⟨hlt, hlt.le⟩

/-- Concrete non-vacuity witness in the plastic yielding steel benchmark regime:
$u(x, y) = 2 \cdot 10^{-3}(x, -y)$ is $C^2$ and solves the elastic Navier–Cauchy predictor while
strictly violating the von Mises yield criterion ($\Phi > 0$). -/
theorem exists_benchmark_plastic_yielding_trial :
    ∃ u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ 2 u ∧
      (∀ x, navierCauchyOp benchmarkLameFirst benchmarkShearModulus u x = 0) ∧
      (∀ x,
        0 < vonMisesYield
            (planeStrainStress3D benchmarkLameFirst benchmarkShearModulus (symmGrad u x))
            benchmarkYieldStress ∧
          IsPlasticYielding
            (planeStrainStress3D benchmarkLameFirst benchmarkShearModulus (symmGrad u x))
            benchmarkYieldStress) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 500, -(1 / 500)]
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ A.toEuclideanLin x
  refine ⟨u, (A.toEuclideanLin.toContinuousLinearMap.contDiff).of_le le_top,
    fun x ↦ navierCauchyOp_toEuclideanLin _ _ A x, fun x ↦ ?_⟩
  have hsymm : symmGrad u x = A := by
    rw [symmGrad_toEuclideanLin,
      Matrix.infinitesimalStrain_eq_self_of_isSymm (Matrix.isSymm_diagonal _)]
  have hgt :
      0 < vonMisesYield
          (planeStrainStress3D benchmarkLameFirst benchmarkShearModulus (symmGrad u x))
          benchmarkYieldStress := by
    rw [hsymm, vonMisesYield_def, vonMisesStress_planeStrain_pureShear, sub_pos,
      benchmarkShearModulus_eq, benchmarkYieldStress, Real.lt_sqrt (by norm_num)]
    norm_num
  exact ⟨hgt, hgt⟩

end SteelBenchmark

end Papers.arxiv_2405_04970

end
