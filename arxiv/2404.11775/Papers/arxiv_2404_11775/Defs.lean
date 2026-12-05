module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, Cory D. Hauck, Jingwei Hu,
   Jeffrey R. Haack, "A Nonlinear, Conservative, Entropic Fokker-Planck Model for Multi-Species
   Collisions", arXiv:2404.11775 (v1), https://arxiv.org/abs/2404.11775. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Calculus.Gradient

/-!
# Multi-Species Space-Homogeneous Lenard-Bernstein (M-LB) Model: Definitions and Core Operators

Core definitions, Maxwellian moment identities, Fokker-Planck collision operators, symmetry and
parameter relations, equilibrium moments, and Boltzmann entropy functionals for the multi-species
space-homogeneous Lenard-Bernstein / Dougherty collision model on `EuclideanSpace ℝ (Fin d)`
(`arXiv:2404.11775v1`, Sections 2–4).

## Main declarations

* `Papers.arxiv_2404_11775.Vel`, `Papers.arxiv_2404_11775.numberDensity`,
  `Papers.arxiv_2404_11775.massDensity`, `Papers.arxiv_2404_11775.bulkVelocity`,
  `Papers.arxiv_2404_11775.temperature`, `Papers.arxiv_2404_11775.kineticEnergyDensity`, and
  `Papers.arxiv_2404_11775.kineticEnergyDensity_eq`: velocity space, species moments, and energy
  decomposition `E_i = (1 / 2) * ρ_i * ‖u_i‖^2 + (d / 2) * n_i * T_i`.
* `Papers.arxiv_2404_11775.maxwellian`,
  `Papers.arxiv_2404_11775.maxwellian_eq_mul_multivariateGaussianPDFReal`,
  `Papers.arxiv_2404_11775.integrable_maxwellian`, `Papers.arxiv_2404_11775.moments_maxwellian`,
  `Papers.arxiv_2404_11775.integral_maxwellian`,
  `Papers.arxiv_2404_11775.integral_maxwellian_smul_id`,
  `Papers.arxiv_2404_11775.integral_norm_sub_sq_mul_maxwellian`,
  `Papers.arxiv_2404_11775.integral_norm_sq_mul_maxwellian`,
  `Papers.arxiv_2404_11775.gradient_log_maxwellian`, and
  `Papers.arxiv_2404_11775.laplacian_log_maxwellian`: isotropic Maxwellians and exact moments.
* `Papers.arxiv_2404_11775.vecDivergence`, `Papers.arxiv_2404_11775.linearFokkerPlanckOp`,
  `Papers.arxiv_2404_11775.pairwiseCollisionOp`, `Papers.arxiv_2404_11775.mixtureBulkVelocity`,
  `Papers.arxiv_2404_11775.mixtureTemperature`, `Papers.arxiv_2404_11775.mixtureTheta`,
  `Papers.arxiv_2404_11775.mixtureMaxwellian`, and `Papers.arxiv_2404_11775.IsMLBSolution`:
  Fokker-Planck collision operators, mixture Maxwellians, and the M-LB evolution system.
* `Papers.arxiv_2404_11775.deltaParam`, `Papers.arxiv_2404_11775.IsModelSymmetric`,
  `Papers.arxiv_2404_11775.IsPhysicallyAdmissibleParams`,
  `Papers.arxiv_2404_11775.equilibriumVelocity`,
  `Papers.arxiv_2404_11775.equilibriumTemperature`, `Papers.arxiv_2404_11775.speciesEntropy`,
  and `Papers.arxiv_2404_11775.totalEntropy`: symmetries, parameter bounds, equilibria, entropy.

## Source correspondence

* `main.tex` (`arXiv:2404.11775v1`):
  Section 2, Eq. (1), Section 3, Section 4, and `\label{eq:Hdefn}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2404_11775

open InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Real
open scoped ContDiff Gradient RealInnerProductSpace

/-- Velocity space $\mathbb{R}^d$ equipped with the standard Euclidean inner product. -/
abbrev Vel (d : ℕ) := EuclideanSpace ℝ (Fin d)

private lemma integral_norm_sub_sq_mul_eq {d : ℕ} {f : Vel d → ℝ} (u : Vel d)
    (hf : Integrable f) (hfv : Integrable (fun v ↦ f v • v))
    (hfv2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) :
    ∫ v, ‖v - u‖ ^ 2 * f v =
      (∫ v, ‖v‖ ^ 2 * f v) - 2 * ⟪u, ∫ v, f v • v⟫ + ‖u‖ ^ 2 * ∫ v, f v := by
  have hinner : Integrable (fun v ↦ ⟪f v • v, u⟫) := hfv.inner_const u
  have h1 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v - 2 * ⟪f v • v, u⟫) :=
    hfv2.sub (hinner.const_mul 2)
  have hsq : (fun v : Vel d ↦ ‖v - u‖ ^ 2 * f v) =
      fun v ↦ (‖v‖ ^ 2 * f v - 2 * ⟪f v • v, u⟫) + ‖u‖ ^ 2 * f v := by
    ext v; rw [norm_sub_sq_real, real_inner_smul_left]; ring
  have hint : ∫ v, ⟪f v • v, u⟫ = ⟪u, ∫ v, f v • v⟫ := by
    rw [show (fun v ↦ ⟪f v • v, u⟫) = fun v ↦ ⟪u, f v • v⟫ from funext fun _ ↦ real_inner_comm _ _,
      integral_inner hfv u]
  rw [hsq, integral_add h1 (hf.const_mul (‖u‖ ^ 2)), integral_sub hfv2 (hinner.const_mul 2),
    integral_const_mul, integral_const_mul, hint]

/-! ### 1. Macroscopic Species Moments -/

section Moments
variable {d : ℕ}

/-- Species number density $n = \int_{\mathbb{R}^d} f(\mathbf{v})\,d\mathbf{v}$. -/
def numberDensity (f : Vel d → ℝ) : ℝ := ∫ v, f v
theorem numberDensity_def (f : Vel d → ℝ) : numberDensity f = ∫ v, f v := rfl

/-- Species mass density $\rho = m n = m \int_{\mathbb{R}^d} f(\mathbf{v})\,d\mathbf{v}$. -/
def massDensity (m : ℝ) (f : Vel d → ℝ) : ℝ := m * numberDensity f
theorem massDensity_def (m : ℝ) (f : Vel d → ℝ) : massDensity m f = m * numberDensity f := rfl

/-- Species bulk velocity
$\mathbf{u} = \rho^{-1} \int_{\mathbb{R}^d} m f(\mathbf{v})\mathbf{v}\,d\mathbf{v}$. -/
def bulkVelocity (m : ℝ) (f : Vel d → ℝ) : Vel d := (massDensity m f)⁻¹ • ∫ v, (m * f v) • v
theorem bulkVelocity_def (m : ℝ) (f : Vel d → ℝ) :
    bulkVelocity m f = (massDensity m f)⁻¹ • ∫ v, (m * f v) • v := rfl

/-- For nonzero species mass `m ≠ 0`, `bulkVelocity m f` simplifies to `n⁻¹ • ∫ v, f v • v`. -/
theorem bulkVelocity_eq_inv_numberDensity_smul {m : ℝ} (hm : m ≠ 0) (f : Vel d → ℝ) :
    bulkVelocity m f = (numberDensity f)⁻¹ • ∫ v, f v • v := by
  rw [bulkVelocity_def, massDensity_def, show (fun v : Vel d ↦ (m * f v) • v) =
    fun v ↦ m • (f v • v) from funext fun _ ↦ mul_smul _ _ _, integral_smul, smul_smul]
  congr 1; field_simp [hm]

/-- Species temperature
$T = \frac{m}{n d} \int_{\mathbb{R}^d} \|\mathbf{v} - \mathbf{u}\|^2 f(\mathbf{v})\,d\mathbf{v}$. -/
def temperature (d : ℕ) (m : ℝ) (f : Vel d → ℝ) : ℝ :=
  (m / (numberDensity f * (d : ℝ))) * ∫ v, ‖v - bulkVelocity m f‖ ^ 2 * f v
theorem temperature_def (d : ℕ) (m : ℝ) (f : Vel d → ℝ) :
    temperature d m f =
      (m / (numberDensity f * (d : ℝ))) * ∫ v, ‖v - bulkVelocity m f‖ ^ 2 * f v := rfl

/-- Species kinetic energy density
$E = \frac{1}{2} \int_{\mathbb{R}^d} m \|\mathbf{v}\|^2 f(\mathbf{v})\,d\mathbf{v}$. -/
def kineticEnergyDensity (m : ℝ) (f : Vel d → ℝ) : ℝ := (1 / 2 : ℝ) * ∫ v, m * ‖v‖ ^ 2 * f v
theorem kineticEnergyDensity_def (m : ℝ) (f : Vel d → ℝ) :
    kineticEnergyDensity m f = (1 / 2 : ℝ) * ∫ v, m * ‖v‖ ^ 2 * f v := rfl

/-- Decomposition of the species energy density into bulk kinetic energy plus thermal energy:
$E = \frac{1}{2}\rho\|\mathbf{u}\|^2 + \frac{d}{2} n T$. -/
theorem kineticEnergyDensity_eq {m : ℝ} (hm : m ≠ 0) (hd : d ≠ 0) {f : Vel d → ℝ}
    (hf : Integrable f) (hfv : Integrable (fun v ↦ f v • v))
    (hfv2 : Integrable (fun v ↦ ‖v‖ ^ 2 * f v)) (hn : numberDensity f ≠ 0) :
    kineticEnergyDensity m f =
      (1 / 2 : ℝ) * massDensity m f * ‖bulkVelocity m f‖ ^ 2 +
        ((d : ℝ) / 2) * numberDensity f * temperature d m f := by
  have hu : ∫ v, f v • v = numberDensity f • bulkVelocity m f := by
    rw [bulkVelocity_eq_inv_numberDensity_smul hm f, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hsub := integral_norm_sub_sq_mul_eq (bulkVelocity m f) hf hfv hfv2
  rw [hu, real_inner_smul_right, real_inner_self_eq_norm_sq,
    show (∫ v, f v) = numberDensity f from rfl] at hsub
  have hm_int : ∫ v, m * ‖v‖ ^ 2 * f v = m * ∫ v, ‖v‖ ^ 2 * f v := by
    rw [show (fun v : Vel d ↦ m * ‖v‖ ^ 2 * f v) = fun v ↦ m * (‖v‖ ^ 2 * f v) from
      funext fun _ ↦ mul_assoc _ _ _, integral_const_mul]
  rw [kineticEnergyDensity_def, massDensity_def, temperature_def, hm_int, hsub]
  have hd_real : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  field_simp [hm, hn, hd_real]; ring

end Moments

/-! ### 2. Maxwellian Distribution and Exact Moments -/

section Maxwellian
variable {d : ℕ}

/-- Isotropic $d$-dimensional Maxwellian distribution
$M_{n, \mathbf{u}, \theta}(\mathbf{v}) = \frac{n}{(2\pi\theta)^{d/2}}
\exp\left(-\frac{\|\mathbf{v} - \mathbf{u}\|^2}{2\theta}\right)$. -/
def maxwellian (n : ℝ) (u : Vel d) (θ : ℝ) (v : Vel d) : ℝ :=
  (n / (2 * π * θ) ^ ((d : ℝ) / 2)) * exp (-‖v - u‖ ^ 2 / (2 * θ))
theorem maxwellian_def (n : ℝ) (u : Vel d) (θ : ℝ) :
    maxwellian n u θ = fun v ↦
      (n / (2 * π * θ) ^ ((d : ℝ) / 2)) * exp (-‖v - u‖ ^ 2 / (2 * θ)) := rfl

/-- Positivity of `maxwellian n u θ v` when `0 < n` and `0 < θ`. -/
theorem maxwellian_pos {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (u v : Vel d) :
    0 < maxwellian n u θ v := by rw [maxwellian]; positivity

/-- Every Maxwellian `maxwellian n u θ` is smooth (`C^∞`) in velocity. -/
theorem maxwellian_contDiff {n θ : ℝ} (u : Vel d) : ContDiff ℝ ∞ (maxwellian n u θ) := by
  rw [maxwellian_def]
  exact contDiff_const.mul (Real.contDiff_exp.comp
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).neg.div_const (2 * θ)))

/-- Bridge between `maxwellian n u θ` and `TauCeti.Probability.multivariateGaussianPDFReal`
with mean `u` and isotropic covariance `θ • 1`. -/
theorem maxwellian_eq_mul_multivariateGaussianPDFReal {n θ : ℝ} (hθ : 0 < θ) (u v : Vel d) :
    maxwellian n u θ v = n * TauCeti.Probability.multivariateGaussianPDFReal
      u (θ • (1 : Matrix (Fin d) (Fin d) ℝ)) v := by
  set S : Matrix (Fin d) (Fin d) ℝ := θ • 1
  have hSinv : S⁻¹ = θ⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hθ.ne', one_smul]
  have hquad : -⟪v - u, S⁻¹.toEuclideanLin (v - u)⟫ / 2 = -‖v - u‖ ^ 2 / (2 * θ) := by
    have hlin : S⁻¹.toEuclideanLin (v - u) = θ⁻¹ • (v - u) := by
      ext i; simp [hSinv, Matrix.toEuclideanLin]
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hθ.ne']
  have hrpow1 : S.det ^ (-(1 : ℝ) / 2) = θ ^ (-(d : ℝ) / 2) := by
    rw [show S.det = θ ^ d by simp [S], ← Real.rpow_natCast θ d, ← Real.rpow_mul hθ.le]
    congr 1; ring
  rw [maxwellian, congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def u S) v,
    Fintype.card_fin, hrpow1, hquad, Real.mul_rpow (by positivity) hθ.le,
    show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (by positivity), Real.rpow_neg hθ.le]
  ring

private lemma integrable_pdf_smul_iff {θ : ℝ} (hθ : 0 < θ) (u : Vel d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : Vel d → E} :
    Integrable g (multivariateGaussian u (θ • (1 : Matrix (Fin d) (Fin d) ℝ))) ↔
    Integrable (fun v ↦ TauCeti.Probability.multivariateGaussianPDFReal
      u (θ • (1 : Matrix (Fin d) (Fin d) ℝ)) v • g v) := by
  set S : Matrix (Fin d) (Fin d) ℝ := θ • 1
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hθ) u,
    integrable_withDensity_iff_integrable_smul'
      (TauCeti.Probability.measurable_multivariateGaussianPDF u S)
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDF_lt_top u S))]
  simp only [TauCeti.Probability.toReal_multivariateGaussianPDF]

private lemma integral_maxwellian_smul_eq (n : ℝ) (u : Vel d) {θ : ℝ} (hθ : 0 < θ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Vel d → E) :
    ∫ v, maxwellian n u θ v • g v =
      n • ∫ v, g v ∂(multivariateGaussian u (θ • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  set S : Matrix (Fin d) (Fin d) ℝ := θ • 1
  rw [show (fun v ↦ maxwellian n u θ v • g v) =
      fun v ↦ n • (TauCeti.Probability.multivariateGaussianPDFReal u S v • g v) from
      funext fun v ↦ by rw [maxwellian_eq_mul_multivariateGaussianPDFReal hθ u v, mul_smul],
    integral_smul,
    TauCeti.Probability.multivariateGaussian_eq_withDensity (Matrix.PosDef.one.smul hθ) u,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF u S)
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDF_lt_top u S))]
  simp only [TauCeti.Probability.toReal_multivariateGaussianPDF]

private lemma integrable_coord_sq_gaussian (u : Vel d) (S : Matrix (Fin d) (Fin d) ℝ) (k : Fin d) :
    Integrable (fun v : Vel d ↦ (v k - u k) ^ 2) (multivariateGaussian u S) := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp'
    (IsGaussian.memLp_two_id (μ := multivariateGaussian u S))
  exact (h.sub (memLp_const (u k))).integrable_sq

/-- A Maxwellian `maxwellian n u θ` with `0 < θ` is integrable over velocity space. -/
theorem integrable_maxwellian (n : ℝ) (u : Vel d) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (maxwellian n u θ) := by
  have hpdf : Integrable (TauCeti.Probability.multivariateGaussianPDFReal
      u (θ • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    simpa [smul_eq_mul] using (integrable_pdf_smul_iff hθ u).mp (integrable_const (1 : ℝ))
  rw [show maxwellian n u θ = fun v ↦ n * TauCeti.Probability.multivariateGaussianPDFReal
    u (θ • 1) v from funext (maxwellian_eq_mul_multivariateGaussianPDFReal hθ u)]
  exact hpdf.const_mul n

/-- The first-moment integrand `v ↦ maxwellian n u θ v • v` is integrable when `0 < θ`. -/
theorem integrable_maxwellian_smul_id (n : ℝ) (u : Vel d) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun v ↦ maxwellian n u θ v • v) := by
  refine (((integrable_pdf_smul_iff hθ u).mp
    (IsGaussian.integrable_id (μ := multivariateGaussian u (θ • 1)))).smul n).congr
      (ae_of_all _ fun v ↦ ?_)
  simp [maxwellian_eq_mul_multivariateGaussianPDFReal hθ u v, mul_smul]

/-- The centered second-moment integrand `v ↦ ‖v - u‖ ^ 2 * maxwellian n u θ v` is integrable
when `0 < θ`. -/
theorem integrable_norm_sub_sq_mul_maxwellian (n : ℝ) (u : Vel d) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun v ↦ ‖v - u‖ ^ 2 * maxwellian n u θ v) := by
  set S : Matrix (Fin d) (Fin d) ℝ := θ • 1
  have hgauss : Integrable (fun v : Vel d ↦ ‖v - u‖ ^ 2) (multivariateGaussian u S) := by
    rw [show (fun v : Vel d ↦ ‖v - u‖ ^ 2) = fun v ↦ ∑ k : Fin d, (v k - u k) ^ 2 from
      funext fun v ↦ by simp [EuclideanSpace.real_norm_sq_eq]]
    exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ integrable_coord_sq_gaussian u S k
  refine (((integrable_pdf_smul_iff hθ u).mp hgauss).const_mul n).congr (ae_of_all _ fun v ↦ ?_)
  dsimp only; rw [maxwellian_eq_mul_multivariateGaussianPDFReal hθ u v, smul_eq_mul]; ring

/-- The second-moment integrand `v ↦ ‖v‖ ^ 2 * maxwellian n u θ v` is integrable when `0 < θ`. -/
theorem integrable_norm_sq_mul_maxwellian (n : ℝ) (u : Vel d) {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun v ↦ ‖v‖ ^ 2 * maxwellian n u θ v) := by
  have hinner : Integrable (fun v ↦ ⟪maxwellian n u θ v • v, u⟫) :=
    (integrable_maxwellian_smul_id n u hθ).inner_const u
  rw [show (fun v : Vel d ↦ ‖v‖ ^ 2 * maxwellian n u θ v) =
    fun v ↦ (‖v - u‖ ^ 2 * maxwellian n u θ v + 2 * ⟪maxwellian n u θ v • v, u⟫) -
      ‖u‖ ^ 2 * maxwellian n u θ v from
        funext fun v ↦ by rw [norm_sub_sq_real, real_inner_smul_left]; ring]
  exact ((integrable_norm_sub_sq_mul_maxwellian n u hθ).add (hinner.const_mul 2)).sub
    ((integrable_maxwellian n u hθ).const_mul _)

/-- Zeroth moment (number density) of `maxwellian n u θ` is `n` (`0 < θ`). -/
theorem integral_maxwellian (n : ℝ) (u : Vel d) {θ : ℝ} (hθ : 0 < θ) :
    ∫ v, maxwellian n u θ v = n := by
  simpa [smul_eq_mul, measureReal_def] using integral_maxwellian_smul_eq n u hθ (fun _ ↦ (1 : ℝ))

/-- First moment of `maxwellian n u θ` is `n • u` (`0 < θ`). -/
theorem integral_maxwellian_smul_id (n : ℝ) (u : Vel d) {θ : ℝ} (hθ : 0 < θ) :
    ∫ v, maxwellian n u θ v • v = n • u := by
  rw [integral_maxwellian_smul_eq n u hθ (fun v ↦ v), integral_id_multivariateGaussian]

/-- Centered second moment of `maxwellian n u θ` is `d * n * θ` (`0 < θ`). -/
theorem integral_norm_sub_sq_mul_maxwellian (n : ℝ) (u : Vel d) {θ : ℝ} (hθ : 0 < θ) :
    ∫ v, ‖v - u‖ ^ 2 * maxwellian n u θ v = (d : ℝ) * n * θ := by
  set S : Matrix (Fin d) (Fin d) ℝ := θ • 1
  have hcoord_var : ∀ k : Fin d, ∫ v, (v k - u k) ^ 2 ∂multivariateGaussian u S = θ := fun k ↦ by
    have hvar :=
      variance_eval_multivariateGaussian (μ := u) (Matrix.PosDef.one.smul hθ).posSemidef k
    rw [variance_eq_integral (by fun_prop),
      TauCeti.Probability.integral_eval_multivariateGaussian u S k] at hvar
    simpa [S] using hvar
  have hsum : ∫ v, ‖v - u‖ ^ 2 ∂multivariateGaussian u S = (d : ℝ) * θ := by
    rw [show (fun v : Vel d ↦ ‖v - u‖ ^ 2) = fun v ↦ ∑ k : Fin d, (v k - u k) ^ 2 from
        funext fun v ↦ by simp [EuclideanSpace.real_norm_sq_eq],
      MeasureTheory.integral_finsetSum _ fun k _ ↦ integrable_coord_sq_gaussian u S k]
    simp [hcoord_var]
  rw [show (fun v : Vel d ↦ ‖v - u‖ ^ 2 * maxwellian n u θ v) =
      fun v ↦ maxwellian n u θ v • ‖v - u‖ ^ 2 from funext fun _ ↦ mul_comm _ _,
    integral_maxwellian_smul_eq n u hθ, hsum, smul_eq_mul]; ring

/-- Second moment of `maxwellian n u θ` is `n * ‖u‖^2 + d * n * θ` (`0 < θ`). -/
theorem integral_norm_sq_mul_maxwellian (n : ℝ) (u : Vel d) {θ : ℝ} (hθ : 0 < θ) :
    ∫ v, ‖v‖ ^ 2 * maxwellian n u θ v = n * ‖u‖ ^ 2 + (d : ℝ) * n * θ := by
  have h := integral_norm_sub_sq_mul_eq u (integrable_maxwellian n u hθ)
    (integrable_maxwellian_smul_id n u hθ) (integrable_norm_sq_mul_maxwellian n u hθ)
  rw [integral_norm_sub_sq_mul_maxwellian n u hθ, integral_maxwellian_smul_id n u hθ,
    integral_maxwellian n u hθ, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  linarith

/-- Gradient of `log ∘ maxwellian n u θ` equals `-θ⁻¹ • (w - u)` (`0 < n`, `0 < θ`). -/
theorem gradient_log_maxwellian {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (u w : Vel d) :
    ∇ (fun z ↦ Real.log (maxwellian n u θ z)) w = (-θ⁻¹) • (w - u) := by
  let c := Real.log (n / (2 * π * θ) ^ ((d : ℝ) / 2))
  have hlog : (fun z : Vel d ↦ Real.log (maxwellian n u θ z)) =
      (fun _ : Vel d ↦ c) + ((-1 / (2 * θ)) • fun z : Vel d ↦ ‖z - u‖ ^ 2) := by
    ext z; simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [maxwellian, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
  have hdiff : DifferentiableAt ℝ ((-1 / (2 * θ)) • fun z : Vel d ↦ ‖z - u‖ ^ 2) w :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).differentiable one_ne_zero w).const_smul _
  rw [hlog, TauCeti.gradient_add (differentiableAt_const c) hdiff,
    show (fun _ : Vel d ↦ c) = Function.const (Vel d) c from rfl, gradient_const, zero_add,
    TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial, TauCeti.gradient_norm_sq_sub,
    smul_smul]
  congr 1; field_simp [hθ.ne']

/-- Velocity Laplacian of `log ∘ maxwellian n u θ` equals `-d / θ` (`0 < n`, `0 < θ`). -/
theorem laplacian_log_maxwellian {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (u v : Vel d) :
    Δ (fun w ↦ Real.log (maxwellian n u θ w)) v = -(d : ℝ) / θ := by
  have hlog : (fun w : Vel d ↦ Real.log (maxwellian n u θ w)) =
      (fun _ : Vel d ↦ Real.log (n / (2 * π * θ) ^ ((d : ℝ) / 2))) -
        fun w : Vel d ↦ (1 / (2 * θ)) • ‖w - u‖ ^ 2 := by
    ext w; simp only [Pi.sub_apply, smul_eq_mul]
    rw [maxwellian, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
  have hnorm_cd : ContDiff ℝ 2 (fun w : Vel d ↦ ‖w - u‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hnorm_lap : Δ (fun w : Vel d ↦ ‖w - u‖ ^ 2) v = 2 * (d : ℝ) := by
    rw [show (fun w : Vel d ↦ ‖w - u‖ ^ 2) = fun w ↦ (fun z : Vel d ↦ ‖z‖ ^ 2) (w + (-u)) from
        funext fun _ ↦ by simp [sub_eq_add_neg],
      congrFun (TauCeti.laplacian_comp_add_right (fun z : Vel d ↦ ‖z‖ ^ 2) (-u)) v,
      TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
  rw [hlog, ContDiffAt.laplacian_sub contDiff_const.contDiffAt
      (hnorm_cd.const_smul (1 / (2 * θ))).contDiffAt, InnerProductSpace.laplacian_const,
    Pi.zero_apply, zero_sub, show (fun w : Vel d ↦ (1 / (2 * θ)) • ‖w - u‖ ^ 2) =
      (1 / (2 * θ)) • fun w : Vel d ↦ ‖w - u‖ ^ 2 from rfl,
    InnerProductSpace.laplacian_smul _ hnorm_cd.contDiffAt, hnorm_lap]
  simp only [smul_eq_mul]; field_simp [hθ.ne']

/-- For `0 < n` and `0 < θ`, `maxwellian n u θ` has `numberDensity = n`, `bulkVelocity = u`
(`m ≠ 0`), `temperature = m * θ` (`d ≠ 0`), and kinetic energy density
`(1 / 2) * (m * n) * ‖u‖^2 + (d / 2) * n * (m * θ)`. -/
theorem moments_maxwellian {n m θ : ℝ} (hn : 0 < n) (hm : m ≠ 0) (hθ : 0 < θ)
    (hd : d ≠ 0) (u : Vel d) :
    numberDensity (maxwellian n u θ) = n ∧ bulkVelocity m (maxwellian n u θ) = u ∧
    temperature d m (maxwellian n u θ) = m * θ ∧
    kineticEnergyDensity m (maxwellian n u θ) =
      (1 / 2 : ℝ) * (m * n) * ‖u‖ ^ 2 + ((d : ℝ) / 2) * n * (m * θ) := by
  have h1 : numberDensity (maxwellian n u θ) = n := integral_maxwellian n u hθ
  have h2 : bulkVelocity m (maxwellian n u θ) = u := by
    rw [bulkVelocity_eq_inv_numberDensity_smul hm, h1, integral_maxwellian_smul_id n u hθ,
      smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  have h3 : temperature d m (maxwellian n u θ) = m * θ := by
    rw [temperature_def, h1, h2, integral_norm_sub_sq_mul_maxwellian n u hθ]
    have hd_real : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    field_simp [hn.ne', hd_real]
  have h4 : kineticEnergyDensity m (maxwellian n u θ) =
      (1 / 2 : ℝ) * (m * n) * ‖u‖ ^ 2 + ((d : ℝ) / 2) * n * (m * θ) := by
    rw [kineticEnergyDensity_eq hm hd (integrable_maxwellian n u hθ)
      (integrable_maxwellian_smul_id n u hθ) (integrable_norm_sq_mul_maxwellian n u hθ)
      (by rw [h1]; exact hn.ne'), massDensity_def, h1, h2, h3]
  exact ⟨h1, h2, h3, h4⟩

end Maxwellian

/-! ### 3. Fokker-Planck Collision Operators and Mixture Parameters -/

section Operators
variable {d N : ℕ}

/-- Velocity divergence
$\nabla_{\mathbf{v}} \cdot \mathbf{F}(\mathbf{v}) = \mathrm{tr}(D\mathbf{F}(\mathbf{v}))$. -/
def vecDivergence (F : Vel d → Vel d) (v : Vel d) : ℝ :=
  LinearMap.trace ℝ (Vel d) (fderiv ℝ F v).toLinearMap
theorem vecDivergence_def (F : Vel d → Vel d) (v : Vel d) :
    vecDivergence F v = LinearMap.trace ℝ (Vel d) (fderiv ℝ F v).toLinearMap := rfl

@[simp] theorem vecDivergence_zero (v : Vel d) : vecDivergence (0 : Vel d → Vel d) v = 0 := by
  simp [vecDivergence]

/-- Orthonormal-basis coordinate expansion of `vecDivergence`. -/
theorem vecDivergence_eq_sum (F : Vel d → Vel d) (v : Vel d) :
    vecDivergence F v =
      ∑ k : Fin d, ⟪EuclideanSpace.single k 1, fderiv ℝ F v (EuclideanSpace.single k 1)⟫ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [vecDivergence_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simpa [b, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_apply] using b.repr_apply_apply (fderiv ℝ F v (b k)) k

/-- Linearity of `vecDivergence` under addition of differentiable vector fields. -/
theorem vecDivergence_add {F G : Vel d → Vel d} {v : Vel d}
    (hF : DifferentiableAt ℝ F v) (hG : DifferentiableAt ℝ G v) :
    vecDivergence (fun w ↦ F w + G w) v = vecDivergence F v + vecDivergence G v := by
  rw [vecDivergence_eq_sum, vecDivergence_eq_sum, vecDivergence_eq_sum, fderiv_fun_add hF hG]
  simp [inner_add_right, Finset.sum_add_distrib]

/-- Linearity of `vecDivergence` under subtraction of differentiable vector fields. -/
theorem vecDivergence_sub {F G : Vel d → Vel d} {v : Vel d}
    (hF : DifferentiableAt ℝ F v) (hG : DifferentiableAt ℝ G v) :
    vecDivergence (fun w ↦ F w - G w) v = vecDivergence F v - vecDivergence G v := by
  rw [vecDivergence_eq_sum, vecDivergence_eq_sum, vecDivergence_eq_sum, fderiv_fun_sub hF hG]
  simp [inner_sub_right, Finset.sum_sub_distrib]

/-- Scalar-multiplication linearity of `vecDivergence` for a constant scalar `c : ℝ`. -/
theorem vecDivergence_const_smul (c : ℝ) (F : Vel d → Vel d) (v : Vel d) :
    vecDivergence (fun w ↦ c • F w) v = c * vecDivergence F v := by
  rw [vecDivergence_eq_sum, vecDivergence_eq_sum, show (fun w ↦ c • F w) = c • F from rfl,
    fderiv_const_smul_field, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Pi.smul_apply, _root_.smul_apply, real_inner_smul_right]

/-- Product rule `div(φ • F)(v) = φ(v) * div F(v) + ⟪∇φ(v), F(v)⟫`. -/
theorem vecDivergence_smul {φ : Vel d → ℝ} {F : Vel d → Vel d} {v : Vel d}
    (hφ : DifferentiableAt ℝ φ v) (hF : DifferentiableAt ℝ F v) :
    vecDivergence (fun w ↦ φ w • F w) v = φ v * vecDivergence F v + ⟪∇ φ v, F v⟫ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [vecDivergence_eq_sum, vecDivergence_eq_sum, fderiv_fun_smul hφ hF]
  simp_rw [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
    inner_add_right, real_inner_smul_right, Finset.sum_add_distrib]
  have h1 : ∑ k : Fin d,
      ⟪EuclideanSpace.single k 1, (φ v • fderiv ℝ F v) (EuclideanSpace.single k 1)⟫ =
      φ v * ∑ k : Fin d, ⟪EuclideanSpace.single k 1, fderiv ℝ F v (EuclideanSpace.single k 1)⟫ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [_root_.smul_apply, real_inner_smul_right]
  rw [h1]; congr 1
  have h2 : ∀ k : Fin d,
      fderiv ℝ φ v (EuclideanSpace.single k 1) * ⟪EuclideanSpace.single k 1, F v⟫ =
        ⟪∇ φ v, b k⟫ * ⟪b k, F v⟫ := fun k ↦ by
    rw [← inner_gradient_left]; simp [b, EuclideanSpace.basisFun_apply, real_inner_comm]
  simp_rw [h2]; exact b.sum_inner_mul_inner (∇ φ v) (F v)

/-- For a $C^2$ scalar function `φ`, `div(∇φ)(v) = Δφ(v)`. -/
theorem vecDivergence_gradient_eq_laplacian {φ : Vel d → ℝ} {v : Vel d}
    (hφ : ContDiffAt ℝ 2 φ v) : vecDivergence (∇ φ) v = Δ φ v := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [vecDivergence_eq_sum,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ b) v]
  have hfd := (hφ.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiableAt (by norm_num)
  let L : StrongDual ℝ (Vel d) →L[ℝ] Vel d :=
    (InnerProductSpace.toDual ℝ (Vel d)).symm.toContinuousLinearMap
  have hderiv : fderiv ℝ (∇ φ) v = L.comp (fderiv ℝ (fderiv ℝ φ) v) :=
    (L.hasFDerivAt.comp v hfd.hasFDerivAt).fderiv
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hderiv, ContinuousLinearMap.comp_apply]
  change ⟪EuclideanSpace.single k 1, (InnerProductSpace.toDual ℝ (Vel d)).symm
    (fderiv ℝ (fderiv ℝ φ) v (EuclideanSpace.single k 1))⟫ = _
  rw [real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply, iteratedFDeriv_two_apply]
  simp [b, EuclideanSpace.basisFun_apply]

/-- Linearized Fokker-Planck operator
$\mathcal{L}(f, M) = \nabla_{\mathbf{v}} \cdot (M \nabla_{\mathbf{v}}(f / M))$. -/
def linearFokkerPlanckOp (M f : Vel d → ℝ) (v : Vel d) : ℝ :=
  vecDivergence (fun w ↦ M w • ∇ (fun z ↦ f z / M z) w) v
theorem linearFokkerPlanckOp_def (M f : Vel d → ℝ) (v : Vel d) :
    linearFokkerPlanckOp M f v = vecDivergence (fun w ↦ M w • ∇ (fun z ↦ f z / M z) w) v := rfl

/-- Logarithmic flux identity $M(\mathbf{w}) \nabla(f / M)(\mathbf{w}) =
\nabla f(\mathbf{w}) - f(\mathbf{w}) \nabla(\log \circ M)(\mathbf{w})$ for positive $C^1$
functions `f` and `M`. -/
theorem maxwellian_smul_gradient_div_eq {M f : Vel d → ℝ} {w : Vel d}
    (hM_diff : DifferentiableAt ℝ M w) (hf_diff : DifferentiableAt ℝ f w) (hM_pos : 0 < M w) :
    M w • ∇ (fun z ↦ f z / M z) w = ∇ f w - f w • ∇ (fun z ↦ Real.log (M z)) w := by
  have hlog : ∇ (fun z ↦ Real.log (M z)) w = (M w)⁻¹ • ∇ M w :=
    ((Real.hasDerivAt_log hM_pos.ne').comp_hasGradientAt hM_diff.hasGradientAt).gradient
  have hinv : HasGradientAt (fun z ↦ (M z)⁻¹) (-(M w ^ 2)⁻¹ • ∇ M w) w :=
    (hasDerivAt_inv hM_pos.ne').comp_hasGradientAt hM_diff.hasGradientAt
  have hprod : HasGradientAt (fun z ↦ f z / M z)
      ((M w)⁻¹ • ∇ f w - (f w / M w ^ 2) • ∇ M w) w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hmul := hf_diff.hasFDerivAt.mul (hasGradientAt_iff_hasFDerivAt.mp hinv)
    rw [show (f * fun z ↦ (M z)⁻¹) = fun z ↦ f z / M z from
      funext fun _ ↦ (div_eq_mul_inv _ _).symm] at hmul
    refine hmul.congr_fderiv ?_
    ext y
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, map_sub, map_smul,
      toDual_gradient, smul_eq_mul]
    field_simp [hM_pos.ne']; ring
  rw [hprod.gradient, hlog, smul_sub, smul_smul, smul_smul, smul_smul,
    mul_inv_cancel₀ hM_pos.ne', one_smul]
  congr 1; refine congrArg (fun c : ℝ ↦ c • ∇ M w) ?_; field_simp [hM_pos.ne']

/-- Equivalent logarithmic divergence form of `linearFokkerPlanckOp`:
$\mathcal{L}(f, M) = \nabla_{\mathbf{v}} \cdot (\nabla f - f \nabla(\log M))$ for $C^1$ densities
`f` and `M` with `0 < M`. -/
theorem linearFokkerPlanckOp_eq_div_log {M f : Vel d → ℝ}
    (hM_cd : ContDiff ℝ 1 M) (hf_cd : ContDiff ℝ 1 f) (hM_pos : ∀ w, 0 < M w) (v : Vel d) :
    linearFokkerPlanckOp M f v =
      vecDivergence (fun w ↦ ∇ f w - f w • ∇ (fun z ↦ Real.log (M z)) w) v := by
  rw [linearFokkerPlanckOp_def]; congr 1; funext w
  exact maxwellian_smul_gradient_div_eq
    (hM_cd.differentiable one_ne_zero w) (hf_cd.differentiable one_ne_zero w) (hM_pos w)

/-- Every nowhere-vanishing density `M` lies in the kernel of its own linearized Fokker-Planck
operator: `linearFokkerPlanckOp M M v = 0`. -/
theorem linearFokkerPlanckOp_self_eq_zero {M : Vel d → ℝ} (hM : ∀ w, M w ≠ 0) (v : Vel d) :
    linearFokkerPlanckOp M M v = 0 := by
  have h1 : (fun z ↦ M z / M z) = Function.const (Vel d) (1 : ℝ) := funext fun z ↦ div_self (hM z)
  have h2 : (fun w ↦ M w • ∇ (fun z ↦ M z / M z) w) = (0 : Vel d → Vel d) := by
    funext w; rw [h1, gradient_const, smul_zero, Pi.zero_apply]
  rw [linearFokkerPlanckOp_def, h2, vecDivergence_zero]

/-- Pairwise M-LB collision operator
$\mathcal{C}_{i,j}(f_i, f_j)(\mathbf{v}) = \lambda_{i,j} \theta_{i,j}
\nabla_{\mathbf{v}} \cdot \left(\frac{\mathbf{v} - \mathbf{u}_{i,j}}{\theta_{i,j}} f_i(\mathbf{v})
+ \nabla_{\mathbf{v}} f_i(\mathbf{v})\right)$. -/
def pairwiseCollisionOp (lam θ : ℝ) (u : Vel d) (f : Vel d → ℝ) (v : Vel d) : ℝ :=
  lam * θ * vecDivergence (fun w ↦ (f w / θ) • (w - u) + ∇ f w) v
theorem pairwiseCollisionOp_def (lam θ : ℝ) (u : Vel d) (f : Vel d → ℝ) (v : Vel d) :
    pairwiseCollisionOp lam θ u f v =
      lam * θ * vecDivergence (fun w ↦ (f w / θ) • (w - u) + ∇ f w) v := rfl

/-- Equivalence $\mathcal{C}_{i,j}(f_i, f_j) = \lambda_{i,j} \theta_{i,j} \mathcal{L}(f_i, M_{i,j})$
when $M_{i,j} = M_{n_i, \mathbf{u}_{i,j}, \theta_{i,j}}$ with $n_i > 0$ and $\theta_{i,j} > 0$. -/
theorem pairwiseCollisionOp_eq_linearFokkerPlanckOp {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ)
    (lam : ℝ) (u : Vel d) {f : Vel d → ℝ} (hf : ContDiff ℝ 1 f) (v : Vel d) :
    pairwiseCollisionOp lam θ u f v =
      lam * θ * linearFokkerPlanckOp (maxwellian n u θ) f v := by
  have hM_cd : ContDiff ℝ 1 (maxwellian n u θ) := (maxwellian_contDiff u).of_le (by simp)
  rw [pairwiseCollisionOp_def, linearFokkerPlanckOp_eq_div_log hM_cd hf (maxwellian_pos hn hθ u)]
  congr 2; funext w; rw [gradient_log_maxwellian hn hθ u w]; ext k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp [hθ.ne']; ring

/-- Mixture bulk velocity
$\mathbf{u}_{i,j} = \alpha_{i,j}\mathbf{u}_i + (1 - \alpha_{i,j})\mathbf{u}_j$. -/
def mixtureBulkVelocity (α : Fin N → Fin N → ℝ) (u : Fin N → Vel d) (i j : Fin N) : Vel d :=
  α i j • u i + (1 - α i j) • u j
theorem mixtureBulkVelocity_def (α : Fin N → Fin N → ℝ) (u : Fin N → Vel d) (i j : Fin N) :
    mixtureBulkVelocity α u i j = α i j • u i + (1 - α i j) • u j := rfl

@[simp] theorem mixtureBulkVelocity_self (α : Fin N → Fin N → ℝ) (u : Fin N → Vel d) (i : Fin N) :
    mixtureBulkVelocity α u i i = u i := by
  rw [mixtureBulkVelocity_def, ← add_smul, add_sub_cancel, one_smul]

/-- Mixture temperature $T_{i,j} = \beta_{i,j} T_i + (1 - \beta_{i,j}) T_j +
\frac{1}{d}\gamma_{i,j}\|\mathbf{u}_i - \mathbf{u}_j\|^2$. -/
def mixtureTemperature (d : ℕ) (β γ : Fin N → Fin N → ℝ) (u : Fin N → Vel d)
    (T : Fin N → ℝ) (i j : Fin N) : ℝ :=
  β i j * T i + (1 - β i j) * T j + (1 / (d : ℝ)) * γ i j * ‖u i - u j‖ ^ 2
theorem mixtureTemperature_def (d : ℕ) (β γ : Fin N → Fin N → ℝ) (u : Fin N → Vel d)
    (T : Fin N → ℝ) (i j : Fin N) :
    mixtureTemperature d β γ u T i j =
      β i j * T i + (1 - β i j) * T j + (1 / (d : ℝ)) * γ i j * ‖u i - u j‖ ^ 2 := rfl

@[simp] theorem mixtureTemperature_self (d : ℕ) (β γ : Fin N → Fin N → ℝ) (u : Fin N → Vel d)
    (T : Fin N → ℝ) (i : Fin N) : mixtureTemperature d β γ u T i i = T i := by
  rw [mixtureTemperature_def, sub_self, norm_zero]; ring

/-- Thermal speed squared $\theta_{i,j} = T_{i,j} / m_i$. -/
def mixtureTheta (m T_ij : ℝ) : ℝ := T_ij / m
theorem mixtureTheta_def (m T_ij : ℝ) : mixtureTheta m T_ij = T_ij / m := rfl

/-- Mixture Maxwellian $M_{i,j} = M_{n_i, \mathbf{u}_{i,j}, \theta_{i,j}}$. -/
def mixtureMaxwellian (n m : Fin N → ℝ) (u : Fin N → Vel d) (T : Fin N → ℝ)
    (α β γ : Fin N → Fin N → ℝ) (i j : Fin N) : Vel d → ℝ :=
  maxwellian (n i) (mixtureBulkVelocity α u i j)
    (mixtureTheta (m i) (mixtureTemperature d β γ u T i j))
theorem mixtureMaxwellian_def (n m : Fin N → ℝ) (u : Fin N → Vel d) (T : Fin N → ℝ)
    (α β γ : Fin N → Fin N → ℝ) (i j : Fin N) :
    mixtureMaxwellian n m u T α β γ i j = maxwellian (n i) (mixtureBulkVelocity α u i j)
      (mixtureTheta (m i) (mixtureTemperature d β γ u T i j)) := rfl
@[simp] theorem mixtureMaxwellian_self (n m : Fin N → ℝ) (u : Fin N → Vel d) (T : Fin N → ℝ)
    (α β γ : Fin N → Fin N → ℝ) (i : Fin N) :
    mixtureMaxwellian n m u T α β γ i i = maxwellian (n i) (u i) (T i / m i) := by
  rw [mixtureMaxwellian_def, mixtureBulkVelocity_self, mixtureTemperature_self, mixtureTheta_def]

/-- Multi-species solution predicate on a time set `I` for the space-homogeneous M-LB evolution
system with time-dependent collision frequencies `lam` and mixture parameters `(α, β, γ)`. -/
def IsMLBSolution (I : Set ℝ) (m : Fin N → ℝ) (lam α β γ : ℝ → Fin N → Fin N → ℝ)
    (f : Fin N → ℝ → Vel d → ℝ) : Prop :=
  ∀ i : Fin N, ∀ t ∈ I, ∀ v : Vel d, derivWithin (fun s ↦ f i s v) I t = ∑ j : Fin N,
    let u := fun k ↦ bulkVelocity (m k) (f k t)
    let T := fun k ↦ temperature d (m k) (f k t)
    pairwiseCollisionOp (lam t i j)
      (mixtureTheta (m i) (mixtureTemperature d (β t) (γ t) u T i j))
      (mixtureBulkVelocity (α t) u i j) (f i t) v
theorem isMLBSolution_iff (I : Set ℝ) (m : Fin N → ℝ) (lam α β γ : ℝ → Fin N → Fin N → ℝ)
    (f : Fin N → ℝ → Vel d → ℝ) :
    IsMLBSolution I m lam α β γ f ↔ ∀ i : Fin N, ∀ t ∈ I, ∀ v : Vel d,
      derivWithin (fun s ↦ f i s v) I t = ∑ j : Fin N,
        let u := fun k ↦ bulkVelocity (m k) (f k t)
        let T := fun k ↦ temperature d (m k) (f k t)
        pairwiseCollisionOp (lam t i j)
          (mixtureTheta (m i) (mixtureTemperature d (β t) (γ t) u T i j))
          (mixtureBulkVelocity (α t) u i j) (f i t) v := Iff.rfl

end Operators

/-! ### 4. Symmetry Relations, Parameter Constraints, Equilibrium Moments, and Entropy -/

section SymmetryEquilibriumEntropy
variable {d N : ℕ}

/-- Momentum-exchange coupling $\delta_{i,j} = m_i n_i \lambda_{i,j} (1 - \alpha_{i,j})$. -/
def deltaParam (m n : Fin N → ℝ) (lam α : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  m i * n i * lam i j * (1 - α i j)
theorem deltaParam_def (m n : Fin N → ℝ) (lam α : Fin N → Fin N → ℝ) (i j : Fin N) :
    deltaParam m n lam α i j = m i * n i * lam i j * (1 - α i j) := rfl

/-- Pairwise conservation symmetry relations on the collision frequencies and mixture parameters
`(α, β, γ)` for species masses `m` and number densities `n`. -/
structure IsModelSymmetric (m n : Fin N → ℝ) (lam α β γ : Fin N → Fin N → ℝ) : Prop where
  /-- Symmetry of the momentum-transfer coefficients `δ_{i,j} = δ_{j,i}`. -/
  delta_symm : ∀ i j, deltaParam m n lam α i j = deltaParam m n lam α j i
  /-- Symmetry `n_i λ_{i,j} (1 - β_{i,j}) = n_j λ_{j,i} (1 - β_{j,i})`. -/
  beta_symm : ∀ i j, n i * lam i j * (1 - β i j) = n j * lam j i * (1 - β j i)
  /-- Shifted symmetry relation for the friction-heating coefficients `γ_{i,j}`. -/
  gamma_symm : ∀ i j, deltaParam m n lam α i j - 2 * n i * lam i j * γ i j =
    2 * n j * lam j i * γ j i - deltaParam m n lam α j i
theorem isModelSymmetric_iff (m n : Fin N → ℝ) (lam α β γ : Fin N → Fin N → ℝ) :
    IsModelSymmetric m n lam α β γ ↔
      (∀ i j, deltaParam m n lam α i j = deltaParam m n lam α j i) ∧
      (∀ i j, n i * lam i j * (1 - β i j) = n j * lam j i * (1 - β j i)) ∧
      (∀ i j, deltaParam m n lam α i j - 2 * n i * lam i j * γ i j =
        2 * n j * lam j i * γ j i - deltaParam m n lam α j i) :=
  ⟨fun h ↦ ⟨h.delta_symm, h.beta_symm, h.gamma_symm⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Physical admissibility bounds $0 \le \alpha_{i,j}, \beta_{i,j} \le 1$ and $\gamma_{i,j} \ge 0$
on the pairwise mixture parameters. -/
def IsPhysicallyAdmissibleParams (α β γ : Fin N → Fin N → ℝ) : Prop :=
  ∀ i j, (0 ≤ α i j ∧ α i j ≤ 1) ∧ (0 ≤ β i j ∧ β i j ≤ 1) ∧ 0 ≤ γ i j
@[simp] theorem isPhysicallyAdmissibleParams_iff (α β γ : Fin N → Fin N → ℝ) :
    IsPhysicallyAdmissibleParams α β γ ↔
      ∀ i j, (0 ≤ α i j ∧ α i j ≤ 1) ∧ (0 ≤ β i j ∧ β i j ≤ 1) ∧ 0 ≤ γ i j := Iff.rfl

/-- Asymptotic mixture equilibrium velocity
$\mathbf{u}^\infty = \left(\sum_i \rho_i\right)^{-1} \sum_i \rho_i \mathbf{u}_i$. -/
def equilibriumVelocity (m : Fin N → ℝ) (f : Fin N → Vel d → ℝ) : Vel d :=
  (∑ i : Fin N, massDensity (m i) (f i))⁻¹ •
    ∑ i : Fin N, massDensity (m i) (f i) • bulkVelocity (m i) (f i)
theorem equilibriumVelocity_def (m : Fin N → ℝ) (f : Fin N → Vel d → ℝ) :
    equilibriumVelocity m f = (∑ i : Fin N, massDensity (m i) (f i))⁻¹ •
      ∑ i : Fin N, massDensity (m i) (f i) • bulkVelocity (m i) (f i) := rfl

/-- Asymptotic mixture equilibrium temperature
$T^\infty = \frac{\sum_i n_i T_i}{\sum_i n_i} +
\frac{\sum_i \rho_i (\|\mathbf{u}_i\|^2 - \|\mathbf{u}^\infty\|^2)}{d \sum_i n_i}$. -/
def equilibriumTemperature (d : ℕ) (m : Fin N → ℝ) (f : Fin N → Vel d → ℝ) : ℝ :=
  (∑ i : Fin N, numberDensity (f i) * temperature d (m i) (f i)) /
    (∑ i : Fin N, numberDensity (f i)) +
  (∑ i : Fin N, massDensity (m i) (f i) *
    (‖bulkVelocity (m i) (f i)‖ ^ 2 - ‖equilibriumVelocity m f‖ ^ 2)) /
    ((d : ℝ) * ∑ i : Fin N, numberDensity (f i))
theorem equilibriumTemperature_def (d : ℕ) (m : Fin N → ℝ) (f : Fin N → Vel d → ℝ) :
    equilibriumTemperature d m f =
      (∑ i : Fin N, numberDensity (f i) * temperature d (m i) (f i)) /
        (∑ i : Fin N, numberDensity (f i)) +
      (∑ i : Fin N, massDensity (m i) (f i) *
        (‖bulkVelocity (m i) (f i)‖ ^ 2 - ‖equilibriumVelocity m f‖ ^ 2)) /
        ((d : ℝ) * ∑ i : Fin N, numberDensity (f i)) := rfl

/-- Single-species Boltzmann entropy functional
$\mathcal{H}_1[f] = \int_{\mathbb{R}^d}
(f(\mathbf{v})\log f(\mathbf{v}) - f(\mathbf{v}))\,d\mathbf{v}$. -/
def speciesEntropy (f : Vel d → ℝ) : ℝ := ∫ v, (f v * Real.log (f v) - f v)
theorem speciesEntropy_def (f : Vel d → ℝ) :
    speciesEntropy f = ∫ v, (f v * Real.log (f v) - f v) := rfl

/-- Total multi-species Boltzmann entropy functional
$\mathcal{H}[\mathbf{f}] = \sum_{i=1}^N \mathcal{H}_1[f_i]$. -/
def totalEntropy (f : Fin N → Vel d → ℝ) : ℝ := ∑ i : Fin N, speciesEntropy (f i)
theorem totalEntropy_def (f : Fin N → Vel d → ℝ) :
    totalEntropy f = ∑ i : Fin N, speciesEntropy (f i) := rfl

end SymmetryEquilibriumEntropy
end Papers.arxiv_2404_11775
