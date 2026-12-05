module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ha Pham, Florian Faucher, Hélène Barucq,
   "Numerical investigation of stabilization in the Hybridizable Discontinuous Galerkin method
   for linear anisotropic elastic equation", arXiv:2403.02862 (v1),
   https://arxiv.org/abs/2403.02862v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02862.PlaneWaves
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Error Metrics, 3D VTI Dispersion Relations, and Thomsen Parametrization

Subsections 6.1–6.2 (benchmark error metrics, scaling invariance, 3D VTI phase speeds and
polarizations, and Thomsen VTI stiffness parametrization) of Ha Pham, Florian Faucher, and
Hélène Barucq (`arXiv:2403.02862v1`), formalized under standard Lean axioms.

## Main declarations
- Discrete relative error metrics (3D and 2D) and scaling: `discreteL2Norm`, `relFieldError`,
  `relL2FieldError`, `relDispError3D`, `relStressError3D`, `relDispError2D`, `relStressError2D`,
  `relFieldError_properties`, `wavelengthCount`, `wavelengthCount_scale`,
  `elastodynamicResidual_scale`.
- Exact 3D VTI dispersion speeds and plane waves:
  `vtiDiscriminant`, `vtiQPSpeedSq`, `vtiSVSpeedSq`, `vtiSHSpeedSq`, `vtiQPSpeed`, `vtiSVSpeed`,
  `vtiSHSpeed`, `vti_wavespeeds_meridian`, `kelvinChristoffel_vti_explicit`,
  `charpoly_kelvinChristoffel_vti`, `elastodynamicResidual_vti_sH`, `vtiQPPol`,
  `elastodynamicResidual_vti_qP`.
- Thomsen VTI parametrization: `vtiFromThomsen`,
  `isHookeTensor_vtiFromThomsen`, `vtiFromThomsen_iso_and_axes`, `vtiFromThomsen_axial_speeds`.

## Source correspondence
- `sections/06-numerics_merged.tex`: `\label{eq:relative-error_field}`,
  `\label{eq:numerics:3dvti:wavespeeds}`.

## Formalization Notes
- `sections/06-numerics_merged.tex` (lines 491–498): in the meridian $\mathrm{qP}$ polarization
  vector, the printed radicands have opposite signs to $\Lambda - D > 0$ and $\Lambda - A > 0$ and
  the normalization denominator omits the square on $c_{\mathrm{qP}}$; `vtiQPPol` and
  `elastodynamicResidual_vti_qP` establish the repaired unit-length eigenvector and exact PDE
  solution (paired with the counterexample `errata4_vti_qP_polarization_repair` in
  `TiltedBenchmarks`).
-/

public section

namespace Papers.arxiv_2403_02862

open Matrix Elasticity Polynomial

/-! ### 1. Discrete Relative Error Metrics (3D and 2D) and Wavelength / PDE Scaling -/

/-- Discrete Euclidean norm $\Vert w \Vert = \sqrt{\sum_{k=1}^N |w_k|^2}$. -/
noncomputable def discreteL2Norm {N : ℕ} (w : Fin N → ℂ) : ℝ :=
  Real.sqrt (∑ k : Fin N, ‖w k‖ ^ 2)

theorem discreteL2Norm_def {N : ℕ} (w : Fin N → ℂ) :
    discreteL2Norm w = Real.sqrt (∑ k : Fin N, ‖w k‖ ^ 2) := by rfl

/-- Sampled scalar relative error $N^{-1}\sum_k |w^{\mathrm{ref}}_k - w_k| /
\Vert w^{\mathrm{ref}} \Vert$. -/
noncomputable def relFieldError {N : ℕ} (wRef w : Fin N → ℂ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, ‖wRef k - w k‖ / discreteL2Norm wRef

theorem relFieldError_def {N : ℕ} (wRef w : Fin N → ℂ) :
    relFieldError wRef w = (N : ℝ)⁻¹ * ∑ k : Fin N, ‖wRef k - w k‖ / discreteL2Norm wRef := by rfl

/-- Discrete relative $\ell^2$ error
$\sqrt{\sum_k |w_k - w^{\mathrm{ref}}_k|^2 / \sum_k |w^{\mathrm{ref}}_k|^2}$. -/
noncomputable def relL2FieldError {N : ℕ} (wRef w : Fin N → ℂ) : ℝ :=
  Real.sqrt ((∑ k : Fin N, ‖w k - wRef k‖ ^ 2) / (∑ k : Fin N, ‖wRef k‖ ^ 2))

theorem relL2FieldError_def {N : ℕ} (wRef w : Fin N → ℂ) :
    relL2FieldError wRef w =
      Real.sqrt ((∑ k : Fin N, ‖w k - wRef k‖ ^ 2) / (∑ k : Fin N, ‖wRef k‖ ^ 2)) := by rfl

/-- Three-dimensional total displacement relative error $\mathfrak{E}[\mathbf{u}]$
($\mathfrak{n}_d = 3$). -/
noncomputable def relDispError3D {N : ℕ} (uRef u : Space3 → (Fin 3 → ℂ)) (pts : Fin N → Space3) :
    ℝ :=
  (3 : ℝ)⁻¹ * ∑ j : Fin 3, relFieldError (fun k ↦ uRef (pts k) j) (fun k ↦ u (pts k) j)

theorem relDispError3D_def {N : ℕ} (uRef u : Space3 → (Fin 3 → ℂ)) (pts : Fin N → Space3) :
    relDispError3D uRef u pts =
      (3 : ℝ)⁻¹ * ∑ j : Fin 3, relFieldError (fun k ↦ uRef (pts k) j) (fun k ↦ u (pts k) j) := by
  rfl

/-- Three-dimensional total stress relative error $\mathfrak{E}[\boldsymbol{\sigma}]$
($\mathfrak{N}_d = 6$). -/
noncomputable def relStressError3D {N : ℕ} (σRef σ : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (pts : Fin N → Space3) : ℝ :=
  (6 : ℝ)⁻¹ * ∑ J : Fin 6,
    relFieldError (fun k ↦ voigtVecGen (σRef (pts k)) J) (fun k ↦ voigtVecGen (σ (pts k)) J)

theorem relStressError3D_def {N : ℕ} (σRef σ : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (pts : Fin N → Space3) :
    relStressError3D σRef σ pts = (6 : ℝ)⁻¹ * ∑ J : Fin 6,
      relFieldError (fun k ↦ voigtVecGen (σRef (pts k)) J)
        (fun k ↦ voigtVecGen (σ (pts k)) J) := by rfl

/-- Two-dimensional $(x, z)$-plane total displacement relative error $\mathfrak{E}[\mathbf{u}]$
with $\mathfrak{n}_d = 2$ over components $(u_x, u_z)$ (`![0, 2]`). -/
noncomputable def relDispError2D {N : ℕ} (uRef u : Space3 → (Fin 3 → ℂ)) (pts : Fin N → Space3) :
    ℝ :=
  (2 : ℝ)⁻¹ * ∑ a : Fin 2,
    relFieldError (fun k ↦ uRef (pts k) (![0, 2] a)) (fun k ↦ u (pts k) (![0, 2] a))

theorem relDispError2D_def {N : ℕ} (uRef u : Space3 → (Fin 3 → ℂ)) (pts : Fin N → Space3) :
    relDispError2D uRef u pts = (2 : ℝ)⁻¹ * ∑ a : Fin 2,
      relFieldError (fun k ↦ uRef (pts k) (![0, 2] a)) (fun k ↦ u (pts k) (![0, 2] a)) := by rfl

/-- Two-dimensional $(x, z)$-plane total stress relative error $\mathfrak{E}[\boldsymbol{\sigma}]$
with $\mathfrak{N}_d = 3$ over Voigt indices `![0, 2, 4]` for $(\sigma_{xx}, \sigma_{zz},
\sigma_{xz})$. -/
noncomputable def relStressError2D {N : ℕ} (σRef σ : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (pts : Fin N → Space3) : ℝ :=
  (3 : ℝ)⁻¹ * ∑ a : Fin 3, relFieldError (fun k ↦ voigtVecGen (σRef (pts k)) (![0, 2, 4] a))
    (fun k ↦ voigtVecGen (σ (pts k)) (![0, 2, 4] a))

theorem relStressError2D_def {N : ℕ} (σRef σ : Space3 → Matrix (Fin 3) (Fin 3) ℂ)
    (pts : Fin N → Space3) :
    relStressError2D σRef σ pts = (3 : ℝ)⁻¹ * ∑ a : Fin 3,
      relFieldError (fun k ↦ voigtVecGen (σRef (pts k)) (![0, 2, 4] a))
        (fun k ↦ voigtVecGen (σ (pts k)) (![0, 2, 4] a)) := by rfl

/-- Non-negativity, definiteness on nonzero references, and complex scale invariance of
`relFieldError` and `relL2FieldError`. -/
theorem relFieldError_properties {N : ℕ} (wRef w : Fin N → ℂ) :
    0 ≤ relFieldError wRef w ∧ 0 ≤ relL2FieldError wRef w ∧ (0 < ∑ k : Fin N, ‖wRef k‖ ^ 2 →
      (relFieldError wRef w = 0 ↔ ∀ k : Fin N, w k = wRef k) ∧
        (relL2FieldError wRef w = 0 ↔ ∀ k : Fin N, w k = wRef k)) ∧
    (∀ α : ℂ, α ≠ 0 → relFieldError (α • wRef) (α • w) = relFieldError wRef w ∧
      relL2FieldError (α • wRef) (α • w) = relL2FieldError wRef w) := by
  refine ⟨mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ div_nonneg
    (norm_nonneg _) (Real.sqrt_nonneg _)), Real.sqrt_nonneg _, fun href ↦ ?_, fun α hα ↦ ?_⟩
  · have hN : N ≠ 0 := by rintro rfl; simp at href
    have hd : 0 < discreteL2Norm wRef := by rwa [discreteL2Norm_def, Real.sqrt_pos]
    refine ⟨⟨fun h k ↦ ?_, fun h ↦ by simp [relFieldError_def, h]⟩,
      ⟨fun h k ↦ ?_, fun h ↦ by simp [relL2FieldError_def, h]⟩⟩
    · have hs := (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hN))
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ div_nonneg (norm_nonneg _) hd.le).mp
        hs k (Finset.mem_univ k)
      exact (sub_eq_zero.mp (norm_eq_zero.mp ((div_eq_zero_iff.mp hk).resolve_right hd.ne'))).symm
    · rw [relL2FieldError_def, Real.sqrt_eq_zero (div_nonneg
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) href.le), div_eq_zero_iff] at h
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
        (h.resolve_right href.ne') k (Finset.mem_univ k)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hk))
  · have hαn : ‖α‖ ≠ 0 := norm_ne_zero_iff.mpr hα
    have hsq : ∀ v : Fin N → ℂ, (∑ k : Fin N, ‖(α • v) k‖ ^ 2) = ‖α‖ ^ 2 * ∑ k, ‖v k‖ ^ 2 := by
      intro v; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    have hnorm : discreteL2Norm (α • wRef) = ‖α‖ * discreteL2Norm wRef := by
      rw [discreteL2Norm_def, discreteL2Norm_def, hsq wRef, Real.sqrt_mul (sq_nonneg ‖α‖),
        Real.sqrt_sq (norm_nonneg α)]
    refine ⟨?_, ?_⟩
    · rw [relFieldError_def, relFieldError_def, hnorm]; congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (α • wRef) k - (α • w) k = α * (wRef k - w k) by simp [Pi.smul_apply, mul_sub],
        norm_mul, mul_div_mul_left _ _ hαn]
    · rw [relL2FieldError_def, relL2FieldError_def]; congr 1
      change ((∑ k, ‖(α • w - α • wRef) k‖ ^ 2) / ∑ k, ‖(α • wRef) k‖ ^ 2) = _
      rw [(smul_sub α w wRef).symm, hsq (w - wRef), hsq wRef,
        mul_div_mul_left _ _ (pow_ne_zero 2 hαn)]
      rfl

/-- Number of wavelengths $N_\lambda = (L \cdot f) / c$ propagating across domain length $L$. -/
noncomputable def wavelengthCount (L freq c : ℝ) : ℝ := (L * freq) / c

theorem wavelengthCount_def (L freq c : ℝ) : wavelengthCount L freq c = (L * freq) / c := by rfl

/-- Wavelength-count invariance under simultaneous spatial, frequency, and wave-speed rescaling. -/
theorem wavelengthCount_scale (L freq c : ℝ) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    wavelengthCount (α * L) (β * freq) (α * β * c) = wavelengthCount L freq c ∧
      wavelengthCount (α * L) freq (α * c) = wavelengthCount L freq c ∧
      wavelengthCount 2 8e-3 2.5e-3 = wavelengthCount 2000 8 2500 ∧
      wavelengthCount 2 0.4e-3 1e-4 = wavelengthCount 2000 0.4 100 :=
  ⟨by rw [wavelengthCount_def, wavelengthCount_def,
      show α * L * (β * freq) = (α * β) * (L * freq) by ring,
      mul_div_mul_left _ _ (mul_ne_zero hα hβ)],
   by rw [wavelengthCount_def, wavelengthCount_def, mul_assoc, mul_div_mul_left _ _ hα],
   by norm_num [wavelengthCount_def], by norm_num [wavelengthCount_def]⟩

private theorem fderiv_comp_inv_smul {α : ℝ} (hα : α ≠ 0) (f : Space3 → ℂ) (x : Space3)
    (j : Fin 3) :
    fderiv ℝ (fun y : Space3 ↦ f (α⁻¹ • y)) x (EuclideanSpace.single j 1) =
      ((α⁻¹ : ℝ) : ℂ) * fderiv ℝ f (α⁻¹ • x) (EuclideanSpace.single j 1) := by
  let iso : Space3 ≃L[ℝ] Space3 := ContinuousLinearEquiv.smulLeft (Units.mk0 α hα)⁻¹
  rw [show (fun y : Space3 ↦ f (α⁻¹ • y)) = f ∘ iso from rfl, iso.comp_right_fderiv,
    ContinuousLinearMap.comp_apply,
    show (iso : Space3 →L[ℝ] Space3) (EuclideanSpace.single j 1) =
      α⁻¹ • EuclideanSpace.single j 1 from rfl,
    ContinuousLinearMap.map_smul, Complex.real_smul]
  rfl

/-- Covariant spatial-stiffness scaling of the time-harmonic elastodynamic PDE under
$\tilde{\mathbf{x}} = \alpha \mathbf{x}$, $\tilde{\mathbf{C}} = \alpha^2 \mathbf{C}$. -/
theorem elastodynamicResidual_scale (C : FourthOrderTensor (Fin 3)) (ρ ω : ℝ) {α : ℝ} (hα : α ≠ 0)
    (u : Space3 → (Fin 3 → ℂ)) (x : Space3) :
    pwResidual (α ^ 2 • C) ρ ω (fun y ↦ u (α⁻¹ • y)) x = pwResidual C ρ ω u (α⁻¹ • x) := by
  have hαC : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  set u' : Space3 → (Fin 3 → ℂ) := fun z ↦ u (α⁻¹ • z)
  have hsg : ∀ y : Space3, symGrad u' y = ((α⁻¹ : ℝ) : ℂ) • symGrad u (α⁻¹ • y) := fun y ↦ by
    have hvg : vecGrad u' y = ((α⁻¹ : ℝ) : ℂ) • vecGrad u (α⁻¹ • y) := Matrix.ext fun i j ↦ by
      rw [vecGrad_apply, Matrix.smul_apply, vecGrad_apply, smul_eq_mul]
      exact fderiv_comp_inv_smul hα (fun z ↦ u z i) y j
    rw [symGrad_def, symGrad_def, hvg, transpose_smul, ← smul_add, smul_comm]
  have hst : ∀ y : Space3, pwStress (α ^ 2 • C) u' y = ((α : ℝ) : ℂ) • pwStress C u (α⁻¹ • y) :=
    fun y ↦ Matrix.ext fun i j ↦ by
      simp only [pwStress_def, hsg y, applyMatrixComplex_apply, Matrix.smul_apply, Pi.smul_apply,
        smul_eq_mul, Fin.sum_univ_three, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_inv]
      field_simp [hαC]
  let isoL : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 α hα)
  ext i; simp only [pwResidual_def, Pi.sub_apply, Pi.smul_apply, matDiv_apply, u']; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun y : Space3 ↦ pwStress (α ^ 2 • C) u' y i j) =
        isoL ∘ fun y : Space3 ↦ pwStress C u (α⁻¹ • y) i j by
      funext y; rw [hst y, Matrix.smul_apply, smul_eq_mul]; exact Complex.real_smul.symm,
    isoL.comp_fderiv, ContinuousLinearMap.comp_apply]
  change α • fderiv ℝ (fun y ↦ pwStress C u (α⁻¹ • y) i j) x (EuclideanSpace.single j 1) = _
  rw [Complex.real_smul, fderiv_comp_inv_smul hα (fun z ↦ pwStress C u z i j) x j,
    Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hαC, one_mul]

/-! ### 2. Exact 3D VTI Dispersion Speeds and qP / sH Planewave PDE Solutions -/

/-- Discriminant of the coupled $(\mathrm{qP}, \mathrm{sV})$ VTI dispersion block. -/
def vtiDiscriminant (c11 c13 c33 c55 : ℝ) (d : Fin 3 → ℝ) : ℝ :=
  ((c11 - c55) * (d 0 ^ 2 + d 1 ^ 2) + (c55 - c33) * d 2 ^ 2) ^ 2 +
    4 * (c13 + c55) ^ 2 * (d 0 ^ 2 + d 1 ^ 2) * d 2 ^ 2

theorem vtiDiscriminant_def (c11 c13 c33 c55 : ℝ) (d : Fin 3 → ℝ) :
    vtiDiscriminant c11 c13 c33 c55 d =
      ((c11 - c55) * (d 0 ^ 2 + d 1 ^ 2) + (c55 - c33) * d 2 ^ 2) ^ 2 +
        4 * (c13 + c55) ^ 2 * (d 0 ^ 2 + d 1 ^ 2) * d 2 ^ 2 := by rfl

/-- Squared quasi-compressional wave speed $c_{\mathrm{qP}}^2(\mathbf{d})$ in a 3D VTI medium. -/
noncomputable def vtiQPSpeedSq (c11 c13 c33 c55 ρ : ℝ) (d : Fin 3 → ℝ) : ℝ :=
  (1 / (2 * ρ)) * (c11 * (d 0 ^ 2 + d 1 ^ 2) + c33 * d 2 ^ 2 +
    c55 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) + Real.sqrt (vtiDiscriminant c11 c13 c33 c55 d))

theorem vtiQPSpeedSq_def (c11 c13 c33 c55 ρ : ℝ) (d : Fin 3 → ℝ) :
    vtiQPSpeedSq c11 c13 c33 c55 ρ d =
      (1 / (2 * ρ)) * (c11 * (d 0 ^ 2 + d 1 ^ 2) + c33 * d 2 ^ 2 +
        c55 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) + Real.sqrt (vtiDiscriminant c11 c13 c33 c55 d)) := by
  rfl

/-- Squared quasi-vertical shear wave speed $c_{\mathrm{sV}}^2(\mathbf{d})$ in a 3D VTI medium. -/
noncomputable def vtiSVSpeedSq (c11 c13 c33 c55 ρ : ℝ) (d : Fin 3 → ℝ) : ℝ :=
  (1 / (2 * ρ)) * (c11 * (d 0 ^ 2 + d 1 ^ 2) + c33 * d 2 ^ 2 +
    c55 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) - Real.sqrt (vtiDiscriminant c11 c13 c33 c55 d))

theorem vtiSVSpeedSq_def (c11 c13 c33 c55 ρ : ℝ) (d : Fin 3 → ℝ) :
    vtiSVSpeedSq c11 c13 c33 c55 ρ d =
      (1 / (2 * ρ)) * (c11 * (d 0 ^ 2 + d 1 ^ 2) + c33 * d 2 ^ 2 +
        c55 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) - Real.sqrt (vtiDiscriminant c11 c13 c33 c55 d)) := by
  rfl

/-- Squared horizontal shear wave speed $c_{\mathrm{sH}}^2(\mathbf{d})$ in a 3D VTI medium. -/
noncomputable def vtiSHSpeedSq (c55 c66 ρ : ℝ) (d : Fin 3 → ℝ) : ℝ :=
  (c66 * (d 0 ^ 2 + d 1 ^ 2) + c55 * d 2 ^ 2) / ρ

theorem vtiSHSpeedSq_def (c55 c66 ρ : ℝ) (d : Fin 3 → ℝ) :
    vtiSHSpeedSq c55 c66 ρ d = (c66 * (d 0 ^ 2 + d 1 ^ 2) + c55 * d 2 ^ 2) / ρ := by rfl

/-- Quasi-compressional phase speed $c_{\mathrm{qP}}(\mathbf{d})$ in a 3D VTI medium. -/
noncomputable def vtiQPSpeed (c11 c13 c33 c55 ρ : ℝ) (d : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (vtiQPSpeedSq c11 c13 c33 c55 ρ d)

theorem vtiQPSpeed_def (c11 c13 c33 c55 ρ : ℝ) (d : Fin 3 → ℝ) :
    vtiQPSpeed c11 c13 c33 c55 ρ d = Real.sqrt (vtiQPSpeedSq c11 c13 c33 c55 ρ d) := by rfl

/-- Quasi-vertical shear phase speed $c_{\mathrm{sV}}(\mathbf{d})$ in a 3D VTI medium. -/
noncomputable def vtiSVSpeed (c11 c13 c33 c55 ρ : ℝ) (d : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (vtiSVSpeedSq c11 c13 c33 c55 ρ d)

theorem vtiSVSpeed_def (c11 c13 c33 c55 ρ : ℝ) (d : Fin 3 → ℝ) :
    vtiSVSpeed c11 c13 c33 c55 ρ d = Real.sqrt (vtiSVSpeedSq c11 c13 c33 c55 ρ d) := by rfl

/-- Horizontal shear phase speed $c_{\mathrm{sH}}(\mathbf{d})$ in a 3D VTI medium. -/
noncomputable def vtiSHSpeed (c55 c66 ρ : ℝ) (d : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (vtiSHSpeedSq c55 c66 ρ d)

theorem vtiSHSpeed_def (c55 c66 ρ : ℝ) (d : Fin 3 → ℝ) :
    vtiSHSpeed c55 c66 ρ d = Real.sqrt (vtiSHSpeedSq c55 c66 ρ d) := by rfl

/-- Meridian-plane reduction of `vtiQPSpeedSq` and `vtiSHSpeedSq` for $\mathbf{d} = (d_x, 0, d_z)$
with $\mathbf{d} \cdot \mathbf{d} = 1$. -/
theorem vti_wavespeeds_meridian {c11 c13 c33 c55 c66 ρ : ℝ} {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1)
    (hd1 : d 1 = 0) :
    vtiQPSpeedSq c11 c13 c33 c55 ρ d = (1 / (2 * ρ)) * (c11 * d 0 ^ 2 + c33 * d 2 ^ 2 + c55 +
      Real.sqrt (((c11 - c55) * d 0 ^ 2 + (c55 - c33) * d 2 ^ 2) ^ 2 +
        4 * (c13 + c55) ^ 2 * d 0 ^ 2 * d 2 ^ 2)) ∧
      vtiSHSpeedSq c55 c66 ρ d = (c66 * d 0 ^ 2 + c55 * d 2 ^ 2) / ρ := by
  have hsum : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hd
  rw [vtiQPSpeedSq_def, vtiDiscriminant_def, vtiSHSpeedSq_def, hsum, hd1]
  exact ⟨by ring_nf, by ring_nf⟩

private theorem cons_val_five {α : Type*} (x : α) (u : Fin 5 → α) : vecCons x u 5 = u 4 := rfl

/-- Explicit $3 \times 3$ matrix entries of $\boldsymbol{\Gamma}_{\mathrm{VTI}}(\mathbf{d})$. -/
theorem kelvinChristoffel_vti_explicit (c11 c13 c33 c55 c66 : ℝ) (d : Fin 3 → ℝ) :
    kelvinChristoffel (vtiStiffnessTensor c11 c13 c33 c55 c66) d = Matrix.of
      ![![c11 * d 0 ^ 2 + c66 * d 1 ^ 2 + c55 * d 2 ^ 2, (c11 - c66) * d 0 * d 1,
          (c13 + c55) * d 0 * d 2],
        ![(c11 - c66) * d 0 * d 1, c66 * d 0 ^ 2 + c11 * d 1 ^ 2 + c55 * d 2 ^ 2,
          (c13 + c55) * d 1 * d 2],
        ![(c13 + c55) * d 0 * d 2, (c13 + c55) * d 1 * d 2,
          c55 * (d 0 ^ 2 + d 1 ^ 2) + c33 * d 2 ^ 2]] := by
  ext j k; fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, kelvinChristoffel_apply,
      vtiStiffnessTensor_def, voigtToTensorGen_apply, ismMap_zero_zero, ismMap_one_one,
      ismMap_two_two, ismMap_one_two, ismMap_two_one, ismMap_zero_two, ismMap_two_zero,
      ismMap_zero_one, ismMap_one_zero, vtiStiffnessVoigt_def, of_apply, cons_val_zero,
      cons_val_one, cons_val_two, cons_val_three, cons_val_four, cons_val_five, head_cons,
      tail_cons, Fin.sum_univ_three] <;> ring

/-- Exact characteristic polynomial factorization and eigenvalue characterization of
$\boldsymbol{\Gamma}_{\mathrm{VTI}}(\mathbf{d})$. -/
theorem charpoly_kelvinChristoffel_vti (c11 c13 c33 c55 c66 : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (d : Fin 3 → ℝ) :
    (kelvinChristoffel (vtiStiffnessTensor c11 c13 c33 c55 c66) d).charpoly =
        (X - C (ρ * vtiSHSpeedSq c55 c66 ρ d)) * (X - C (ρ * vtiQPSpeedSq c11 c13 c33 c55 ρ d)) *
          (X - C (ρ * vtiSVSpeedSq c11 c13 c33 c55 ρ d)) ∧
      ∀ μ : ℝ, (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
          kelvinChristoffel (vtiStiffnessTensor c11 c13 c33 c55 c66) d).det = 0 ↔
        μ = ρ * vtiSHSpeedSq c55 c66 ρ d ∨ μ = ρ * vtiQPSpeedSq c11 c13 c33 c55 ρ d ∨
          μ = ρ * vtiSVSpeedSq c11 c13 c33 c55 ρ d := by
  set rh2 := d 0 ^ 2 + d 1 ^ 2; set A := c11 * rh2 + c55 * d 2 ^ 2
  set D := c55 * rh2 + c33 * d 2 ^ 2; set B2 := (c13 + c55) ^ 2 * rh2 * d 2 ^ 2
  set qP := ρ * vtiQPSpeedSq c11 c13 c33 c55 ρ d; set sH := ρ * vtiSHSpeedSq c55 c66 ρ d
  set sV := ρ * vtiSVSpeedSq c11 c13 c33 c55 ρ d
  have hSH : sH = c66 * rh2 + c55 * d 2 ^ 2 := by
    dsimp [sH, rh2, vtiSHSpeedSq]; exact mul_div_cancel₀ _ hρ
  have hsum : qP + sV = A + D := by
    dsimp [qP, sV, A, D, rh2, vtiQPSpeedSq, vtiSVSpeedSq]; field_simp [hρ]; ring
  have hsq : Real.sqrt (vtiDiscriminant c11 c13 c33 c55 d) ^ 2 = (A - D) ^ 2 + 4 * B2 :=
    (Real.sq_sqrt (by rw [vtiDiscriminant_def]; positivity)).trans
      (by dsimp [A, D, B2, rh2, vtiDiscriminant]; ring)
  have hprod : qP * sV = A * D - B2 := by
    have hqP : qP = (A + D + Real.sqrt (vtiDiscriminant c11 c13 c33 c55 d)) / 2 := by
      dsimp [qP, A, D, rh2, vtiQPSpeedSq]; field_simp [hρ]; ring
    have hsV : sV = (A + D - Real.sqrt (vtiDiscriminant c11 c13 c33 c55 d)) / 2 := by
      dsimp [sV, A, D, rh2, vtiSVSpeedSq]; field_simp [hρ]; ring
    rw [hqP, hsV]; linear_combination -hsq / 4
  have hquad : (X - C qP) * (X - C sV) = X ^ 2 - C (A + D) * X + C (A * D - B2) := by
    rw [← hsum, ← hprod]; simp only [map_add, map_mul]; ring
  have hcp : (kelvinChristoffel (vtiStiffnessTensor c11 c13 c33 c55 c66) d).charpoly =
      (X - C sH) * (X - C qP) * (X - C sV) := by
    rw [kelvinChristoffel_vti_explicit, charpoly, det_fin_three]
    have hne : ∀ (a b : Fin 3), a ≠ b → ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
        M.charmatrix a b = -C (M a b) := fun a b h M ↦ charmatrix_apply_ne M a b h
    simp only [charmatrix_apply_eq, hne 0 1 (by decide), hne 0 2 (by decide), hne 1 0 (by decide),
      hne 1 2 (by decide), hne 2 0 (by decide), hne 2 1 (by decide), of_apply, cons_val_zero,
      cons_val_one, cons_val_two, tail_cons, head_cons]
    conv_rhs => rw [mul_assoc, hquad, hSH]
    dsimp [A, D, B2, rh2]; simp only [map_add, map_sub, map_mul, map_pow]; ring
  refine ⟨hcp, fun μ ↦ ?_⟩
  have heval := eval_charpoly (kelvinChristoffel (vtiStiffnessTensor c11 c13 c33 c55 c66) d) μ
  rw [show Matrix.scalar (Fin 3) μ = μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) by
    ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij], hcp] at heval
  simp only [eval_mul, eval_sub, eval_X, eval_C] at heval
  rw [← heval, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]

/-- Exact 3D VTI $\mathrm{sH}$ plane-wave eigenpair and PDE solution on meridian directions
$\mathbf{d} = (d_x, 0, d_z)$. -/
theorem elastodynamicResidual_vti_sH {c11 c13 c33 c55 c66 ρ : ℝ} {d : Fin 3 → ℝ} (hd1 : d 1 = 0)
    (hρ : ρ ≠ 0) (hsh : 0 < vtiSHSpeedSq c55 c66 ρ d) (A₀ : ℂ) (ω : ℝ) (x : Space3) :
    kelvinChristoffel (vtiStiffnessTensor c11 c13 c33 c55 c66) d *ᵥ ![0, 1, 0] =
        (ρ * vtiSHSpeedSq c55 c66 ρ d) • (![0, 1, 0] : Fin 3 → ℝ) ∧
      pwResidual (vtiStiffnessTensor c11 c13 c33 c55 c66) ρ ω
        (planeWave A₀ ![0, 1, 0] d ω (vtiSHSpeed c55 c66 ρ d)) x = 0 := by
  have heig : kelvinChristoffel (vtiStiffnessTensor c11 c13 c33 c55 c66) d *ᵥ ![0, 1, 0] =
      (ρ * vtiSHSpeedSq c55 c66 ρ d) • (![0, 1, 0] : Fin 3 → ℝ) := by
    rw [kelvinChristoffel_vti_explicit, vtiSHSpeedSq_def]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, hd1, mul_div_cancel₀ _ hρ]
  have hpde := (elastodynamicResidual_planeWave_of_eigenpair (c := vtiSHSpeed c55 c66 ρ d)
    (isHookeTensor_vtiStiffnessTensor c11 c13 c33 c55 c66) (Real.sqrt_pos.mpr hsh).ne'
    (by rwa [vtiSHSpeed_def, Real.sq_sqrt hsh.le]) A₀ ω x).1
  rw [show (fun i : Fin 3 ↦ (((![0, 1, 0] : Fin 3 → ℝ) i : ℝ) : ℂ)) = ![0, 1, 0] by
    ext i; fin_cases i <;> simp] at hpde
  exact ⟨heig, hpde⟩

/-- Repaired unit-length quasi-compressional ($\mathrm{qP}$) polarization vector in the meridian
plane $\mathbf{d} = (d_x, 0, d_z)$. -/
noncomputable def vtiQPPol (c11 c13 c33 c55 ρ : ℝ) (d : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let Λ := ρ * vtiQPSpeedSq c11 c13 c33 c55 ρ d
  let A := c11 * d 0 ^ 2 + c55 * d 2 ^ 2; let D := c55 * d 0 ^ 2 + c33 * d 2 ^ 2
  let s := Real.sqrt (2 * Λ - A - D); ![Real.sqrt (Λ - D) / s, 0, Real.sqrt (Λ - A) / s]

theorem vtiQPPol_def (c11 c13 c33 c55 ρ : ℝ) (d : Fin 3 → ℝ) :
    vtiQPPol c11 c13 c33 c55 ρ d =
      let Λ := ρ * vtiQPSpeedSq c11 c13 c33 c55 ρ d
      let A := c11 * d 0 ^ 2 + c55 * d 2 ^ 2; let D := c55 * d 0 ^ 2 + c33 * d 2 ^ 2
      let s := Real.sqrt (2 * Λ - A - D); ![Real.sqrt (Λ - D) / s, 0, Real.sqrt (Λ - A) / s] := by
  rfl

/-- Unit normalization, exact $\boldsymbol{\Gamma}_{\mathrm{VTI}}(\mathbf{d})$ eigenpair, and exact
3D VTI PDE solution for `vtiQPPol` on meridian directions with $(C_{13} + C_{55}) d_x d_z > 0$. -/
theorem elastodynamicResidual_vti_qP {c11 c13 c33 c55 c66 ρ : ℝ} {d : Fin 3 → ℝ} (hd1 : d 1 = 0)
    (hρ : 0 < ρ) (hB : 0 < (c13 + c55) * d 0 * d 2) (hqp : 0 < vtiQPSpeedSq c11 c13 c33 c55 ρ d)
    (A₀ : ℂ) (ω : ℝ) (x : Space3) :
    vtiQPPol c11 c13 c33 c55 ρ d ⬝ᵥ vtiQPPol c11 c13 c33 c55 ρ d = 1 ∧
      kelvinChristoffel (vtiStiffnessTensor c11 c13 c33 c55 c66) d *ᵥ
          vtiQPPol c11 c13 c33 c55 ρ d =
        (ρ * vtiQPSpeedSq c11 c13 c33 c55 ρ d) • vtiQPPol c11 c13 c33 c55 ρ d ∧
      pwResidual (vtiStiffnessTensor c11 c13 c33 c55 c66) ρ ω
        (planeWave A₀ (fun i ↦ (vtiQPPol c11 c13 c33 c55 ρ d i : ℂ)) d ω
          (vtiQPSpeed c11 c13 c33 c55 ρ d)) x = 0 := by
  set A := c11 * d 0 ^ 2 + c55 * d 2 ^ 2; set D := c55 * d 0 ^ 2 + c33 * d 2 ^ 2
  set B := (c13 + c55) * d 0 * d 2; set Δ := Real.sqrt (vtiDiscriminant c11 c13 c33 c55 d)
  set Λ := ρ * vtiQPSpeedSq c11 c13 c33 c55 ρ d; set p := vtiQPPol c11 c13 c33 c55 ρ d
  have hdisc_eq : vtiDiscriminant c11 c13 c33 c55 d = (A - D) ^ 2 + 4 * B ^ 2 := by
    dsimp [A, D, B, vtiDiscriminant]; rw [hd1]; ring
  have hΛ : 2 * Λ = A + D + Δ := by
    dsimp [Λ, A, D, Δ, vtiQPSpeedSq]; rw [hd1]; field_simp [hρ.ne']; ring
  have hΔsq : Δ ^ 2 = (A - D) ^ 2 + 4 * B ^ 2 := by
    dsimp [Δ]; rw [Real.sq_sqrt (by rw [hdisc_eq]; positivity), hdisc_eq]
  have hΔ_gt : |A - D| < Δ := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, hΔsq]; linarith [sq_pos_of_pos hB]
  have hΛD : 0 < Λ - D := by linarith [(abs_lt.mp hΔ_gt).1]
  have hΛA : 0 < Λ - A := by linarith [(abs_lt.mp hΔ_gt).2]
  have hden_pos : 0 < 2 * Λ - A - D := by linarith
  set u := Real.sqrt (Λ - D); set v := Real.sqrt (Λ - A); set s := Real.sqrt (2 * Λ - A - D)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hΛD; have hv_pos : 0 < v := Real.sqrt_pos.mpr hΛA
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'; have hpol : p = ![u / s, 0, v / s] := rfl
  have hu2 : u ^ 2 = Λ - D := Real.sq_sqrt hΛD.le; have hv2 : v ^ 2 = Λ - A := Real.sq_sqrt hΛA.le
  have huv_sq : (u * v) ^ 2 = B ^ 2 := by
    rw [mul_pow, hu2, hv2, show Λ - D = (Δ + (A - D)) / 2 by linarith [hΛ],
      show Λ - A = (Δ - (A - D)) / 2 by linarith [hΛ]]; linear_combination hΔsq / 4
  have huv : u * v = B := by
    nlinarith [mul_nonneg hu_pos.le hv_pos.le, sq_nonneg (u * v - B), sq_nonneg (u * v + B)]
  have hunit : p ⬝ᵥ p = 1 := by
    rw [hpol]; simp only [dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two,
      tail_cons, head_cons]; field_simp [hs_ne]
    linear_combination hu2 + hv2 - Real.sq_sqrt hden_pos.le
  have heig : kelvinChristoffel (vtiStiffnessTensor c11 c13 c33 c55 c66) d *ᵥ p = Λ • p := by
    rw [kelvinChristoffel_vti_explicit, hpol]; ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, mulVec,
      dotProduct, Fin.sum_univ_three, of_apply, cons_val_zero, cons_val_one, cons_val_two,
      tail_cons, head_cons, Pi.smul_apply, smul_eq_mul, hd1, mul_zero, zero_mul, add_zero]
    · field_simp [hs_ne]; linear_combination
        mul_left_cancel₀ hu_pos.ne' (by linear_combination u ^ 2 * hv2 + B * huv - huv_sq :
          u * (A * u + B * v) = u * (Λ * u))
    · field_simp [hs_ne]; linear_combination
        mul_left_cancel₀ hv_pos.ne' (by linear_combination v ^ 2 * hu2 + B * huv - huv_sq :
          v * (B * u + D * v) = v * (Λ * v))
  exact ⟨hunit, heig, (elastodynamicResidual_planeWave_of_eigenpair
    (c := vtiQPSpeed c11 c13 c33 c55 ρ d) (isHookeTensor_vtiStiffnessTensor c11 c13 c33 c55 c66)
    (Real.sqrt_pos.mpr hqp).ne' (by rwa [vtiQPSpeed_def, Real.sq_sqrt hqp.le]) A₀ ω x).1⟩

/-! ### 3. Thomsen VTI Parametrization -/

/-- Fourth-order VTI stiffness tensor parametrized by vertical Lamé moduli
$(\lambda^{\mathrm{TI}}, \mu^{\mathrm{TI}})$ and Thomsen anisotropy parameters
$(\epsilon, \delta, \gamma)$. -/
noncomputable def vtiFromThomsen (lamTI muTI eps delta gamma : ℝ) : FourthOrderTensor (Fin 3) :=
  let c33 := lamTI + 2 * muTI; let c44 := muTI
  let c11 := (1 + 2 * eps) * c33; let c66 := (1 + 2 * gamma) * c44
  let c13 := Real.sqrt ((c33 - c44) * ((1 + 2 * delta) * c33 - c44)) - c44
  vtiStiffnessTensor c11 c13 c33 c44 c66

theorem vtiFromThomsen_def (lamTI muTI eps delta gamma : ℝ) :
    vtiFromThomsen lamTI muTI eps delta gamma =
      let c33 := lamTI + 2 * muTI; let c44 := muTI
      let c11 := (1 + 2 * eps) * c33; let c66 := (1 + 2 * gamma) * c44
      let c13 := Real.sqrt ((c33 - c44) * ((1 + 2 * delta) * c33 - c44)) - c44
      vtiStiffnessTensor c11 c13 c33 c44 c66 := by rfl

/-- Hooke symmetry of `vtiFromThomsen`. -/
theorem isHookeTensor_vtiFromThomsen (lamTI muTI eps delta gamma : ℝ) :
    IsHookeTensor (vtiFromThomsen lamTI muTI eps delta gamma) :=
  isHookeTensor_vtiStiffnessTensor _ _ _ _ _

/-- Isotropic specialization ($\epsilon = \delta = \gamma = 0$) and exact axial Kelvin–Christoffel
matrices of `vtiFromThomsen` along $\mathbf{e}_z = (0, 0, 1)$ and $\mathbf{e}_x = (1, 0, 0)$. -/
theorem vtiFromThomsen_iso_and_axes (lamTI muTI eps delta gamma : ℝ) :
    (0 ≤ lamTI + muTI → vtiFromThomsen lamTI muTI 0 0 0 = isoStiffnessTensor lamTI muTI) ∧
      kelvinChristoffel (vtiFromThomsen lamTI muTI eps delta gamma) ![0, 0, 1] =
        Matrix.diagonal ![muTI, muTI, lamTI + 2 * muTI] ∧
      kelvinChristoffel (vtiFromThomsen lamTI muTI eps delta gamma) ![1, 0, 0] =
        Matrix.diagonal ![(1 + 2 * eps) * (lamTI + 2 * muTI), (1 + 2 * gamma) * muTI, muTI] := by
  refine ⟨fun hlm ↦ ?_, ?_, ?_⟩
  · have h13 : Real.sqrt ((lamTI + 2 * muTI - muTI) *
        ((1 + 2 * (0 : ℝ)) * (lamTI + 2 * muTI) - muTI)) - muTI = lamTI := by
      rw [show (lamTI + 2 * muTI - muTI) * ((1 + 2 * (0 : ℝ)) * (lamTI + 2 * muTI) - muTI) =
        (lamTI + muTI) ^ 2 by ring, Real.sqrt_sq hlm]; ring
    rw [vtiFromThomsen_def]; dsimp only
    rw [h13, isoStiffnessTensor_def, vtiStiffnessTensor_def]; congr 1
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [vtiStiffnessVoigt_def, isoStiffnessVoigt_def, cons_val_five]
  · rw [vtiFromThomsen_def, kelvinChristoffel_vti_explicit]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  · rw [vtiFromThomsen_def, kelvinChristoffel_vti_explicit]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- Exact axial squared phase speeds of a Thomsen VTI medium along symmetry axis $\mathbf{e}_z =
(0, 0, 1)$ and horizontal axis $\mathbf{e}_x = (1, 0, 0)$. -/
theorem vtiFromThomsen_axial_speeds {lamTI muTI eps gamma ρ : ℝ} (c13 : ℝ) (hρ : ρ ≠ 0)
    (hz : 0 ≤ lamTI + muTI) (hx : muTI ≤ (1 + 2 * eps) * (lamTI + 2 * muTI)) :
    let c33 := lamTI + 2 * muTI; let c44 := muTI
    let c11 := (1 + 2 * eps) * c33; let c66 := (1 + 2 * gamma) * c44
    (vtiQPSpeedSq c11 c13 c33 c44 ρ ![0, 0, 1] = c33 / ρ ∧
      vtiSVSpeedSq c11 c13 c33 c44 ρ ![0, 0, 1] = c44 / ρ ∧
      vtiSHSpeedSq c44 c66 ρ ![0, 0, 1] = c44 / ρ) ∧
    (vtiQPSpeedSq c11 c13 c33 c44 ρ ![1, 0, 0] = c11 / ρ ∧
      vtiSVSpeedSq c11 c13 c33 c44 ρ ![1, 0, 0] = c44 / ρ ∧
      vtiSHSpeedSq c44 c66 ρ ![1, 0, 0] = c66 / ρ) := by
  dsimp only
  set c33 := lamTI + 2 * muTI; set c44 := muTI
  set c11 := (1 + 2 * eps) * c33; set c66 := (1 + 2 * gamma) * c44
  have hdz : Real.sqrt (vtiDiscriminant c11 c13 c33 c44 ![0, 0, 1]) = c33 - c44 := by
    rw [show vtiDiscriminant c11 c13 c33 c44 ![0, 0, 1] = (c33 - c44) ^ 2 by
      simp [vtiDiscriminant_def]; ring, Real.sqrt_sq (by dsimp [c33, c44]; linarith)]
  have hdx : Real.sqrt (vtiDiscriminant c11 c13 c33 c44 ![1, 0, 0]) = c11 - c44 := by
    rw [show vtiDiscriminant c11 c13 c33 c44 ![1, 0, 0] = (c11 - c44) ^ 2 by
      simp [vtiDiscriminant_def], Real.sqrt_sq (sub_nonneg.mpr hx)]
  refine ⟨⟨?_, ?_, by simp [vtiSHSpeedSq_def]⟩, ⟨?_, ?_, by simp [vtiSHSpeedSq_def]⟩⟩
  · rw [vtiQPSpeedSq_def, hdz]
    simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
    field_simp [hρ]; ring
  · rw [vtiSVSpeedSq_def, hdz]
    simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
    field_simp [hρ]; ring
  · rw [vtiQPSpeedSq_def, hdx]
    simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
    field_simp [hρ]; ring
  · rw [vtiSVSpeedSq_def, hdx]
    simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons]
    field_simp [hρ]; ring

end Papers.arxiv_2403_02862
