module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabin Poudel, Yasemin Sengul, L. Angela
   Mihai, "Deformation localisation in stretched liquid crystal elastomers", arXiv:2406.05476
   (v2), https://arxiv.org/abs/2406.05476v2, DOI: https://doi.org/10.1007/s42558-024-00063-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05476.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniaxial Necking Kinematics and Constant-Order Non-Necking

Formalization of Section 2 (`\label{sec:necking}`, equations `(1)`–`(8)`) and Appendix A of
Poudel, Şengül, and Mihai (`arXiv:2406.05476v2`) under standard
Lean axioms:

- Uniaxial tensile kinematics aligned with the nematic director `e₁ = (1, 0, 0)`, diagonal
  representation of `G(a, e₁)`, local elastic deformation tensor `A = G⁻¹ F G₀`, two-network
  uniaxial energy `lceStrainEnergy_uniaxial`, principal-stretch instantiation
  `lcePrincipalStretchEnergy` with vanishing lateral stresses `P₂ = P₃ = 0`, positive axial
  stress `P₁ > 0`, and first Piola–Kirchhoff identity `w'(λ) = P₁`.
- Constant-order non-necking theorem `no_necking_of_constant_order` (`w''(λ) =
  \widetilde{w}''(α) a(Q)⁻²/³ > 0`), two-network specialization
  `no_necking_two_network_lce_constant_order`, and Appendix A neo-Hookean and Mooney–Rivlin
  non-necking corollaries.

## Main declarations

- `Papers.arxiv_2406_05476.e1Director`,
  `Papers.arxiv_2406_05476.uniaxialStretchTensor`,
  `Papers.arxiv_2406_05476.uniaxialStretchTensor_isVolumePreserving`,
  `Papers.arxiv_2406_05476.naturalDeformationTensor_e1_eq_diagonal`,
  `Papers.arxiv_2406_05476.localElasticTensor_uniaxial`,
  `Papers.arxiv_2406_05476.lceStrainEnergy_uniaxial`,
  `Papers.arxiv_2406_05476.piolaStress`,
  `Papers.arxiv_2406_05476.hasDerivAt_uniaxialEnergy_eq_piolaStress`,
  `Papers.arxiv_2406_05476.lcePrincipalStretchEnergy`,
  `Papers.arxiv_2406_05476.lcePrincipalStretchEnergy_uniaxial_eq`,
  `Papers.arxiv_2406_05476.lcePrincipalStretch_lateral_piolaStress_eq_zero`,
  `Papers.arxiv_2406_05476.hasDerivAt_lcePrincipalStretchEnergy_uniaxial`,
  `Papers.arxiv_2406_05476.lcePrincipalStretch_axial_piolaStress_pos`.
- `Papers.arxiv_2406_05476.constantOrderUniaxialEnergy`,
  `Papers.arxiv_2406_05476.hasDerivAt_constantOrderUniaxialEnergy`,
  `Papers.arxiv_2406_05476.hasDerivAt_deriv_constantOrderUniaxialEnergy`,
  `Papers.arxiv_2406_05476.no_necking_of_constant_order`,
  `Papers.arxiv_2406_05476.no_necking_two_network_lce_constant_order`,
  `Papers.arxiv_2406_05476.neoHookeanUniaxialEnergy`,
  `Papers.arxiv_2406_05476.hasDerivAt_neoHookeanUniaxialEnergy`,
  `Papers.arxiv_2406_05476.hasDerivAt_deriv_neoHookeanUniaxialEnergy`,
  `Papers.arxiv_2406_05476.no_necking_neoHookean_lce`,
  `Papers.arxiv_2406_05476.mooneyRivlinUniaxialEnergy`,
  `Papers.arxiv_2406_05476.no_necking_mooneyRivlin_lce`.

## Source correspondence

- `LCE-localisation-2024.tex` (`arXiv:2406.05476v2`):
  - Section 2: equations `(1)`–`(8)` and line 158 constant-order claim.
  - Appendix A: constant-order non-necking theorem and neo-Hookean /
    Mooney–Rivlin corollaries.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_05476

open Matrix Elasticity Filter
open scoped Topology

/-! ### 1. Uniaxial Tension Aligned with the Nematic Director -/

/-- The unit nematic director `e₁ = (1, 0, 0)` aligned with the tensile axis. -/
def e1Director : Fin 3 → ℝ := ![1, 0, 0]

theorem e1Director_def : e1Director = ![1, 0, 0] := by simp [e1Director]

@[simp]
theorem e1Director_apply (i : Fin 3) : e1Director i = (![1, 0, 0] : Fin 3 → ℝ) i := by
  simp [e1Director]

@[simp]
theorem e1Director_dot_self : e1Director ⬝ᵥ e1Director = 1 := by
  simp [e1Director_def, dotProduct, Fin.sum_univ_three]

/-- The incompressible uniaxial stretch deformation gradient
`F(λ) = diag(λ, λ⁻¹/², λ⁻¹/²)`. -/
noncomputable def uniaxialStretchTensor (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![lam, lam ^ (-1 / 2 : ℝ), lam ^ (-1 / 2 : ℝ)]

theorem uniaxialStretchTensor_def (lam : ℝ) :
    uniaxialStretchTensor lam =
      Matrix.diagonal ![lam, lam ^ (-1 / 2 : ℝ), lam ^ (-1 / 2 : ℝ)] := by
  simp [uniaxialStretchTensor]

@[simp]
theorem uniaxialStretchTensor_apply (lam : ℝ) (i j : Fin 3) :
    uniaxialStretchTensor lam i j =
      Matrix.diagonal ![lam, lam ^ (-1 / 2 : ℝ), lam ^ (-1 / 2 : ℝ)] i j := by
  simp [uniaxialStretchTensor]

/-- For `λ > 0`, the uniaxial stretch tensor `diag(λ, λ⁻¹/², λ⁻¹/²)` is volume-preserving. -/
theorem uniaxialStretchTensor_isVolumePreserving {lam : ℝ} (hlam : 0 < lam) :
    IsVolumePreserving (uniaxialStretchTensor lam) := by
  rw [isVolumePreserving_iff, uniaxialStretchTensor_def, Matrix.det_diagonal, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hsq : lam ^ (-1 / 2 : ℝ) * lam ^ (-1 / 2 : ℝ) = lam⁻¹ := by
    rw [← Real.rpow_add hlam]
    norm_num [Real.rpow_neg_one]
  rw [mul_assoc, hsq, mul_inv_cancel₀ hlam.ne']

/-- When the nematic director is `e₁ = (1, 0, 0)`, the natural deformation tensor takes the
diagonal form `G(a, e₁) = diag(a¹/³, a⁻¹/⁶, a⁻¹/⁶)`. -/
theorem naturalDeformationTensor_e1_eq_diagonal (a : ℝ) :
    naturalDeformationTensor a e1Director =
      Matrix.diagonal ![a ^ (1 / 3 : ℝ), a ^ (-1 / 6 : ℝ), a ^ (-1 / 6 : ℝ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [naturalDeformationTensor_apply, e1Director_def]

/-- For an isotropic reference state `G₀ = I` and current director `e₁`, the local elastic
deformation tensor `A = G(a, e₁)⁻¹ F(λ) I` equals the uniaxial stretch tensor with effective
stretch `α = λ a⁻¹/³`. -/
theorem localElasticTensor_uniaxial {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    localElasticTensor 1 (naturalDeformationTensor a e1Director)
      (uniaxialStretchTensor lam) =
      uniaxialStretchTensor (lam * a ^ (-1 / 3 : ℝ)) := by
  rw [localElasticTensor_def, Matrix.mul_one,
    naturalDeformationTensor_inv ha e1Director_dot_self,
    naturalDeformationTensor_e1_eq_diagonal a⁻¹,
    uniaxialStretchTensor_def, uniaxialStretchTensor_def, Matrix.diagonal_mul_diagonal]
  have ha1 : (a⁻¹) ^ (1 / 3 : ℝ) = a ^ (-1 / 3 : ℝ) := by
    have hneg : -(1 / 3 : ℝ) = -1 / 3 := by norm_num
    rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, hneg]
  have ha2 : (a⁻¹) ^ (-1 / 6 : ℝ) = a ^ (1 / 6 : ℝ) := by
    have hneg : -(-1 / 6 : ℝ) = 1 / 6 := by norm_num
    rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, hneg]
  have hlat : a ^ (1 / 6 : ℝ) * lam ^ (-1 / 2 : ℝ) =
      (lam * a ^ (-1 / 3 : ℝ)) ^ (-1 / 2 : ℝ) := by
    have hexp : (-1 / 3 : ℝ) * (-1 / 2 : ℝ) = 1 / 6 := by norm_num
    rw [Real.mul_rpow hlam.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le, hexp, mul_comm]
  refine congrArg Matrix.diagonal ?_
  ext i
  fin_cases i
  · dsimp; rw [ha1, mul_comm]
  · dsimp; rw [ha2, hlat]
  · dsimp; rw [ha2, hlat]

private lemma trace_uniaxialStretchTensor_mul_transpose {α : ℝ} (hα : 0 < α) :
    (uniaxialStretchTensor α * (uniaxialStretchTensor α)ᵀ).trace = α ^ 2 + 2 * α⁻¹ := by
  rw [uniaxialStretchTensor_def, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hsq : α ^ (-1 / 2 : ℝ) * α ^ (-1 / 2 : ℝ) = α⁻¹ := by
    rw [← Real.rpow_add hα]
    norm_num [Real.rpow_neg_one]
  rw [hsq]
  ring

/-- Uniaxial specialization of the two-network nematic LCE strain-energy function `W^{(lce)}` for
`F = diag(λ, λ⁻¹/², λ⁻¹/²)`, `G₀ = I`, and `G = G(a, e₁)`. -/
theorem lceStrainEnergy_uniaxial {μ₁ μ₂ a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    lceStrainEnergy μ₁ μ₂ (uniaxialStretchTensor lam) 1
      (naturalDeformationTensor a e1Director) =
      (μ₁ / 2) * (lam ^ 2 + 2 * lam⁻¹ - 3) +
        (μ₂ / 2) * ((lam * a ^ (-1 / 3 : ℝ)) ^ 2 +
          2 * (lam * a ^ (-1 / 3 : ℝ))⁻¹ - 3) := by
  have hα : 0 < lam * a ^ (-1 / 3 : ℝ) := mul_pos hlam (Real.rpow_pos_of_pos ha _)
  rw [lceStrainEnergy_eq_trace, localElasticTensor_uniaxial ha hlam,
    trace_uniaxialStretchTensor_mul_transpose hlam,
    trace_uniaxialStretchTensor_mul_transpose hα]

/-- Principal component `Pᵢ = ∂W/∂λᵢ - p λᵢ⁻¹` of the first Piola–Kirchhoff stress tensor
for an incompressible hyperelastic material with hydrostatic pressure `p`. -/
noncomputable def piolaStress (dWᵢ p lamᵢ : ℝ) : ℝ :=
  dWᵢ - p * lamᵢ⁻¹

theorem piolaStress_def (dWᵢ p lamᵢ : ℝ) :
    piolaStress dWᵢ p lamᵢ = dWᵢ - p * lamᵢ⁻¹ := by simp [piolaStress]

/-- First Piola–Kirchhoff uniaxial stress identity: along the incompressible uniaxial path
`s ↦ (s, s⁻¹/², s⁻¹/²)`, vanishing lateral stresses `P₂ = P₃ = 0` imply
`d/dλ W(λ, λ⁻¹/², λ⁻¹/²) = P₁ = ∂W/∂λ₁ - p λ⁻¹`. -/
theorem hasDerivAt_uniaxialEnergy_eq_piolaStress {W : ℝ × ℝ × ℝ → ℝ}
    {L : ℝ × ℝ × ℝ →L[ℝ] ℝ} {dW₁ dW₂ dW₃ p lam : ℝ} (hlam : 0 < lam)
    (hW : HasFDerivAt W L (lam, lam ^ (-1 / 2 : ℝ), lam ^ (-1 / 2 : ℝ)))
    (hL : ∀ u : ℝ × ℝ × ℝ, L u = dW₁ * u.1 + dW₂ * u.2.1 + dW₃ * u.2.2)
    (hP₂ : piolaStress dW₂ p (lam ^ (-1 / 2 : ℝ)) = 0)
    (hP₃ : piolaStress dW₃ p (lam ^ (-1 / 2 : ℝ)) = 0) :
    HasDerivAt (fun s : ℝ ↦ W (s, s ^ (-1 / 2 : ℝ), s ^ (-1 / 2 : ℝ)))
      (piolaStress dW₁ p lam) lam := by
  have hlat : HasDerivAt (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ))
      ((-1 / 2 : ℝ) * lam ^ (-3 / 2 : ℝ)) lam := by
    have h := Real.hasDerivAt_rpow_const (p := (-1 / 2 : ℝ)) (Or.inl hlam.ne')
    have hexp : (-1 / 2 - 1 : ℝ) = -3 / 2 := by norm_num
    rw [hexp] at h
    exact h
  have hγ : HasDerivAt (fun s : ℝ ↦ (s, s ^ (-1 / 2 : ℝ), s ^ (-1 / 2 : ℝ)))
      ((1 : ℝ), (-1 / 2 : ℝ) * lam ^ (-3 / 2 : ℝ), (-1 / 2 : ℝ) * lam ^ (-3 / 2 : ℝ)) lam :=
    (hasDerivAt_id' lam).prodMk (hlat.prodMk hlat)
  have hcomp := hW.comp_hasDerivAt lam hγ
  refine hcomp.congr_deriv ?_
  rw [hL]
  have hdW₂ : dW₂ = p * (lam ^ (-1 / 2 : ℝ))⁻¹ := sub_eq_zero.mp hP₂
  have hdW₃ : dW₃ = p * (lam ^ (-1 / 2 : ℝ))⁻¹ := sub_eq_zero.mp hP₃
  have hinv_rpow : (lam ^ (-1 / 2 : ℝ))⁻¹ = lam ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg hlam.le]
    norm_num
  have hprod : lam ^ (1 / 2 : ℝ) * ((-1 / 2 : ℝ) * lam ^ (-3 / 2 : ℝ)) =
      (-1 / 2 : ℝ) * lam⁻¹ := by
    calc
      lam ^ (1 / 2 : ℝ) * ((-1 / 2 : ℝ) * lam ^ (-3 / 2 : ℝ))
        = (-1 / 2 : ℝ) * (lam ^ (1 / 2 : ℝ) * lam ^ (-3 / 2 : ℝ)) := by ring
      _ = (-1 / 2 : ℝ) * lam ^ (1 / 2 + (-3 / 2) : ℝ) := by rw [← Real.rpow_add hlam]
      _ = (-1 / 2 : ℝ) * lam⁻¹ := by norm_num [Real.rpow_neg_one]
  rw [hdW₂, hdW₃, hinv_rpow, piolaStress_def]
  calc
    dW₁ * 1 + p * lam ^ (1 / 2 : ℝ) * ((-1 / 2 : ℝ) * lam ^ (-3 / 2 : ℝ)) +
        p * lam ^ (1 / 2 : ℝ) * ((-1 / 2 : ℝ) * lam ^ (-3 / 2 : ℝ))
      = dW₁ + p * (lam ^ (1 / 2 : ℝ) * ((-1 / 2 : ℝ) * lam ^ (-3 / 2 : ℝ))) +
          p * (lam ^ (1 / 2 : ℝ) * ((-1 / 2 : ℝ) * lam ^ (-3 / 2 : ℝ))) := by ring
    _ = dW₁ - p * lam⁻¹ := by rw [hprod]; ring

/-- Principal-stretch representation of the two-network LCE strain-energy function (eq. `(1)`),
with local elastic principal stretches `α₁ = λ₁ a⁻¹/³`, `α₂ = λ₂ a¹/⁶`, `α₃ = λ₃ a¹/⁶`
(eq. `(6)`). -/
noncomputable def lcePrincipalStretchEnergy (μ₁ μ₂ a lam₁ lam₂ lam₃ : ℝ) : ℝ :=
  (μ₁ / 2) * (lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2 - 3) +
    (μ₂ / 2) *
      ((lam₁ * a ^ (-1 / 3 : ℝ)) ^ 2 + (lam₂ * a ^ (1 / 6 : ℝ)) ^ 2 +
        (lam₃ * a ^ (1 / 6 : ℝ)) ^ 2 - 3)

theorem lcePrincipalStretchEnergy_def (μ₁ μ₂ a lam₁ lam₂ lam₃ : ℝ) :
    lcePrincipalStretchEnergy μ₁ μ₂ a lam₁ lam₂ lam₃ =
      (μ₁ / 2) * (lam₁ ^ 2 + lam₂ ^ 2 + lam₃ ^ 2 - 3) +
        (μ₂ / 2) *
          ((lam₁ * a ^ (-1 / 3 : ℝ)) ^ 2 + (lam₂ * a ^ (1 / 6 : ℝ)) ^ 2 +
            (lam₃ * a ^ (1 / 6 : ℝ)) ^ 2 - 3) := by
  simp [lcePrincipalStretchEnergy]

/-- Along the incompressible uniaxial path `(λ, λ⁻¹/², λ⁻¹/²)`, `lcePrincipalStretchEnergy`
agrees identically with the tensorial strain energy `lceStrainEnergy` on
`uniaxialStretchTensor lam`. -/
theorem lcePrincipalStretchEnergy_uniaxial_eq {μ₁ μ₂ a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    lcePrincipalStretchEnergy μ₁ μ₂ a lam (lam ^ (-1 / 2 : ℝ)) (lam ^ (-1 / 2 : ℝ)) =
      lceStrainEnergy μ₁ μ₂ (uniaxialStretchTensor lam) 1
        (naturalDeformationTensor a e1Director) := by
  have hlam_sq : (lam ^ (-1 / 2 : ℝ)) ^ 2 = lam⁻¹ := by
    rw [← Real.rpow_two, ← Real.rpow_mul hlam.le]
    norm_num [Real.rpow_neg_one]
  have ha_sq : (a ^ (1 / 6 : ℝ)) ^ 2 = a ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ha.le]
    norm_num
  have hα_inv : (lam * a ^ (-1 / 3 : ℝ))⁻¹ = lam⁻¹ * a ^ (1 / 3 : ℝ) := by
    rw [mul_inv, ← Real.rpow_neg ha.le]
    norm_num
  rw [lcePrincipalStretchEnergy_def, lceStrainEnergy_uniaxial ha hlam, mul_pow, mul_pow,
    hlam_sq, ha_sq, hα_inv]
  ring

/-- With hydrostatic pressure `p = μ₁ λ⁻¹ + μ₂ λ⁻¹ a¹/³`, the lateral first Piola–Kirchhoff
stresses vanish (`P₂ = P₃ = 0`, eqs. `(7b)`–`(7c)`). -/
theorem lcePrincipalStretch_lateral_piolaStress_eq_zero {μ₁ μ₂ a lam : ℝ} (hlam : 0 < lam) :
    piolaStress ((μ₁ + μ₂ * a ^ (1 / 3 : ℝ)) * lam ^ (-1 / 2 : ℝ))
      (μ₁ * lam⁻¹ + μ₂ * lam⁻¹ * a ^ (1 / 3 : ℝ)) (lam ^ (-1 / 2 : ℝ)) = 0 := by
  rw [piolaStress_def]
  have hinv : (lam ^ (-1 / 2 : ℝ))⁻¹ = lam ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg hlam.le]
    norm_num
  have hmul : lam⁻¹ * lam ^ (1 / 2 : ℝ) = lam ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hlam]
    norm_num
  rw [hinv]
  calc
    (μ₁ + μ₂ * a ^ (1 / 3 : ℝ)) * lam ^ (-1 / 2 : ℝ) -
        (μ₁ * lam⁻¹ + μ₂ * lam⁻¹ * a ^ (1 / 3 : ℝ)) * lam ^ (1 / 2 : ℝ)
      = μ₁ * lam ^ (-1 / 2 : ℝ) + μ₂ * a ^ (1 / 3 : ℝ) * lam ^ (-1 / 2 : ℝ) -
          (μ₁ * (lam⁻¹ * lam ^ (1 / 2 : ℝ)) +
            μ₂ * a ^ (1 / 3 : ℝ) * (lam⁻¹ * lam ^ (1 / 2 : ℝ))) := by ring
    _ = 0 := by rw [hmul]; ring

/-- Concrete uniaxial stress-energy derivative identity (eqs. `(7a)`–`(8)`): applying
`hasDerivAt_uniaxialEnergy_eq_piolaStress` to `lcePrincipalStretchEnergy` at
`p = μ₁ λ⁻¹ + μ₂ λ⁻¹ a¹/³`. -/
theorem hasDerivAt_lcePrincipalStretchEnergy_uniaxial {μ₁ μ₂ a lam : ℝ}
    (ha : 0 < a) (hlam : 0 < lam) :
    HasDerivAt
      (fun s : ℝ ↦ lcePrincipalStretchEnergy μ₁ μ₂ a s (s ^ (-1 / 2 : ℝ)) (s ^ (-1 / 2 : ℝ)))
      (piolaStress (μ₁ * lam + μ₂ * lam * a ^ (-2 / 3 : ℝ))
        (μ₁ * lam⁻¹ + μ₂ * lam⁻¹ * a ^ (1 / 3 : ℝ)) lam) lam := by
  let p₀ : ℝ × ℝ × ℝ := (lam, lam ^ (-1 / 2 : ℝ), lam ^ (-1 / 2 : ℝ))
  have h_u1 : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p₀ := hasFDerivAt_fst
  have h_u2 : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p₀ :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp p₀ hasFDerivAt_snd
  have h_u3 : HasFDerivAt (fun u : ℝ × ℝ × ℝ ↦ u.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p₀ :=
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp p₀ hasFDerivAt_snd
  have h1 := (hasDerivAt_pow 2 p₀.1).comp_hasFDerivAt p₀ h_u1
  have h2 := (hasDerivAt_pow 2 p₀.2.1).comp_hasFDerivAt p₀ h_u2
  have h3 := (hasDerivAt_pow 2 p₀.2.2).comp_hasFDerivAt p₀ h_u3
  have ha_sq1 : (a ^ (-1 / 3 : ℝ)) ^ 2 = a ^ (-2 / 3 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ha.le]
    norm_num
  have ha_sq2 : (a ^ (1 / 6 : ℝ)) ^ 2 = a ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ha.le]
    norm_num
  have hα1 := (hasDerivAt_pow 2 (p₀.1 * a ^ (-1 / 3 : ℝ))).comp_hasFDerivAt p₀
    (h_u1.mul_const (a ^ (-1 / 3 : ℝ)))
  have hα2 := (hasDerivAt_pow 2 (p₀.2.1 * a ^ (1 / 6 : ℝ))).comp_hasFDerivAt p₀
    (h_u2.mul_const (a ^ (1 / 6 : ℝ)))
  have hα3 := (hasDerivAt_pow 2 (p₀.2.2 * a ^ (1 / 6 : ℝ))).comp_hasFDerivAt p₀
    (h_u3.mul_const (a ^ (1 / 6 : ℝ)))
  have hWsum := (((h1.fun_add h2).fun_add h3).sub_const 3).const_mul (μ₁ / 2) |>.fun_add
    ((((hα1.fun_add hα2).fun_add hα3).sub_const 3).const_mul (μ₂ / 2))
  have hW := hWsum.congr_of_eventuallyEq
    (f₁ := fun u : ℝ × ℝ × ℝ ↦ lcePrincipalStretchEnergy μ₁ μ₂ a u.1 u.2.1 u.2.2)
    (Filter.Eventually.of_forall fun u ↦ by
      simp only [Function.comp_apply, lcePrincipalStretchEnergy_def])
  have hlat0 :=
    lcePrincipalStretch_lateral_piolaStress_eq_zero (μ₁ := μ₁) (μ₂ := μ₂) (a := a) hlam
  refine hasDerivAt_uniaxialEnergy_eq_piolaStress (W := fun u ↦
    lcePrincipalStretchEnergy μ₁ μ₂ a u.1 u.2.1 u.2.2) hlam hW (fun u ↦ ?_) hlat0 hlat0
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, p₀]
  rw [← ha_sq1, ← ha_sq2]
  ring

/-- Under `μ₁, μ₂ ≥ 0`, `μ₁ + μ₂ > 0`, `a ≥ 1`, and `λ > a¹/³` (effective stretch
`α = λ a⁻¹/³ > 1`), the axial first Piola–Kirchhoff stress `P₁` (eq. `(7a)`) is strictly
positive. -/
theorem lcePrincipalStretch_axial_piolaStress_pos {μ₁ μ₂ a lam : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ : 0 < μ₁ + μ₂)
    (ha : 1 ≤ a) (hlam : a ^ (1 / 3 : ℝ) < lam) :
    0 < piolaStress (μ₁ * lam + μ₂ * lam * a ^ (-2 / 3 : ℝ))
      (μ₁ * lam⁻¹ + μ₂ * lam⁻¹ * a ^ (1 / 3 : ℝ)) lam := by
  have ha_pos : 0 < a := by linarith
  have ha13_ge : 1 ≤ a ^ (1 / 3 : ℝ) := Real.one_le_rpow ha (by norm_num)
  have hlam_gt1 : 1 < lam := lt_of_le_of_lt ha13_ge hlam
  have ha_neg13_pos : 0 < a ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos ha_pos _
  have ha_prod : a ^ (1 / 3 : ℝ) * a ^ (-1 / 3 : ℝ) = 1 := by
    rw [← Real.rpow_add ha_pos]
    norm_num
  let α : ℝ := lam * a ^ (-1 / 3 : ℝ)
  have hα_gt1 : 1 < α := by
    calc
      1 = a ^ (1 / 3 : ℝ) * a ^ (-1 / 3 : ℝ) := ha_prod.symm
      _ < lam * a ^ (-1 / 3 : ℝ) := mul_lt_mul_of_pos_right hlam ha_neg13_pos
  have hlam_inv_lt1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam_gt1
  have hα_inv_lt1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα_gt1
  have ht1 : 0 < lam - lam⁻¹ ^ 2 := by
    have hsq : lam⁻¹ ^ 2 < 1 := by nlinarith [inv_pos.mpr (by linarith : 0 < lam)]
    linarith
  have ht2 : 0 < α - α⁻¹ ^ 2 := by
    have hsq : α⁻¹ ^ 2 < 1 := by nlinarith [inv_pos.mpr (by linarith : 0 < α)]
    linarith
  have hcsq : a ^ (-2 / 3 : ℝ) = (a ^ (-1 / 3 : ℝ)) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul ha_pos.le]
    norm_num
  have hinv : a ^ (1 / 3 : ℝ) = (a ^ (-1 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg ha_pos.le]
    norm_num
  have halg : piolaStress (μ₁ * lam + μ₂ * lam * a ^ (-2 / 3 : ℝ))
      (μ₁ * lam⁻¹ + μ₂ * lam⁻¹ * a ^ (1 / 3 : ℝ)) lam =
      μ₁ * (lam - lam⁻¹ ^ 2) + μ₂ * a ^ (-1 / 3 : ℝ) * (α - α⁻¹ ^ 2) := by
    rw [piolaStress_def]
    dsimp only [α]
    rw [hcsq, hinv]
    field_simp [ha_neg13_pos.ne']
    ring
  rw [halg]
  by_cases hμ₁0 : μ₁ = 0
  · subst hμ₁0
    have hμ₂_pos : 0 < μ₂ := by linarith
    have hterm2 : 0 < μ₂ * a ^ (-1 / 3 : ℝ) * (α - α⁻¹ ^ 2) :=
      mul_pos (mul_pos hμ₂_pos ha_neg13_pos) ht2
    linarith
  · have hμ₁_pos : 0 < μ₁ := lt_of_le_of_ne hμ₁ (Ne.symm hμ₁0)
    have hterm1 : 0 < μ₁ * (lam - lam⁻¹ ^ 2) := mul_pos hμ₁_pos ht1
    have hterm2 : 0 ≤ μ₂ * a ^ (-1 / 3 : ℝ) * (α - α⁻¹ ^ 2) :=
      mul_nonneg (mul_nonneg hμ₂ ha_neg13_pos.le) ht2.le
    linarith

/-! ### 2. Constant-Order Non-Necking Theorem and Corollaries -/

/-- The uniaxial strain-energy function `w(λ) = \widetilde{w}(λ a(Q)⁻¹/³)` of an incompressible
nematic LCE with constant scalar order parameter `Q`. -/
noncomputable def constantOrderUniaxialEnergy (wTilde : ℝ → ℝ) (Q lam : ℝ) : ℝ :=
  wTilde (lam * (naturalShapeParam Q) ^ (-1 / 3 : ℝ))

theorem constantOrderUniaxialEnergy_def (wTilde : ℝ → ℝ) (Q lam : ℝ) :
    constantOrderUniaxialEnergy wTilde Q lam =
      wTilde (lam * (naturalShapeParam Q) ^ (-1 / 3 : ℝ)) := by
  simp [constantOrderUniaxialEnergy]

/-- First-derivative chain rule `dw/dλ = (d\widetilde{w}/dα) a(Q)⁻¹/³` for a constant-order
nematic LCE. -/
theorem hasDerivAt_constantOrderUniaxialEnergy {wTilde : ℝ → ℝ} {Q lam dw : ℝ}
    (hw : HasDerivAt wTilde dw (lam * (naturalShapeParam Q) ^ (-1 / 3 : ℝ))) :
    HasDerivAt (constantOrderUniaxialEnergy wTilde Q)
      (dw * (naturalShapeParam Q) ^ (-1 / 3 : ℝ)) lam := by
  have hlin :
      HasDerivAt (fun s : ℝ ↦ s * (naturalShapeParam Q) ^ (-1 / 3 : ℝ))
        (1 * (naturalShapeParam Q) ^ (-1 / 3 : ℝ)) lam :=
    (hasDerivAt_id' lam).mul_const _
  rw [one_mul] at hlin
  exact hw.comp lam hlin

/-- Second-derivative chain rule `d²w/dλ² = (d²\widetilde{w}/dα²) a(Q)⁻²/³` for a constant-order
nematic LCE. -/
theorem hasDerivAt_deriv_constantOrderUniaxialEnergy {wTilde dw : ℝ → ℝ} {Q lam d2w : ℝ}
    (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) (hlam : 0 < lam)
    (hw : ∀ x > 0, HasDerivAt wTilde (dw x) x)
    (hdw : HasDerivAt dw d2w (lam * (naturalShapeParam Q) ^ (-1 / 3 : ℝ))) :
    HasDerivAt (deriv (constantOrderUniaxialEnergy wTilde Q))
      (d2w * (naturalShapeParam Q) ^ (-2 / 3 : ℝ)) lam := by
  set c := (naturalShapeParam Q) ^ (-1 / 3 : ℝ)
  have ha : 0 < naturalShapeParam Q := naturalShapeParam_pos (by linarith) hQ1
  have hc : 0 < c := Real.rpow_pos_of_pos ha _
  have hev : deriv (constantOrderUniaxialEnergy wTilde Q) =ᶠ[nhds lam] fun s ↦ dw (s * c) * c := by
    filter_upwards [eventually_gt_nhds hlam] with s hs
    exact (hasDerivAt_constantOrderUniaxialEnergy (hw (s * c) (mul_pos hs hc))).deriv
  have hlin : HasDerivAt (fun s : ℝ ↦ s * c) (1 * c) lam := (hasDerivAt_id' lam).mul_const c
  rw [one_mul] at hlin
  have hcomp : HasDerivAt (fun s : ℝ ↦ dw (s * c) * c) ((d2w * c) * c) lam :=
    (hdw.comp lam hlin).mul_const c
  have hcc : c * c = (naturalShapeParam Q) ^ (-2 / 3 : ℝ) := by
    dsimp only [c]
    rw [← Real.rpow_add ha]
    norm_num
  have hderiv_eq : (d2w * c) * c = d2w * (naturalShapeParam Q) ^ (-2 / 3 : ℝ) := by
    rw [mul_assoc, hcc]
  exact (hderiv_eq ▸ hcomp).congr_of_eventuallyEq hev

/-- Appendix A constant-order non-necking theorem: if `Q ∈ [0, 1)` is constant and the
underlying polymeric uniaxial energy `\widetilde{w}` satisfies `\widetilde{w}''(α) > 0`, then
`w''(λ) > 0` for all `λ > 0`, so necking cannot form. -/
theorem no_necking_of_constant_order {wTilde dw : ℝ → ℝ} {Q lam d2w : ℝ}
    (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) (hlam : 0 < lam)
    (hw : ∀ x > 0, HasDerivAt wTilde (dw x) x)
    (hdw : HasDerivAt dw d2w (lam * (naturalShapeParam Q) ^ (-1 / 3 : ℝ)))
    (hd2w : 0 < d2w) :
    0 < deriv (deriv (constantOrderUniaxialEnergy wTilde Q)) lam := by
  have h2 := hasDerivAt_deriv_constantOrderUniaxialEnergy hQ0 hQ1 hlam hw hdw
  rw [h2.deriv]
  have ha : 0 < naturalShapeParam Q := naturalShapeParam_pos (by linarith) hQ1
  exact mul_pos hd2w (Real.rpow_pos_of_pos ha _)

/-- Uniaxial strain-energy function `\widetilde{w}_{NH}(α) = (μ / 2)(α² + 2 α⁻¹ - 3)` of an
incompressible neo-Hookean hyperelastic network. -/
noncomputable def neoHookeanUniaxialEnergy (μ α : ℝ) : ℝ :=
  (μ / 2) * (α ^ 2 + 2 * α⁻¹ - 3)

theorem neoHookeanUniaxialEnergy_def (μ α : ℝ) :
    neoHookeanUniaxialEnergy μ α = (μ / 2) * (α ^ 2 + 2 * α⁻¹ - 3) := by
  simp [neoHookeanUniaxialEnergy]

/-- Neoclassical LCE uniaxial energy coincides with `constantOrderUniaxialEnergy` applied to
the neo-Hookean uniaxial energy. -/
theorem lceStrainEnergy_neoclassical_uniaxial_eq {μ Q lam : ℝ}
    (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) (hlam : 0 < lam) :
    lceStrainEnergy 0 μ (uniaxialStretchTensor lam) 1
      (naturalDeformationTensor (naturalShapeParam Q) e1Director) =
      constantOrderUniaxialEnergy (neoHookeanUniaxialEnergy μ) Q lam := by
  have ha : 0 < naturalShapeParam Q := naturalShapeParam_pos (by linarith) hQ1
  rw [lceStrainEnergy_uniaxial ha hlam, constantOrderUniaxialEnergy_def,
    neoHookeanUniaxialEnergy_def]
  ring

/-- First derivative of the uniaxial neo-Hookean energy for `α > 0`:
`d\widetilde{w}_{NH}/dα = μ (α - α⁻²)`. -/
theorem hasDerivAt_neoHookeanUniaxialEnergy (μ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (neoHookeanUniaxialEnergy μ) (μ * (α - α ^ (-2 : ℝ))) α := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * α) α := by
    simpa using (hasDerivAt_id' α).fun_pow 2
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x⁻¹) (2 * (-1 / α ^ 2)) α :=
    ((hasDerivAt_id' α).fun_inv hα.ne').const_mul 2
  have h3 : HasDerivAt (fun x : ℝ ↦ (μ / 2) * (x ^ 2 + 2 * x⁻¹ - 3))
      ((μ / 2) * (2 * α + 2 * (-1 / α ^ 2))) α :=
    ((h1.fun_add h2).sub_const 3).const_mul (μ / 2)
  have hpow : (α ^ 2)⁻¹ = α ^ (-2 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_neg hα.le]
  have heq : (μ / 2) * (2 * α + 2 * (-1 / α ^ 2)) = μ * (α - α ^ (-2 : ℝ)) := by
    rw [neg_div, one_div, hpow]
    ring
  have hfun : neoHookeanUniaxialEnergy μ =
      fun x : ℝ ↦ (μ / 2) * (x ^ 2 + 2 * x⁻¹ - 3) := by
    funext x; exact neoHookeanUniaxialEnergy_def μ x
  rw [hfun]
  exact heq ▸ h3

/-- Derivative of the uniaxial neo-Hookean stress derivative for `α > 0`:
`d/dα (μ (α - α⁻²)) = μ (1 + 2 α⁻³)`. -/
theorem hasDerivAt_deriv_neoHookeanUniaxialEnergy (μ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (fun x : ℝ ↦ μ * (x - x ^ (-2 : ℝ))) (μ * (1 + 2 * α ^ (-3 : ℝ))) α := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (-2 : ℝ)) ((-2 : ℝ) * α ^ (-3 : ℝ)) α := by
    have h := Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl hα.ne')
    have hexp : (-2 - 1 : ℝ) = -3 := by norm_num
    rw [hexp] at h
    exact h
  have h2 : HasDerivAt (fun x : ℝ ↦ μ * (x - x ^ (-2 : ℝ)))
      (μ * (1 - (-2 : ℝ) * α ^ (-3 : ℝ))) α :=
    ((hasDerivAt_id' α).fun_sub h1).const_mul μ
  have heq : μ * (1 - (-2 : ℝ) * α ^ (-3 : ℝ)) = μ * (1 + 2 * α ^ (-3 : ℝ)) := by ring
  exact heq ▸ h2

/-- Second derivative of the uniaxial neo-Hookean energy:
`d²\widetilde{w}_{NH}/dα² = μ (1 + 2 α⁻³)` for `α > 0`. -/
theorem deriv_deriv_neoHookeanUniaxialEnergy {μ α : ℝ} (hα : 0 < α) :
    deriv (deriv (neoHookeanUniaxialEnergy μ)) α = μ * (1 + 2 * α ^ (-3 : ℝ)) := by
  have hev : deriv (neoHookeanUniaxialEnergy μ) =ᶠ[nhds α] fun x ↦ μ * (x - x ^ (-2 : ℝ)) := by
    filter_upwards [eventually_gt_nhds hα] with x hx
    exact (hasDerivAt_neoHookeanUniaxialEnergy μ hx).deriv
  rw [Filter.EventuallyEq.deriv_eq hev]
  exact (hasDerivAt_deriv_neoHookeanUniaxialEnergy μ hα).deriv

theorem deriv_deriv_neoHookeanUniaxialEnergy_pos {μ α : ℝ} (hμ : 0 < μ) (hα : 0 < α) :
    0 < deriv (deriv (neoHookeanUniaxialEnergy μ)) α := by
  rw [deriv_deriv_neoHookeanUniaxialEnergy hα]
  have hpow : 0 < α ^ (-3 : ℝ) := Real.rpow_pos_of_pos hα _
  positivity

/-- Appendix A Corollary 1: a constant-order nematic LCE governed by an incompressible
neo-Hookean network (`μ > 0`) cannot exhibit necking (`w''(λ) > 0`). -/
theorem no_necking_neoHookean_lce {μ Q lam : ℝ}
    (hμ : 0 < μ) (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) (hlam : 0 < lam) :
    0 < deriv (deriv (constantOrderUniaxialEnergy (neoHookeanUniaxialEnergy μ) Q)) lam := by
  have ha : 0 < naturalShapeParam Q := naturalShapeParam_pos (by linarith) hQ1
  have hα : 0 < lam * (naturalShapeParam Q) ^ (-1 / 3 : ℝ) :=
    mul_pos hlam (Real.rpow_pos_of_pos ha _)
  exact no_necking_of_constant_order hQ0 hQ1 hlam
    (fun x hx ↦ hasDerivAt_neoHookeanUniaxialEnergy μ hx)
    (hasDerivAt_deriv_neoHookeanUniaxialEnergy μ hα)
    (mul_pos hμ (by have := Real.rpow_pos_of_pos hα (-3 : ℝ); positivity))

/-- Decomposition of the two-network LCE uniaxial strain energy at constant order `Q ∈ [0, 1)`
into neo-Hookean plus constant-order neoclassical terms. -/
theorem lceStrainEnergy_two_network_uniaxial_eq {μ₁ μ₂ Q lam : ℝ}
    (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) (hlam : 0 < lam) :
    lceStrainEnergy μ₁ μ₂ (uniaxialStretchTensor lam) 1
      (naturalDeformationTensor (naturalShapeParam Q) e1Director) =
      neoHookeanUniaxialEnergy μ₁ lam +
        constantOrderUniaxialEnergy (neoHookeanUniaxialEnergy μ₂) Q lam := by
  have ha : 0 < naturalShapeParam Q := naturalShapeParam_pos (by linarith) hQ1
  rw [lceStrainEnergy_uniaxial ha hlam, neoHookeanUniaxialEnergy_def,
    constantOrderUniaxialEnergy_def, neoHookeanUniaxialEnergy_def]

/-- Section 2 constant-order non-necking theorem for the two-network LCE strain energy: when `Q`
is held constant in `[0, 1)`, `μ₁, μ₂ ≥ 0`, and `μ₁ + μ₂ > 0`, the second derivative of
`λ ↦ W^{(lce)}(F(λ), I, G(a(Q), e₁))` is strictly positive for all `λ > 0`. -/
theorem no_necking_two_network_lce_constant_order {μ₁ μ₂ Q lam : ℝ}
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hμ : 0 < μ₁ + μ₂)
    (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) (hlam : 0 < lam) :
    0 < deriv (deriv (fun s : ℝ ↦ lceStrainEnergy μ₁ μ₂ (uniaxialStretchTensor s) 1
      (naturalDeformationTensor (naturalShapeParam Q) e1Director))) lam := by
  set c := (naturalShapeParam Q) ^ (-1 / 3 : ℝ)
  have ha : 0 < naturalShapeParam Q := naturalShapeParam_pos (by linarith) hQ1
  have hc : 0 < c := Real.rpow_pos_of_pos ha _
  set w : ℝ → ℝ := fun s ↦ neoHookeanUniaxialEnergy μ₁ s +
    constantOrderUniaxialEnergy (neoHookeanUniaxialEnergy μ₂) Q s
  set w' : ℝ → ℝ := fun s ↦ μ₁ * (s - s ^ (-2 : ℝ)) +
    μ₂ * (s * c - (s * c) ^ (-2 : ℝ)) * c
  have hdw : ∀ s > 0, HasDerivAt w (w' s) s := fun s hs ↦
    (hasDerivAt_neoHookeanUniaxialEnergy μ₁ hs).fun_add
      (hasDerivAt_constantOrderUniaxialEnergy
        (hasDerivAt_neoHookeanUniaxialEnergy μ₂ (mul_pos hs hc)))
  have hev_d : deriv (fun s : ℝ ↦ lceStrainEnergy μ₁ μ₂ (uniaxialStretchTensor s) 1
      (naturalDeformationTensor (naturalShapeParam Q) e1Director)) =ᶠ[nhds lam] w' := by
    filter_upwards [eventually_gt_nhds hlam] with s hs
    have hlocal : (fun t : ℝ ↦ lceStrainEnergy μ₁ μ₂ (uniaxialStretchTensor t) 1
        (naturalDeformationTensor (naturalShapeParam Q) e1Director)) =ᶠ[nhds s] w := by
      filter_upwards [eventually_gt_nhds hs] with t ht
      exact lceStrainEnergy_two_network_uniaxial_eq hQ0 hQ1 ht
    rw [hlocal.deriv_eq, (hdw s hs).deriv]
  have hlin : HasDerivAt (fun s : ℝ ↦ s * c) c lam := by
    simpa using (hasDerivAt_id' lam).mul_const c
  have h2 : HasDerivAt (fun s : ℝ ↦ μ₂ * (s * c - (s * c) ^ (-2 : ℝ)) * c)
      (μ₂ * (1 + 2 * (lam * c) ^ (-3 : ℝ)) * c * c) lam := by
    simpa [mul_assoc] using
      ((hasDerivAt_deriv_neoHookeanUniaxialEnergy μ₂ (mul_pos hlam hc)).comp lam hlin).mul_const c
  rw [hev_d.deriv_eq, ((hasDerivAt_deriv_neoHookeanUniaxialEnergy μ₁ hlam).fun_add h2).deriv]
  have hp1 : 0 < 1 + 2 * lam ^ (-3 : ℝ) := by
    have := Real.rpow_pos_of_pos hlam (-3 : ℝ); positivity
  have hp2 : 0 < (1 + 2 * (lam * c) ^ (-3 : ℝ)) * c * c := by
    have := Real.rpow_pos_of_pos (mul_pos hlam hc) (-3 : ℝ); positivity
  by_cases hμ₁0 : μ₁ = 0
  · subst hμ₁0
    have hμ₂_pos : 0 < μ₂ := by linarith
    simpa [mul_assoc] using mul_pos hμ₂_pos hp2
  · have hμ₁_pos : 0 < μ₁ := lt_of_le_of_ne hμ₁ (Ne.symm hμ₁0)
    have ht1 : 0 < μ₁ * (1 + 2 * lam ^ (-3 : ℝ)) := mul_pos hμ₁_pos hp1
    have ht2 : 0 ≤ μ₂ * (1 + 2 * (lam * c) ^ (-3 : ℝ)) * c * c := by
      have : 0 ≤ μ₂ * ((1 + 2 * (lam * c) ^ (-3 : ℝ)) * c * c) := mul_nonneg hμ₂ hp2.le
      linarith
    linarith

/-- Uniaxial strain-energy function
`\widetilde{w}_{MR}(α) = c₁ (α² + 2 α⁻¹ - 3) + c₂ (α⁻² + 2 α - 3)` of an incompressible
Mooney–Rivlin hyperelastic network. -/
noncomputable def mooneyRivlinUniaxialEnergy (c₁ c₂ α : ℝ) : ℝ :=
  c₁ * (α ^ 2 + 2 * α⁻¹ - 3) + c₂ * (α ^ (-2 : ℝ) + 2 * α - 3)

theorem mooneyRivlinUniaxialEnergy_def (c₁ c₂ α : ℝ) :
    mooneyRivlinUniaxialEnergy c₁ c₂ α =
      c₁ * (α ^ 2 + 2 * α⁻¹ - 3) + c₂ * (α ^ (-2 : ℝ) + 2 * α - 3) := by
  simp [mooneyRivlinUniaxialEnergy]

private noncomputable def mooneyRivlinUniaxialDeriv (c₁ c₂ α : ℝ) : ℝ :=
  2 * c₁ * (α - α ^ (-2 : ℝ)) + 2 * c₂ * (1 - α ^ (-3 : ℝ))

private lemma hasDerivAt_mooneyRivlinUniaxialEnergy (c₁ c₂ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (mooneyRivlinUniaxialEnergy c₁ c₂) (mooneyRivlinUniaxialDeriv c₁ c₂ α) α := by
  have h1 : HasDerivAt (fun x : ℝ ↦ c₁ * (x ^ 2 + 2 * x⁻¹ - 3))
      (2 * c₁ * (α - α ^ (-2 : ℝ))) α := by
    have h := hasDerivAt_neoHookeanUniaxialEnergy (2 * c₁) hα
    have hfun : neoHookeanUniaxialEnergy (2 * c₁) =
        fun x : ℝ ↦ c₁ * (x ^ 2 + 2 * x⁻¹ - 3) := by
      funext x
      rw [neoHookeanUniaxialEnergy_def]
      ring
    rwa [hfun] at h
  have hpow2 : HasDerivAt (fun x : ℝ ↦ x ^ (-2 : ℝ)) ((-2 : ℝ) * α ^ (-3 : ℝ)) α := by
    have h := Real.hasDerivAt_rpow_const (p := (-2 : ℝ)) (Or.inl hα.ne')
    have hexp : (-2 - 1 : ℝ) = -3 := by norm_num
    rw [hexp] at h
    exact h
  have h2 : HasDerivAt (fun x : ℝ ↦ c₂ * (x ^ (-2 : ℝ) + 2 * x - 3))
      (2 * c₂ * (1 - α ^ (-3 : ℝ))) α := by
    have h := ((hpow2.fun_add ((hasDerivAt_id' α).const_mul 2)).sub_const 3).const_mul c₂
    refine h.congr_deriv ?_
    ring
  have hfun : mooneyRivlinUniaxialEnergy c₁ c₂ =
      fun x : ℝ ↦ c₁ * (x ^ 2 + 2 * x⁻¹ - 3) + c₂ * (x ^ (-2 : ℝ) + 2 * x - 3) := by
    funext x; exact mooneyRivlinUniaxialEnergy_def c₁ c₂ x
  rw [hfun]
  exact h1.fun_add h2

private lemma hasDerivAt_deriv_mooneyRivlinUniaxialEnergy (c₁ c₂ : ℝ) {α : ℝ} (hα : 0 < α) :
    HasDerivAt (mooneyRivlinUniaxialDeriv c₁ c₂)
      (2 * c₁ * (1 + 2 * α ^ (-3 : ℝ)) + 6 * c₂ * α ^ (-4 : ℝ)) α := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * c₁ * (x - x ^ (-2 : ℝ)))
      (2 * c₁ * (1 + 2 * α ^ (-3 : ℝ))) α :=
    hasDerivAt_deriv_neoHookeanUniaxialEnergy (2 * c₁) hα
  have hpow3 : HasDerivAt (fun x : ℝ ↦ x ^ (-3 : ℝ)) ((-3 : ℝ) * α ^ (-4 : ℝ)) α := by
    have h := Real.hasDerivAt_rpow_const (p := (-3 : ℝ)) (Or.inl hα.ne')
    have hexp : (-3 - 1 : ℝ) = -4 := by norm_num
    rw [hexp] at h
    exact h
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * c₂ * (1 - x ^ (-3 : ℝ)))
      (6 * c₂ * α ^ (-4 : ℝ)) α := by
    have h := (hpow3.const_sub (1 : ℝ)).const_mul (2 * c₂)
    refine h.congr_deriv ?_
    ring
  have hfun : mooneyRivlinUniaxialDeriv c₁ c₂ =
      fun x : ℝ ↦ 2 * c₁ * (x - x ^ (-2 : ℝ)) + 2 * c₂ * (1 - x ^ (-3 : ℝ)) := rfl
  rw [hfun]
  exact h1.fun_add h2

/-- Second derivative of the uniaxial Mooney–Rivlin energy:
`d²\widetilde{w}_{MR}/dα² = 2 c₁ (1 + 2 α⁻³) + 6 c₂ α⁻⁴` for `α > 0`. -/
theorem deriv_deriv_mooneyRivlinUniaxialEnergy {c₁ c₂ α : ℝ} (hα : 0 < α) :
    deriv (deriv (mooneyRivlinUniaxialEnergy c₁ c₂)) α =
      2 * c₁ * (1 + 2 * α ^ (-3 : ℝ)) + 6 * c₂ * α ^ (-4 : ℝ) := by
  have hev : deriv (mooneyRivlinUniaxialEnergy c₁ c₂) =ᶠ[nhds α]
      mooneyRivlinUniaxialDeriv c₁ c₂ := by
    filter_upwards [eventually_gt_nhds hα] with x hx
    exact (hasDerivAt_mooneyRivlinUniaxialEnergy c₁ c₂ hx).deriv
  rw [Filter.EventuallyEq.deriv_eq hev]
  exact (hasDerivAt_deriv_mooneyRivlinUniaxialEnergy c₁ c₂ hα).deriv

theorem deriv_deriv_mooneyRivlinUniaxialEnergy_pos {c₁ c₂ α : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : 0 < c₁ + c₂) (hα : 0 < α) :
    0 < deriv (deriv (mooneyRivlinUniaxialEnergy c₁ c₂)) α := by
  rw [deriv_deriv_mooneyRivlinUniaxialEnergy hα]
  have hp3 : 0 < α ^ (-3 : ℝ) := Real.rpow_pos_of_pos hα _
  have hp4 : 0 < α ^ (-4 : ℝ) := Real.rpow_pos_of_pos hα _
  by_cases hc₁0 : c₁ = 0
  · subst hc₁0
    have hc₂_pos : 0 < c₂ := by linarith
    positivity
  · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc₁0)
    positivity

/-- Appendix A Corollary 2: a constant-order nematic LCE governed by an incompressible
Mooney–Rivlin network (`c₁, c₂ ≥ 0`, `c₁ + c₂ > 0`) cannot exhibit necking (`w''(λ) > 0`). -/
theorem no_necking_mooneyRivlin_lce {c₁ c₂ Q lam : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc : 0 < c₁ + c₂)
    (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) (hlam : 0 < lam) :
    0 < deriv (deriv (constantOrderUniaxialEnergy (mooneyRivlinUniaxialEnergy c₁ c₂) Q)) lam := by
  have ha : 0 < naturalShapeParam Q := naturalShapeParam_pos (by linarith) hQ1
  have hα : 0 < lam * (naturalShapeParam Q) ^ (-1 / 3 : ℝ) :=
    mul_pos hlam (Real.rpow_pos_of_pos ha _)
  have hd2w : 0 < 2 * c₁ * (1 + 2 * (lam * (naturalShapeParam Q) ^ (-1 / 3 : ℝ)) ^ (-3 : ℝ)) +
      6 * c₂ * (lam * (naturalShapeParam Q) ^ (-1 / 3 : ℝ)) ^ (-4 : ℝ) := by
    rw [← deriv_deriv_mooneyRivlinUniaxialEnergy hα]
    exact deriv_deriv_mooneyRivlinUniaxialEnergy_pos hc₁ hc₂ hc hα
  exact no_necking_of_constant_order hQ0 hQ1 hlam
    (fun x hx ↦ hasDerivAt_mooneyRivlinUniaxialEnergy c₁ c₂ hx)
    (hasDerivAt_deriv_mooneyRivlinUniaxialEnergy c₁ c₂ hα)
    hd2w

end Papers.arxiv_2406_05476
