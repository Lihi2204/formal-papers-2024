module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rabin Poudel, Yasemin Sengul, L. Angela
   Mihai, "Deformation localisation in stretched liquid crystal elastomers", arXiv:2406.05476
   (v1), https://arxiv.org/abs/2406.05476v1, DOI: https://doi.org/10.1007/s42558-024-00063-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.IncompressibleKinematics
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nematic Liquid Crystal Elastomer Constitutive Model

Core constitutive definitions and kinematic identities for incompressible uniaxial nematic liquid
crystal elastomers (LCEs) following Section 2 and Section 3.1 of Poudel, Şengül, and Mihai
(`arXiv:2406.05476v1`).

## Main declarations

- `Papers.arxiv_2406_05476.naturalShapeParam`,
  `Papers.arxiv_2406_05476.naturalShapeParam_def`,
  `Papers.arxiv_2406_05476.naturalShapeParam_pos`,
  `Papers.arxiv_2406_05476.naturalShapeParam_ge_one`,
  `Papers.arxiv_2406_05476.one_lt_naturalShapeParam_iff`.
- `Papers.arxiv_2406_05476.naturalDeformationTensor`,
  `Papers.arxiv_2406_05476.naturalDeformationTensor_def`,
  `Papers.arxiv_2406_05476.naturalDeformationTensor_apply`,
  `Papers.arxiv_2406_05476.naturalDeformationTensor_one`,
  `Papers.arxiv_2406_05476.isSymm_naturalDeformationTensor`,
  `Papers.arxiv_2406_05476.naturalDeformationTensor_mul_inv`,
  `Papers.arxiv_2406_05476.naturalDeformationTensor_inv_mul`,
  `Papers.arxiv_2406_05476.naturalDeformationTensor_inv`,
  `Papers.arxiv_2406_05476.naturalDeformationTensor_isVolumePreserving`.
- `Papers.arxiv_2406_05476.localElasticTensor`,
  `Papers.arxiv_2406_05476.localElasticTensor_def`,
  `Papers.arxiv_2406_05476.localElasticTensor_isVolumePreserving`.
- `Papers.arxiv_2406_05476.lceStrainEnergy`,
  `Papers.arxiv_2406_05476.lceStrainEnergy_def`,
  `Papers.arxiv_2406_05476.lceStrainEnergy_eq_trace`,
  `Papers.arxiv_2406_05476.lceStrainEnergy_eq_sum_eigenvalues`,
  `Papers.arxiv_2406_05476.lceStrainEnergy_neoHookean_limit`,
  `Papers.arxiv_2406_05476.lceStrainEnergy_neoclassical_limit`.
- `Papers.arxiv_2406_05476.frankElasticEnergy`,
  `Papers.arxiv_2406_05476.frankElasticEnergy_def`,
  `Papers.arxiv_2406_05476.frankLceStrainEnergy`,
  `Papers.arxiv_2406_05476.frankLceStrainEnergy_def`.

## Source correspondence

- `LCE-localisation-2024.tex` (`arXiv:2406.05476v1`):
  - Section 2: two-network strain-energy function
    `\label{eq:Wlce:nh:nc}`, natural deformation tensor `\label{NLC:eq:G}`, natural shape
    parameter `\label{NLC:eq:aQ}`, local elastic tensor `A = G⁻¹ F G₀`, and neo-Hookean /
    neoclassical limits.
  - Section 3.1: Frank-augmented nematic LCE strain-energy density `\label{eq:Wnlce:nh:nc:f}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_05476

open Matrix Elasticity
open scoped Matrix Matrix.Norms.Frobenius

/-! ### Natural Shape Parameter and Natural Deformation Tensor -/

/-- The natural shape parameter `a = (1 + 2 Q) / (1 - Q)` associated with a scalar uniaxial
nematic order parameter `Q`. -/
noncomputable def naturalShapeParam (Q : ℝ) : ℝ :=
  (1 + 2 * Q) / (1 - Q)

theorem naturalShapeParam_def (Q : ℝ) :
    naturalShapeParam Q = (1 + 2 * Q) / (1 - Q) := by
  simp [naturalShapeParam]

@[simp]
theorem naturalShapeParam_zero : naturalShapeParam 0 = 1 := by
  simp [naturalShapeParam]

theorem naturalShapeParam_pos {Q : ℝ} (hQ0 : -1 / 2 < Q) (hQ1 : Q < 1) :
    0 < naturalShapeParam Q := by
  rw [naturalShapeParam_def]
  apply div_pos <;> linarith

theorem naturalShapeParam_ge_one {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q < 1) :
    1 ≤ naturalShapeParam Q := by
  rw [naturalShapeParam_def, one_le_div (by linarith)]
  linarith

theorem one_lt_naturalShapeParam_iff {Q : ℝ} (hQ1 : Q < 1) :
    1 < naturalShapeParam Q ↔ 0 < Q := by
  rw [naturalShapeParam_def, one_lt_div (by linarith)]
  constructor <;> intro h <;> linarith

/-- The uniaxial natural deformation tensor
`G(a, n) = a ^ (-1 / 6) • I + (a ^ (1 / 3) - a ^ (-1 / 6)) • (n ⊗ n)`
for natural shape parameter `a` and director vector `n : Fin 3 → ℝ`. -/
noncomputable def naturalDeformationTensor (a : ℝ) (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  a ^ (-1 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    (a ^ (1 / 3 : ℝ) - a ^ (-1 / 6 : ℝ)) • Matrix.vecMulVec n n

theorem naturalDeformationTensor_def (a : ℝ) (n : Fin 3 → ℝ) :
    naturalDeformationTensor a n =
      a ^ (-1 / 6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (a ^ (1 / 3 : ℝ) - a ^ (-1 / 6 : ℝ)) • Matrix.vecMulVec n n := by
  simp [naturalDeformationTensor]

@[simp]
theorem naturalDeformationTensor_apply (a : ℝ) (n : Fin 3 → ℝ) (i j : Fin 3) :
    naturalDeformationTensor a n i j =
      a ^ (-1 / 6 : ℝ) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
        (a ^ (1 / 3 : ℝ) - a ^ (-1 / 6 : ℝ)) * (n i * n j) := by
  simp [naturalDeformationTensor, vecMulVec_apply]

@[simp]
theorem naturalDeformationTensor_one (n : Fin 3 → ℝ) :
    naturalDeformationTensor 1 n = 1 := by
  ext i j
  simp [naturalDeformationTensor_apply]

theorem isSymm_naturalDeformationTensor (a : ℝ) (n : Fin 3 → ℝ) :
    (naturalDeformationTensor a n).IsSymm := by
  ext i j
  simp only [transpose_apply, naturalDeformationTensor_apply]
  by_cases hij : i = j
  · subst hij; ring
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji, mul_comm]

private lemma rpow_neg_sixth_mul_inv {a : ℝ} (ha : 0 < a) :
    a ^ (-1 / 6 : ℝ) * a⁻¹ ^ (-1 / 6 : ℝ) = 1 := by
  rw [Real.inv_rpow ha.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos ha _).ne']

private lemma rpow_third_mul_inv {a : ℝ} (ha : 0 < a) :
    a ^ (1 / 3 : ℝ) * a⁻¹ ^ (1 / 3 : ℝ) = 1 := by
  rw [Real.inv_rpow ha.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos ha _).ne']

/-- Right inverse identity `G(a, n) * G(a⁻¹, n) = I` for any positive shape parameter `a` and
unit director `n`. -/
theorem naturalDeformationTensor_mul_inv {a : ℝ} (ha : 0 < a) {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) :
    naturalDeformationTensor a n * naturalDeformationTensor a⁻¹ n = 1 := by
  have hβ : a ^ (-1 / 6 : ℝ) * a⁻¹ ^ (-1 / 6 : ℝ) = 1 := rpow_neg_sixth_mul_inv ha
  have hα : a ^ (1 / 3 : ℝ) * a⁻¹ ^ (1 / 3 : ℝ) = 1 := rpow_third_mul_inv ha
  set β₁ := a ^ (-1 / 6 : ℝ)
  set α₁ := a ^ (1 / 3 : ℝ)
  set β₂ := a⁻¹ ^ (-1 / 6 : ℝ)
  set α₂ := a⁻¹ ^ (1 / 3 : ℝ)
  have hcomb : β₁ * (α₂ - β₂) + (α₁ - β₁) * β₂ + (α₁ - β₁) * (α₂ - β₂) = 0 := by
    linear_combination hα - hβ
  ext i j
  rw [Matrix.mul_apply]
  have hrow :
      ∑ k : Fin 3, naturalDeformationTensor a n i k * naturalDeformationTensor a⁻¹ n k j =
        β₁ * β₂ * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j +
          (β₁ * (α₂ - β₂) + (α₁ - β₁) * β₂ + (α₁ - β₁) * (α₂ - β₂) * (n ⬝ᵥ n)) *
            (n i * n j) := by
    have hsum1 :
        ∑ k : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (n k * n j) = n i * n j := by
      simp [Matrix.one_apply]
    have hsum2 :
        ∑ k : Fin 3, (n i * n k) * (1 : Matrix (Fin 3) (Fin 3) ℝ) k j = n i * n j := by
      simp [Matrix.one_apply]
    have hsum3 :
        ∑ k : Fin 3, (n i * n k) * (n k * n j) = (n ⬝ᵥ n) * (n i * n j) := by
      simp only [dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hexp :
        ∀ k : Fin 3,
          naturalDeformationTensor a n i k * naturalDeformationTensor a⁻¹ n k j =
            β₁ * β₂ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) k j) +
              β₁ * (α₂ - β₂) * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (n k * n j)) +
              (α₁ - β₁) * β₂ * ((n i * n k) * (1 : Matrix (Fin 3) (Fin 3) ℝ) k j) +
              (α₁ - β₁) * (α₂ - β₂) * ((n i * n k) * (n k * n j)) := by
      intro k
      simp only [naturalDeformationTensor_apply]
      dsimp only [β₁, α₁, β₂, α₂]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 :
        ∑ k : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) k j =
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      simpa [Matrix.mul_apply] using
        congrFun (congrFun (Matrix.one_mul (1 : Matrix (Fin 3) (Fin 3) ℝ)) i) j
    rw [h1, hsum1, hsum2, hsum3]
    ring
  rw [hrow, hn, mul_one, hcomb, zero_mul, add_zero, hβ, one_mul]

/-- Left inverse identity `G(a⁻¹, n) * G(a, n) = I` for any positive shape parameter `a` and
unit director `n`. -/
theorem naturalDeformationTensor_inv_mul {a : ℝ} (ha : 0 < a) {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) :
    naturalDeformationTensor a⁻¹ n * naturalDeformationTensor a n = 1 := by
  simpa using naturalDeformationTensor_mul_inv (inv_pos.mpr ha) hn

/-- Explicit inverse formula `(G(a, n))⁻¹ = G(a⁻¹, n)` for `a > 0` and unit director `n`. -/
theorem naturalDeformationTensor_inv {a : ℝ} (ha : 0 < a) {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) :
    (naturalDeformationTensor a n)⁻¹ = naturalDeformationTensor a⁻¹ n :=
  Matrix.inv_eq_right_inv (naturalDeformationTensor_mul_inv ha hn)

private lemma rpow_neg_sixth_sq_mul_third {a : ℝ} (ha : 0 < a) :
    (a ^ (-1 / 6 : ℝ)) ^ 2 * a ^ (1 / 3 : ℝ) = 1 := by
  have h1 : (a ^ (-1 / 6 : ℝ)) ^ 2 = a ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
  rw [h1, ← Real.rpow_add ha]
  norm_num

/-- Every uniaxial natural deformation tensor `G(a, n)` with `a > 0` and unit director `n` is
volume-preserving (`det G(a, n) = 1`). -/
theorem naturalDeformationTensor_isVolumePreserving {a : ℝ} (ha : 0 < a) {n : Fin 3 → ℝ}
    (hn : n ⬝ᵥ n = 1) :
    IsVolumePreserving (naturalDeformationTensor a n) := by
  rw [isVolumePreserving_iff, Matrix.det_fin_three]
  simp only [naturalDeformationTensor_apply, one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
    one_apply_ne, Fin.reduceEq, one_ne_zero, mul_one, mul_zero, zero_add]
  have hdot : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hn
  set β := a ^ (-1 / 6 : ℝ)
  set α := a ^ (1 / 3 : ℝ)
  have halg :
      (β + (α - β) * (n 0 * n 0)) * (β + (α - β) * (n 1 * n 1)) * (β + (α - β) * (n 2 * n 2)) -
        (β + (α - β) * (n 0 * n 0)) * ((α - β) * (n 1 * n 2)) * ((α - β) * (n 2 * n 1)) -
        ((α - β) * (n 0 * n 1)) * ((α - β) * (n 1 * n 0)) * (β + (α - β) * (n 2 * n 2)) +
        ((α - β) * (n 0 * n 1)) * ((α - β) * (n 1 * n 2)) * ((α - β) * (n 2 * n 0)) +
        ((α - β) * (n 0 * n 2)) * ((α - β) * (n 1 * n 0)) * ((α - β) * (n 2 * n 1)) -
        ((α - β) * (n 0 * n 2)) * (β + (α - β) * (n 1 * n 1)) * ((α - β) * (n 2 * n 0)) =
      β ^ 2 * α := by
    calc
      _ = β ^ 3 + β ^ 2 * (α - β) * (n 0 * n 0 + n 1 * n 1 + n 2 * n 2) := by ring
      _ = β ^ 2 * α := by rw [hdot]; ring
  rw [halg]
  exact rpow_neg_sixth_sq_mul_third ha

/-! ### Local Elastic Deformation Tensor and Two-Network Strain Energy -/

/-- The local elastic deformation tensor `A = G⁻¹ * F * G₀` relative to reference and current
natural deformation tensors `G₀` and `G`. -/
noncomputable def localElasticTensor (G₀ G F : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  G⁻¹ * F * G₀

theorem localElasticTensor_def (G₀ G F : Matrix (Fin 3) (Fin 3) ℝ) :
    localElasticTensor G₀ G F = G⁻¹ * F * G₀ := by
  simp [localElasticTensor]

theorem localElasticTensor_isVolumePreserving {G₀ G F : Matrix (Fin 3) (Fin 3) ℝ}
    (hG₀ : IsVolumePreserving G₀) (hG : IsVolumePreserving G) (hF : IsVolumePreserving F) :
    IsVolumePreserving (localElasticTensor G₀ G F) := by
  rw [localElasticTensor_def]
  exact (hG.inv.mul hF).mul hG₀

/-- The two-network incompressible nematic LCE strain-energy function
`W^{(lce)} = (μ⁽¹⁾ / 2) (tr(F Fᵀ) - 3) + (μ⁽²⁾ / 2) (tr(A Aᵀ) - 3)`
expressed via `Elasticity.neoHookeanEnergy` on the macroscopic deformation gradient `F` and local
elastic deformation tensor `A = G⁻¹ F G₀`. -/
noncomputable def lceStrainEnergy (μ₁ μ₂ : ℝ) (F G₀ G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  μ₁ * (neoHookeanEnergy F - 3 / 2) +
    μ₂ * (neoHookeanEnergy (localElasticTensor G₀ G F) - 3 / 2)

theorem lceStrainEnergy_def (μ₁ μ₂ : ℝ) (F G₀ G : Matrix (Fin 3) (Fin 3) ℝ) :
    lceStrainEnergy μ₁ μ₂ F G₀ G =
      μ₁ * (neoHookeanEnergy F - 3 / 2) +
        μ₂ * (neoHookeanEnergy (localElasticTensor G₀ G F) - 3 / 2) := by
  simp [lceStrainEnergy]

private lemma two_mul_neoHookeanEnergy_eq_trace (M : Matrix (Fin 3) (Fin 3) ℝ) :
    2 * neoHookeanEnergy M = (M * Mᵀ).trace := by
  rw [neoHookeanEnergy_eq_half_trace_rightCauchyGreen, Matrix.rightCauchyGreen_def,
    Matrix.trace_mul_comm Mᵀ M]
  ring

/-- Trace representation `W^{(lce)} = (μ⁽¹⁾ / 2) (tr(F Fᵀ) - 3) + (μ⁽²⁾ / 2) (tr(A Aᵀ) - 3)`. -/
theorem lceStrainEnergy_eq_trace (μ₁ μ₂ : ℝ) (F G₀ G : Matrix (Fin 3) (Fin 3) ℝ) :
    lceStrainEnergy μ₁ μ₂ F G₀ G =
      (μ₁ / 2) * ((F * Fᵀ).trace - 3) +
        (μ₂ / 2) * ((localElasticTensor G₀ G F * (localElasticTensor G₀ G F)ᵀ).trace - 3) := by
  rw [lceStrainEnergy_def, ← two_mul_neoHookeanEnergy_eq_trace F,
    ← two_mul_neoHookeanEnergy_eq_trace (localElasticTensor G₀ G F)]
  ring

/-- Eigenvalue representation of the two-network LCE strain energy `W^{(lce)}`:
`W^{(lce)} = (μ⁽¹⁾ / 2) (∑ᵢ λᵢ² - 3) + (μ⁽²⁾ / 2) (∑ᵢ αᵢ² - 3)`, where `λᵢ²` and `αᵢ²` are
the eigenvalues of `F Fᵀ` and `A Aᵀ`, respectively. -/
theorem lceStrainEnergy_eq_sum_eigenvalues (μ₁ μ₂ : ℝ) (F G₀ G : Matrix (Fin 3) (Fin 3) ℝ) :
    lceStrainEnergy μ₁ μ₂ F G₀ G =
      (μ₁ / 2) *
          ((∑ i : Fin 3, (Matrix.isHermitian_mul_conjTranspose_self F).eigenvalues i) - 3) +
        (μ₂ / 2) *
          ((∑ i : Fin 3,
            (Matrix.isHermitian_mul_conjTranspose_self
              (localElasticTensor G₀ G F)).eigenvalues i) - 3) := by
  have htr : ∀ M : Matrix (Fin 3) (Fin 3) ℝ,
      (M * Mᵀ).trace =
        ∑ i : Fin 3, (Matrix.isHermitian_mul_conjTranspose_self M).eigenvalues i := by
    intro M
    have h := (Matrix.isHermitian_mul_conjTranspose_self M).trace_eq_sum_eigenvalues
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
      using h
  rw [lceStrainEnergy_eq_trace, htr F, htr (localElasticTensor G₀ G F)]

/-- When `μ⁽²⁾ = 0`, `W^{(lce)}` reduces to the classical neo-Hookean strain energy for rubber. -/
@[simp]
theorem lceStrainEnergy_neoHookean_limit (μ₁ : ℝ) (F G₀ G : Matrix (Fin 3) (Fin 3) ℝ) :
    lceStrainEnergy μ₁ 0 F G₀ G = μ₁ * (neoHookeanEnergy F - 3 / 2) := by
  simp [lceStrainEnergy_def]

/-- When `μ⁽¹⁾ = 0`, `W^{(lce)}` simplifies to the neoclassical strain energy for nematic LCEs. -/
@[simp]
theorem lceStrainEnergy_neoclassical_limit (μ₂ : ℝ) (F G₀ G : Matrix (Fin 3) (Fin 3) ℝ) :
    lceStrainEnergy 0 μ₂ F G₀ G =
      μ₂ * (neoHookeanEnergy (localElasticTensor G₀ G F) - 3 / 2) := by
  simp [lceStrainEnergy_def]

/-! ### Frank-Augmented Nematic LCE Strain Energy -/

/-- The Frank director-gradient elastic energy density `(k / 2) ‖Fᵀ Grad n‖²`. -/
noncomputable def frankElasticEnergy (k : ℝ) (F gradN : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (k / 2) * ‖Fᵀ * gradN‖ ^ 2

theorem frankElasticEnergy_def (k : ℝ) (F gradN : Matrix (Fin 3) (Fin 3) ℝ) :
    frankElasticEnergy k F gradN = (k / 2) * ‖Fᵀ * gradN‖ ^ 2 := by
  simp [frankElasticEnergy]

/-- The Frank-augmented nematic LCE strain-energy function
`W^{(nlce)} = W^{(lce)} + (k / 2) ‖Fᵀ Grad n‖²`. -/
noncomputable def frankLceStrainEnergy (μ₁ μ₂ k : ℝ)
    (F G₀ G gradN : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  lceStrainEnergy μ₁ μ₂ F G₀ G + frankElasticEnergy k F gradN

theorem frankLceStrainEnergy_def (μ₁ μ₂ k : ℝ) (F G₀ G gradN : Matrix (Fin 3) (Fin 3) ℝ) :
    frankLceStrainEnergy μ₁ μ₂ k F G₀ G gradN =
      lceStrainEnergy μ₁ μ₂ F G₀ G + frankElasticEnergy k F gradN := by
  simp [frankLceStrainEnergy]

end Papers.arxiv_2406_05476
