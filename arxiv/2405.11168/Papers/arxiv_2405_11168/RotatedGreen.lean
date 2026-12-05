module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alphonse Finel, "A fast and robust discrete
   FFT-based solver for computational homogenization", arXiv:2405.11168,
   https://arxiv.org/abs/2405.11168v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.GreenSymbol
public import PaperLib.Analysis.Elasticity.Orthotropic
public import PaperLib.Analysis.Elasticity.TensorInvariants
public import Papers.arxiv_2405_11168.RotatedStencil

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic Elasticity Tensor, Rotated Green Operators, and $L_{100}$ Matrix Limits

Formalization of the cubic constitutive model, rotated-scheme displacement and strain Green
tensors, Lippmann–Schwinger equivalence, and leading $L_{100}$ asymptotics from Appendix B
(`sec:appendixB`) of Finel (`arXiv:2405.11168`):
- **Cubic elasticity & rotated Green operators (`CubicAndGreen`)**: `cubicTensor`, Hooke
  symmetries, isotropic limit, Voigt matrix, Born stability, strong ellipticity, `rotInvGreen`,
  `rotGreen`, `rotStrainGreenReal`, `rotStrainGreen`, and `rotStrainGreen_lippmannSchwinger`.
- **Cubic $L_{100}$ matrix limits (`CubicL100Limits`)**: `cubicL100InvGreenLimit`,
  `cubicL100BlockDet` positivity, `cubicL100GreenLimit`, $O(\varepsilon^2)/O(\varepsilon^3)$
  `rotInvGreen` limits, `tendsto_rotGreen_l100Ray`, and `tendsto_rotStrainGreen_l100Ray`.

## Source correspondence

* `main.tex` (`arXiv:2405.11168`), Section `\ref{sec:appendixB}`:
  Eqs. `\eqref{eq:displacement_Lippmann_Schwinger_rotated}`–`\eqref{eq:G_ij_theta}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_11168

open Matrix
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix.Norms.Frobenius

/-! ### 3. Cubic Elasticity Tensor and Rotated-Scheme Green Operators -/

section CubicAndGreen

/-- Three-dimensional cubic elasticity stiffness tensor with Voigt moduli $(C_{11}, C_{12}, C_{44})$
aligned with the Cartesian crystal axes. -/
def cubicTensor (C₁₁ C₁₂ C₄₄ : ℝ) : Elasticity.FourthOrderTensor (Fin 3) := fun i j k l ↦
  C₁₂ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) +
    C₄₄ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) j l +
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i l * (1 : Matrix (Fin 3) (Fin 3) ℝ) j k) +
    (C₁₁ - C₁₂ - 2 * C₄₄) * (if i = j ∧ j = k ∧ k = l then 1 else 0)

theorem cubicTensor_def (C₁₁ C₁₂ C₄₄ : ℝ) : cubicTensor C₁₁ C₁₂ C₄₄ = fun i j k l ↦
    C₁₂ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) +
      C₄₄ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) j l +
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i l * (1 : Matrix (Fin 3) (Fin 3) ℝ) j k) +
      (C₁₁ - C₁₂ - 2 * C₄₄) * (if i = j ∧ j = k ∧ k = l then 1 else 0) := by rfl

@[simp, grind =]
theorem cubicTensor_apply (C₁₁ C₁₂ C₄₄ : ℝ) (i j k l : Fin 3) :
    cubicTensor C₁₁ C₁₂ C₄₄ i j k l =
      C₁₂ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (1 : Matrix (Fin 3) (Fin 3) ℝ) k l) +
        C₄₄ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) j l +
          (1 : Matrix (Fin 3) (Fin 3) ℝ) i l * (1 : Matrix (Fin 3) (Fin 3) ℝ) j k) +
        (C₁₁ - C₁₂ - 2 * C₄₄) * (if i = j ∧ j = k ∧ k = l then 1 else 0) := by rfl

private lemma cubicTensor_ite_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℝ) else 0) = if Q then 1 else 0 := by simp only [h]

theorem hasMinorSymm_cubicTensor (C₁₁ C₁₂ C₄₄ : ℝ) :
    Elasticity.HasMinorSymm (cubicTensor C₁₁ C₁₂ C₄₄) := by
  have h1 : ∀ a b : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) a b =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) b a := fun a b ↦ by simp only [Matrix.one_apply, eq_comm]
  rw [Elasticity.hasMinorSymm_iff]; intro i j k l
  have hij : (j = i ∧ i = k ∧ k = l) ↔ (i = j ∧ j = k ∧ k = l) := by
    constructor <;> rintro ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  have hkl : (i = j ∧ j = l ∧ l = k) ↔ (i = j ∧ j = k ∧ k = l) := by
    constructor <;> rintro ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  exact ⟨by rw [cubicTensor_apply, cubicTensor_apply, h1 j i, cubicTensor_ite_congr hij]; ring,
    by rw [cubicTensor_apply, cubicTensor_apply, h1 l k, cubicTensor_ite_congr hkl]; ring⟩

theorem hasMajorSymm_cubicTensor (C₁₁ C₁₂ C₄₄ : ℝ) :
    Elasticity.HasMajorSymm (cubicTensor C₁₁ C₁₂ C₄₄) := by
  have h1 : ∀ a b : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℝ) a b =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) b a := fun a b ↦ by simp only [Matrix.one_apply, eq_comm]
  rw [Elasticity.hasMajorSymm_iff]; intro i j k l
  have hmaj : (k = l ∧ l = i ∧ i = j) ↔ (i = j ∧ j = k ∧ k = l) := by
    constructor <;> rintro ⟨rfl, rfl, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
  rw [cubicTensor_apply, cubicTensor_apply, h1 k i, h1 l j, h1 k j, h1 l i,
    cubicTensor_ite_congr hmaj]; ring

theorem isHookeTensor_cubicTensor (C₁₁ C₁₂ C₄₄ : ℝ) :
    Elasticity.IsHookeTensor (cubicTensor C₁₁ C₁₂ C₄₄) :=
  (Elasticity.isHookeTensor_iff).mpr
    ⟨hasMinorSymm_cubicTensor C₁₁ C₁₂ C₄₄, hasMajorSymm_cubicTensor C₁₁ C₁₂ C₄₄⟩

/-- Specialization of `cubicTensor` to isotropic elasticity with bulk modulus `K` and shear
modulus `G`. -/
theorem cubicTensor_isotropic (K G : ℝ) :
    cubicTensor (K + 4 / 3 * G) (K - 2 / 3 * G) G = Elasticity.isotropicElasticity K G := by
  funext i j k l; rw [cubicTensor_apply, Elasticity.isotropicElasticity_fin_three_apply]; ring

/-- The $6 \times 6$ Voigt stiffness matrix of `cubicTensor C₁₁ C₁₂ C₄₄`. -/
theorem voigtMatrixOfTensor_cubicTensor (C₁₁ C₁₂ C₄₄ : ℝ) :
    Elasticity.voigtMatrixOfTensor (cubicTensor C₁₁ C₁₂ C₄₄) =
      Elasticity.orthotropicBlockMatrix
        !![C₁₁, C₁₂, C₁₂; C₁₂, C₁₁, C₁₂; C₁₂, C₁₂, C₁₁] C₄₄ C₄₄ C₄₄ := by
  ext a b
  rcases fin6_eq a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_eq b with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Elasticity.voigtMatrixOfTensor_apply, Elasticity.orthotropicBlockMatrix_def,
      cubicTensor_apply] <;> ring

/-- Born stability criterion: the $6 \times 6$ Voigt stiffness matrix of `cubicTensor C₁₁ C₁₂ C₄₄`
is positive definite iff $C_{44} > 0$, $C_{11} - C_{12} > 0$, and $C_{11} + 2 C_{12} > 0$. -/
theorem posDef_voigtMatrixOfTensor_cubicTensor_iff (C₁₁ C₁₂ C₄₄ : ℝ) :
    (Elasticity.voigtMatrixOfTensor (cubicTensor C₁₁ C₁₂ C₄₄)).PosDef ↔
      0 < C₄₄ ∧ 0 < C₁₁ - C₁₂ ∧ 0 < C₁₁ + 2 * C₁₂ := by
  rw [voigtMatrixOfTensor_cubicTensor, Elasticity.posDef_orthotropicBlockMatrix_iff,
    Elasticity.posDef_iff_isSylvesterPosDef3, Elasticity.isSylvesterPosDef3_iff]
  set A : Matrix (Fin 3) (Fin 3) ℝ := !![C₁₁, C₁₂, C₁₂; C₁₂, C₁₁, C₁₂; C₁₂, C₁₂, C₁₁]
  have hsym : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h00 : A 0 0 = C₁₁ := rfl
  have hΔ2 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = (C₁₁ - C₁₂) * (C₁₁ + C₁₂) := by
    change C₁₁ * C₁₁ - C₁₂ * C₁₂ = _; ring
  have hdet : A.det = (C₁₁ - C₁₂) ^ 2 * (C₁₁ + 2 * C₁₂) := by
    rw [Matrix.det_fin_three]; change C₁₁ * C₁₁ * C₁₁ - C₁₁ * C₁₂ * C₁₂ - C₁₂ * C₁₂ * C₁₁ +
      C₁₂ * C₁₂ * C₁₂ + C₁₂ * C₁₂ * C₁₂ - C₁₂ * C₁₁ * C₁₂ = _; ring
  rw [hΔ2, h00, hdet]; refine ⟨?_, fun ⟨h4, hs, ha⟩ ↦ ⟨⟨hsym, by linarith,
    mul_pos hs (by linarith), mul_pos (sq_pos_of_pos hs) ha⟩, h4, h4, h4⟩⟩
  rintro ⟨⟨_, _, h2, h3⟩, h4, _, _⟩
  have hne : C₁₁ - C₁₂ ≠ 0 := fun hz ↦ by rw [hz, zero_mul] at h2; linarith
  refine ⟨h4, ?_, by have := sq_pos_of_ne_zero hne; nlinarith⟩
  by_contra hle; push Not at hle
  linarith [show C₁₁ + C₁₂ < 0 by nlinarith [lt_of_le_of_ne hle hne]]

/-- Explicit closed-form acoustic tensor of `cubicTensor C₁₁ C₁₂ C₄₄` along any vector `r`. -/
theorem acousticTensor_cubicTensor_eq (C₁₁ C₁₂ C₄₄ : ℝ) (r : Fin 3 → ℝ) :
    Elasticity.acousticTensor (cubicTensor C₁₁ C₁₂ C₄₄) r =
      !![C₁₁ * r 0 ^ 2 + C₄₄ * (r 1 ^ 2 + r 2 ^ 2), (C₁₂ + C₄₄) * r 0 * r 1,
          (C₁₂ + C₄₄) * r 0 * r 2;
        (C₁₂ + C₄₄) * r 0 * r 1, C₁₁ * r 1 ^ 2 + C₄₄ * (r 0 ^ 2 + r 2 ^ 2),
          (C₁₂ + C₄₄) * r 1 * r 2;
        (C₁₂ + C₄₄) * r 0 * r 2, (C₁₂ + C₄₄) * r 1 * r 2,
          C₁₁ * r 2 ^ 2 + C₄₄ * (r 0 ^ 2 + r 1 ^ 2)] := by
  ext i k; rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq k with rfl | rfl | rfl <;>
    simp [Elasticity.acousticTensor_apply, cubicTensor_apply, Fin.sum_univ_three] <;> ring

private lemma infinitesimalStrain_rankOne_ne_zero {v r : Fin 3 → ℝ} (hv : v ≠ 0) (hr : r ≠ 0) :
    Matrix.infinitesimalStrain (Matrix.of fun i j ↦ v i * r j) ≠ 0 := by
  intro h; rcases Function.ne_iff.mp hv with ⟨i, hi⟩; rcases Function.ne_iff.mp hr with ⟨j, hj⟩
  have hij := congrFun (congrFun h i) j
  have hii := congrFun (congrFun h i) i; have hjj := congrFun (congrFun h j) j
  simp only [Matrix.infinitesimalStrain_apply, Matrix.of_apply, Matrix.zero_apply] at hij hii hjj
  have hri : r i = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hi
  have hvj : v j = 0 := (mul_eq_zero.mp (by linarith)).resolve_right hj
  rw [hri, hvj] at hij; exact mul_ne_zero hi hj (by linarith)

/-- Strong ellipticity of `cubicTensor` under Born stability. -/
theorem posDef_acousticTensor_cubicTensor {C₁₁ C₁₂ C₄₄ : ℝ}
    (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + 2 * C₁₂)
    {r : Fin 3 → ℝ} (hr : r ≠ 0) :
    (Elasticity.acousticTensor (cubicTensor C₁₁ C₁₂ C₄₄) r).PosDef := by
  have hpd6 := (posDef_voigtMatrixOfTensor_cubicTensor_iff C₁₁ C₁₂ C₄₄).mpr ⟨h44, hsub, hadd⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (Elasticity.isSymm_acousticTensor (hasMajorSymm_cubicTensor C₁₁ C₁₂ C₄₄) r)) fun v hv ↦ ?_
  rw [star_trivial, Elasticity.dotProduct_mulVec_acousticTensor]
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ v i * r j
  set E : Matrix (Fin 3) (Fin 3) ℝ := Matrix.infinitesimalStrain M
  have hE_sym : E.IsSymm := Matrix.isSymm_infinitesimalStrain M
  have hminor := hasMinorSymm_cubicTensor C₁₁ C₁₂ C₄₄
  have hinner : ⟪M, Elasticity.applyMatrix (cubicTensor C₁₁ C₁₂ C₄₄) M⟫_ℝ =
      2 * Elasticity.hookeStoredEnergy (cubicTensor C₁₁ C₁₂ C₄₄) E := by
    rw [← Elasticity.applyMatrix_infinitesimalStrain_of_hasMinorSymm hminor M]
    set S : Matrix (Fin 3) (Fin 3) ℝ := Elasticity.applyMatrix (cubicTensor C₁₁ C₁₂ C₄₄) E
    have hS : S.IsSymm := Elasticity.applyMatrix_isSymm hminor E
    have hMe : ⟪M, S⟫_ℝ = ⟪E, S⟫_ℝ := by
      simp only [Matrix.frobenius_real_inner_eq_sum_mul, E, Matrix.infinitesimalStrain_apply]
      have htr : ∑ i : Fin 3, ∑ j : Fin 3, M j i * S i j =
          ∑ i : Fin 3, ∑ j : Fin 3, M i j * S i j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by rw [hS.apply j i]
      simp_rw [show ∀ i j : Fin 3, (1 / 2 : ℝ) * (M i j + M j i) * S i j =
          (1 / 2 : ℝ) * (M i j * S i j) + (1 / 2 : ℝ) * (M j i * S i j) from fun _ _ ↦ by ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]; rw [htr]; ring
    rw [hMe, Elasticity.hookeStoredEnergy_def, real_inner_comm]; ring
  rw [hinner, Elasticity.hookeStoredEnergy_eq_voigt_quad hminor hE_sym]
  let x : Fin 6 → ℝ := fun a ↦ Elasticity.voigtMult a * Elasticity.voigtVec E a
  have hx : x ≠ 0 := fun h0 ↦ by
    have hv0 : Elasticity.voigtVec E = 0 := funext fun a ↦
      (mul_eq_zero.mp (congrFun h0 a)).resolve_left (by fin_cases a <;> norm_num)
    have hE0 : E = 0 := by
      rw [← Elasticity.voigtToMatrix_voigtVec hE_sym, hv0, ← Elasticity.voigtVec_zero,
        Elasticity.voigtToMatrix_voigtVec Matrix.isSymm_zero]
    exact infinitesimalStrain_rankOne_ne_zero hv hr hE0
  have hxeq : 2 * ((1 / 2 : ℝ) * ∑ a : Fin 6, ∑ b : Fin 6,
      x a * Elasticity.voigtMatrixOfTensor (cubicTensor C₁₁ C₁₂ C₄₄) a b * x b) =
      star x ⬝ᵥ (Elasticity.voigtMatrixOfTensor (cubicTensor C₁₁ C₁₂ C₄₄) *ᵥ x) := by
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul]
    simp only [star_trivial, dotProduct, Matrix.mulVec]; exact Finset.sum_congr rfl fun a _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hxeq]; exact hpd6.dotProduct_mulVec_pos hx

/-- Inverse displacement Green operator $\underline{\underline{\Omega}}(\underline{q})^{-1}$
from Eq. `eq:inverse_displacement_Green_function_rotated`. -/
noncomputable def rotInvGreen (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.acousticTensor lam0 ((2 : ℝ) • rotRealDir q)

theorem rotInvGreen_def (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ) :
    rotInvGreen lam0 q = Elasticity.acousticTensor lam0 ((2 : ℝ) • rotRealDir q) := by rfl
@[simp, grind =]
theorem rotInvGreen_apply (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ)
    (i k : Fin 3) :
    rotInvGreen lam0 q i k = Elasticity.acousticTensor lam0 ((2 : ℝ) • rotRealDir q) i k := by rfl

/-- Exact equality with $\sum_{j,l} \overline{D_j(\underline{q})} \lambda^0_{ijkl}
D_l(\underline{q})$ (Eq. `eq:inverse_displacement_Green_function_rotated`). -/
theorem rotInvGreen_eq_complex_sum (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) (i k : Fin 3) :
    (rotInvGreen lam0 q i k : ℂ) =
      ∑ j : Fin 3, ∑ l : Fin 3, star (rotSymbol q j) * (lam0 i j k l : ℂ) * rotSymbol q l := by
  rw [rotInvGreen_apply, Elasticity.acousticTensor_apply]; push_cast
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hs : (((2 : ℝ) • rotRealDir q) j : ℂ) * (lam0 i j k l : ℂ) *
      (((2 : ℝ) • rotRealDir q) l : ℂ) =
      (rotSymbol q l * star (rotSymbol q j)) * (lam0 i j k l : ℂ) := by
    rw [rotSymbol_mul_star]; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [hs]; ring

/-- Rotated-scheme displacement Green operator $\underline{\underline{\Omega}}(\underline{q})$,
set to zero when `rotSymbol q = 0`. -/
noncomputable def rotGreen (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  if rotSymbol q = 0 then 0 else (rotInvGreen lam0 q)⁻¹

theorem rotGreen_def (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ) :
    rotGreen lam0 q = if rotSymbol q = 0 then 0 else (rotInvGreen lam0 q)⁻¹ := by rfl
@[simp, grind =]
theorem rotGreen_apply (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ)
    (i k : Fin 3) :
    rotGreen lam0 q i k = (if rotSymbol q = 0 then 0 else (rotInvGreen lam0 q)⁻¹) i k := by rfl

theorem rotInvGreen_of_rotSymbol_eq_zero (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    {q : Fin 3 → ℝ} (hq : rotSymbol q = 0) : rotInvGreen lam0 q = 0 := by
  rw [rotInvGreen_def, (rotSymbol_eq_zero_iff_rotRealDir_eq_zero q).mp hq, smul_zero,
    Elasticity.acousticTensor_zero_right]

theorem rotGreen_eq_inv (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ) :
    rotGreen lam0 q = (rotInvGreen lam0 q)⁻¹ := by
  rw [rotGreen_def]; split_ifs with hq
  · rw [rotInvGreen_of_rotSymbol_eq_zero lam0 hq, matrix_inv_zero_fin_three]
  · rfl

/-- Real-valued strain Green tensor of the rotated scheme. -/
noncomputable def rotStrainGreenReal (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) : Elasticity.FourthOrderTensor (Fin 3) := fun i j k l ↦
  let r := (2 : ℝ) • rotRealDir q; let Ω := rotGreen lam0 q
  (1 / 4 : ℝ) * (r i * Ω j k * r l + r j * Ω i k * r l + r i * Ω j l * r k + r j * Ω i l * r k)

theorem rotStrainGreenReal_def (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ) :
    rotStrainGreenReal lam0 q = fun i j k l ↦ let r := (2 : ℝ) • rotRealDir q;
      let Ω := rotGreen lam0 q; (1 / 4 : ℝ) * (r i * Ω j k * r l + r j * Ω i k * r l +
        r i * Ω j l * r k + r j * Ω i l * r k) := by rfl
@[simp, grind =]
theorem rotStrainGreenReal_apply (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ)
    (i j k l : Fin 3) : rotStrainGreenReal lam0 q i j k l = let r := (2 : ℝ) • rotRealDir q;
      let Ω := rotGreen lam0 q; (1 / 4 : ℝ) * (r i * Ω j k * r l + r j * Ω i k * r l +
        r i * Ω j l * r k + r j * Ω i l * r k) := by rfl

/-- Complex strain Green tensor $G_{ijkl}(\underline{q})$ from Eq.
`eq:strain_Green_function_rotated`. -/
noncomputable def rotStrainGreen (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ)
    (i j k l : Fin 3) : ℂ := (1 / 4 : ℂ) *
  (rotSymbol q i * (rotGreen lam0 q j k : ℂ) * star (rotSymbol q l) +
   rotSymbol q j * (rotGreen lam0 q i k : ℂ) * star (rotSymbol q l) +
   rotSymbol q i * (rotGreen lam0 q j l : ℂ) * star (rotSymbol q k) +
   rotSymbol q j * (rotGreen lam0 q i l : ℂ) * star (rotSymbol q k))

theorem rotStrainGreen_def (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ) :
    rotStrainGreen lam0 q = fun i j k l ↦ (1 / 4 : ℂ) * (rotSymbol q i *
      (rotGreen lam0 q j k : ℂ) * star (rotSymbol q l) + rotSymbol q j * (rotGreen lam0 q i k : ℂ)
      * star (rotSymbol q l) + rotSymbol q i * (rotGreen lam0 q j l : ℂ) * star (rotSymbol q k) +
      rotSymbol q j * (rotGreen lam0 q i l : ℂ) * star (rotSymbol q k)) := by rfl
@[simp, grind =]
theorem rotStrainGreen_apply (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ)
    (i j k l : Fin 3) : rotStrainGreen lam0 q i j k l = (1 / 4 : ℂ) * (rotSymbol q i *
      (rotGreen lam0 q j k : ℂ) * star (rotSymbol q l) + rotSymbol q j * (rotGreen lam0 q i k : ℂ)
      * star (rotSymbol q l) + rotSymbol q i * (rotGreen lam0 q j l : ℂ) * star (rotSymbol q k) +
      rotSymbol q j * (rotGreen lam0 q i l : ℂ) * star (rotSymbol q k)) := by rfl

/-- Every component of `rotStrainGreen` is purely real and equals `rotStrainGreenReal`. -/
theorem rotStrainGreen_eq_ofReal (lam0 : Elasticity.FourthOrderTensor (Fin 3)) (q : Fin 3 → ℝ)
    (i j k l : Fin 3) :
    rotStrainGreen lam0 q i j k l = (rotStrainGreenReal lam0 q i j k l : ℂ) := by
  have hterm (a b c d : Fin 3) : rotSymbol q a * (rotGreen lam0 q b c : ℂ) * star (rotSymbol q d) =
      ((((2 : ℝ) • rotRealDir q) a * rotGreen lam0 q b c *
        ((2 : ℝ) • rotRealDir q) d : ℝ) : ℂ) := by
    rw [mul_assoc, mul_comm (rotGreen lam0 q b c : ℂ), ← mul_assoc, rotSymbol_mul_star]
    simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [rotStrainGreen_apply, rotStrainGreenReal_apply, hterm, hterm, hterm, hterm]; push_cast; rfl

theorem hasMinorSymm_rotStrainGreenReal (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    (q : Fin 3 → ℝ) : Elasticity.HasMinorSymm (rotStrainGreenReal lam0 q) := by
  rw [Elasticity.hasMinorSymm_iff]; intro i j k l
  constructor <;> simp only [rotStrainGreenReal_apply] <;> ring

theorem hasMajorSymm_rotStrainGreenReal {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    (hlam : Elasticity.HasMajorSymm lam0) (q : Fin 3 → ℝ) :
    Elasticity.HasMajorSymm (rotStrainGreenReal lam0 q) := by
  have hΩ : (rotGreen lam0 q).IsSymm := by
    rw [rotGreen_eq_inv, Matrix.IsSymm, Matrix.transpose_nonsing_inv, rotInvGreen_def,
      (Elasticity.isSymm_acousticTensor hlam _).eq]
  rw [Elasticity.hasMajorSymm_iff]; intro i j k l
  simp only [rotStrainGreenReal_apply]
  rw [hΩ.apply j k, hΩ.apply i k, hΩ.apply j l, hΩ.apply i l]; ring

/-- Equivalence of the displacement-based and strain-based rotated Lippmann–Schwinger equations
(Eqs. `eq:displacement_Lippmann_Schwinger_rotated` and `eq:stain_Lippmann_Schwinger_rotated`). -/
theorem rotStrainGreen_lippmannSchwinger (lam0 : Elasticity.FourthOrderTensor (Fin 3))
    {q : Fin 3 → ℝ} (hdet : (rotInvGreen lam0 q).det ≠ 0)
    {τ : Matrix (Fin 3) (Fin 3) ℂ} (hτ : τ.IsSymm) {u : Fin 3 → ℂ}
    (hu : (rotInvGreen lam0 q).map Complex.ofReal *ᵥ u = -(τ *ᵥ star (rotSymbol q))) :
    symmProd (rotSymbol q) u =
      -Matrix.of fun i j ↦ ∑ k : Fin 3, ∑ l : Fin 3, rotStrainGreen lam0 q i j k l * τ k l := by
  have hmul :
      (rotGreen lam0 q).map Complex.ofReal * (rotInvGreen lam0 q).map Complex.ofReal = 1 := by
    have hreal := Matrix.nonsing_inv_mul (rotInvGreen lam0 q) (isUnit_iff_ne_zero.mpr hdet)
    ext i j; have hij := congrArg Complex.ofReal (congrFun (congrFun hreal i) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, rotGreen_eq_inv] at hij ⊢
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal] using hij
  have hu_eq : u = -((rotGreen lam0 q).map Complex.ofReal *ᵥ (τ *ᵥ star (rotSymbol q))) := by
    rw [← Matrix.one_mulVec u, ← hmul, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_neg]
  ext i j; rw [symmProd_apply, hu_eq, Matrix.neg_apply, Matrix.of_apply]
  have h1 (a b : Fin 3) :
      rotSymbol q a * (-((rotGreen lam0 q).map Complex.ofReal *ᵥ (τ *ᵥ star (rotSymbol q)))) b =
        -(∑ k : Fin 3, ∑ l : Fin 3,
          rotSymbol q a * (rotGreen lam0 q b k : ℂ) * star (rotSymbol q l) * τ k l) := by
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.star_apply,
      mul_neg, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hswap (a b : Fin 3) : ∑ k : Fin 3, ∑ l : Fin 3, rotSymbol q a * (rotGreen lam0 q b l : ℂ) *
      star (rotSymbol q k) * τ k l = ∑ k : Fin 3, ∑ l : Fin 3, rotSymbol q a *
      (rotGreen lam0 q b k : ℂ) * star (rotSymbol q l) * τ k l := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by rw [hτ.apply l k]
  rw [h1 i j, h1 j i]
  have hrhs : ∑ k : Fin 3, ∑ l : Fin 3, rotStrainGreen lam0 q i j k l * τ k l = (1 / 4 : ℂ) *
      ∑ k : Fin 3, ∑ l : Fin 3, (rotSymbol q i * (rotGreen lam0 q j k : ℂ) * star (rotSymbol q l) *
        τ k l + rotSymbol q j * (rotGreen lam0 q i k : ℂ) * star (rotSymbol q l) * τ k l +
        rotSymbol q i * (rotGreen lam0 q j l : ℂ) * star (rotSymbol q k) * τ k l +
        rotSymbol q j * (rotGreen lam0 q i l : ℂ) * star (rotSymbol q k) * τ k l) := by
    simp only [rotStrainGreen_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrhs]; simp only [Finset.sum_add_distrib, hswap i j, hswap j i]; ring

end CubicAndGreen

/-! ### 4. Cubic $L_{100}$ Matrix Limits -/

section CubicL100Limits

/-- Leading $3 \times 3$ angular matrix factor of $\varepsilon^{-2}\sin^{-2}\frac{q_1 - \pi}{2}
\underline{\underline{\Omega}}(\underline{q})^{-1}$ along $L_{100}$. -/
noncomputable def cubicL100InvGreenLimit (C₁₁ C₁₂ C₄₄ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![C₄₄, 0, 0;
     0, C₁₁ * Real.cos θ ^ 2 + C₄₄ * Real.sin θ ^ 2, (C₁₂ + C₄₄) * Real.sin θ * Real.cos θ;
     0, (C₁₂ + C₄₄) * Real.sin θ * Real.cos θ, C₁₁ * Real.sin θ ^ 2 + C₄₄ * Real.cos θ ^ 2]

theorem cubicL100InvGreenLimit_def (C₁₁ C₁₂ C₄₄ θ : ℝ) :
    cubicL100InvGreenLimit C₁₁ C₁₂ C₄₄ θ = !![C₄₄, 0, 0;
      0, C₁₁ * Real.cos θ ^ 2 + C₄₄ * Real.sin θ ^ 2, (C₁₂ + C₄₄) * Real.sin θ * Real.cos θ; 0,
      (C₁₂ + C₄₄) * Real.sin θ * Real.cos θ, C₁₁ * Real.sin θ ^ 2 + C₄₄ * Real.cos θ ^ 2] := by rfl
@[simp, grind =]
theorem cubicL100InvGreenLimit_apply (C₁₁ C₁₂ C₄₄ θ : ℝ) (i j : Fin 3) :
    cubicL100InvGreenLimit C₁₁ C₁₂ C₄₄ θ i j = !![C₄₄, 0, 0;
      0, C₁₁ * Real.cos θ ^ 2 + C₄₄ * Real.sin θ ^ 2, (C₁₂ + C₄₄) * Real.sin θ * Real.cos θ; 0,
      (C₁₂ + C₄₄) * Real.sin θ * Real.cos θ,
      C₁₁ * Real.sin θ ^ 2 + C₄₄ * Real.cos θ ^ 2] i j := by rfl

/-- Determinant of the $2 \times 2$ bottom-right block of `cubicL100InvGreenLimit`. -/
noncomputable def cubicL100BlockDet (C₁₁ C₁₂ C₄₄ θ : ℝ) : ℝ :=
  (C₁₁ * Real.cos θ ^ 2 + C₄₄ * Real.sin θ ^ 2) * (C₁₁ * Real.sin θ ^ 2 + C₄₄ * Real.cos θ ^ 2) -
    ((C₁₂ + C₄₄) * Real.sin θ * Real.cos θ) ^ 2

theorem cubicL100BlockDet_def (C₁₁ C₁₂ C₄₄ : ℝ) : cubicL100BlockDet C₁₁ C₁₂ C₄₄ = fun θ ↦
    (C₁₁ * Real.cos θ ^ 2 + C₄₄ * Real.sin θ ^ 2) * (C₁₁ * Real.sin θ ^ 2 + C₄₄ * Real.cos θ ^ 2) -
      ((C₁₂ + C₄₄) * Real.sin θ * Real.cos θ) ^ 2 := by rfl
@[simp, grind =]
theorem cubicL100BlockDet_apply (C₁₁ C₁₂ C₄₄ θ : ℝ) : cubicL100BlockDet C₁₁ C₁₂ C₄₄ θ =
    (C₁₁ * Real.cos θ ^ 2 + C₄₄ * Real.sin θ ^ 2) * (C₁₁ * Real.sin θ ^ 2 + C₄₄ * Real.cos θ ^ 2) -
      ((C₁₂ + C₄₄) * Real.sin θ * Real.cos θ) ^ 2 := by rfl

theorem cubicL100BlockDet_eq (C₁₁ C₁₂ C₄₄ θ : ℝ) :
    cubicL100BlockDet C₁₁ C₁₂ C₄₄ θ = C₁₁ * C₄₄ * (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 +
      (C₁₁ - C₁₂) * (C₁₁ + C₁₂ + 2 * C₄₄) * (Real.sin θ * Real.cos θ) ^ 2 := by
  rw [cubicL100BlockDet_apply]; ring

theorem cubicL100BlockDet_pos {C₁₁ C₁₂ C₄₄ : ℝ} (h11 : 0 < C₁₁) (h44 : 0 < C₄₄)
    (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + C₁₂ + 2 * C₄₄) (θ : ℝ) :
    0 < cubicL100BlockDet C₁₁ C₁₂ C₄₄ θ := by
  rw [cubicL100BlockDet_eq]
  have hpyth : (Real.cos θ ^ 2 - Real.sin θ ^ 2) ^ 2 + 4 * (Real.sin θ * Real.cos θ) ^ 2 = 1 := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  have ha := mul_pos h11 h44; have hb := mul_pos hsub hadd
  have hc1 := sq_nonneg (Real.cos θ ^ 2 - Real.sin θ ^ 2)
  by_cases hz : (Real.sin θ * Real.cos θ) ^ 2 = 0
  · rw [hz] at hpyth ⊢; nlinarith
  · have := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz); nlinarith

theorem det_cubicL100InvGreenLimit (C₁₁ C₁₂ C₄₄ θ : ℝ) :
    (cubicL100InvGreenLimit C₁₁ C₁₂ C₄₄ θ).det = C₄₄ * cubicL100BlockDet C₁₁ C₁₂ C₄₄ θ := by
  rw [Matrix.det_fin_three, cubicL100BlockDet_apply]
  simp only [cubicL100InvGreenLimit_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Explicit inverse `cubicL100GreenLimit` of `cubicL100InvGreenLimit` matching the leading
block structure of Eq. `eq:Green_function_rotated_limit`. -/
noncomputable def cubicL100GreenLimit (C₁₁ C₁₂ C₄₄ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Δ := cubicL100BlockDet C₁₁ C₁₂ C₄₄ θ; !![C₄₄⁻¹, 0, 0;
    0, (C₁₁ * Real.sin θ ^ 2 + C₄₄ * Real.cos θ ^ 2) / Δ,
      -((C₁₂ + C₄₄) * Real.sin θ * Real.cos θ) / Δ; 0,
    -((C₁₂ + C₄₄) * Real.sin θ * Real.cos θ) / Δ,
      (C₁₁ * Real.cos θ ^ 2 + C₄₄ * Real.sin θ ^ 2) / Δ]

theorem cubicL100GreenLimit_def (C₁₁ C₁₂ C₄₄ θ : ℝ) :
    cubicL100GreenLimit C₁₁ C₁₂ C₄₄ θ = let Δ := cubicL100BlockDet C₁₁ C₁₂ C₄₄ θ; !![C₄₄⁻¹, 0, 0;
      0, (C₁₁ * Real.sin θ ^ 2 + C₄₄ * Real.cos θ ^ 2) / Δ,
        -((C₁₂ + C₄₄) * Real.sin θ * Real.cos θ) / Δ; 0,
      -((C₁₂ + C₄₄) * Real.sin θ * Real.cos θ) / Δ,
        (C₁₁ * Real.cos θ ^ 2 + C₄₄ * Real.sin θ ^ 2) / Δ] := by rfl
@[simp, grind =]
theorem cubicL100GreenLimit_apply (C₁₁ C₁₂ C₄₄ θ : ℝ) (i j : Fin 3) :
    cubicL100GreenLimit C₁₁ C₁₂ C₄₄ θ i j = (let Δ := cubicL100BlockDet C₁₁ C₁₂ C₄₄ θ; !![C₄₄⁻¹, 0,
      0; 0, (C₁₁ * Real.sin θ ^ 2 + C₄₄ * Real.cos θ ^ 2) / Δ,
        -((C₁₂ + C₄₄) * Real.sin θ * Real.cos θ) / Δ; 0,
      -((C₁₂ + C₄₄) * Real.sin θ * Real.cos θ) / Δ,
        (C₁₁ * Real.cos θ ^ 2 + C₄₄ * Real.sin θ ^ 2) / Δ]) i j := by rfl

theorem inv_cubicL100InvGreenLimit {C₁₁ C₁₂ C₄₄ θ : ℝ}
    (h44 : C₄₄ ≠ 0) (hΔ : cubicL100BlockDet C₁₁ C₁₂ C₄₄ θ ≠ 0) :
    (cubicL100InvGreenLimit C₁₁ C₁₂ C₄₄ θ)⁻¹ = cubicL100GreenLimit C₁₁ C₁₂ C₄₄ θ := by
  refine Matrix.inv_eq_right_inv ?_; ext i j
  rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, cubicL100InvGreenLimit_apply,
      cubicL100GreenLimit_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.one_apply, Fin.isValue,
      Fin.reduceEq, ↓reduceIte] <;>
    (field_simp [h44, hΔ]; (try rw [cubicL100BlockDet_apply]); ring)

/-- Leading $O(\varepsilon^2)$ matrix limit of $\underline{\underline{\Omega}}(\underline{q})^{-1}$
for a cubic medium approaching $L_{100}$. -/
theorem tendsto_rotInvGreen_l100Ray (C₁₁ C₁₂ C₄₄ q₁ θ : ℝ) :
    Filter.Tendsto
      (fun ε : ℝ ↦ (ε ^ 2)⁻¹ • rotInvGreen (cubicTensor C₁₁ C₁₂ C₄₄) (l100Ray q₁ ε θ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (Real.sin ((q₁ - Real.pi) / 2) ^ 2 • cubicL100InvGreenLimit C₁₁ C₁₂ C₄₄ θ)) := by
  rw [tendsto_matrix_iff]; intro i j
  have h0 := tendsto_scaled_rotRealDir_zero_div_eps q₁ θ
  have h1 := tendsto_scaled_rotRealDir_one q₁ θ; have h2 := tendsto_scaled_rotRealDir_two q₁ θ
  have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  refine Filter.Tendsto.congr' ?_ (?_ : Filter.Tendsto (fun ε : ℝ ↦ Elasticity.acousticTensor
    (cubicTensor C₁₁ C₁₂ C₄₄) (fun k ↦ (2 * rotRealDir (l100Ray q₁ ε θ) k) / ε) i j) _ _)
  · filter_upwards [self_mem_nhdsWithin] with ε _
    have hs : (fun k ↦ (2 * rotRealDir (l100Ray q₁ ε θ) k) / ε) =
        ε⁻¹ • ((2 : ℝ) • rotRealDir (l100Ray q₁ ε θ)) := by ext k; simp [div_eq_inv_mul]
    rw [Matrix.smul_apply, smul_eq_mul, rotInvGreen_def, hs,
      Elasticity.acousticTensor_smul_right, Matrix.smul_apply, smul_eq_mul, inv_pow]
  · simp_rw [acousticTensor_cubicTensor_eq]
    have ha := ((h1.pow 2).const_mul C₁₁).add (((h0.pow 2).add (h2.pow 2)).const_mul C₄₄)
    have hb := ((h2.pow 2).const_mul C₁₁).add (((h0.pow 2).add (h1.pow 2)).const_mul C₄₄)
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.smul_apply, smul_eq_mul,
        cubicL100InvGreenLimit_apply]
    · have ht := ((h0.pow 2).const_mul C₁₁).add (((h1.pow 2).add (h2.pow 2)).const_mul C₄₄)
      rwa [show C₁₁ * 0 ^ 2 + C₄₄ * ((Real.sin ((q₁ - Real.pi) / 2) * Real.cos θ) ^ 2 +
          (Real.sin ((q₁ - Real.pi) / 2) * Real.sin θ) ^ 2) =
          Real.sin ((q₁ - Real.pi) / 2) ^ 2 * C₄₄ by
        linear_combination C₄₄ * Real.sin ((q₁ - Real.pi) / 2) ^ 2 * hsq] at ht
    · simpa using (h0.const_mul (C₁₂ + C₄₄)).mul h1
    · simpa using (h0.const_mul (C₁₂ + C₄₄)).mul h2
    · simpa using (h0.const_mul (C₁₂ + C₄₄)).mul h1
    · convert ha using 2; ring
    · convert (h1.const_mul (C₁₂ + C₄₄)).mul h2 using 2; ring
    · simpa using (h0.const_mul (C₁₂ + C₄₄)).mul h2
    · convert (h1.const_mul (C₁₂ + C₄₄)).mul h2 using 2; ring
    · convert hb using 2; ring

private lemma sin_sub_pi_eq (q₁ : ℝ) : Real.sin (q₁ - Real.pi) =
    2 * Real.sin ((q₁ - Real.pi) / 2) * Real.cos ((q₁ - Real.pi) / 2) := by
  conv_lhs => rw [show q₁ - Real.pi = 2 * ((q₁ - Real.pi) / 2) by ring, Real.sin_two_mul]

/-- Exact $O(\varepsilon^3)$ off-diagonal `(0, 1)` coefficient of
$\underline{\underline{\Omega}}(\underline{q})^{-1}$ near $L_{100}$. -/
theorem tendsto_rotInvGreen_l100Ray_01 (C₁₁ C₁₂ C₄₄ q₁ θ : ℝ) : Filter.Tendsto
      (fun ε : ℝ ↦ rotInvGreen (cubicTensor C₁₁ C₁₂ C₄₄) (l100Ray q₁ ε θ) 0 1 / ε ^ 3)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((1 / 4 : ℝ) * (C₁₂ + C₄₄) * Real.sin (q₁ - Real.pi) *
        Real.cos θ ^ 2 * Real.sin θ)) := by
  have hlim := ((tendsto_scaled_rotRealDir_zero q₁ θ).const_mul (C₁₂ + C₄₄)).mul
    (tendsto_scaled_rotRealDir_one q₁ θ)
  rw [show (C₁₂ + C₄₄) * ((1 / 2 : ℝ) * Real.cos ((q₁ - Real.pi) / 2) * Real.sin θ * Real.cos θ) *
      (Real.sin ((q₁ - Real.pi) / 2) * Real.cos θ) = (1 / 4 : ℝ) * (C₁₂ + C₄₄) *
      Real.sin (q₁ - Real.pi) * Real.cos θ ^ 2 * Real.sin θ by rw [sin_sub_pi_eq]; ring] at hlim
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [rotInvGreen_apply, acousticTensor_cubicTensor_eq]; simp only [Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
  field_simp [Set.mem_compl_singleton_iff.mp hε]

/-- Exact $O(\varepsilon^3)$ off-diagonal `(0, 2)` coefficient of
$\underline{\underline{\Omega}}(\underline{q})^{-1}$ near $L_{100}$. -/
theorem tendsto_rotInvGreen_l100Ray_02 (C₁₁ C₁₂ C₄₄ q₁ θ : ℝ) : Filter.Tendsto
      (fun ε : ℝ ↦ rotInvGreen (cubicTensor C₁₁ C₁₂ C₄₄) (l100Ray q₁ ε θ) 0 2 / ε ^ 3)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((1 / 4 : ℝ) * (C₁₂ + C₄₄) * Real.sin (q₁ - Real.pi) *
        Real.cos θ * Real.sin θ ^ 2)) := by
  have hlim := ((tendsto_scaled_rotRealDir_zero q₁ θ).const_mul (C₁₂ + C₄₄)).mul
    (tendsto_scaled_rotRealDir_two q₁ θ)
  rw [show (C₁₂ + C₄₄) * ((1 / 2 : ℝ) * Real.cos ((q₁ - Real.pi) / 2) * Real.sin θ * Real.cos θ) *
      (Real.sin ((q₁ - Real.pi) / 2) * Real.sin θ) = (1 / 4 : ℝ) * (C₁₂ + C₄₄) *
      Real.sin (q₁ - Real.pi) * Real.cos θ * Real.sin θ ^ 2 by rw [sin_sub_pi_eq]; ring] at hlim
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [rotInvGreen_apply, acousticTensor_cubicTensor_eq]; simp only [Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply,
    smul_eq_mul]; field_simp [Set.mem_compl_singleton_iff.mp hε]

/-- Leading $\varepsilon^{-2}\sin^{-2}\frac{q_1 - \pi}{2}$ limit of the displacement Green tensor
$\underline{\underline{\Omega}}(\underline{q})$ near $L_{100}$
(Eq. `eq:Green_function_rotated_limit`). -/
theorem tendsto_rotGreen_l100Ray {C₁₁ C₁₂ C₄₄ q₁ θ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + C₁₂ + 2 * C₄₄)
    (hq₁ : Real.sin ((q₁ - Real.pi) / 2) ≠ 0) :
    Filter.Tendsto
      (fun ε : ℝ ↦ (ε ^ 2 * Real.sin ((q₁ - Real.pi) / 2) ^ 2) •
        rotGreen (cubicTensor C₁₁ C₁₂ C₄₄) (l100Ray q₁ ε θ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (cubicL100GreenLimit C₁₁ C₁₂ C₄₄ θ)) := by
  set S : ℝ := Real.sin ((q₁ - Real.pi) / 2); have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hq₁
  have hΔpos := cubicL100BlockDet_pos h11 h44 hsub hadd θ
  have hdetPos : 0 < (cubicL100InvGreenLimit C₁₁ C₁₂ C₄₄ θ).det := by
    rw [det_cubicL100InvGreenLimit]; exact mul_pos h44 hΔpos
  have hinvLim : Filter.Tendsto
      (fun ε : ℝ ↦ (ε ^ 2 * S ^ 2)⁻¹ • rotInvGreen (cubicTensor C₁₁ C₁₂ C₄₄) (l100Ray q₁ ε θ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (cubicL100InvGreenLimit C₁₁ C₁₂ C₄₄ θ)) := by
    have h1 := (tendsto_rotInvGreen_l100Ray C₁₁ C₁₂ C₄₄ q₁ θ).const_smul (S ^ 2)⁻¹
    rw [smul_smul, inv_mul_cancel₀ hS2, one_smul] at h1
    exact h1.congr fun ε ↦ by rw [smul_smul, mul_inv, mul_comm (ε ^ 2)⁻¹]
  have hinv := tendsto_matrix_inv_fin_three hinvLim hdetPos.ne'
  rw [inv_cubicL100InvGreenLimit h44.ne' hΔpos.ne'] at hinv
  refine hinv.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε hε
  have hc : (ε ^ 2 * S ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (pow_ne_zero 2 (Set.mem_compl_singleton_iff.mp hε)) hS2)
  rw [rotGreen_eq_inv, smul_inv_fin_three hc, inv_inv]

/-- Limiting directional strain Green tensor along $L_{100}$ as a function of polar angle `θ`
(Eq. `eq:G_ij_theta`). -/
noncomputable def cubicL100StrainGreenLimit (C₁₁ C₁₂ C₄₄ θ : ℝ) :
    Elasticity.FourthOrderTensor (Fin 3) := fun i j k l ↦
  let u : Fin 3 → ℝ := ![0, Real.cos θ, Real.sin θ]; let W := cubicL100GreenLimit C₁₁ C₁₂ C₄₄ θ
  (1 / 4 : ℝ) * (u i * W j k * u l + u j * W i k * u l + u i * W j l * u k + u j * W i l * u k)

theorem cubicL100StrainGreenLimit_def (C₁₁ C₁₂ C₄₄ θ : ℝ) :
    cubicL100StrainGreenLimit C₁₁ C₁₂ C₄₄ θ = fun i j k l ↦
      let u : Fin 3 → ℝ := ![0, Real.cos θ, Real.sin θ]; let W := cubicL100GreenLimit C₁₁ C₁₂ C₄₄ θ
      (1 / 4 : ℝ) * (u i * W j k * u l + u j * W i k * u l +
        u i * W j l * u k + u j * W i l * u k) := by rfl

@[simp, grind =]
theorem cubicL100StrainGreenLimit_apply (C₁₁ C₁₂ C₄₄ θ : ℝ) (i j k l : Fin 3) :
    cubicL100StrainGreenLimit C₁₁ C₁₂ C₄₄ θ i j k l =
      let u : Fin 3 → ℝ := ![0, Real.cos θ, Real.sin θ]; let W := cubicL100GreenLimit C₁₁ C₁₂ C₄₄ θ
      (1 / 4 : ℝ) * (u i * W j k * u l + u j * W i k * u l +
        u i * W j l * u k + u j * W i l * u k) := by rfl

/-- General ray-limit transfer from scaled `rotRealDir` and `rotGreen` asymptotics to
`rotStrainGreen`. -/
theorem tendsto_rotStrainGreen_of_dir_and_green {lam0 : Elasticity.FourthOrderTensor (Fin 3)}
    {ray : ℝ → Fin 3 → ℝ} {scale : ℝ → ℝ} {v : Fin 3 → ℝ} {W : Matrix (Fin 3) (Fin 3) ℝ}
    (hscale : ∀ᶠ ε in nhdsWithin 0 {(0 : ℝ)}ᶜ, scale ε ≠ 0)
    (hv : ∀ a : Fin 3, Filter.Tendsto (fun ε ↦ (2 * rotRealDir (ray ε) a) / scale ε)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (v a)))
    (hW : Filter.Tendsto (fun ε ↦ (scale ε ^ 2) • rotGreen lam0 (ray ε))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds W)) (i j k l : Fin 3) :
    Filter.Tendsto (fun ε ↦ rotStrainGreen lam0 (ray ε) i j k l) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds (((1 / 4 : ℝ) * (v i * W j k * v l + v j * W i k * v l +
        v i * W j l * v k + v j * W i l * v k) : ℝ) : ℂ)) := by
  have hWe := tendsto_matrix_iff.mp hW
  have ht (a b c d : Fin 3) : Filter.Tendsto (fun ε ↦
      ((2 * rotRealDir (ray ε) a) / scale ε) * ((scale ε ^ 2) * rotGreen lam0 (ray ε) b c) *
        ((2 * rotRealDir (ray ε) d) / scale ε))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (v a * W b c * v d)) :=
    ((hv a).mul (by simpa [Matrix.smul_apply, smul_eq_mul] using hWe b c)).mul (hv d)
  have hreal : Filter.Tendsto (fun ε ↦ rotStrainGreenReal lam0 (ray ε) i j k l)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((1 / 4 : ℝ) * (v i * W j k * v l +
        v j * W i k * v l + v i * W j l * v k + v j * W i l * v k))) := by
    refine ((((ht i j k l).add (ht j i k l)).add (ht i j l k)).add (ht j i l k) |>.const_mul
      (1 / 4 : ℝ)).congr' ?_
    filter_upwards [hscale] with ε hε
    simp only [rotStrainGreenReal_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hε]
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).congr fun ε ↦
    (rotStrainGreen_eq_ofReal _ _ i j k l).symm

/-- Exact directional limit of every component of the rotated strain Green tensor along `l100Ray`
(Eq. `eq:G_ij_theta`). -/
theorem tendsto_rotStrainGreen_l100Ray {C₁₁ C₁₂ C₄₄ q₁ θ : ℝ}
    (h11 : 0 < C₁₁) (h44 : 0 < C₄₄) (hsub : 0 < C₁₁ - C₁₂) (hadd : 0 < C₁₁ + C₁₂ + 2 * C₄₄)
    (hq₁ : Real.sin ((q₁ - Real.pi) / 2) ≠ 0) (i j k l : Fin 3) :
    Filter.Tendsto
      (fun ε : ℝ ↦ rotStrainGreen (cubicTensor C₁₁ C₁₂ C₄₄) (l100Ray q₁ ε θ) i j k l)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((cubicL100StrainGreenLimit C₁₁ C₁₂ C₄₄ θ i j k l : ℝ) : ℂ)) := by
  set S : ℝ := Real.sin ((q₁ - Real.pi) / 2); set u : Fin 3 → ℝ := ![0, Real.cos θ, Real.sin θ]
  have hu (a : Fin 3) : Filter.Tendsto (fun ε : ℝ ↦ (2 * rotRealDir (l100Ray q₁ ε θ) a) / (ε * S))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (u a)) := by
    rcases fin3_eq a with rfl | rfl | rfl
    · simpa [div_div, u] using (tendsto_scaled_rotRealDir_zero_div_eps q₁ θ).div_const S
    · have ht := (tendsto_scaled_rotRealDir_one q₁ θ).div_const S
      rw [show S * Real.cos θ / S = u 1 by simp [u]; field_simp [hq₁]] at ht
      exact ht.congr fun ε ↦ by rw [div_div]
    · have ht := (tendsto_scaled_rotRealDir_two q₁ θ).div_const S
      rw [show S * Real.sin θ / S = u 2 by simp [u]; field_simp [hq₁]] at ht
      exact ht.congr fun ε ↦ by rw [div_div]
  have hscale : ∀ᶠ ε in nhdsWithin 0 {(0 : ℝ)}ᶜ, ε * S ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_ne_zero (Set.mem_compl_singleton_iff.mp hε) hq₁
  have hW : Filter.Tendsto (fun ε : ℝ ↦ ((ε * S) ^ 2) •
        rotGreen (cubicTensor C₁₁ C₁₂ C₄₄) (l100Ray q₁ ε θ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (cubicL100GreenLimit C₁₁ C₁₂ C₄₄ θ)) := by
    simpa only [mul_pow] using tendsto_rotGreen_l100Ray h11 h44 hsub hadd hq₁ (θ := θ)
  exact tendsto_rotStrainGreen_of_dir_and_green hscale hu hW i j k l

end CubicL100Limits

end Papers.arxiv_2405_11168
