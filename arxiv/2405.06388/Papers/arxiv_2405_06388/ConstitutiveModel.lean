module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanz Martin Cheng, Tapio Helin,
   Ville-Petteri Manninen, Timo Holopainen, Juha Jokinen, Samu Sorvari, Andreas Rupp, "Recovery
   of transversely-isotropic elastic material parameters in induction motor rotors",
   arXiv:2405.06388 (v1), https://arxiv.org/abs/2405.06388v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.Orthotropic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constitutive Stress-Strain Relations and Positive-Definiteness Constraints

Formalizes the three-dimensional linear elastic constitutive relations, Voigt stiffness-compliance
duality, isotropic Lamé models and incompressible limit, five-parameter transversely isotropic
compliance and stiffness operators, $z$-axis rotational invariance characterization, and
Arnold–Falk positive-(semi)definiteness constraints under standard Lean axioms.

## Main declarations

- **Voigt stiffness-compliance duality and Frobenius work forms**:
  `Papers.arxiv_2405_06388.applyVoigtOperator`,
  `Papers.arxiv_2405_06388.hooke_voigt_stiff_iff_comp`,
  `Papers.arxiv_2405_06388.hooke_tensor_stiff_iff_comp`,
  `Papers.arxiv_2405_06388.isUnit_orthotropicBlockMatrix_iff`,
  `Papers.arxiv_2405_06388.orthotropicBlockMatrix_inv`,
  `Papers.arxiv_2405_06388.posSemidef_orthotropicBlockMatrix_iff`,
  `Papers.arxiv_2405_06388.orthotropicBlockMatrix_isSymm_iff_frobenius`,
  `Papers.arxiv_2405_06388.posSemidef_orthotropicBlockMatrix_iff_frobenius`,
  `Papers.arxiv_2405_06388.posDef_orthotropicBlockMatrix_iff_frobenius`,
  `Papers.arxiv_2405_06388.stiffness_work_pos_of_posDef_orthotropicBlockMatrix`.
- **Isotropic elasticity, $O(3)$ equivariance, and incompressible limit**:
  `Papers.arxiv_2405_06388.isotropicComplianceNormalBlock`,
  `Papers.arxiv_2405_06388.isotropicComplianceVoigt`, `Papers.arxiv_2405_06388.shearModulusIso`,
  `Papers.arxiv_2405_06388.lameFirstIso`, `Papers.arxiv_2405_06388.isotropicStress`,
  `Papers.arxiv_2405_06388.isotropicComplianceStrain`,
  `Papers.arxiv_2405_06388.isotropic_stress_iff_compliance_strain`,
  `Papers.arxiv_2405_06388.applyVoigtOperator_isotropicComplianceVoigt`,
  `Papers.arxiv_2405_06388.applyVoigtOperator_inv_isotropicComplianceVoigt`,
  `Papers.arxiv_2405_06388.posDef_isotropicComplianceVoigt_iff`,
  `Papers.arxiv_2405_06388.posSemidef_isotropicComplianceVoigt_iff`,
  `Papers.arxiv_2405_06388.isotropicStress_conj`,
  `Papers.arxiv_2405_06388.isotropicComplianceStrain_conj`,
  `Papers.arxiv_2405_06388.tendsto_lameFirstIso_atTop`,
  `Papers.arxiv_2405_06388.tendsto_isotropicComplianceStrain_atTop`,
  `Papers.arxiv_2405_06388.not_posDef_isotropicComplianceVoigt_half`.
- **Transversely isotropic model, $z$-axis invariance, and compliance constraints**:
  `Papers.arxiv_2405_06388.TransIsoParams`, `Papers.arxiv_2405_06388.mkTransIsoParams`,
  `Papers.arxiv_2405_06388.HasPositiveModuli`,
  `Papers.arxiv_2405_06388.transIsoComplianceVoigt`,
  `Papers.arxiv_2405_06388.transIsoStiffnessVoigt`,
  `Papers.arxiv_2405_06388.transIsoComplianceVoigtLiteral`,
  `Papers.arxiv_2405_06388.applyVoigtOperator_orthotropicBlockMatrix_cylToCartMatrix_comm_iff`,
  `Papers.arxiv_2405_06388.applyVoigtOperator_transIsoComplianceVoigt_cylToCartMatrix`,
  `Papers.arxiv_2405_06388.applyVoigtOperator_transIsoStiffnessVoigt_cylToCartMatrix`,
  `Papers.arxiv_2405_06388.SatisfiesPaperConstraint`,
  `Papers.arxiv_2405_06388.SatisfiesStrictPaperConstraint`,
  `Papers.arxiv_2405_06388.posDef_transIsoComplianceVoigt_iff`,
  `Papers.arxiv_2405_06388.posSemidef_transIsoComplianceVoigt_iff`,
  `Papers.arxiv_2405_06388.posSemidef_transIsoComplianceVoigtLiteral_iff`,
  `Papers.arxiv_2405_06388.posSemidef_transIsoComplianceVoigt_of_satisfiesPaperConstraint`,
  `Papers.arxiv_2405_06388.satisfiesPaperConstraint_iff_posSemidef_transIsoComplianceVoigt`,
  `Papers.arxiv_2405_06388.groundTruthParams`,
  `Papers.arxiv_2405_06388.not_posSemidef_transIsoComplianceVoigtLiteral_groundTruthParams`,
  `Papers.arxiv_2405_06388.satisfiesStrictPaperConstraint_of_Ex_mem_Icc`,
  `Papers.arxiv_2405_06388.not_posSemidef_transIsoComplianceVoigt_at_3_1e11`,
  `Papers.arxiv_2405_06388.auxeticParams`.

## Source correspondence

- `ElectricEngine.tex` (`arXiv:2405.06388v1`, Section 2.2):
  6-component Voigt convention and Hooke stiffness/compliance laws (`eq:Hookes_stiff`,
  `eq:Hookes_comp`), isotropic compliance matrix, Lamé stress-strain and strain-stress laws, and
  incompressible limit (`eq:stress_strain_isotropic`, `eq:strain_stress_isotropic`), and
  five-parameter transversely isotropic compliance model with $z$-axis rotational invariance
  (`eq:comp_tIsotropic`).
- `numerical_methods.tex` (`arXiv:2405.06388v1`, Section 4):
  benchmark rotor parameters $\mathbf{p}_{\mathrm{true}}$, simplified Arnold–Falk positive
  semidefiniteness constraints (`eq:cons_simp`), admissible $E_x$ interval
  $[2.36 \times 10^9, 3.076 \times 10^{11}]$, and non-positive-semidefinite breakdown at
  $E_x = 3.1 \times 10^{11}$.

## Formalization Notes

- In `ElectricEngine.tex` (`arXiv:2405.06388v1`, Section 2.2.2,
  `eq:comp_tIsotropic`), the off-diagonal normal-axial compliance entries are printed as
  $-\nu_{xz} / E_z$ in rows 1–2 and $-\nu_{zx} / E_x$ in row 3 together with the relation
  $\nu_{zx} / E_x = \nu_{xz} / E_z$, placing $-\nu_{xz} / E_z = -p_4 / p_1$ in all four
  normal-axial positions (`transIsoComplianceVoigtLiteral`). Under standard Maxwell–Betti
  reciprocity $\nu_{zx} / E_z = \nu_{xz} / E_x$ matching Section 4 (`eq:cons_simp`), those four
  entries equal $-\nu_{xz} / E_x = -p_4 / p_0$ (`transIsoComplianceVoigt`). At the paper's
  benchmark `groundTruthParams`, `SatisfiesStrictPaperConstraint groundTruthParams` holds while
  `transIsoComplianceVoigtLiteral groundTruthParams` is not positive semidefinite
  (`not_posSemidef_transIsoComplianceVoigtLiteral_groundTruthParams`); the Maxwell–Betti matrix
  `transIsoComplianceVoigt` satisfies the constraint theorem and is strictly positive definite on
  `groundTruthParams`.
-/

public section

namespace Papers.arxiv_2405_06388

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Voigt Operator, Hooke Duality, and Block-Diagonal Frobenius Work Form -/

section VoigtDualityAndWork

/-- Applies a `6 × 6` Voigt matrix operator to a `3 × 3` tensor via `voigtVec` and
`voigtToMatrix`. -/
def applyVoigtOperator (M : Matrix (Fin 6) (Fin 6) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Elasticity.voigtToMatrix (M *ᵥ Elasticity.voigtVec A)

theorem applyVoigtOperator_def (M : Matrix (Fin 6) (Fin 6) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    applyVoigtOperator M A = Elasticity.voigtToMatrix (M *ᵥ Elasticity.voigtVec A) := by rfl

/-- Every output of `applyVoigtOperator` is a symmetric `3 × 3` matrix. -/
@[simp] theorem isSymm_applyVoigtOperator (M : Matrix (Fin 6) (Fin 6) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) : (applyVoigtOperator M A).IsSymm :=
  Elasticity.isSymm_voigtToMatrix _

/-- Extracting the Voigt vector of `applyVoigtOperator M A` recovers `M *ᵥ voigtVec A`. -/
@[simp, grind =] theorem voigtVec_applyVoigtOperator (M : Matrix (Fin 6) (Fin 6) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Elasticity.voigtVec (applyVoigtOperator M A) = M *ᵥ Elasticity.voigtVec A :=
  Elasticity.voigtVec_voigtToMatrix _

@[simp, grind =] theorem applyVoigtOperator_zero (M : Matrix (Fin 6) (Fin 6) ℝ) :
    applyVoigtOperator M 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [applyVoigtOperator_def, Elasticity.voigtToMatrix_def]

@[simp, grind =] theorem applyVoigtOperator_one {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    applyVoigtOperator 1 A = A := by
  rw [applyVoigtOperator_def, one_mulVec, Elasticity.voigtToMatrix_voigtVec hA]

/-- Additivity of `applyVoigtOperator` in its `3 × 3` matrix argument. -/
@[simp, grind =] theorem applyVoigtOperator_add (M : Matrix (Fin 6) (Fin 6) ℝ)
    (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    applyVoigtOperator M (A + B) = applyVoigtOperator M A + applyVoigtOperator M B := by
  rw [applyVoigtOperator_def, applyVoigtOperator_def, applyVoigtOperator_def,
    Elasticity.voigtVec_add, mulVec_add]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Elasticity.voigtToMatrix_def]

/-- Homogeneity of `applyVoigtOperator` in its `3 × 3` matrix argument. -/
@[simp, grind =] theorem applyVoigtOperator_smul (M : Matrix (Fin 6) (Fin 6) ℝ) (c : ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    applyVoigtOperator M (c • A) = c • applyVoigtOperator M A := by
  rw [applyVoigtOperator_def, applyVoigtOperator_def, Elasticity.voigtVec_smul, mulVec_smul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Elasticity.voigtToMatrix_def]

theorem applyVoigtOperator_smul_left (c : ℝ) (M : Matrix (Fin 6) (Fin 6) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    applyVoigtOperator (c • M) A = c • applyVoigtOperator M A := by
  rw [applyVoigtOperator_def, applyVoigtOperator_def, smul_mulVec]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Elasticity.voigtToMatrix_def]

theorem applyVoigtOperator_sub (M : Matrix (Fin 6) (Fin 6) ℝ)
    (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    applyVoigtOperator M (A - B) = applyVoigtOperator M A - applyVoigtOperator M B := by
  rw [sub_eq_add_neg, applyVoigtOperator_add, ← neg_one_smul ℝ B, applyVoigtOperator_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- Composition of Voigt operators corresponds to `6 × 6` matrix multiplication. -/
@[simp, grind =] theorem applyVoigtOperator_applyVoigtOperator (M N : Matrix (Fin 6) (Fin 6) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    applyVoigtOperator M (applyVoigtOperator N A) = applyVoigtOperator (M * N) A := by
  rw [applyVoigtOperator_def, voigtVec_applyVoigtOperator, mulVec_mulVec, ← applyVoigtOperator_def]

/-- Equivalence between Hooke's law in stiffness form `s = C *ᵥ e` and compliance form
`e = C⁻¹ *ᵥ s` for an invertible `6 × 6` Voigt stiffness matrix `C`. -/
theorem hooke_voigt_stiff_iff_comp {C : Matrix (Fin 6) (Fin 6) ℝ} (hC : IsUnit C)
    (s e : Fin 6 → ℝ) : s = C *ᵥ e ↔ e = C⁻¹ *ᵥ s := by
  have hdet : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC
  refine ⟨?_, ?_⟩ <;> rintro rfl
  · rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  · rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]

/-- Equivalence between tensorial Hooke's law in stiffness form `σ = applyVoigtOperator C ε` and
compliance form `ε = applyVoigtOperator C⁻¹ σ` for symmetric stress and strain matrices. -/
theorem hooke_tensor_stiff_iff_comp {C : Matrix (Fin 6) (Fin 6) ℝ} (hC : IsUnit C)
    {σ ε : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm) (hε : ε.IsSymm) :
    σ = applyVoigtOperator C ε ↔ ε = applyVoigtOperator C⁻¹ σ := by
  have hdet : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC
  refine ⟨?_, ?_⟩ <;> rintro rfl
  · rw [applyVoigtOperator_applyVoigtOperator, nonsing_inv_mul _ hdet, applyVoigtOperator_one hε]
  · rw [applyVoigtOperator_applyVoigtOperator, mul_nonsing_inv _ hdet, applyVoigtOperator_one hσ]

/-- Scalar multiplication distributes across the normal and shear blocks of
`Elasticity.orthotropicBlockMatrix`. -/
theorem smul_orthotropicBlockMatrix (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (d0 d1 d2 : ℝ) :
    c • Elasticity.orthotropicBlockMatrix A d0 d1 d2 =
      Elasticity.orthotropicBlockMatrix (c • A) (c * d0) (c * d1) (c * d2) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Elasticity.orthotropicBlockMatrix_def]

/-- Characterization of invertibility for an orthotropic block-diagonal `6 × 6` Voigt matrix. -/
theorem isUnit_orthotropicBlockMatrix_iff {A : Matrix (Fin 3) (Fin 3) ℝ} {d0 d1 d2 : ℝ} :
    IsUnit (Elasticity.orthotropicBlockMatrix A d0 d1 d2) ↔
      IsUnit A ∧ d0 ≠ 0 ∧ d1 ≠ 0 ∧ d2 ≠ 0 := by
  constructor
  · rintro ⟨u, hu⟩
    set N : Matrix (Fin 6) (Fin 6) ℝ := ↑u⁻¹
    have hMN : Elasticity.orthotropicBlockMatrix A d0 d1 d2 * N = 1 := hu ▸ u.mul_inv
    let emb : Fin 3 → Fin 6 := fun i ↦ ⟨i.val, by omega⟩
    let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ N (emb i) (emb j)
    have hAB : A * B = 1 := by
      ext i j; have hij := congrFun (congrFun hMN (emb i)) (emb j)
      fin_cases i <;> fin_cases j <;>
        simpa [Matrix.mul_apply, Fin.sum_univ_six, Fin.sum_univ_three, B, emb,
          Elasticity.orthotropicBlockMatrix_def] using hij
    have hd : ∀ k : Fin 6, (Elasticity.orthotropicBlockMatrix A d0 d1 d2 * N) k k = 1 := fun k ↦
      by simpa using congrFun (congrFun hMN k) k
    have hd0 : d0 * N 3 3 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_six, Elasticity.orthotropicBlockMatrix_def] using hd 3
    have hd1 : d1 * N 4 4 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_six, Elasticity.orthotropicBlockMatrix_def] using hd 4
    have hd2 : d2 * N 5 5 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_six, Elasticity.orthotropicBlockMatrix_def] using hd 5
    exact ⟨⟨⟨A, B, hAB, mul_eq_one_comm.mp hAB⟩, rfl⟩,
      left_ne_zero_of_mul_eq_one hd0, left_ne_zero_of_mul_eq_one hd1,
      left_ne_zero_of_mul_eq_one hd2⟩
  · rintro ⟨hA, hd0, hd1, hd2⟩
    have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
    refine ⟨⟨Elasticity.orthotropicBlockMatrix A d0 d1 d2,
      Elasticity.orthotropicBlockMatrix A⁻¹ d0⁻¹ d1⁻¹ d2⁻¹, ?_, ?_⟩, rfl⟩
    · rw [Elasticity.orthotropicBlockMatrix_mul, mul_nonsing_inv _ hdet, mul_inv_cancel₀ hd0,
        mul_inv_cancel₀ hd1, mul_inv_cancel₀ hd2, Elasticity.orthotropicBlockMatrix_one]
    · rw [Elasticity.orthotropicBlockMatrix_mul, nonsing_inv_mul _ hdet, inv_mul_cancel₀ hd0,
        inv_mul_cancel₀ hd1, inv_mul_cancel₀ hd2, Elasticity.orthotropicBlockMatrix_one]

/-- Block-diagonal inversion formula for `Elasticity.orthotropicBlockMatrix`. -/
theorem orthotropicBlockMatrix_inv {A : Matrix (Fin 3) (Fin 3) ℝ} {d0 d1 d2 : ℝ}
    (hA : IsUnit A) (hd0 : d0 ≠ 0) (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    (Elasticity.orthotropicBlockMatrix A d0 d1 d2)⁻¹ =
      Elasticity.orthotropicBlockMatrix A⁻¹ d0⁻¹ d1⁻¹ d2⁻¹ := by
  have hdetA : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA
  have hdetM : IsUnit (Elasticity.orthotropicBlockMatrix A d0 d1 d2).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_orthotropicBlockMatrix_iff.mpr ⟨hA, hd0, hd1, hd2⟩)
  have hmul : Elasticity.orthotropicBlockMatrix A d0 d1 d2 *
      Elasticity.orthotropicBlockMatrix A⁻¹ d0⁻¹ d1⁻¹ d2⁻¹ = 1 := by
    rw [Elasticity.orthotropicBlockMatrix_mul, mul_nonsing_inv _ hdetA, mul_inv_cancel₀ hd0,
      mul_inv_cancel₀ hd1, mul_inv_cancel₀ hd2, Elasticity.orthotropicBlockMatrix_one]
  calc (Elasticity.orthotropicBlockMatrix A d0 d1 d2)⁻¹
      = (Elasticity.orthotropicBlockMatrix A d0 d1 d2)⁻¹ *
          (Elasticity.orthotropicBlockMatrix A d0 d1 d2 *
            Elasticity.orthotropicBlockMatrix A⁻¹ d0⁻¹ d1⁻¹ d2⁻¹) := by rw [hmul, Matrix.mul_one]
    _ = ((Elasticity.orthotropicBlockMatrix A d0 d1 d2)⁻¹ *
          Elasticity.orthotropicBlockMatrix A d0 d1 d2) *
            Elasticity.orthotropicBlockMatrix A⁻¹ d0⁻¹ d1⁻¹ d2⁻¹ := by rw [Matrix.mul_assoc]
    _ = Elasticity.orthotropicBlockMatrix A⁻¹ d0⁻¹ d1⁻¹ d2⁻¹ := by
          rw [nonsing_inv_mul _ hdetM, Matrix.one_mul]

/-- An orthotropic block-diagonal `6 × 6` Voigt matrix is positive semidefinite iff its `3 × 3`
normal block is positive semidefinite and all three shear diagonal entries are nonnegative. -/
theorem posSemidef_orthotropicBlockMatrix_iff {A : Matrix (Fin 3) (Fin 3) ℝ} {d0 d1 d2 : ℝ} :
    (Elasticity.orthotropicBlockMatrix A d0 d1 d2).PosSemidef ↔
      A.PosSemidef ∧ 0 ≤ d0 ∧ 0 ≤ d1 ∧ 0 ≤ d2 := by
  let emb : Fin 3 → Fin 6 := fun i ↦ ⟨i.val, by omega⟩
  have hquad : ∀ x : Fin 6 → ℝ,
      star x ⬝ᵥ (Elasticity.orthotropicBlockMatrix A d0 d1 d2 *ᵥ x) =
        star (x ∘ emb) ⬝ᵥ (A *ᵥ (x ∘ emb)) + d0 * x 3 ^ 2 + d1 * x 4 ^ 2 + d2 * x 5 ^ 2 := by
    intro x
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_six, Fin.sum_univ_three,
      Function.comp_apply, emb, Elasticity.orthotropicBlockMatrix_def, Matrix.of_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]; norm_num; ring
  constructor
  · intro hM
    refine ⟨?_, by simpa using hM.diag_nonneg (i := 3), by simpa using hM.diag_nonneg (i := 4),
      by simpa using hM.diag_nonneg (i := 5)⟩
    have hsub : (Elasticity.orthotropicBlockMatrix A d0 d1 d2).submatrix emb emb = A := by
      ext i j; exact Elasticity.orthotropicBlockMatrix_apply_normal A d0 d1 d2 i j
    rw [← hsub]; exact hM.submatrix emb
  · rintro ⟨hA, hd0, hd1, hd2⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr
        (Elasticity.orthotropicBlockMatrix_isSymm_iff.mpr
          (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian))) fun x ↦ ?_
    rw [hquad]
    linarith [hA.dotProduct_mulVec_nonneg (x ∘ emb), (by positivity : 0 ≤ d0 * x 3 ^ 2),
      (by positivity : 0 ≤ d1 * x 4 ^ 2), (by positivity : 0 ≤ d2 * x 5 ^ 2)]

/-- Explicit expansion of the Frobenius work pairing
`⟪σ, applyVoigtOperator (orthotropicBlockMatrix A d0 d1 d2) τ⟫_ℝ` on symmetric `3 × 3` matrices. -/
theorem frobenius_inner_applyVoigtOperator_orthotropicBlockMatrix
    (A : Matrix (Fin 3) (Fin 3) ℝ) (d0 d1 d2 : ℝ)
    {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm) (τ : Matrix (Fin 3) (Fin 3) ℝ) :
    let emb : Fin 3 → Fin 6 := fun i ↦ ⟨i.val, by omega⟩
    ⟪σ, applyVoigtOperator (Elasticity.orthotropicBlockMatrix A d0 d1 d2) τ⟫_ℝ =
      star (Elasticity.voigtVec σ ∘ emb) ⬝ᵥ (A *ᵥ (Elasticity.voigtVec τ ∘ emb)) +
        2 * d0 * Elasticity.voigtVec σ 3 * Elasticity.voigtVec τ 3 +
        2 * d1 * Elasticity.voigtVec σ 4 * Elasticity.voigtVec τ 4 +
        2 * d2 * Elasticity.voigtVec σ 5 * Elasticity.voigtVec τ 5 := by
  intro emb
  rw [Elasticity.frobenius_inner_eq_voigt_sum hσ (isSymm_applyVoigtOperator _ _),
    voigtVec_applyVoigtOperator]
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_six, Fin.sum_univ_three,
    Function.comp_apply, emb, Elasticity.orthotropicBlockMatrix_def, Matrix.of_apply,
    Elasticity.voigtMult_zero, Elasticity.voigtMult_one, Elasticity.voigtMult_two,
    Elasticity.voigtMult_three, Elasticity.voigtMult_four, Elasticity.voigtMult_five,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]; norm_num; ring

private lemma frobenius_voigtToMatrix_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (d0 d1 d2 : ℝ)
    (v w : Fin 6 → ℝ) :
    let emb : Fin 3 → Fin 6 := fun i ↦ ⟨i.val, by omega⟩
    ⟪Elasticity.voigtToMatrix v,
      applyVoigtOperator (Elasticity.orthotropicBlockMatrix A d0 d1 d2)
        (Elasticity.voigtToMatrix w)⟫_ℝ =
      star (v ∘ emb) ⬝ᵥ (A *ᵥ (w ∘ emb)) +
        2 * d0 * v 3 * w 3 + 2 * d1 * v 4 * w 4 + 2 * d2 * v 5 * w 5 := by
  intro emb
  rw [frobenius_inner_applyVoigtOperator_orthotropicBlockMatrix A d0 d1 d2
    (Elasticity.isSymm_voigtToMatrix v) (Elasticity.voigtToMatrix w),
    Elasticity.voigtVec_voigtToMatrix, Elasticity.voigtVec_voigtToMatrix]

/-- An orthotropic block-diagonal Voigt matrix `M` is symmetric iff `applyVoigtOperator M` is
self-adjoint with respect to the Frobenius inner product on symmetric `3 × 3` matrices. -/
theorem orthotropicBlockMatrix_isSymm_iff_frobenius {A : Matrix (Fin 3) (Fin 3) ℝ}
    {d0 d1 d2 : ℝ} :
    (Elasticity.orthotropicBlockMatrix A d0 d1 d2).IsSymm ↔
      ∀ σ τ : Matrix (Fin 3) (Fin 3) ℝ, σ.IsSymm → τ.IsSymm →
        ⟪applyVoigtOperator (Elasticity.orthotropicBlockMatrix A d0 d1 d2) σ, τ⟫_ℝ =
          ⟪σ, applyVoigtOperator (Elasticity.orthotropicBlockMatrix A d0 d1 d2) τ⟫_ℝ := by
  rw [Elasticity.orthotropicBlockMatrix_isSymm_iff]
  constructor
  · intro hA σ τ hσ hτ
    rw [real_inner_comm,
      frobenius_inner_applyVoigtOperator_orthotropicBlockMatrix A d0 d1 d2 hτ σ,
      frobenius_inner_applyVoigtOperator_orthotropicBlockMatrix A d0 d1 d2 hσ τ]
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Function.comp_apply]
    rw [hA.apply 0 1, hA.apply 0 2, hA.apply 1 2]; ring
  · intro h; ext i j
    let emb : Fin 3 → Fin 6 := fun k ↦ ⟨k.val, by omega⟩
    have hστ := h (Elasticity.voigtToMatrix (Pi.single (emb i) 1))
      (Elasticity.voigtToMatrix (Pi.single (emb j) 1))
      (Elasticity.isSymm_voigtToMatrix _) (Elasticity.isSymm_voigtToMatrix _)
    rw [real_inner_comm, frobenius_voigtToMatrix_apply, frobenius_voigtToMatrix_apply] at hστ
    fin_cases i <;> fin_cases j <;>
      simp only [emb, star_trivial, dotProduct, mulVec, Fin.sum_univ_three,
        Function.comp_apply] at hστ <;> norm_num at hστ <;> first | rfl | exact hστ

/-- Positive semidefiniteness of an orthotropic block-diagonal Voigt matrix is equivalent to
symmetry together with nonnegativity of the Frobenius work form on symmetric `3 × 3` tensors. -/
theorem posSemidef_orthotropicBlockMatrix_iff_frobenius {A : Matrix (Fin 3) (Fin 3) ℝ}
    {d0 d1 d2 : ℝ} :
    (Elasticity.orthotropicBlockMatrix A d0 d1 d2).PosSemidef ↔
      (Elasticity.orthotropicBlockMatrix A d0 d1 d2).IsSymm ∧
        ∀ σ : Matrix (Fin 3) (Fin 3) ℝ, σ.IsSymm →
          0 ≤ ⟪σ, applyVoigtOperator (Elasticity.orthotropicBlockMatrix A d0 d1 d2) σ⟫_ℝ := by
  rw [posSemidef_orthotropicBlockMatrix_iff, Elasticity.orthotropicBlockMatrix_isSymm_iff]
  constructor
  · rintro ⟨hA, hd0, hd1, hd2⟩
    refine ⟨Matrix.isHermitian_iff_isSymm.mp hA.isHermitian, fun σ hσ ↦ ?_⟩
    rw [frobenius_inner_applyVoigtOperator_orthotropicBlockMatrix A d0 d1 d2 hσ σ]
    have h0 :=
      hA.dotProduct_mulVec_nonneg (Elasticity.voigtVec σ ∘ fun i : Fin 3 ↦ ⟨i.val, by omega⟩)
    nlinarith [sq_nonneg (Elasticity.voigtVec σ 3), sq_nonneg (Elasticity.voigtVec σ 4),
      sq_nonneg (Elasticity.voigtVec σ 5)]
  · rintro ⟨hAsymm, hwork⟩
    have htest : ∀ v : Fin 6 → ℝ,
        0 ≤ star (v ∘ fun i : Fin 3 ↦ ⟨i.val, by omega⟩) ⬝ᵥ
          (A *ᵥ (v ∘ fun i : Fin 3 ↦ ⟨i.val, by omega⟩)) +
          2 * d0 * v 3 * v 3 + 2 * d1 * v 4 * v 4 + 2 * d2 * v 5 * v 5 := fun v ↦ by
      rw [← frobenius_voigtToMatrix_apply A d0 d1 d2 v v]
      exact hwork _ (Elasticity.isSymm_voigtToMatrix v)
    refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hAsymm) fun w ↦ ?_, ?_, ?_, ?_⟩
    · have hw := htest ![w 0, w 1, w 2, 0, 0, 0]
      have heq : (![w 0, w 1, w 2, 0, 0, 0] ∘ fun i : Fin 3 ↦ (⟨i.val, by omega⟩ : Fin 6)) = w := by
        ext i; fin_cases i <;> rfl
      rw [heq] at hw; norm_num at hw; exact hw
    · have hw := htest ![0, 0, 0, 1, 0, 0]
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Function.comp_apply] at hw
      norm_num at hw; linarith
    · have hw := htest ![0, 0, 0, 0, 1, 0]
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Function.comp_apply] at hw
      norm_num at hw; linarith
    · have hw := htest ![0, 0, 0, 0, 0, 1]
      simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Function.comp_apply] at hw
      norm_num at hw; linarith

/-- Positive definiteness of an orthotropic block-diagonal Voigt matrix is equivalent to symmetry
together with strict positivity of the Frobenius work form on nonzero symmetric `3 × 3` tensors. -/
theorem posDef_orthotropicBlockMatrix_iff_frobenius {A : Matrix (Fin 3) (Fin 3) ℝ}
    {d0 d1 d2 : ℝ} :
    (Elasticity.orthotropicBlockMatrix A d0 d1 d2).PosDef ↔
      (Elasticity.orthotropicBlockMatrix A d0 d1 d2).IsSymm ∧
        ∀ σ : Matrix (Fin 3) (Fin 3) ℝ, σ.IsSymm → σ ≠ 0 →
          0 < ⟪σ, applyVoigtOperator (Elasticity.orthotropicBlockMatrix A d0 d1 d2) σ⟫_ℝ := by
  rw [Elasticity.posDef_orthotropicBlockMatrix_iff, Elasticity.orthotropicBlockMatrix_isSymm_iff]
  let emb : Fin 3 → Fin 6 := fun i ↦ ⟨i.val, by omega⟩
  constructor
  · rintro ⟨hA, hd0, hd1, hd2⟩
    refine ⟨Matrix.isHermitian_iff_isSymm.mp hA.isHermitian, fun σ hσ hσ0 ↦ ?_⟩
    rw [frobenius_inner_applyVoigtOperator_orthotropicBlockMatrix A d0 d1 d2 hσ σ]
    set u := Elasticity.voigtVec σ with hu_def
    have h3 : 0 ≤ 2 * d0 * u 3 * u 3 := by nlinarith [sq_nonneg (u 3)]
    have h4 : 0 ≤ 2 * d1 * u 4 * u 4 := by nlinarith [sq_nonneg (u 4)]
    have h5 : 0 ≤ 2 * d2 * u 5 * u 5 := by nlinarith [sq_nonneg (u 5)]
    by_cases hu0 : u ∘ emb ≠ 0
    · linarith [hA.dotProduct_mulVec_pos hu0]
    · push Not at hu0
      have hzero : star (u ∘ emb) ⬝ᵥ (A *ᵥ (u ∘ emb)) = 0 := by simp [hu0]
      have h345 : u 3 ≠ 0 ∨ u 4 ≠ 0 ∨ u 5 ≠ 0 := by
        by_contra hnot; push Not at hnot; apply hσ0
        rw [← Elasticity.voigtToMatrix_voigtVec hσ, ← hu_def]
        have hu_zero : u = 0 := by
          ext k; fin_cases k <;>
            first | exact congrFun hu0 0 | exact congrFun hu0 1 | exact congrFun hu0 2 |
              exact hnot.1 | exact hnot.2.1 | exact hnot.2.2
        rw [hu_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [Elasticity.voigtToMatrix_def]
      rcases h345 with h3' | h4' | h5'
      · linarith [mul_pos (by positivity : 0 < 2 * d0) (mul_self_pos.mpr h3')]
      · linarith [mul_pos (by positivity : 0 < 2 * d1) (mul_self_pos.mpr h4')]
      · linarith [mul_pos (by positivity : 0 < 2 * d2) (mul_self_pos.mpr h5')]
  · rintro ⟨hAsymm, hwork⟩
    have htest : ∀ v : Fin 6 → ℝ, v ≠ 0 →
        0 < star (v ∘ emb) ⬝ᵥ (A *ᵥ (v ∘ emb)) +
          2 * d0 * v 3 * v 3 + 2 * d1 * v 4 * v 4 + 2 * d2 * v 5 * v 5 := fun v hv ↦ by
      have hv_mat : Elasticity.voigtToMatrix v ≠ 0 := fun h0 ↦ hv (by
        rw [← Elasticity.voigtVec_voigtToMatrix v, h0, Elasticity.voigtVec_zero])
      rw [← frobenius_voigtToMatrix_apply A d0 d1 d2 v v]
      exact hwork _ (Elasticity.isSymm_voigtToMatrix v) hv_mat
    refine ⟨Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hAsymm) fun w hw ↦ ?_, ?_, ?_, ?_⟩
    · let v : Fin 6 → ℝ := ![w 0, w 1, w 2, 0, 0, 0]
      have hv0 : v ≠ 0 := fun h0 ↦ hw (by
        ext i; fin_cases i <;> first | exact congrFun h0 0 | exact congrFun h0 1 |
          exact congrFun h0 2)
      have hpos := htest v hv0
      have heq : (v ∘ emb) = w := by ext i; fin_cases i <;> rfl
      rw [heq] at hpos; simp only [v] at hpos; norm_num at hpos; exact hpos
    · have hpos := htest ![0, 0, 0, 1, 0, 0] (fun h0 ↦ by simpa using congrFun h0 3)
      simp only [emb, star_trivial, dotProduct, mulVec, Fin.sum_univ_three,
        Function.comp_apply] at hpos; norm_num at hpos; linarith
    · have hpos := htest ![0, 0, 0, 0, 1, 0] (fun h0 ↦ by simpa using congrFun h0 4)
      simp only [emb, star_trivial, dotProduct, mulVec, Fin.sum_univ_three,
        Function.comp_apply] at hpos; norm_num at hpos; linarith
    · have hpos := htest ![0, 0, 0, 0, 0, 1] (fun h0 ↦ by simpa using congrFun h0 5)
      simp only [emb, star_trivial, dotProduct, mulVec, Fin.sum_univ_three,
        Function.comp_apply] at hpos; norm_num at hpos; linarith

/-- If an orthotropic block-diagonal compliance matrix `S` is positive definite, then its inverse
stiffness matrix `S⁻¹` is also positive definite and defines a strictly positive Frobenius work
form on all nonzero symmetric strain tensors. -/
theorem stiffness_work_pos_of_posDef_orthotropicBlockMatrix {A : Matrix (Fin 3) (Fin 3) ℝ}
    {d0 d1 d2 : ℝ} (hS : (Elasticity.orthotropicBlockMatrix A d0 d1 d2).PosDef) :
    (Elasticity.orthotropicBlockMatrix A d0 d1 d2)⁻¹.PosDef ∧
      ∀ ε : Matrix (Fin 3) (Fin 3) ℝ, ε.IsSymm → ε ≠ 0 →
        0 < ⟪ε, applyVoigtOperator (Elasticity.orthotropicBlockMatrix A d0 d1 d2)⁻¹ ε⟫_ℝ := by
  obtain ⟨hA, hd0, hd1, hd2⟩ := Elasticity.posDef_orthotropicBlockMatrix_iff.mp hS
  have hinv_eq := orthotropicBlockMatrix_inv hA.isUnit hd0.ne' hd1.ne' hd2.ne'
  refine ⟨hS.inv, fun ε hε hε0 ↦ ?_⟩
  rw [hinv_eq]
  exact (posDef_orthotropicBlockMatrix_iff_frobenius.mp (hinv_eq ▸ hS.inv)).2 ε hε hε0

end VoigtDualityAndWork

/-! ### Isotropic Material Model, Rotational Equivariance, and Incompressible Limit -/

section IsotropicModel

/-- The `3 × 3` normal compliance subblock of an isotropic material with Poisson ratio `ν`. -/
def isotropicComplianceNormalBlock (ν : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -ν, -ν], ![-ν, 1, -ν], ![-ν, -ν, 1]]

theorem isotropicComplianceNormalBlock_def (ν : ℝ) :
    isotropicComplianceNormalBlock ν =
      Matrix.of ![![1, -ν, -ν], ![-ν, 1, -ν], ![-ν, -ν, 1]] := by rfl

@[simp] theorem isSymm_isotropicComplianceNormalBlock (ν : ℝ) :
    (isotropicComplianceNormalBlock ν).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem det_isotropicComplianceNormalBlock (ν : ℝ) :
    (isotropicComplianceNormalBlock ν).det = (1 + ν) ^ 2 * (1 - 2 * ν) := by
  rw [Matrix.det_fin_three]
  simp only [isotropicComplianceNormalBlock_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring

/-- The `6 × 6` Voigt compliance matrix of an isotropic material with Young's modulus `E` and
Poisson ratio `ν`. -/
noncomputable def isotropicComplianceVoigt (E ν : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (1 / E) • Elasticity.orthotropicBlockMatrix (isotropicComplianceNormalBlock ν)
    (1 + ν) (1 + ν) (1 + ν)

theorem isotropicComplianceVoigt_def (E ν : ℝ) :
    isotropicComplianceVoigt E ν =
      (1 / E) • Elasticity.orthotropicBlockMatrix (isotropicComplianceNormalBlock ν)
        (1 + ν) (1 + ν) (1 + ν) := by rfl

theorem isotropicComplianceVoigt_eq_orthotropicBlockMatrix (E ν : ℝ) :
    isotropicComplianceVoigt E ν =
      Elasticity.orthotropicBlockMatrix ((1 / E) • isotropicComplianceNormalBlock ν)
        ((1 + ν) / E) ((1 + ν) / E) ((1 + ν) / E) := by
  rw [isotropicComplianceVoigt_def, smul_orthotropicBlockMatrix]; congr 1 <;> ring

@[simp] theorem isSymm_isotropicComplianceVoigt (E ν : ℝ) :
    (isotropicComplianceVoigt E ν).IsSymm := by
  rw [isotropicComplianceVoigt_eq_orthotropicBlockMatrix,
    Elasticity.orthotropicBlockMatrix_isSymm_iff]
  exact (isSymm_isotropicComplianceNormalBlock ν).smul (1 / E)

/-- Shear modulus `G = E / (2 * (1 + ν))` of an isotropic material. -/
noncomputable def shearModulusIso (E ν : ℝ) : ℝ := E / (2 * (1 + ν))
theorem shearModulusIso_def (E ν : ℝ) : shearModulusIso E ν = E / (2 * (1 + ν)) := by rfl

/-- Young's modulus identity `E = 2 * G * (1 + ν)` when `1 + ν ≠ 0`. -/
theorem young_eq_two_mul_shearModulusIso (E : ℝ) {ν : ℝ} (hν : 1 + ν ≠ 0) :
    E = 2 * shearModulusIso E ν * (1 + ν) := by rw [shearModulusIso_def]; field_simp [hν]

/-- First Lamé constant `λ = (E / (1 - 2 * ν)) * (ν / (1 + ν))` of an isotropic material. -/
noncomputable def lameFirstIso (E ν : ℝ) : ℝ := (E / (1 - 2 * ν)) * (ν / (1 + ν))
theorem lameFirstIso_def (E ν : ℝ) :
    lameFirstIso E ν = (E / (1 - 2 * ν)) * (ν / (1 + ν)) := by rfl

/-- Bulk-trace combination `3 * λ + 2 * G = E / (1 - 2 * ν)` for isotropic Lamé parameters. -/
theorem three_mul_lameFirstIso_add_two_mul_shearModulusIso (E : ℝ) {ν : ℝ}
    (hν1 : 1 + ν ≠ 0) (hν2 : 1 - 2 * ν ≠ 0) :
    3 * lameFirstIso E ν + 2 * shearModulusIso E ν = E / (1 - 2 * ν) := by
  rw [lameFirstIso_def, shearModulusIso_def]; field_simp [hν1, hν2]; ring

/-- Tensorial isotropic Hooke stress `σ = 2 * G • ε + (λ * tr(ε)) • I`. -/
def isotropicStress (G lam : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 * G) • ε + (lam * ε.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem isotropicStress_def (G lam : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicStress G lam ε =
      (2 * G) • ε + (lam * ε.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

@[simp] theorem isSymm_isotropicStress (G lam : ℝ) {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    (isotropicStress G lam ε).IsSymm :=
  (hε.smul (2 * G)).add (isSymm_one.smul (lam * ε.trace))

@[simp, grind =] theorem trace_isotropicStress (G lam : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ) :
    (isotropicStress G lam ε).trace = (3 * lam + 2 * G) * ε.trace := by
  rw [isotropicStress_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]; ring

/-- Tensorial isotropic compliance strain
`ε = (1 / (2 * G)) • (σ - (λ / (3 * λ + 2 * G) * tr(σ)) • I)`. -/
noncomputable def isotropicComplianceStrain (G lam : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / (2 * G)) • (σ - (lam / (3 * lam + 2 * G) * σ.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

theorem isotropicComplianceStrain_def (G lam : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicComplianceStrain G lam σ =
      (1 / (2 * G)) •
        (σ - (lam / (3 * lam + 2 * G) * σ.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rfl

@[simp] theorem isSymm_isotropicComplianceStrain (G lam : ℝ) {σ : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : σ.IsSymm) : (isotropicComplianceStrain G lam σ).IsSymm :=
  (hσ.sub (isSymm_one.smul _)).smul (1 / (2 * G))

theorem trace_isotropicComplianceStrain {G lam : ℝ} (hG : G ≠ 0) (hK : 3 * lam + 2 * G ≠ 0)
    (σ : Matrix (Fin 3) (Fin 3) ℝ) :
    (isotropicComplianceStrain G lam σ).trace = σ.trace / (3 * lam + 2 * G) := by
  have h2G : 2 * G ≠ 0 := mul_ne_zero two_ne_zero hG
  rw [isotropicComplianceStrain_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul, Nat.cast_ofNat]; rw [eq_div_iff hK]
  calc (1 / (2 * G) * (σ.trace - lam / (3 * lam + 2 * G) * σ.trace * 3)) * (3 * lam + 2 * G)
      = (1 / (2 * G)) * ((3 * lam + 2 * G) * σ.trace -
          ((lam * σ.trace * 3) / (3 * lam + 2 * G)) * (3 * lam + 2 * G)) := by ring
    _ = (1 / (2 * G)) * ((3 * lam + 2 * G) * σ.trace - lam * σ.trace * 3) := by
          rw [div_mul_cancel₀ _ hK]
    _ = ((2 * G) / (2 * G)) * σ.trace := by ring
    _ = σ.trace := by rw [div_self h2G, one_mul]

/-- Exact mutual inversion between `isotropicStress` and `isotropicComplianceStrain` whenever
`G ≠ 0` and `3 * lam + 2 * G ≠ 0`. -/
theorem isotropic_stress_iff_compliance_strain {G lam : ℝ} (hG : G ≠ 0)
    (hK : 3 * lam + 2 * G ≠ 0) (σ ε : Matrix (Fin 3) (Fin 3) ℝ) :
    σ = isotropicStress G lam ε ↔ ε = isotropicComplianceStrain G lam σ := by
  have h2G : 2 * G ≠ 0 := mul_ne_zero two_ne_zero hG
  constructor
  · rintro rfl
    rw [isotropicComplianceStrain_def, trace_isotropicStress, isotropicStress_def]
    have htr : lam / (3 * lam + 2 * G) * ((3 * lam + 2 * G) * ε.trace) = lam * ε.trace := by
      calc lam / (3 * lam + 2 * G) * ((3 * lam + 2 * G) * ε.trace)
          = ((lam / (3 * lam + 2 * G)) * (3 * lam + 2 * G)) * ε.trace := by ring
        _ = lam * ε.trace := by rw [div_mul_cancel₀ _ hK]
    rw [htr, add_sub_cancel_right, smul_smul, one_div_mul_cancel h2G, one_smul]
  · rintro rfl
    rw [isotropicStress_def, trace_isotropicComplianceStrain hG hK, isotropicComplianceStrain_def,
      smul_smul, mul_one_div_cancel h2G, one_smul]
    have htr : lam * (σ.trace / (3 * lam + 2 * G)) = lam / (3 * lam + 2 * G) * σ.trace := by ring
    rw [htr, sub_add_cancel]

/-- Applying `isotropicComplianceVoigt E ν` to a symmetric stress tensor agrees identically with
the Lamé compliance law `isotropicComplianceStrain`. -/
theorem applyVoigtOperator_isotropicComplianceVoigt {E ν : ℝ} (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0)
    (hν2 : 1 - 2 * ν ≠ 0) {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm) :
    applyVoigtOperator (isotropicComplianceVoigt E ν) σ =
      isotropicComplianceStrain (shearModulusIso E ν) (lameFirstIso E ν) σ := by
  have hrat : lameFirstIso E ν / (3 * lameFirstIso E ν + 2 * shearModulusIso E ν) =
      ν / (1 + ν) := by
    rw [three_mul_lameFirstIso_add_two_mul_shearModulusIso E hν1 hν2, lameFirstIso_def]
    field_simp [hE, hν1, hν2]
  have h10 := hσ.apply 0 1; have h20 := hσ.apply 0 2; have h21 := hσ.apply 1 2
  rw [isotropicComplianceStrain_def, hrat, shearModulusIso_def, isotropicComplianceVoigt_def,
    applyVoigtOperator_smul_left]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [applyVoigtOperator_def, Elasticity.voigtToMatrix_def,
      Elasticity.orthotropicBlockMatrix_def, isotropicComplianceNormalBlock_def,
      Elasticity.voigtVec_apply, Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one,
      Elasticity.voigtIdx_two, Elasticity.voigtIdx_three, Elasticity.voigtIdx_four,
      Elasticity.voigtIdx_five, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.trace,
      Matrix.diag_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    simp only [h10, h20, h21, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    (apply eq_of_sub_eq_zero; norm_num; field_simp [hE, hν1]; ring)

/-- Invertibility of `isotropicComplianceVoigt E ν` away from `E = 0`, `ν = -1`, and `ν = 1 / 2`. -/
theorem isUnit_isotropicComplianceVoigt {E ν : ℝ} (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0)
    (hν2 : 1 - 2 * ν ≠ 0) : IsUnit (isotropicComplianceVoigt E ν) := by
  rw [isotropicComplianceVoigt_eq_orthotropicBlockMatrix, isUnit_orthotropicBlockMatrix_iff]
  have hdet : ((1 / E) • isotropicComplianceNormalBlock ν).det ≠ 0 := by
    rw [Matrix.det_smul, Fintype.card_fin, det_isotropicComplianceNormalBlock]
    exact mul_ne_zero (pow_ne_zero 3 (one_div_ne_zero hE))
      (mul_ne_zero (pow_ne_zero 2 hν1) hν2)
  have hd : (1 + ν) / E ≠ 0 := div_ne_zero hν1 hE
  exact ⟨(isUnit_iff_isUnit_det _).mpr hdet.isUnit, hd, hd, hd⟩

/-- Applying `(isotropicComplianceVoigt E ν)⁻¹` to a symmetric strain tensor agrees identically
with the Lamé stress law `isotropicStress`. -/
theorem applyVoigtOperator_inv_isotropicComplianceVoigt {E ν : ℝ} (hE : E ≠ 0) (hν1 : 1 + ν ≠ 0)
    (hν2 : 1 - 2 * ν ≠ 0) {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    applyVoigtOperator (isotropicComplianceVoigt E ν)⁻¹ ε =
      isotropicStress (shearModulusIso E ν) (lameFirstIso E ν) ε := by
  have hG : shearModulusIso E ν ≠ 0 := by
    rw [shearModulusIso_def]; exact div_ne_zero hE (mul_ne_zero two_ne_zero hν1)
  have hK : 3 * lameFirstIso E ν + 2 * shearModulusIso E ν ≠ 0 := by
    rw [three_mul_lameFirstIso_add_two_mul_shearModulusIso E hν1 hν2]; exact div_ne_zero hE hν2
  set σ := isotropicStress (shearModulusIso E ν) (lameFirstIso E ν) ε
  have hσ : σ.IsSymm := isSymm_isotropicStress _ _ hε
  have hcomp : ε = applyVoigtOperator (isotropicComplianceVoigt E ν) σ := by
    rw [applyVoigtOperator_isotropicComplianceVoigt hE hν1 hν2 hσ]
    exact (isotropic_stress_iff_compliance_strain hG hK σ ε).mp rfl
  have hdet : IsUnit (isotropicComplianceVoigt E ν).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_isotropicComplianceVoigt hE hν1 hν2)
  calc applyVoigtOperator (isotropicComplianceVoigt E ν)⁻¹ ε
      = applyVoigtOperator (isotropicComplianceVoigt E ν)⁻¹
          (applyVoigtOperator (isotropicComplianceVoigt E ν) σ) := by rw [← hcomp]
    _ = applyVoigtOperator ((isotropicComplianceVoigt E ν)⁻¹ * isotropicComplianceVoigt E ν) σ :=
          applyVoigtOperator_applyVoigtOperator _ _ _
    _ = σ := by rw [nonsing_inv_mul _ hdet, applyVoigtOperator_one hσ]

/-- Exact characterization of strict positive definiteness for `isotropicComplianceVoigt E ν`:
`0 < E` and `-1 < ν < 1 / 2`. -/
theorem posDef_isotropicComplianceVoigt_iff {E ν : ℝ} :
    (isotropicComplianceVoigt E ν).PosDef ↔ 0 < E ∧ -1 < ν ∧ ν < 1 / 2 := by
  rw [isotropicComplianceVoigt_eq_orthotropicBlockMatrix,
    Elasticity.posDef_orthotropicBlockMatrix_iff, Elasticity.posDef_iff_isSylvesterPosDef3,
    Elasticity.isSylvesterPosDef3_iff]
  have hsymm : ((1 / E) • isotropicComplianceNormalBlock ν).IsSymm :=
    (isSymm_isotropicComplianceNormalBlock ν).smul (1 / E)
  have hdet : ((1 / E) • isotropicComplianceNormalBlock ν).det =
      (1 / E) ^ 3 * ((1 + ν) ^ 2 * (1 - 2 * ν)) := by
    rw [Matrix.det_smul, Fintype.card_fin, det_isotropicComplianceNormalBlock]
  have h00 : ((1 / E) • isotropicComplianceNormalBlock ν) 0 0 = 1 / E := by
    simp [isotropicComplianceNormalBlock_def]
  have h01 : ((1 / E) • isotropicComplianceNormalBlock ν) 0 1 = -(ν / E) := by
    simp [isotropicComplianceNormalBlock_def]; ring
  have h10 : ((1 / E) • isotropicComplianceNormalBlock ν) 1 0 = -(ν / E) := by
    simp [isotropicComplianceNormalBlock_def]; ring
  have h11 : ((1 / E) • isotropicComplianceNormalBlock ν) 1 1 = 1 / E := by
    simp [isotropicComplianceNormalBlock_def]
  rw [hdet, h00, h01, h10, h11]
  constructor
  · rintro ⟨⟨_, hE1, _, hΔ3⟩, hd, _, _⟩
    have hE : 0 < E := one_div_pos.mp hE1
    have hν1 : -1 < ν := by linarith [(div_pos_iff_of_pos_right hE).mp hd]
    have h12 : 0 < (1 + ν) ^ 2 * (1 - 2 * ν) :=
      pos_of_mul_pos_right hΔ3 (by positivity : 0 ≤ (1 / E) ^ 3)
    have h12' : 0 < 1 - 2 * ν := pos_of_mul_pos_right h12 (sq_pos_of_pos (by linarith)).le
    exact ⟨hE, hν1, by linarith⟩
  · rintro ⟨hE, hν1, hν2⟩
    have h1ν : 0 < 1 + ν := by linarith
    have h1mν : 0 < 1 - ν := by linarith
    have h12ν : 0 < 1 - 2 * ν := by linarith
    have hd : 0 < (1 + ν) / E := div_pos h1ν hE
    refine ⟨⟨hsymm, one_div_pos.mpr hE, ?_, by positivity⟩, hd, hd, hd⟩
    have hfac : 1 / E * (1 / E) - -(ν / E) * -(ν / E) =
        (1 / E) ^ 2 * ((1 + ν) * (1 - ν)) := by ring
    rw [hfac]; positivity

/-- Exact characterization of positive semidefiniteness for `isotropicComplianceVoigt E ν` when
`0 < E`: `-1 ≤ ν ≤ 1 / 2`. -/
theorem posSemidef_isotropicComplianceVoigt_iff {E ν : ℝ} (hE : 0 < E) :
    (isotropicComplianceVoigt E ν).PosSemidef ↔ -1 ≤ ν ∧ ν ≤ 1 / 2 := by
  rw [isotropicComplianceVoigt_eq_orthotropicBlockMatrix, posSemidef_orthotropicBlockMatrix_iff]
  have hquad : ∀ x : Fin 3 → ℝ,
      star x ⬝ᵥ (((1 / E) • isotropicComplianceNormalBlock ν) *ᵥ x) =
        (1 / E) * (((1 + ν) / 3) * ((x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2) +
          ((1 - 2 * ν) / 3) * (x 0 + x 1 + x 2) ^ 2) := fun x ↦ by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three,
      isotropicComplianceNormalBlock_def, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, smul_eq_mul]; ring
  constructor
  · rintro ⟨hN, hd, _, _⟩
    have hm0 := mul_nonneg hd hE.le
    rw [div_mul_cancel₀ _ hE.ne'] at hm0
    have h111 := hN.dotProduct_mulVec_nonneg ![1, 1, 1]
    rw [hquad] at h111
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h111
    have hmul := mul_nonneg h111 hE.le
    have hsimp : 1 / E * ((1 + ν) / 3 * ((1 - 1) ^ 2 + (1 - 1) ^ 2 + (1 - 1) ^ 2) +
        (1 - 2 * ν) / 3 * (1 + 1 + 1) ^ 2) * E = 3 * (1 - 2 * ν) := by field_simp [hE.ne']; ring
    rw [hsimp] at hmul; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hν1, hν2⟩
    have hd : 0 ≤ (1 + ν) / E := div_nonneg (by linarith) hE.le
    refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr ((isSymm_isotropicComplianceNormalBlock ν).smul (1 / E)))
      fun x ↦ ?_, hd, hd, hd⟩
    rw [hquad]
    have h1 : 0 ≤ (1 + ν) / 3 := by linarith
    have h2 : 0 ≤ (1 - 2 * ν) / 3 := by linarith
    have hE1 : 0 ≤ 1 / E := (one_div_pos.mpr hE).le
    positivity

private lemma trace_conj_of_mul_transpose_eq_one {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q * Qᵀ = 1) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (Q * A * Qᵀ).trace = A.trace := by
  rw [Matrix.trace_mul_comm (Q * A) Qᵀ, ← Matrix.mul_assoc, mul_eq_one_comm.mp hQ, Matrix.one_mul]

/-- Full $O(3)$ rotational equivariance of the isotropic Hooke stress law. -/
theorem isotropicStress_conj (G lam : ℝ) (ε : Matrix (Fin 3) (Fin 3) ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q * Qᵀ = 1) :
    isotropicStress G lam (Q * ε * Qᵀ) = Q * isotropicStress G lam ε * Qᵀ := by
  rw [isotropicStress_def, isotropicStress_def, trace_conj_of_mul_transpose_eq_one hQ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ]

/-- Full $O(3)$ rotational equivariance of the isotropic Hooke compliance strain law. -/
theorem isotropicComplianceStrain_conj (G lam : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q * Qᵀ = 1) :
    isotropicComplianceStrain G lam (Q * σ * Qᵀ) =
      Q * isotropicComplianceStrain G lam σ * Qᵀ := by
  rw [isotropicComplianceStrain_def, isotropicComplianceStrain_def,
    trace_conj_of_mul_transpose_eq_one hQ]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ]

/-- Divergence `λ → +∞` of `lameFirstIso E ν` in the incompressible limit `ν → (1 / 2)⁻` when
`0 < E`. -/
theorem tendsto_lameFirstIso_atTop {E : ℝ} (hE : 0 < E) :
    Filter.Tendsto (lameFirstIso E) (nhdsWithin (1 / 2) (Set.Iio (1 / 2))) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro b
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  let B : ℝ := max b 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  refine ⟨min (1 / 4) (E / (12 * B)), by positivity, fun ν hdist hνlt ↦ ?_⟩
  have hlt_half : ν < 1 / 2 := hνlt
  have hdist1 : dist ν (1 / 2) < 1 / 4 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist2 : dist ν (1 / 2) < E / (12 * B) := lt_of_lt_of_le hdist (min_le_right _ _)
  rw [Real.dist_eq, abs_of_neg (by linarith : ν - 1 / 2 < 0)] at hdist1 hdist2
  have h12_pos : 0 < 1 - 2 * ν := by linarith
  have hrat : 1 / 6 ≤ ν / (1 + ν) := by rw [le_div_iff₀ (by linarith : 0 < 1 + ν)]; linarith
  have hdiv : 6 * B ≤ E / (1 - 2 * ν) := by
    rw [le_div_iff₀ h12_pos]
    have hmul := mul_lt_mul_of_pos_left hdist2 (by positivity : (0 : ℝ) < 12 * B)
    have hcancel : 12 * B * (E / (12 * B)) = E := by field_simp [hB.ne']
    nlinarith
  have hprod : B ≤ lameFirstIso E ν := by
    rw [lameFirstIso_def]
    calc B = (6 * B) * (1 / 6) := by ring
      _ ≤ (E / (1 - 2 * ν)) * (ν / (1 + ν)) :=
          mul_le_mul hdiv hrat (by norm_num) (div_nonneg hE.le h12_pos.le)
  exact le_trans (le_max_left b 1) hprod

/-- Convergence of `isotropicComplianceStrain G lam σ` as `lam → +∞` to the incompressible
compliance operator `isotropicComplianceVoigt (3 * G) (1 / 2)` for `0 < G` and symmetric `σ`. -/
theorem tendsto_isotropicComplianceStrain_atTop {G : ℝ} (hG : 0 < G)
    {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm) :
    Filter.Tendsto (fun lam ↦ isotropicComplianceStrain G lam σ) Filter.atTop
      (nhds (applyVoigtOperator (isotropicComplianceVoigt (3 * G) (1 / 2)) σ)) := by
  have hlim_scalar : Filter.Tendsto (fun lam : ℝ ↦ lam / (3 * lam + 2 * G)) Filter.atTop
      (nhds (1 / 3 : ℝ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    refine ⟨max 1 (|G| + |G| / ε), fun lam hlam ↦ ?_⟩
    have hlam1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
    have hlamG : |G| + |G| / ε ≤ lam := le_trans (le_max_right _ _) hlam
    have hdenom_gt : lam < 3 * lam + 2 * G := by
      linarith [neg_abs_le G, div_nonneg (abs_nonneg G) hε.le]
    have hdenom_pos : 0 < 3 * lam + 2 * G := by linarith
    rw [Real.dist_eq]
    have hdiff : lam / (3 * lam + 2 * G) - 1 / 3 = (-2 * G) / (3 * (3 * lam + 2 * G)) := by
      field_simp [hdenom_pos.ne']; ring
    rw [hdiff, abs_div, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg,
      abs_of_pos (by positivity : 0 < 3 * (3 * lam + 2 * G)),
      div_lt_iff₀ (by positivity : 0 < 3 * (3 * lam + 2 * G))]
    have hmul : |G| ≤ ε * lam := by
      have h1 : |G| / ε ≤ lam := by linarith [abs_nonneg G]
      rwa [div_le_iff₀ hε, mul_comm] at h1
    nlinarith
  have htarget : applyVoigtOperator (isotropicComplianceVoigt (3 * G) (1 / 2)) σ =
      (1 / (2 * G)) • (σ - ((1 / 3 : ℝ) * σ.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    have h10 := hσ.apply 0 1; have h20 := hσ.apply 0 2; have h21 := hσ.apply 1 2
    rw [isotropicComplianceVoigt_def, applyVoigtOperator_smul_left]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [applyVoigtOperator_def, Elasticity.voigtToMatrix_def,
        Elasticity.orthotropicBlockMatrix_def, isotropicComplianceNormalBlock_def,
        Elasticity.voigtVec_apply, Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one,
        Elasticity.voigtIdx_two, Elasticity.voigtIdx_three, Elasticity.voigtIdx_four,
        Elasticity.voigtIdx_five, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.trace,
        Matrix.diag_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.smul_apply,
        Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue] <;>
      simp only [h10, h20, h21, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      (apply eq_of_sub_eq_zero; norm_num; field_simp [hG.ne']; ring)
  rw [htarget]
  exact (tendsto_const_nhds.sub
    ((hlim_scalar.mul_const σ.trace).smul_const (1 : Matrix (Fin 3) (Fin 3) ℝ))).const_smul
    (1 / (2 * G))

/-- At `ν = 1 / 2` with `0 < E`, `isotropicComplianceVoigt E (1 / 2)` is positive semidefinite. -/
theorem posSemidef_isotropicComplianceVoigt_half {E : ℝ} (hE : 0 < E) :
    (isotropicComplianceVoigt E (1 / 2)).PosSemidef :=
  (posSemidef_isotropicComplianceVoigt_iff hE).mpr ⟨by norm_num, le_rfl⟩

/-- Hydrostatic stress `voigtVec 1` lies in the kernel of `isotropicComplianceVoigt E (1 / 2)`. -/
theorem isotropicComplianceVoigt_half_mulVec_one (E : ℝ) :
    isotropicComplianceVoigt E (1 / 2) *ᵥ Elasticity.voigtVec (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      0 := by
  ext k; fin_cases k <;>
    simp only [isotropicComplianceVoigt_eq_orthotropicBlockMatrix,
      Elasticity.orthotropicBlockMatrix_def, isotropicComplianceNormalBlock_def,
      Elasticity.voigtVec_apply, Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one,
      Elasticity.voigtIdx_two, Elasticity.voigtIdx_three, Elasticity.voigtIdx_four,
      Elasticity.voigtIdx_five, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.of_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.isValue, Pi.zero_apply] <;> norm_num <;> ring

/-- `isotropicComplianceVoigt E (1 / 2)` is never strictly positive definite. -/
theorem not_posDef_isotropicComplianceVoigt_half (E : ℝ) :
    ¬ (isotropicComplianceVoigt E (1 / 2)).PosDef := by
  rw [posDef_isotropicComplianceVoigt_iff]; rintro ⟨_, _, hlt⟩; exact lt_irrefl (1 / 2 : ℝ) hlt

end IsotropicModel

/-! ### Transversely Isotropic Model, Rotational Invariance, and Compliance Constraints -/

section TransverselyIsotropicModel

/-- Five-parameter vector `p = ![Ex, Ez, Gxy, Gxz, nuxz]` of a transversely isotropic material
with isotropy plane `xy` and symmetry axis `z`. -/
abbrev TransIsoParams := Fin 5 → ℝ

/-- Constructs a 5-parameter transversely isotropic vector `![Ex, Ez, Gxy, Gxz, nuxz]`. -/
def mkTransIsoParams (Ex Ez Gxy Gxz nuxz : ℝ) : Fin 5 → ℝ := ![Ex, Ez, Gxy, Gxz, nuxz]
theorem mkTransIsoParams_def (Ex Ez Gxy Gxz nuxz : ℝ) :
    mkTransIsoParams Ex Ez Gxy Gxz nuxz = ![Ex, Ez, Gxy, Gxz, nuxz] := by rfl

@[simp, grind =] theorem mkTransIsoParams_zero (Ex Ez Gxy Gxz nuxz : ℝ) :
    mkTransIsoParams Ex Ez Gxy Gxz nuxz 0 = Ex := by rfl
@[simp, grind =] theorem mkTransIsoParams_one (Ex Ez Gxy Gxz nuxz : ℝ) :
    mkTransIsoParams Ex Ez Gxy Gxz nuxz 1 = Ez := by rfl
@[simp, grind =] theorem mkTransIsoParams_two (Ex Ez Gxy Gxz nuxz : ℝ) :
    mkTransIsoParams Ex Ez Gxy Gxz nuxz 2 = Gxy := by rfl
@[simp, grind =] theorem mkTransIsoParams_three (Ex Ez Gxy Gxz nuxz : ℝ) :
    mkTransIsoParams Ex Ez Gxy Gxz nuxz 3 = Gxz := by rfl
@[simp, grind =] theorem mkTransIsoParams_four (Ex Ez Gxy Gxz nuxz : ℝ) :
    mkTransIsoParams Ex Ez Gxy Gxz nuxz 4 = nuxz := by rfl

/-- Physical positivity of the four Young's and shear moduli `Ex, Ez, Gxy, Gxz > 0` while allowing
arbitrary sign for the Poisson ratio `nuxz`. -/
def HasPositiveModuli (p : Fin 5 → ℝ) : Prop := 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 ∧ 0 < p 3
theorem hasPositiveModuli_def (p : Fin 5 → ℝ) :
    HasPositiveModuli p = (0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 ∧ 0 < p 3) := by rfl
@[simp, grind =] theorem hasPositiveModuli_iff {p : Fin 5 → ℝ} :
    HasPositiveModuli p ↔ 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 ∧ 0 < p 3 := Iff.rfl

/-- Standard `3 × 3` normal compliance block of a transversely isotropic material under
Maxwell–Betti reciprocity `ν_{zx} / E_z = ν_{xz} / E_x`. -/
noncomputable def transIsoNormalBlock (p : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / p 0, 1 / p 0 - 1 / (2 * p 2), -p 4 / p 0],
    ![1 / p 0 - 1 / (2 * p 2), 1 / p 0, -p 4 / p 0], ![-p 4 / p 0, -p 4 / p 0, 1 / p 1]]

theorem transIsoNormalBlock_def (p : Fin 5 → ℝ) :
    transIsoNormalBlock p = Matrix.of ![![1 / p 0, 1 / p 0 - 1 / (2 * p 2), -p 4 / p 0],
      ![1 / p 0 - 1 / (2 * p 2), 1 / p 0, -p 4 / p 0], ![-p 4 / p 0, -p 4 / p 0, 1 / p 1]] := by
  rfl

@[simp] theorem isSymm_transIsoNormalBlock (p : Fin 5 → ℝ) : (transIsoNormalBlock p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Standard `6 × 6` Voigt compliance matrix of a transversely isotropic material with parameters
`p = ![Ex, Ez, Gxy, Gxz, nuxz]` under Maxwell–Betti reciprocity. -/
noncomputable def transIsoComplianceVoigt (p : Fin 5 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Elasticity.orthotropicBlockMatrix (transIsoNormalBlock p)
    (1 / (2 * p 3)) (1 / (2 * p 3)) (1 / (2 * p 2))

theorem transIsoComplianceVoigt_def (p : Fin 5 → ℝ) :
    transIsoComplianceVoigt p = Elasticity.orthotropicBlockMatrix (transIsoNormalBlock p)
      (1 / (2 * p 3)) (1 / (2 * p 3)) (1 / (2 * p 2)) := by rfl

@[simp] theorem isSymm_transIsoComplianceVoigt (p : Fin 5 → ℝ) :
    (transIsoComplianceVoigt p).IsSymm :=
  Elasticity.orthotropicBlockMatrix_isSymm_iff.mpr (isSymm_transIsoNormalBlock p)

/-- Transversely isotropic `6 × 6` Voigt stiffness matrix `(transIsoComplianceVoigt p)⁻¹`. -/
noncomputable def transIsoStiffnessVoigt (p : Fin 5 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (transIsoComplianceVoigt p)⁻¹
theorem transIsoStiffnessVoigt_def (p : Fin 5 → ℝ) :
    transIsoStiffnessVoigt p = (transIsoComplianceVoigt p)⁻¹ := by rfl

/-- Literal `3 × 3` normal compliance block placing `-p 4 / p 1 = -ν_{xz} / E_z` in all four
normal-axial coupling entries. -/
noncomputable def transIsoNormalBlockLiteral (p : Fin 5 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 / p 0, 1 / p 0 - 1 / (2 * p 2), -p 4 / p 1],
    ![1 / p 0 - 1 / (2 * p 2), 1 / p 0, -p 4 / p 1], ![-p 4 / p 1, -p 4 / p 1, 1 / p 1]]

theorem transIsoNormalBlockLiteral_def (p : Fin 5 → ℝ) :
    transIsoNormalBlockLiteral p = Matrix.of ![![1 / p 0, 1 / p 0 - 1 / (2 * p 2), -p 4 / p 1],
      ![1 / p 0 - 1 / (2 * p 2), 1 / p 0, -p 4 / p 1], ![-p 4 / p 1, -p 4 / p 1, 1 / p 1]] := by
  rfl

@[simp] theorem isSymm_transIsoNormalBlockLiteral (p : Fin 5 → ℝ) :
    (transIsoNormalBlockLiteral p).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Literal `6 × 6` Voigt compliance matrix with normal-axial coupling entries `-p 4 / p 1`. -/
noncomputable def transIsoComplianceVoigtLiteral (p : Fin 5 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Elasticity.orthotropicBlockMatrix (transIsoNormalBlockLiteral p)
    (1 / (2 * p 3)) (1 / (2 * p 3)) (1 / (2 * p 2))

theorem transIsoComplianceVoigtLiteral_def (p : Fin 5 → ℝ) :
    transIsoComplianceVoigtLiteral p =
      Elasticity.orthotropicBlockMatrix (transIsoNormalBlockLiteral p)
        (1 / (2 * p 3)) (1 / (2 * p 3)) (1 / (2 * p 2)) := by rfl

@[simp] theorem isSymm_transIsoComplianceVoigtLiteral (p : Fin 5 → ℝ) :
    (transIsoComplianceVoigtLiteral p).IsSymm :=
  Elasticity.orthotropicBlockMatrix_isSymm_iff.mpr (isSymm_transIsoNormalBlockLiteral p)

/-- Necessary and sufficient algebraic conditions for a symmetric orthotropic block-diagonal Voigt
operator to commute with arbitrary rotations `Elasticity.cylToCartMatrix θ` about the `z`-axis on
all symmetric `3 × 3` tensors. -/
theorem applyVoigtOperator_orthotropicBlockMatrix_cylToCartMatrix_comm_iff
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) {d0 d1 d2 : ℝ} :
    (∀ (θ : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ), σ.IsSymm →
      applyVoigtOperator (Elasticity.orthotropicBlockMatrix A d0 d1 d2)
        (Elasticity.cylToCartMatrix θ * σ * (Elasticity.cylToCartMatrix θ)ᵀ) =
      Elasticity.cylToCartMatrix θ *
        applyVoigtOperator (Elasticity.orthotropicBlockMatrix A d0 d1 d2) σ *
        (Elasticity.cylToCartMatrix θ)ᵀ) ↔
      A 0 0 = A 1 1 ∧ A 0 2 = A 1 2 ∧ d0 = d1 ∧ A 0 0 - A 0 1 = d2 := by
  have h10 := hA.apply 0 1; have h20 := hA.apply 0 2; have h21 := hA.apply 1 2
  constructor
  · intro hrot
    let σ₁ := Elasticity.voigtToMatrix ![1, 0, 0, 0, 0, 0]
    have h₁ := hrot (Real.pi / 2) σ₁ (Elasticity.isSymm_voigtToMatrix _)
    have h00_11 : A 1 1 = A 0 0 := by
      simpa [σ₁, applyVoigtOperator_def, Elasticity.cylToCartMatrix_def,
        Elasticity.voigtToMatrix_def, Elasticity.orthotropicBlockMatrix_def,
        Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_six,
        Real.cos_pi_div_two, Real.sin_pi_div_two] using congrFun (congrFun h₁ 1) 1
    have h02_12 : A 1 2 = A 0 2 := by
      have heq := congrFun (congrFun h₁ 2) 2
      simp only [σ₁, applyVoigtOperator_def, Elasticity.cylToCartMatrix_def,
        Elasticity.voigtToMatrix_def, Elasticity.orthotropicBlockMatrix_def,
        Elasticity.voigtVec_apply, Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one,
        Elasticity.voigtIdx_two, Elasticity.voigtIdx_three, Elasticity.voigtIdx_four,
        Elasticity.voigtIdx_five, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_six, Matrix.of_apply, Matrix.transpose_apply,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Fin.val_zero, Fin.val_one, Fin.val_two,
        Fin.isValue] at heq
      norm_num [h20, h21] at heq; exact heq
    let σ₂ := Elasticity.voigtToMatrix ![0, 0, 0, 0, 1, 0]
    have h₂ := hrot (Real.pi / 2) σ₂ (Elasticity.isSymm_voigtToMatrix _)
    have hd0_d1 : d0 = d1 := by
      simpa [σ₂, applyVoigtOperator_def, Elasticity.cylToCartMatrix_def,
        Elasticity.voigtToMatrix_def, Elasticity.orthotropicBlockMatrix_def,
        Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_six,
        Real.cos_pi_div_two, Real.sin_pi_div_two] using congrFun (congrFun h₂ 1) 2
    let σ₃ := Elasticity.voigtToMatrix ![1, -1, 0, 0, 0, 0]
    have h₃ := hrot (Real.pi / 4) σ₃ (Elasticity.isSymm_voigtToMatrix _)
    have hshear : A 0 0 - A 0 1 = d2 := by
      have heq := congrFun (congrFun h₃ 0) 1
      simp only [σ₃, applyVoigtOperator_def, Elasticity.cylToCartMatrix_def,
        Elasticity.voigtToMatrix_def, Elasticity.orthotropicBlockMatrix_def,
        Elasticity.voigtVec_apply, Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one,
        Elasticity.voigtIdx_two, Elasticity.voigtIdx_three, Elasticity.voigtIdx_four,
        Elasticity.voigtIdx_five, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_six, Matrix.of_apply, Matrix.transpose_apply,
        Real.cos_pi_div_four, Real.sin_pi_div_four, Fin.val_zero, Fin.val_one, Fin.val_two,
        Fin.isValue] at heq
      norm_num [h10, h00_11] at heq; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact ⟨h00_11.symm, h02_12.symm, hd0_d1, hshear⟩
  · rintro ⟨h00, h02, hd01, hshear⟩ θ σ hσ
    have h11 : A 1 1 = A 0 0 := h00.symm; have h12 : A 1 2 = A 0 2 := h02.symm
    have hd1_eq : d1 = d0 := hd01.symm; have hd2_eq : d2 = A 0 0 - A 0 1 := hshear.symm
    have hσ10 := hσ.apply 0 1; have hσ20 := hσ.apply 0 2; have hσ21 := hσ.apply 1 2
    have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.cos_sq_add_sin_sq θ]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [applyVoigtOperator_def, Elasticity.cylToCartMatrix_def,
        Elasticity.voigtToMatrix_def, Elasticity.orthotropicBlockMatrix_def,
        Elasticity.voigtVec_apply, Elasticity.voigtIdx_zero, Elasticity.voigtIdx_one,
        Elasticity.voigtIdx_two, Elasticity.voigtIdx_three, Elasticity.voigtIdx_four,
        Elasticity.voigtIdx_five, Matrix.mul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_six, Matrix.of_apply, Matrix.transpose_apply,
        Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue] <;>
      norm_num [h10, h20, h21, h11, h12, hd1_eq, hd2_eq, hσ10, hσ20, hσ21] <;>
      ring_nf <;> simp only [hs2] <;> ring

/-- Rotational equivariance of `transIsoComplianceVoigt p` under arbitrary rotations
`Elasticity.cylToCartMatrix θ` about the `z`-axis for all parameters `p` and symmetric stresses. -/
theorem applyVoigtOperator_transIsoComplianceVoigt_cylToCartMatrix (p : Fin 5 → ℝ) (θ : ℝ)
    {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm) :
    applyVoigtOperator (transIsoComplianceVoigt p)
        (Elasticity.cylToCartMatrix θ * σ * (Elasticity.cylToCartMatrix θ)ᵀ) =
      Elasticity.cylToCartMatrix θ *
        applyVoigtOperator (transIsoComplianceVoigt p) σ *
        (Elasticity.cylToCartMatrix θ)ᵀ := by
  rw [transIsoComplianceVoigt_def]
  refine (applyVoigtOperator_orthotropicBlockMatrix_cylToCartMatrix_comm_iff
    (isSymm_transIsoNormalBlock p)).mpr ⟨rfl, rfl, rfl, ?_⟩ θ σ hσ
  simp [transIsoNormalBlock_def]

/-- Rotational equivariance of `transIsoStiffnessVoigt p` under arbitrary rotations
`Elasticity.cylToCartMatrix θ` about the `z`-axis whenever `transIsoComplianceVoigt p` is
invertible. -/
theorem applyVoigtOperator_transIsoStiffnessVoigt_cylToCartMatrix {p : Fin 5 → ℝ}
    (hS : IsUnit (transIsoComplianceVoigt p)) (θ : ℝ)
    {ε : Matrix (Fin 3) (Fin 3) ℝ} (hε : ε.IsSymm) :
    applyVoigtOperator (transIsoStiffnessVoigt p)
        (Elasticity.cylToCartMatrix θ * ε * (Elasticity.cylToCartMatrix θ)ᵀ) =
      Elasticity.cylToCartMatrix θ *
        applyVoigtOperator (transIsoStiffnessVoigt p) ε *
        (Elasticity.cylToCartMatrix θ)ᵀ := by
  rw [transIsoStiffnessVoigt_def]
  set σ := applyVoigtOperator (transIsoComplianceVoigt p)⁻¹ ε
  have hσ : σ.IsSymm := isSymm_applyVoigtOperator _ _
  have hdet : IsUnit (transIsoComplianceVoigt p).det := (isUnit_iff_isUnit_det _).mp hS
  have hSσ : applyVoigtOperator (transIsoComplianceVoigt p) σ = ε := by
    rw [applyVoigtOperator_applyVoigtOperator, mul_nonsing_inv _ hdet, applyVoigtOperator_one hε]
  have hrot_symm : (Elasticity.cylToCartMatrix θ * σ * (Elasticity.cylToCartMatrix θ)ᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hσ.eq, Matrix.mul_assoc]
  have hcomm := applyVoigtOperator_transIsoComplianceVoigt_cylToCartMatrix p θ hσ
  rw [hSσ] at hcomm
  calc applyVoigtOperator (transIsoComplianceVoigt p)⁻¹
        (Elasticity.cylToCartMatrix θ * ε * (Elasticity.cylToCartMatrix θ)ᵀ)
      = applyVoigtOperator (transIsoComplianceVoigt p)⁻¹
          (applyVoigtOperator (transIsoComplianceVoigt p)
            (Elasticity.cylToCartMatrix θ * σ * (Elasticity.cylToCartMatrix θ)ᵀ)) := by rw [hcomm]
    _ = Elasticity.cylToCartMatrix θ * σ * (Elasticity.cylToCartMatrix θ)ᵀ := by
          rw [applyVoigtOperator_applyVoigtOperator, nonsing_inv_mul _ hdet,
            applyVoigtOperator_one hrot_symm]

private lemma quad_transIsoPattern {a b c d : ℝ} (x : Fin 3 → ℝ) :
    2 * d * (star x ⬝ᵥ (Matrix.of ![![a, b, c], ![b, a, c], ![c, c, d]] *ᵥ x)) =
      d * (a - b) * (x 0 - x 1) ^ 2 + 2 * (d * x 2 + c * (x 0 + x 1)) ^ 2 +
        ((a + b) * d - 2 * c ^ 2) * (x 0 + x 1) ^ 2 := by
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]; ring

private lemma posSemidef_transIsoPattern_iff {a b c d : ℝ} (hab : 0 < a - b) (hd : 0 < d) :
    (Matrix.of ![![a, b, c], ![b, a, c], ![c, c, d]]).PosSemidef ↔
      0 ≤ (a + b) * d - 2 * c ^ 2 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![a, b, c], ![b, a, c], ![c, c, d]]
  have hsymm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  constructor
  · intro hM
    have h2d := mul_nonneg (by positivity : 0 ≤ 2 * d) (hM.dotProduct_mulVec_nonneg ![d, d, -2 * c])
    rw [quad_transIsoPattern] at h2d
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h2d
    have hsimp : d * (a - b) * (d - d) ^ 2 + 2 * (d * (-2 * c) + c * (d + d)) ^ 2 +
        ((a + b) * d - 2 * c ^ 2) * (d + d) ^ 2 = ((a + b) * d - 2 * c ^ 2) * (2 * d) ^ 2 := by ring
    rw [hsimp] at h2d; exact nonneg_of_mul_nonneg_left h2d (by positivity)
  · intro hcond
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_
    have hrhs : 0 ≤ 2 * d * (star x ⬝ᵥ (M *ᵥ x)) := by
      rw [quad_transIsoPattern]
      linarith [(by positivity : 0 ≤ d * (a - b) * (x 0 - x 1) ^ 2),
        (by positivity : 0 ≤ 2 * (d * x 2 + c * (x 0 + x 1)) ^ 2),
        mul_nonneg hcond (sq_nonneg (x 0 + x 1))]
    exact nonneg_of_mul_nonneg_right hrhs (by positivity)

private lemma posDef_transIsoPattern_iff {a b c d : ℝ} (hab : 0 < a - b) (hd : 0 < d) :
    (Matrix.of ![![a, b, c], ![b, a, c], ![c, c, d]]).PosDef ↔
      0 < (a + b) * d - 2 * c ^ 2 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![a, b, c], ![b, a, c], ![c, c, d]]
  have hsymm : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  constructor
  · intro hM
    have hne : (![d, d, -2 * c] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ hd.ne' (by simpa using congrFun h0 0)
    have h2d := mul_pos (by positivity : 0 < 2 * d) (hM.dotProduct_mulVec_pos hne)
    rw [quad_transIsoPattern] at h2d
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at h2d
    have hsimp : d * (a - b) * (d - d) ^ 2 + 2 * (d * (-2 * c) + c * (d + d)) ^ 2 +
        ((a + b) * d - 2 * c ^ 2) * (d + d) ^ 2 = ((a + b) * d - 2 * c ^ 2) * (2 * d) ^ 2 := by ring
    rw [hsimp] at h2d; exact pos_of_mul_pos_left h2d (by positivity)
  · intro hcond
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun x hx ↦ ?_
    have hrhs : 0 < 2 * d * (star x ⬝ᵥ (M *ᵥ x)) := by
      rw [quad_transIsoPattern]
      have h1 : 0 ≤ d * (a - b) * (x 0 - x 1) ^ 2 := by positivity
      have h2 : 0 ≤ 2 * (d * x 2 + c * (x 0 + x 1)) ^ 2 := by positivity
      have h3 : 0 ≤ ((a + b) * d - 2 * c ^ 2) * (x 0 + x 1) ^ 2 :=
        mul_nonneg hcond.le (sq_nonneg _)
      by_cases hsum : x 0 + x 1 ≠ 0
      · linarith [mul_pos hcond (sq_pos_of_ne_zero hsum)]
      · push Not at hsum
        by_cases hdiff : x 0 - x 1 ≠ 0
        · linarith [mul_pos (mul_pos hd hab) (sq_pos_of_ne_zero hdiff)]
        · push Not at hdiff
          have hx0 : x 0 = 0 := by linarith
          have hx1 : x 1 = 0 := by linarith
          have hx2 : x 2 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
          rw [hsum, mul_zero, add_zero]
          linarith [mul_pos two_pos (sq_pos_of_ne_zero (mul_ne_zero hd.ne' hx2))]
    exact pos_of_mul_pos_right hrhs (by positivity)

/-- Under `HasPositiveModuli p`, `transIsoComplianceVoigt p` is strictly positive definite iff
`p 0 ^ 2 - 4 * p 2 * p 0 + 4 * p 2 * p 4 ^ 2 * p 1 < 0`. -/
theorem posDef_transIsoComplianceVoigt_iff {p : Fin 5 → ℝ} (hp : HasPositiveModuli p) :
    (transIsoComplianceVoigt p).PosDef ↔
      (p 0) ^ 2 - 4 * p 2 * p 0 + 4 * p 2 * (p 4) ^ 2 * p 1 < 0 := by
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  rw [transIsoComplianceVoigt_def, Elasticity.posDef_orthotropicBlockMatrix_iff]
  have hd3 : 0 < 1 / (2 * p 3) := by positivity
  have hd2 : 0 < 1 / (2 * p 2) := by positivity
  have hab : 0 < 1 / p 0 - (1 / p 0 - 1 / (2 * p 2)) := by ring_nf; positivity
  rw [and_iff_left hd2, and_iff_left hd3, and_iff_left hd3, transIsoNormalBlock_def,
    posDef_transIsoPattern_iff hab (by positivity)]
  have halg : (1 / p 0 + (1 / p 0 - 1 / (2 * p 2))) * (1 / p 1) - 2 * (-p 4 / p 0) ^ 2 =
      -((p 0) ^ 2 - 4 * p 2 * p 0 + 4 * p 2 * (p 4) ^ 2 * p 1) /
        (2 * (p 0) ^ 2 * p 1 * p 2) := by field_simp [hp0.ne', hp1.ne', hp2.ne']; ring
  rw [halg, div_pos_iff_of_pos_right (by positivity : 0 < 2 * (p 0) ^ 2 * p 1 * p 2), neg_pos]

/-- Under `HasPositiveModuli p`, `transIsoComplianceVoigt p` is positive semidefinite iff
`p 0 ^ 2 - 4 * p 2 * p 0 + 4 * p 2 * p 4 ^ 2 * p 1 ≤ 0`. -/
theorem posSemidef_transIsoComplianceVoigt_iff {p : Fin 5 → ℝ} (hp : HasPositiveModuli p) :
    (transIsoComplianceVoigt p).PosSemidef ↔
      (p 0) ^ 2 - 4 * p 2 * p 0 + 4 * p 2 * (p 4) ^ 2 * p 1 ≤ 0 := by
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  rw [transIsoComplianceVoigt_def, posSemidef_orthotropicBlockMatrix_iff]
  have hd3 : 0 ≤ 1 / (2 * p 3) := by positivity
  have hd2 : 0 ≤ 1 / (2 * p 2) := by positivity
  have hab : 0 < 1 / p 0 - (1 / p 0 - 1 / (2 * p 2)) := by ring_nf; positivity
  rw [and_iff_left hd2, and_iff_left hd3, and_iff_left hd3, transIsoNormalBlock_def,
    posSemidef_transIsoPattern_iff hab (by positivity)]
  have halg : (1 / p 0 + (1 / p 0 - 1 / (2 * p 2))) * (1 / p 1) - 2 * (-p 4 / p 0) ^ 2 =
      -((p 0) ^ 2 - 4 * p 2 * p 0 + 4 * p 2 * (p 4) ^ 2 * p 1) /
        (2 * (p 0) ^ 2 * p 1 * p 2) := by field_simp [hp0.ne', hp1.ne', hp2.ne']; ring
  have hden : 0 < 2 * (p 0) ^ 2 * p 1 * p 2 := by positivity
  rw [halg]
  refine ⟨fun h ↦ ?_, fun h ↦ div_nonneg (neg_nonneg.mpr h) hden.le⟩
  have hm := mul_nonneg h hden.le; rw [div_mul_cancel₀ _ hden.ne'] at hm; linarith

/-- Under `HasPositiveModuli p`, `transIsoComplianceVoigtLiteral p` is positive semidefinite iff
`p 0 * (p 1 + 4 * p 2 * p 4 ^ 2) ≤ 4 * p 2 * p 1`. -/
theorem posSemidef_transIsoComplianceVoigtLiteral_iff {p : Fin 5 → ℝ}
    (hp : HasPositiveModuli p) :
    (transIsoComplianceVoigtLiteral p).PosSemidef ↔
      p 0 * (p 1 + 4 * p 2 * (p 4) ^ 2) ≤ 4 * p 2 * p 1 := by
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  rw [transIsoComplianceVoigtLiteral_def, posSemidef_orthotropicBlockMatrix_iff]
  have hd3 : 0 ≤ 1 / (2 * p 3) := by positivity
  have hd2 : 0 ≤ 1 / (2 * p 2) := by positivity
  have hab : 0 < 1 / p 0 - (1 / p 0 - 1 / (2 * p 2)) := by ring_nf; positivity
  rw [and_iff_left hd2, and_iff_left hd3, and_iff_left hd3, transIsoNormalBlockLiteral_def,
    posSemidef_transIsoPattern_iff hab (by positivity)]
  have halg : (1 / p 0 + (1 / p 0 - 1 / (2 * p 2))) * (1 / p 1) - 2 * (-p 4 / p 1) ^ 2 =
      (4 * p 2 * p 1 - p 0 * (p 1 + 4 * p 2 * (p 4) ^ 2)) /
        (2 * p 0 * (p 1) ^ 2 * p 2) := by field_simp [hp0.ne', hp1.ne', hp2.ne']; ring
  have hden : 0 < 2 * p 0 * (p 1) ^ 2 * p 2 := by positivity
  rw [halg]
  refine ⟨fun h ↦ ?_, fun h ↦ div_nonneg (sub_nonneg.mpr h) hden.le⟩
  have hm := mul_nonneg h hden.le; rw [div_mul_cancel₀ _ hden.ne'] at hm; linarith

/-- Simplified Arnold–Falk parameter inequality system guaranteeing positive semidefiniteness of
the transversely isotropic compliance matrix. -/
def SatisfiesPaperConstraint (p : Fin 5 → ℝ) : Prop :=
  p 0 * |p 0 / (2 * p 2) - 1| + (p 4) ^ 2 * p 1 ≤ p 0 - (p 4) ^ 2 * p 1 ∧ p 0 - 4 * p 2 ≤ 0

theorem satisfiesPaperConstraint_def (p : Fin 5 → ℝ) :
    SatisfiesPaperConstraint p =
      (p 0 * |p 0 / (2 * p 2) - 1| + (p 4) ^ 2 * p 1 ≤ p 0 - (p 4) ^ 2 * p 1 ∧
        p 0 - 4 * p 2 ≤ 0) := by rfl

@[simp, grind =] theorem satisfiesPaperConstraint_iff {p : Fin 5 → ℝ} :
    SatisfiesPaperConstraint p ↔
      p 0 * |p 0 / (2 * p 2) - 1| + (p 4) ^ 2 * p 1 ≤ p 0 - (p 4) ^ 2 * p 1 ∧
        p 0 - 4 * p 2 ≤ 0 := Iff.rfl

/-- Strict form of the Arnold–Falk parameter inequality system guaranteeing positive definiteness
of both compliance and stiffness matrices. -/
def SatisfiesStrictPaperConstraint (p : Fin 5 → ℝ) : Prop :=
  p 0 * |p 0 / (2 * p 2) - 1| + (p 4) ^ 2 * p 1 < p 0 - (p 4) ^ 2 * p 1 ∧ p 0 - 4 * p 2 < 0

theorem satisfiesStrictPaperConstraint_def (p : Fin 5 → ℝ) :
    SatisfiesStrictPaperConstraint p =
      (p 0 * |p 0 / (2 * p 2) - 1| + (p 4) ^ 2 * p 1 < p 0 - (p 4) ^ 2 * p 1 ∧
        p 0 - 4 * p 2 < 0) := by rfl

@[simp, grind =] theorem satisfiesStrictPaperConstraint_iff {p : Fin 5 → ℝ} :
    SatisfiesStrictPaperConstraint p ↔
      p 0 * |p 0 / (2 * p 2) - 1| + (p 4) ^ 2 * p 1 < p 0 - (p 4) ^ 2 * p 1 ∧
        p 0 - 4 * p 2 < 0 := Iff.rfl

theorem SatisfiesStrictPaperConstraint.satisfiesPaperConstraint {p : Fin 5 → ℝ}
    (h : SatisfiesStrictPaperConstraint p) : SatisfiesPaperConstraint p := ⟨h.1.le, h.2.le⟩

/-- Under `HasPositiveModuli p`, `SatisfiesPaperConstraint p` implies
`(transIsoComplianceVoigt p).PosSemidef`. -/
theorem posSemidef_transIsoComplianceVoigt_of_satisfiesPaperConstraint {p : Fin 5 → ℝ}
    (hp : HasPositiveModuli p) (hc : SatisfiesPaperConstraint p) :
    (transIsoComplianceVoigt p).PosSemidef := by
  rw [posSemidef_transIsoComplianceVoigt_iff hp]; rcases hp with ⟨hp0, _, hp2, _⟩
  have hle : p 0 * (p 0 / (2 * p 2) - 1) ≤ p 0 * |p 0 / (2 * p 2) - 1| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hp0.le
  have h1 : p 0 * (p 0 / (2 * p 2) - 1) ≤ p 0 - 2 * (p 4) ^ 2 * p 1 := by linarith [hc.1]
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * p 2)
  have hsimp : 2 * p 2 * (p 0 * (p 0 / (2 * p 2) - 1)) = (p 0) ^ 2 - 2 * p 2 * p 0 := by
    field_simp [hp2.ne']
  linarith

/-- Under `HasPositiveModuli p`, `SatisfiesStrictPaperConstraint p` implies
`(transIsoComplianceVoigt p).PosDef`. -/
theorem posDef_transIsoComplianceVoigt_of_satisfiesStrictPaperConstraint {p : Fin 5 → ℝ}
    (hp : HasPositiveModuli p) (hc : SatisfiesStrictPaperConstraint p) :
    (transIsoComplianceVoigt p).PosDef := by
  rw [posDef_transIsoComplianceVoigt_iff hp]; rcases hp with ⟨hp0, _, hp2, _⟩
  have hle : p 0 * (p 0 / (2 * p 2) - 1) ≤ p 0 * |p 0 / (2 * p 2) - 1| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hp0.le
  have h1 : p 0 * (p 0 / (2 * p 2) - 1) < p 0 - 2 * (p 4) ^ 2 * p 1 := by linarith [hc.1]
  have hmul := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * p 2)
  have hsimp : 2 * p 2 * (p 0 * (p 0 / (2 * p 2) - 1)) = (p 0) ^ 2 - 2 * p 2 * p 0 := by
    field_simp [hp2.ne']
  linarith

/-- Under `HasPositiveModuli p` and `SatisfiesStrictPaperConstraint p`,
`(transIsoStiffnessVoigt p).PosDef` holds. -/
theorem posDef_transIsoStiffnessVoigt_of_satisfiesStrictPaperConstraint {p : Fin 5 → ℝ}
    (hp : HasPositiveModuli p) (hc : SatisfiesStrictPaperConstraint p) :
    (transIsoStiffnessVoigt p).PosDef :=
  (posDef_transIsoComplianceVoigt_of_satisfiesStrictPaperConstraint hp hc).inv

/-- When `2 * p 2 ≤ p 0`, `SatisfiesPaperConstraint p` is equivalent to
`(transIsoComplianceVoigt p).PosSemidef`. -/
theorem satisfiesPaperConstraint_iff_posSemidef_transIsoComplianceVoigt {p : Fin 5 → ℝ}
    (hp : HasPositiveModuli p) (hnu : 2 * p 2 ≤ p 0) :
    SatisfiesPaperConstraint p ↔ (transIsoComplianceVoigt p).PosSemidef := by
  refine ⟨posSemidef_transIsoComplianceVoigt_of_satisfiesPaperConstraint hp, fun hpsd ↦ ?_⟩
  rw [posSemidef_transIsoComplianceVoigt_iff hp] at hpsd; rcases hp with ⟨hp0, hp1, hp2, _⟩
  have hnonneg : 0 ≤ p 0 / (2 * p 2) - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  rw [satisfiesPaperConstraint_iff, abs_of_nonneg hnonneg]
  have h4p2 : p 0 - 4 * p 2 ≤ 0 := by
    have hnn : 0 ≤ 4 * p 2 * (p 4) ^ 2 * p 1 := by positivity
    exact nonpos_of_mul_nonpos_right (by linarith : p 0 * (p 0 - 4 * p 2) ≤ 0) hp0
  have hsimp : p 0 * (p 0 / (2 * p 2) - 1) = ((p 0) ^ 2 - 2 * p 2 * p 0) / (2 * p 2) := by
    field_simp [hp2.ne']
  have hdiv : p 0 * (p 0 / (2 * p 2) - 1) ≤ p 0 - 2 * (p 4) ^ 2 * p 1 := by
    rw [hsimp, div_le_iff₀ (by positivity)]; linarith
  exact ⟨by linarith, h4p2⟩

/-- When `2 * p 2 ≤ p 0`, `SatisfiesStrictPaperConstraint p` is equivalent to
`(transIsoComplianceVoigt p).PosDef`. -/
theorem satisfiesStrictPaperConstraint_iff_posDef_transIsoComplianceVoigt {p : Fin 5 → ℝ}
    (hp : HasPositiveModuli p) (hnu : 2 * p 2 ≤ p 0) :
    SatisfiesStrictPaperConstraint p ↔ (transIsoComplianceVoigt p).PosDef := by
  refine ⟨posDef_transIsoComplianceVoigt_of_satisfiesStrictPaperConstraint hp, fun hpd ↦ ?_⟩
  rw [posDef_transIsoComplianceVoigt_iff hp] at hpd; rcases hp with ⟨hp0, hp1, hp2, _⟩
  have hnonneg : 0 ≤ p 0 / (2 * p 2) - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]; linarith
  rw [satisfiesStrictPaperConstraint_iff, abs_of_nonneg hnonneg]
  have h4p2 : p 0 - 4 * p 2 < 0 := by
    have hnn : 0 ≤ 4 * p 2 * (p 4) ^ 2 * p 1 := by positivity
    exact neg_of_mul_neg_right (by linarith : p 0 * (p 0 - 4 * p 2) < 0) hp0.le
  have hsimp : p 0 * (p 0 / (2 * p 2) - 1) = ((p 0) ^ 2 - 2 * p 2 * p 0) / (2 * p 2) := by
    field_simp [hp2.ne']
  have hdiv : p 0 * (p 0 / (2 * p 2) - 1) < p 0 - 2 * (p 4) ^ 2 * p 1 := by
    rw [hsimp, div_lt_iff₀ (by positivity)]; linarith
  exact ⟨by linarith, h4p2⟩

/-- Ground-truth laminated rotor material parameter vector `![2e11, 2e8, 7.6923e10, 5e8, 0.3]`. -/
noncomputable def groundTruthParams : Fin 5 → ℝ := ![2e11, 2e8, 7.6923e10, 5e8, 0.3]
theorem groundTruthParams_def : groundTruthParams = ![2e11, 2e8, 7.6923e10, 5e8, 0.3] := by rfl

@[simp, grind =] theorem groundTruthParams_zero : groundTruthParams 0 = 2e11 := by rfl
@[simp, grind =] theorem groundTruthParams_one : groundTruthParams 1 = 2e8 := by rfl
@[simp, grind =] theorem groundTruthParams_two : groundTruthParams 2 = 7.6923e10 := by rfl
@[simp, grind =] theorem groundTruthParams_three : groundTruthParams 3 = 5e8 := by rfl
@[simp, grind =] theorem groundTruthParams_four : groundTruthParams 4 = 0.3 := by rfl

theorem hasPositiveModuli_groundTruthParams : HasPositiveModuli groundTruthParams := by
  rw [hasPositiveModuli_iff]; norm_num

theorem satisfiesStrictPaperConstraint_groundTruthParams :
    SatisfiesStrictPaperConstraint groundTruthParams := by
  rw [satisfiesStrictPaperConstraint_iff]; norm_num

theorem satisfiesPaperConstraint_groundTruthParams :
    SatisfiesPaperConstraint groundTruthParams :=
  satisfiesStrictPaperConstraint_groundTruthParams.satisfiesPaperConstraint

/-- Explicit negative quadratic-form value on `![200, 200, 1, 0, 0, 0]` for
`transIsoComplianceVoigtLiteral groundTruthParams`. -/
theorem quadForm_neg_transIsoComplianceVoigtLiteral_groundTruthParams :
    star (![200, 200, 1, 0, 0, 0] : Fin 6 → ℝ) ⬝ᵥ
        (transIsoComplianceVoigtLiteral groundTruthParams *ᵥ ![200, 200, 1, 0, 0, 0]) < 0 := by
  rw [transIsoComplianceVoigtLiteral_def, transIsoNormalBlockLiteral_def,
    Elasticity.orthotropicBlockMatrix_def]
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_six, Matrix.of_apply,
    groundTruthParams_zero, groundTruthParams_one, groundTruthParams_two,
    groundTruthParams_three, groundTruthParams_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]; norm_num

/-- Although `groundTruthParams` satisfies `HasPositiveModuli` and
`SatisfiesStrictPaperConstraint`, the literal matrix `transIsoComplianceVoigtLiteral` at
`groundTruthParams` is not positive semidefinite. -/
theorem not_posSemidef_transIsoComplianceVoigtLiteral_groundTruthParams :
    ¬ (transIsoComplianceVoigtLiteral groundTruthParams).PosSemidef := fun hpsd ↦
  not_lt_of_ge (hpsd.dotProduct_mulVec_nonneg ![200, 200, 1, 0, 0, 0])
    quadForm_neg_transIsoComplianceVoigtLiteral_groundTruthParams

theorem posDef_transIsoComplianceVoigt_groundTruthParams :
    (transIsoComplianceVoigt groundTruthParams).PosDef :=
  posDef_transIsoComplianceVoigt_of_satisfiesStrictPaperConstraint
    hasPositiveModuli_groundTruthParams satisfiesStrictPaperConstraint_groundTruthParams

theorem posDef_transIsoStiffnessVoigt_groundTruthParams :
    (transIsoStiffnessVoigt groundTruthParams).PosDef :=
  posDef_transIsoComplianceVoigt_groundTruthParams.inv

/-- Every `Ex ∈ [2.36e9, 3.076e11]` with the remaining entries of `groundTruthParams` has
strictly positive moduli. -/
theorem hasPositiveModuli_of_Ex_mem_Icc {Ex : ℝ}
    (hEx : Ex ∈ Set.Icc (2.36e9 : ℝ) (3.076e11 : ℝ)) :
    HasPositiveModuli ![Ex, 2e8, 7.6923e10, 5e8, 0.3] := by
  rcases hEx with ⟨hlo, _⟩; rw [hasPositiveModuli_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  exact ⟨by linarith, by norm_num, by norm_num, by norm_num⟩

/-- Every `Ex ∈ [2.36e9, 3.076e11]` with the remaining entries of `groundTruthParams` satisfies
`SatisfiesStrictPaperConstraint`. -/
theorem satisfiesStrictPaperConstraint_of_Ex_mem_Icc {Ex : ℝ}
    (hEx : Ex ∈ Set.Icc (2.36e9 : ℝ) (3.076e11 : ℝ)) :
    SatisfiesStrictPaperConstraint ![Ex, 2e8, 7.6923e10, 5e8, 0.3] := by
  rcases hEx with ⟨hlo, hhi⟩; rw [satisfiesStrictPaperConstraint_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨?_, by linarith⟩
  have h1 : Ex * (Ex / (2 * 7.6923e10) - 1) + 0.3 ^ 2 * 2e8 < Ex - 0.3 ^ 2 * 2e8 := by
    have hprod : (Ex - 2.36e9) * (Ex - 3.076e11) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  have h2 : Ex * -(Ex / (2 * 7.6923e10) - 1) + 0.3 ^ 2 * 2e8 < Ex - 0.3 ^ 2 * 2e8 := by
    nlinarith [sq_nonneg Ex]
  rcases le_or_gt 0 (Ex / (2 * 7.6923e10) - 1) with hnn | hneg
  · rwa [abs_of_nonneg hnn]
  · rwa [abs_of_neg hneg]

/-- Every `Ex ∈ [2.36e9, 3.076e11]` with the remaining entries of `groundTruthParams` yields a
strictly positive-definite compliance matrix `transIsoComplianceVoigt`. -/
theorem posDef_transIsoComplianceVoigt_of_Ex_mem_Icc {Ex : ℝ}
    (hEx : Ex ∈ Set.Icc (2.36e9 : ℝ) (3.076e11 : ℝ)) :
    (transIsoComplianceVoigt ![Ex, 2e8, 7.6923e10, 5e8, 0.3]).PosDef :=
  posDef_transIsoComplianceVoigt_of_satisfiesStrictPaperConstraint
    (hasPositiveModuli_of_Ex_mem_Icc hEx) (satisfiesStrictPaperConstraint_of_Ex_mem_Icc hEx)

/-- At `Ex = 3.1e11`, `![3.1e11, 2e8, 7.6923e10, 5e8, 0.3]` violates `SatisfiesPaperConstraint`. -/
theorem not_satisfiesPaperConstraint_at_3_1e11 :
    ¬ SatisfiesPaperConstraint ![3.1e11, 2e8, 7.6923e10, 5e8, 0.3] := by
  rw [satisfiesPaperConstraint_iff]; norm_num

/-- At `Ex = 3.1e11`, `transIsoComplianceVoigt ![3.1e11, 2e8, 7.6923e10, 5e8, 0.3]` is not
positive semidefinite. -/
theorem not_posSemidef_transIsoComplianceVoigt_at_3_1e11 :
    ¬ (transIsoComplianceVoigt ![3.1e11, 2e8, 7.6923e10, 5e8, 0.3]).PosSemidef := by
  have hp : HasPositiveModuli ![3.1e11, 2e8, 7.6923e10, 5e8, 0.3] := by
    rw [hasPositiveModuli_iff]; norm_num
  rw [posSemidef_transIsoComplianceVoigt_iff hp]; norm_num

/-- Concrete auxetic transversely isotropic witness with negative Poisson ratio `p 4 = -0.3 < 0`. -/
noncomputable def auxeticParams : Fin 5 → ℝ := ![1e11, 2e8, 7.6923e10, 5e8, -0.3]
theorem auxeticParams_def : auxeticParams = ![1e11, 2e8, 7.6923e10, 5e8, -0.3] := by rfl
theorem auxeticParams_poisson_neg : auxeticParams 4 < 0 := by change (-0.3 : ℝ) < 0; norm_num

theorem hasPositiveModuli_auxeticParams : HasPositiveModuli auxeticParams := by
  rw [hasPositiveModuli_iff, auxeticParams_def]; norm_num

theorem satisfiesStrictPaperConstraint_auxeticParams :
    SatisfiesStrictPaperConstraint auxeticParams := by
  rw [satisfiesStrictPaperConstraint_iff, auxeticParams_def]; norm_num

theorem posDef_transIsoComplianceVoigt_auxeticParams :
    (transIsoComplianceVoigt auxeticParams).PosDef :=
  posDef_transIsoComplianceVoigt_of_satisfiesStrictPaperConstraint
    hasPositiveModuli_auxeticParams satisfiesStrictPaperConstraint_auxeticParams

/-- Sharpness witness for `2 * p 2 ≤ p 0` in
`satisfiesPaperConstraint_iff_posSemidef_transIsoComplianceVoigt`. -/
theorem sharpness_posDef_not_satisfiesPaperConstraint :
    HasPositiveModuli ![1, 1, 1, 1, 0.6] ∧
      (transIsoComplianceVoigt ![1, 1, 1, 1, 0.6]).PosDef ∧
      ¬ SatisfiesPaperConstraint ![1, 1, 1, 1, 0.6] := by
  have hp : HasPositiveModuli ![1, 1, 1, 1, 0.6] := by rw [hasPositiveModuli_iff]; norm_num
  exact ⟨hp, (posDef_transIsoComplianceVoigt_iff hp).mpr (by norm_num),
    by rw [satisfiesPaperConstraint_iff]; norm_num⟩

end TransverselyIsotropicModel

end Papers.arxiv_2405_06388
