module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Tim Sulimov, "Maurer-Cartan
   methods in perturbative quantum mechanics", arXiv:2401.17476 (v1),
   https://arxiv.org/abs/2401.17476. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.DifferentialGraded.Lie
public import Papers.arxiv_2401_17476.Grassmann

/-!
# Superspace of Eigensystems as a Differential Graded Lie Algebra

This module formalizes Section 2.1 of
Losev--Sulimov (`arXiv:2401.17476v1`):

1. **Superspace of eigensystems**: `EigensystemSuperspace ℋ` (`(ℂ[θ, c] ⊗ ℋ) × ℂ[c]`),
   six-component constructor `mkEigensystem` and coordinate projections, `ℤ`-grading
   `eigensystemGrading` (`ℋ̂ = ℋ̂₀ ⊕ ℋ̂₁ ⊕ ℋ̂₂`) with `DirectSum.Decomposition`, and
   `ℤ₂`-grading `eigensystemZ2Grading` (`ℋ̂_even ⊕ ℋ̂_odd`).
2. **Graded Lie bracket and differential**: `eigensystemBracket` (`{Ψ, Φ}`), generic bracket
   formulas in `ℋ̂₀` and `ℋ̂₁`, graded-antisymmetry, the degree-`1` differential
   `eigensystemDiff H` (`Q`), and the `TauCeti.IsDGLieAlgebra` theorem on `ℋ̂`.

## Main declarations

* `EigensystemSuperspace`, `mkEigensystem`, `eigensystemGrading`, `eigensystemZ2Grading`
* `eigensystemBracket`, `eigensystemBracket_gradeZero`, `eigensystemBracket_gradeOne`
* `eigensystemBracket_graded_antisymm`, `eigensystemDiff`, `isDGLieAlgebra_eigensystem`

## Source correspondence

* `main.tex`: Section 2.1, Examples 1--2, Remark 1, and
  DGLA structure of `ℋ̂`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2401_17476

/-- The **superspace of eigensystems** `ℋ̂ = (ℂ[θ, c] ⊗ ℋ) × ℂ[c]` associated to a complex
vector space `ℋ`. -/
abbrev EigensystemSuperspace (ℋ : Type*) [AddCommGroup ℋ] [Module ℂ ℋ] : Type _ :=
  (GrassmannAlg ⊗[ℂ] ℋ) × GhostAlg

section SuperspaceStructure

variable {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]

/-- Helper extracting the `ℋ`-component along a scalar linear functional `f : ℂ[θ, c] →ₗ[ℂ] ℂ`. -/
noncomputable def tensorCoordProj (f : GrassmannAlg →ₗ[ℂ] ℂ) :
    (GrassmannAlg ⊗[ℂ] ℋ) →ₗ[ℂ] ℋ :=
  (TensorProduct.lid ℂ ℋ).toLinearMap.comp (f.rTensor ℋ)

@[simp] theorem tensorCoordProj_tmul (f : GrassmannAlg →ₗ[ℂ] ℂ) (x : GrassmannAlg) (v : ℋ) :
    tensorCoordProj f (x ⊗ₜ[ℂ] v) = f x • v := rfl

/-- Body vector component `ψ₁` of `Ψ ∈ ℋ̂`. -/
noncomputable def comp1 : EigensystemSuperspace ℋ →ₗ[ℂ] ℋ :=
  (tensorCoordProj grassmannCoord0).comp (LinearMap.fst ℂ (GrassmannAlg ⊗[ℂ] ℋ) GhostAlg)

/-- Odd `θ`-vector component `ψ₂` of `Ψ ∈ ℋ̂`. -/
noncomputable def compTheta : EigensystemSuperspace ℋ →ₗ[ℂ] ℋ :=
  (tensorCoordProj grassmannCoordTheta).comp (LinearMap.fst ℂ (GrassmannAlg ⊗[ℂ] ℋ) GhostAlg)

/-- Odd `c`-vector component `ψ₃` of `Ψ ∈ ℋ̂`. -/
noncomputable def compGhost : EigensystemSuperspace ℋ →ₗ[ℂ] ℋ :=
  (tensorCoordProj grassmannCoordGhost).comp (LinearMap.fst ℂ (GrassmannAlg ⊗[ℂ] ℋ) GhostAlg)

/-- Soul `c θ`-vector component `ψ₄` of `Ψ ∈ ℋ̂`. -/
noncomputable def compGhostTheta : EigensystemSuperspace ℋ →ₗ[ℂ] ℋ :=
  (tensorCoordProj grassmannCoordGhostTheta).comp (LinearMap.fst ℂ (GrassmannAlg ⊗[ℂ] ℋ) GhostAlg)

/-- Body scalar component `E₁` of `Ψ ∈ ℋ̂`. -/
noncomputable def compScalar0 : EigensystemSuperspace ℋ →ₗ[ℂ] ℂ :=
  ghostCoord0.comp (LinearMap.snd ℂ (GrassmannAlg ⊗[ℂ] ℋ) GhostAlg)

/-- Odd `c`-scalar component `E₂` of `Ψ ∈ ℋ̂`. -/
noncomputable def compScalarGhost : EigensystemSuperspace ℋ →ₗ[ℂ] ℂ :=
  ghostCoord1.comp (LinearMap.snd ℂ (GrassmannAlg ⊗[ℂ] ℋ) GhostAlg)

/-- Six-component constructor `mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂` representing
`(ψ₁ + θ ψ₂ + c ψ₃ + c θ ψ₄, E₁ + c E₂) ∈ ℋ̂`. -/
def mkEigensystem (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) : EigensystemSuperspace ℋ :=
  ((1 : GrassmannAlg) ⊗ₜ[ℂ] ψ₁ + thetaGen ⊗ₜ[ℂ] ψ₂ + ghostGen ⊗ₜ[ℂ] ψ₃ +
      ghostTheta ⊗ₜ[ℂ] ψ₄,
    E₁ • (1 : GhostAlg) + E₂ • ghostSubGen)

@[simp] theorem comp1_mkEigensystem (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    comp1 (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) = ψ₁ := by
  simp only [comp1, mkEigensystem, LinearMap.comp_apply, LinearMap.fst_apply, map_add,
    tensorCoordProj_tmul, grassmannCoord0_one, grassmannCoord0_thetaGen, grassmannCoord0_ghostGen,
    grassmannCoord0_ghostTheta, one_smul, zero_smul, add_zero]

@[simp] theorem compTheta_mkEigensystem (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    compTheta (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) = ψ₂ := by
  simp only [compTheta, mkEigensystem, LinearMap.comp_apply, LinearMap.fst_apply, map_add,
    tensorCoordProj_tmul, grassmannCoordTheta_one, grassmannCoordTheta_thetaGen,
    grassmannCoordTheta_ghostGen, grassmannCoordTheta_ghostTheta,
    zero_smul, one_smul, zero_add, add_zero]

@[simp] theorem compGhost_mkEigensystem (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    compGhost (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) = ψ₃ := by
  simp only [compGhost, mkEigensystem, LinearMap.comp_apply, LinearMap.fst_apply, map_add,
    tensorCoordProj_tmul, grassmannCoordGhost_one, grassmannCoordGhost_thetaGen,
    grassmannCoordGhost_ghostGen, grassmannCoordGhost_ghostTheta,
    zero_smul, one_smul, zero_add, add_zero]

@[simp] theorem compGhostTheta_mkEigensystem (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    compGhostTheta (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) = ψ₄ := by
  simp only [compGhostTheta, mkEigensystem, LinearMap.comp_apply, LinearMap.fst_apply, map_add,
    tensorCoordProj_tmul, grassmannCoordGhostTheta_one, grassmannCoordGhostTheta_thetaGen,
    grassmannCoordGhostTheta_ghostGen, grassmannCoordGhostTheta_ghostTheta,
    zero_smul, one_smul, zero_add]

@[simp] theorem compScalar0_mkEigensystem (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    compScalar0 (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) = E₁ := by
  simp only [compScalar0, mkEigensystem, LinearMap.comp_apply, LinearMap.snd_apply, map_add,
    map_smul, smul_eq_mul, ghostCoord0_one, ghostCoord0_ghostSubGen, mul_one, mul_zero, add_zero]

@[simp] theorem compScalarGhost_mkEigensystem (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    compScalarGhost (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) = E₂ := by
  simp only [compScalarGhost, mkEigensystem, LinearMap.comp_apply, LinearMap.snd_apply, map_add,
    map_smul, smul_eq_mul, ghostCoord1_one, ghostCoord1_ghostSubGen, mul_zero, mul_one, zero_add]

@[simp] theorem mkEigensystem_zero :
    mkEigensystem (0 : ℋ) 0 0 0 0 0 = 0 := by
  simp [mkEigensystem]

@[simp] theorem mkEigensystem_add (ψ₁ ψ₂ ψ₃ ψ₄ φ₁ φ₂ φ₃ φ₄ : ℋ) (E₁ E₂ F₁ F₂ : ℂ) :
    mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂ + mkEigensystem φ₁ φ₂ φ₃ φ₄ F₁ F₂ =
      mkEigensystem (ψ₁ + φ₁) (ψ₂ + φ₂) (ψ₃ + φ₃) (ψ₄ + φ₄) (E₁ + F₁) (E₂ + F₂) := by
  simp only [mkEigensystem, Prod.mk_add_mk, TensorProduct.tmul_add, add_smul]
  ext <;> abel_nf

@[simp] theorem mkEigensystem_neg (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    -mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂ =
      mkEigensystem (-ψ₁) (-ψ₂) (-ψ₃) (-ψ₄) (-E₁) (-E₂) := by
  simp only [mkEigensystem, Prod.neg_mk, TensorProduct.tmul_neg, neg_smul]
  ext <;> abel_nf

@[simp] theorem mkEigensystem_sub (ψ₁ ψ₂ ψ₃ ψ₄ φ₁ φ₂ φ₃ φ₄ : ℋ) (E₁ E₂ F₁ F₂ : ℂ) :
    mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂ - mkEigensystem φ₁ φ₂ φ₃ φ₄ F₁ F₂ =
      mkEigensystem (ψ₁ - φ₁) (ψ₂ - φ₂) (ψ₃ - φ₃) (ψ₄ - φ₄) (E₁ - F₁) (E₂ - F₂) := by
  rw [sub_eq_add_neg, mkEigensystem_neg, mkEigensystem_add]
  simp only [sub_eq_add_neg]

@[simp] theorem mkEigensystem_smul (z : ℂ) (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    z • mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂ =
      mkEigensystem (z • ψ₁) (z • ψ₂) (z • ψ₃) (z • ψ₄) (z * E₁) (z * E₂) := by
  simp only [mkEigensystem, Prod.smul_mk, smul_add, TensorProduct.tmul_smul, smul_smul]

private lemma tensor_decompose (α : GrassmannAlg ⊗[ℂ] ℋ) :
    α = (1 : GrassmannAlg) ⊗ₜ[ℂ] tensorCoordProj grassmannCoord0 α +
      thetaGen ⊗ₜ[ℂ] tensorCoordProj grassmannCoordTheta α +
      ghostGen ⊗ₜ[ℂ] tensorCoordProj grassmannCoordGhost α +
      ghostTheta ⊗ₜ[ℂ] tensorCoordProj grassmannCoordGhostTheta α := by
  induction α using TensorProduct.inductionOn with
  | tmul x v =>
    simp only [tensorCoordProj_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    exact congrArg (· ⊗ₜ[ℂ] v) (grassmann_expand x)
  | add a b ha hb =>
    simp only [map_add, TensorProduct.tmul_add]
    nth_rw 1 [ha, hb]
    abel

/-- Every element `Ψ ∈ ℋ̂` decomposes into its six canonical components. -/
theorem eigensystem_decompose (Ψ : EigensystemSuperspace ℋ) :
    Ψ = mkEigensystem (comp1 Ψ) (compTheta Ψ) (compGhost Ψ) (compGhostTheta Ψ)
      (compScalar0 Ψ) (compScalarGhost Ψ) := by
  rcases Ψ with ⟨α, β⟩
  exact Prod.ext (tensor_decompose α) (ghost_expand β)

/-- Two elements of `ℋ̂` are equal iff all six canonical components agree. -/
theorem eigensystem_ext_iff {Ψ Φ : EigensystemSuperspace ℋ} :
    Ψ = Φ ↔
      comp1 Ψ = comp1 Φ ∧ compTheta Ψ = compTheta Φ ∧ compGhost Ψ = compGhost Φ ∧
      compGhostTheta Ψ = compGhostTheta Φ ∧ compScalar0 Ψ = compScalar0 Φ ∧
      compScalarGhost Ψ = compScalarGhost Φ := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [eigensystem_decompose Ψ, eigensystem_decompose Φ, h1, h2, h3, h4, h5, h6]

@[simp] theorem mkEigensystem_inj {ψ₁ ψ₂ ψ₃ ψ₄ φ₁ φ₂ φ₃ φ₄ : ℋ} {E₁ E₂ F₁ F₂ : ℂ} :
    mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂ = mkEigensystem φ₁ φ₂ φ₃ φ₄ F₁ F₂ ↔
      ψ₁ = φ₁ ∧ ψ₂ = φ₂ ∧ ψ₃ = φ₃ ∧ ψ₄ = φ₄ ∧ E₁ = F₁ ∧ E₂ = F₂ := by
  rw [eigensystem_ext_iff]
  simp

/-! ### `ℤ`-grading and `ℤ₂`-grading on `ℋ̂` -/

/-- Degree-`0` projection `ℋ̂ →ₗ[ℂ] ℋ̂` onto `ℋ̂₀ = ℋ ⊕ ℂ`. -/
noncomputable def projGrade0 : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ where
  toFun Ψ := mkEigensystem (comp1 Ψ) 0 0 0 (compScalar0 Ψ) 0
  map_add' Ψ Φ := by simp
  map_smul' z Ψ := by simp

/-- Degree-`1` projection `ℋ̂ →ₗ[ℂ] ℋ̂` onto `ℋ̂₁ = (θ ℋ ⊕ c ℋ) ⊕ c ℂ`. -/
noncomputable def projGrade1 : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ where
  toFun Ψ := mkEigensystem 0 (compTheta Ψ) (compGhost Ψ) 0 0 (compScalarGhost Ψ)
  map_add' Ψ Φ := by simp
  map_smul' z Ψ := by simp

/-- Degree-`2` projection `ℋ̂ →ₗ[ℂ] ℋ̂` onto `ℋ̂₂ = c θ ℋ`. -/
noncomputable def projGrade2 : EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ where
  toFun Ψ := mkEigensystem 0 0 0 (compGhostTheta Ψ) 0 0
  map_add' Ψ Φ := by simp
  map_smul' z Ψ := by simp

@[simp] theorem projGrade0_mkEigensystem (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    projGrade0 (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) = mkEigensystem ψ₁ 0 0 0 E₁ 0 := by
  simp [projGrade0]

@[simp] theorem projGrade1_mkEigensystem (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    projGrade1 (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) = mkEigensystem 0 ψ₂ ψ₃ 0 0 E₂ := by
  simp [projGrade1]

@[simp] theorem projGrade2_mkEigensystem (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    projGrade2 (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) = mkEigensystem 0 0 0 ψ₄ 0 0 := by
  simp [projGrade2]

theorem projGrade_sum (Ψ : EigensystemSuperspace ℋ) :
    projGrade0 Ψ + projGrade1 Ψ + projGrade2 Ψ = Ψ := by
  rw [eigensystem_ext_iff]; simp [projGrade0, projGrade1, projGrade2]

variable (ℋ) in
/-- The `ℤ`-grading `ℋ̂ = ℋ̂₀ ⊕ ℋ̂₁ ⊕ ℋ̂₂` by total Grassmann degree in `θ` and `c`. -/
noncomputable def eigensystemGrading : ℤ → Submodule ℂ (EigensystemSuperspace ℋ)
  | (0 : ℤ) => LinearMap.range (projGrade0 : EigensystemSuperspace ℋ →ₗ[ℂ] _)
  | (1 : ℤ) => LinearMap.range (projGrade1 : EigensystemSuperspace ℋ →ₗ[ℂ] _)
  | (2 : ℤ) => LinearMap.range (projGrade2 : EigensystemSuperspace ℋ →ₗ[ℂ] _)
  | _ => ⊥

theorem mem_eigensystemGrading_zero_iff {Ψ : EigensystemSuperspace ℋ} :
    Ψ ∈ eigensystemGrading ℋ 0 ↔
      compTheta Ψ = 0 ∧ compGhost Ψ = 0 ∧ compGhostTheta Ψ = 0 ∧ compScalarGhost Ψ = 0 := by
  change Ψ ∈ LinearMap.range (projGrade0 : EigensystemSuperspace ℋ →ₗ[ℂ] _) ↔ _
  constructor
  · rintro ⟨Φ, rfl⟩; simp [projGrade0]
  · rintro ⟨h2, h3, h4, h6⟩
    refine ⟨Ψ, ?_⟩
    rw [eigensystem_ext_iff]; simp [projGrade0, h2, h3, h4, h6]

theorem mem_eigensystemGrading_one_iff {Ψ : EigensystemSuperspace ℋ} :
    Ψ ∈ eigensystemGrading ℋ 1 ↔
      comp1 Ψ = 0 ∧ compGhostTheta Ψ = 0 ∧ compScalar0 Ψ = 0 := by
  change Ψ ∈ LinearMap.range (projGrade1 : EigensystemSuperspace ℋ →ₗ[ℂ] _) ↔ _
  constructor
  · rintro ⟨Φ, rfl⟩; simp [projGrade1]
  · rintro ⟨h1, h4, h5⟩
    refine ⟨Ψ, ?_⟩
    rw [eigensystem_ext_iff]; simp [projGrade1, h1, h4, h5]

theorem mem_eigensystemGrading_two_iff {Ψ : EigensystemSuperspace ℋ} :
    Ψ ∈ eigensystemGrading ℋ 2 ↔
      comp1 Ψ = 0 ∧ compTheta Ψ = 0 ∧ compGhost Ψ = 0 ∧
      compScalar0 Ψ = 0 ∧ compScalarGhost Ψ = 0 := by
  change Ψ ∈ LinearMap.range (projGrade2 : EigensystemSuperspace ℋ →ₗ[ℂ] _) ↔ _
  constructor
  · rintro ⟨Φ, rfl⟩; simp [projGrade2]
  · rintro ⟨h1, h2, h3, h5, h6⟩
    refine ⟨Ψ, ?_⟩
    rw [eigensystem_ext_iff]; simp [projGrade2, h1, h2, h3, h5, h6]

@[simp] theorem mkEigensystem_mem_grading_zero (ψ₁ : ℋ) (E₁ : ℂ) :
    mkEigensystem ψ₁ 0 0 0 E₁ 0 ∈ eigensystemGrading ℋ 0 :=
  mem_eigensystemGrading_zero_iff.mpr (by simp)

@[simp] theorem mkEigensystem_mem_grading_one (ψ₂ ψ₃ : ℋ) (E₂ : ℂ) :
    mkEigensystem 0 ψ₂ ψ₃ 0 0 E₂ ∈ eigensystemGrading ℋ 1 :=
  mem_eigensystemGrading_one_iff.mpr (by simp)

@[simp] theorem mkEigensystem_mem_grading_two (ψ₄ : ℋ) :
    mkEigensystem 0 0 0 ψ₄ 0 0 ∈ eigensystemGrading ℋ 2 :=
  mem_eigensystemGrading_two_iff.mpr (by simp)

theorem eigensystemGrading_of_ne {p : ℤ} (h0 : p ≠ 0) (h1 : p ≠ 1) (h2 : p ≠ 2) :
    eigensystemGrading ℋ p = ⊥ := by
  rcases p with n | n
  · match n with
    | 0 => exact absurd rfl h0
    | 1 => exact absurd rfl h1
    | 2 => exact absurd rfl h2
    | _ + 3 => rfl
  · rfl

/-- Direct-sum decomposition `ℋ̂ = ⨁_{p ∈ ℤ} ℋ̂_p`. -/
noncomputable instance instDecompositionEigensystemGrading :
    DirectSum.Decomposition (eigensystemGrading ℋ) :=
  let p0 : EigensystemSuperspace ℋ →ₗ[ℂ] ↥(eigensystemGrading ℋ 0) :=
    projGrade0.codRestrict (eigensystemGrading ℋ 0) fun Ψ ↦ ⟨Ψ, rfl⟩
  let p1 : EigensystemSuperspace ℋ →ₗ[ℂ] ↥(eigensystemGrading ℋ 1) :=
    projGrade1.codRestrict (eigensystemGrading ℋ 1) fun Ψ ↦ ⟨Ψ, rfl⟩
  let p2 : EigensystemSuperspace ℋ →ₗ[ℂ] ↥(eigensystemGrading ℋ 2) :=
    projGrade2.codRestrict (eigensystemGrading ℋ 2) fun Ψ ↦ ⟨Ψ, rfl⟩
  DirectSum.Decomposition.ofLinearMap (eigensystemGrading ℋ)
    ((DirectSum.lof ℂ ℤ (fun i ↦ ↥(eigensystemGrading ℋ i)) 0).comp p0 +
      (DirectSum.lof ℂ ℤ (fun i ↦ ↥(eigensystemGrading ℋ i)) 1).comp p1 +
      (DirectSum.lof ℂ ℤ (fun i ↦ ↥(eigensystemGrading ℋ i)) 2).comp p2)
    (LinearMap.ext fun Ψ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      change projGrade0 Ψ + projGrade1 Ψ + projGrade2 Ψ = Ψ
      exact projGrade_sum Ψ)
    (DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases eq_or_ne i 0 with rfl | hi0
      · obtain ⟨Φ, hΦ⟩ := y.2
        have h0 : p0 (y : EigensystemSuperspace ℋ) = y := Subtype.ext <| by
          rw [← hΦ]; simp [p0, projGrade0]
        have h1 : p1 (y : EigensystemSuperspace ℋ) = 0 := Subtype.ext <| by
          rw [← hΦ]; simp [p1, projGrade0, projGrade1]
        have h2 : p2 (y : EigensystemSuperspace ℋ) = 0 := Subtype.ext <| by
          rw [← hΦ]; simp [p2, projGrade0, projGrade2]
        rw [h0, h1, h2, map_zero, map_zero, add_zero, add_zero]
      · rcases eq_or_ne i 1 with rfl | hi1
        · obtain ⟨Φ, hΦ⟩ := y.2
          have h0 : p0 (y : EigensystemSuperspace ℋ) = 0 := Subtype.ext <| by
            rw [← hΦ]; simp [p0, projGrade0, projGrade1]
          have h1 : p1 (y : EigensystemSuperspace ℋ) = y := Subtype.ext <| by
            rw [← hΦ]; simp [p1, projGrade1]
          have h2 : p2 (y : EigensystemSuperspace ℋ) = 0 := Subtype.ext <| by
            rw [← hΦ]; simp [p2, projGrade1, projGrade2]
          rw [h0, h1, h2, map_zero, map_zero, zero_add, add_zero]
        · rcases eq_or_ne i 2 with rfl | hi2
          · obtain ⟨Φ, hΦ⟩ := y.2
            have h0 : p0 (y : EigensystemSuperspace ℋ) = 0 := Subtype.ext <| by
              rw [← hΦ]; simp [p0, projGrade0, projGrade2]
            have h1 : p1 (y : EigensystemSuperspace ℋ) = 0 := Subtype.ext <| by
              rw [← hΦ]; simp [p1, projGrade1, projGrade2]
            have h2 : p2 (y : EigensystemSuperspace ℋ) = y := Subtype.ext <| by
              rw [← hΦ]; simp [p2, projGrade2]
            rw [h0, h1, h2, map_zero, map_zero, zero_add, zero_add]
          · have hy0 : (y : EigensystemSuperspace ℋ) = 0 := by
              rw [← Submodule.mem_bot ℂ, ← eigensystemGrading_of_ne hi0 hi1 hi2]
              exact y.2
            have hy : y = 0 := Subtype.ext hy0
            rw [hy, Submodule.coe_zero, map_zero, map_zero, map_zero, map_zero, map_zero, map_zero,
              map_zero, add_zero, add_zero])

variable (ℋ) in
/-- Even-odd `ℤ₂`-grading `ℋ̂ = ℋ̂_even ⊕ ℋ̂_odd` with `ℋ̂_even = ℋ̂₀ ⊔ ℋ̂₂` and `ℋ̂_odd = ℋ̂₁`. -/
noncomputable def eigensystemZ2Grading : ZMod 2 → Submodule ℂ (EigensystemSuperspace ℋ)
  | 0 => eigensystemGrading ℋ 0 ⊔ eigensystemGrading ℋ 2
  | 1 => eigensystemGrading ℋ 1

theorem mem_eigensystemZ2Grading_zero_iff {Ψ : EigensystemSuperspace ℋ} :
    Ψ ∈ eigensystemZ2Grading ℋ 0 ↔
      compTheta Ψ = 0 ∧ compGhost Ψ = 0 ∧ compScalarGhost Ψ = 0 := by
  change Ψ ∈ eigensystemGrading ℋ 0 ⊔ eigensystemGrading ℋ 2 ↔ _
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [mem_eigensystemGrading_zero_iff] at ha
    rw [mem_eigensystemGrading_two_iff] at hb
    simp [ha.1, ha.2.1, ha.2.2.2, hb.2.1, hb.2.2.1, hb.2.2.2.2]
  · rintro ⟨h2, h3, h6⟩
    refine ⟨projGrade0 Ψ, ⟨Ψ, rfl⟩, projGrade2 Ψ, ⟨Ψ, rfl⟩, ?_⟩
    rw [eigensystem_ext_iff]; simp [projGrade0, projGrade2, h2, h3, h6]

theorem mem_eigensystemZ2Grading_one_iff {Ψ : EigensystemSuperspace ℋ} :
    Ψ ∈ eigensystemZ2Grading ℋ 1 ↔ Ψ ∈ eigensystemGrading ℋ 1 := Iff.rfl

/-- Direct-sum decomposition `ℋ̂ = ℋ̂_even ⊕ ℋ̂_odd`. -/
noncomputable instance instDecompositionEigensystemZ2Grading :
    DirectSum.Decomposition (eigensystemZ2Grading ℋ) :=
  let p0 : EigensystemSuperspace ℋ →ₗ[ℂ] ↥(eigensystemZ2Grading ℋ 0) :=
    (projGrade0 + projGrade2).codRestrict (eigensystemZ2Grading ℋ 0) fun Ψ ↦
      Submodule.add_mem_sup ⟨Ψ, rfl⟩ ⟨Ψ, rfl⟩
  let p1 : EigensystemSuperspace ℋ →ₗ[ℂ] ↥(eigensystemZ2Grading ℋ 1) :=
    projGrade1.codRestrict (eigensystemZ2Grading ℋ 1) fun Ψ ↦ ⟨Ψ, rfl⟩
  DirectSum.Decomposition.ofLinearMap (eigensystemZ2Grading ℋ)
    ((DirectSum.lof ℂ (ZMod 2) (fun i ↦ ↥(eigensystemZ2Grading ℋ i)) 0).comp p0 +
      (DirectSum.lof ℂ (ZMod 2) (fun i ↦ ↥(eigensystemZ2Grading ℋ i)) 1).comp p1)
    (LinearMap.ext fun Ψ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add,
        DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      change (projGrade0 Ψ + projGrade2 Ψ) + projGrade1 Ψ = Ψ
      have hsum := projGrade_sum Ψ
      rw [add_right_comm] at hsum
      exact hsum)
    (DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.add_apply,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · rcases (mem_eigensystemZ2Grading_zero_iff.mp y.2) with ⟨h2, h3, h6⟩
        have h0 : p0 (y : EigensystemSuperspace ℋ) = y := Subtype.ext <| by
          change projGrade0 (y : EigensystemSuperspace ℋ) +
            projGrade2 (y : EigensystemSuperspace ℋ) = y
          rw [eigensystem_ext_iff]; simp [projGrade0, projGrade2, h2, h3, h6]
        have h1 : p1 (y : EigensystemSuperspace ℋ) = 0 := Subtype.ext <| by
          change projGrade1 (y : EigensystemSuperspace ℋ) = 0
          rw [eigensystem_ext_iff]; simp [projGrade1, h2, h3, h6]
        rw [h0, h1, map_zero, add_zero]
      · rcases (mem_eigensystemGrading_one_iff.mp y.2) with ⟨h1, h4, h5⟩
        have h0 : p0 (y : EigensystemSuperspace ℋ) = 0 := Subtype.ext <| by
          change projGrade0 (y : EigensystemSuperspace ℋ) +
            projGrade2 (y : EigensystemSuperspace ℋ) = 0
          rw [eigensystem_ext_iff]; simp [projGrade0, projGrade2, h1, h4, h5]
        have hP1 : p1 (y : EigensystemSuperspace ℋ) = y := Subtype.ext <| by
          change projGrade1 (y : EigensystemSuperspace ℋ) = y
          rw [eigensystem_ext_iff]; simp [projGrade1, h1, h4, h5]
        rw [h0, hP1, map_zero, zero_add])

/-! ### Graded Lie bracket `{Ψ, Φ}` and differential `Q` -/

/-- Right multiplication by `y ∈ ℂ[θ, c]` on `ℂ[θ, c] ⊗ ℋ`. -/
noncomputable def tensorMulRight :
    (GrassmannAlg ⊗[ℂ] ℋ) →ₗ[ℂ] GrassmannAlg →ₗ[ℂ] (GrassmannAlg ⊗[ℂ] ℋ) :=
  LinearMap.mk₂ ℂ (fun α y ↦ (LinearMap.mul ℂ GrassmannAlg).flip y |>.rTensor ℋ α)
    (fun α₁ α₂ y ↦ by simp) (fun z α y ↦ by simp)
    (fun α y₁ y₂ ↦ by
      rw [map_add, LinearMap.rTensor_add, LinearMap.add_apply])
    (fun z α y ↦ by
      rw [map_smul, LinearMap.rTensor_smul, LinearMap.smul_apply])

@[simp] theorem tensorMulRight_tmul (x : GrassmannAlg) (v : ℋ) (y : GrassmannAlg) :
    tensorMulRight (x ⊗ₜ[ℂ] v) y = (x * y) ⊗ₜ[ℂ] v := rfl

/-- Left multiplication by `y ∈ ℂ[θ, c]` on `ℂ[θ, c] ⊗ ℋ`. -/
noncomputable def tensorMulLeft :
    GrassmannAlg →ₗ[ℂ] (GrassmannAlg ⊗[ℂ] ℋ) →ₗ[ℂ] (GrassmannAlg ⊗[ℂ] ℋ) where
  toFun y := (LinearMap.mul ℂ GrassmannAlg y).rTensor ℋ
  map_add' y₁ y₂ := by rw [map_add, LinearMap.rTensor_add]
  map_smul' z y := by rw [map_smul, LinearMap.rTensor_smul]; rfl

@[simp] theorem tensorMulLeft_tmul (y x : GrassmannAlg) (v : ℋ) :
    tensorMulLeft y (x ⊗ₜ[ℂ] v) = (y * x) ⊗ₜ[ℂ] v := rfl

variable (ℋ) in
/-- The **graded Lie bracket** `{Ψ, Φ} = (Ψᵀ ε Φ, 0)` on `ℋ̂`. -/
noncomputable def eigensystemBracket :
    EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ where
  toFun Ψ :=
    { toFun := fun Φ ↦
        (tensorMulRight Ψ.1 (ghostIncl Φ.2) - tensorMulLeft (ghostIncl Ψ.2) Φ.1, 0)
      map_add' := fun Φ₁ Φ₂ ↦ by
        apply Prod.ext
        · dsimp only [Prod.fst_add, Prod.snd_add]; simp only [map_add]; abel
        · simp
      map_smul' := fun z Φ ↦ by
        apply Prod.ext
        · dsimp only [Prod.smul_fst, Prod.smul_snd]; simp [smul_sub]
        · simp }
  map_add' Ψ₁ Ψ₂ := by
    apply LinearMap.ext; intro Φ
    apply Prod.ext
    · dsimp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add]
      simp only [map_add, LinearMap.add_apply]; abel
    · simp
  map_smul' z Ψ := by
    apply LinearMap.ext; intro Φ
    apply Prod.ext
    · dsimp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Prod.smul_fst, Prod.smul_snd]
      simp [smul_sub]
    · simp

private lemma tensorMulRight_mk (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (F₁ F₂ : ℂ) :
    tensorMulRight
        ((1 : GrassmannAlg) ⊗ₜ[ℂ] ψ₁ + thetaGen ⊗ₜ[ℂ] ψ₂ + ghostGen ⊗ₜ[ℂ] ψ₃ +
          ghostTheta ⊗ₜ[ℂ] ψ₄)
        (ghostIncl (F₁ • (1 : GhostAlg) + F₂ • ghostSubGen)) =
      (1 : GrassmannAlg) ⊗ₜ[ℂ] (F₁ • ψ₁) + thetaGen ⊗ₜ[ℂ] (F₁ • ψ₂) +
        ghostGen ⊗ₜ[ℂ] (F₁ • ψ₃ + F₂ • ψ₁) + ghostTheta ⊗ₜ[ℂ] (F₁ • ψ₄ - F₂ • ψ₂) := by
  simp only [map_add, map_smul, map_one, ghostIncl_ghostSubGen, LinearMap.add_apply,
    tensorMulRight_tmul, one_mul, mul_one, thetaGen_mul_ghostGen, ghostGen_mul_self,
    ghostTheta_mul_ghostGen, TensorProduct.neg_tmul, TensorProduct.zero_tmul, add_zero, smul_add,
    smul_neg, ← TensorProduct.tmul_smul, TensorProduct.tmul_add, TensorProduct.tmul_sub]
  abel

private lemma tensorMulLeft_mk (E₁ E₂ : ℂ) (φ₁ φ₂ φ₃ φ₄ : ℋ) :
    tensorMulLeft (ghostIncl (E₁ • (1 : GhostAlg) + E₂ • ghostSubGen))
        ((1 : GrassmannAlg) ⊗ₜ[ℂ] φ₁ + thetaGen ⊗ₜ[ℂ] φ₂ + ghostGen ⊗ₜ[ℂ] φ₃ +
          ghostTheta ⊗ₜ[ℂ] φ₄) =
      (1 : GrassmannAlg) ⊗ₜ[ℂ] (E₁ • φ₁) + thetaGen ⊗ₜ[ℂ] (E₁ • φ₂) +
        ghostGen ⊗ₜ[ℂ] (E₁ • φ₃ + E₂ • φ₁) + ghostTheta ⊗ₜ[ℂ] (E₁ • φ₄ + E₂ • φ₂) := by
  simp only [map_add, map_smul, map_one, ghostIncl_ghostSubGen, LinearMap.add_apply,
    LinearMap.smul_apply, tensorMulLeft_tmul, one_mul, mul_one, ← ghostTheta_def,
    ghostGen_mul_self, ghostGen_mul_ghostTheta, TensorProduct.zero_tmul,
    ← TensorProduct.tmul_smul, TensorProduct.tmul_add]
  abel

/-- Explicit six-component formula for `{Ψ, Φ}`. -/
@[simp] theorem eigensystemBracket_mkEigensystem (ψ₁ ψ₂ ψ₃ ψ₄ φ₁ φ₂ φ₃ φ₄ : ℋ)
    (E₁ E₂ F₁ F₂ : ℂ) :
    eigensystemBracket ℋ (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂)
      (mkEigensystem φ₁ φ₂ φ₃ φ₄ F₁ F₂) =
    mkEigensystem
      (F₁ • ψ₁ - E₁ • φ₁)
      (F₁ • ψ₂ - E₁ • φ₂)
      (F₁ • ψ₃ + F₂ • ψ₁ - E₁ • φ₃ - E₂ • φ₁)
      (F₁ • ψ₄ - F₂ • ψ₂ - E₁ • φ₄ - E₂ • φ₂)
      0 0 := by
  apply Prod.ext
  · change tensorMulRight ((mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂).1)
        (ghostIncl (mkEigensystem φ₁ φ₂ φ₃ φ₄ F₁ F₂).2) -
      tensorMulLeft (ghostIncl (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂).2)
        ((mkEigensystem φ₁ φ₂ φ₃ φ₄ F₁ F₂).1) = _
    dsimp only [mkEigensystem]
    rw [tensorMulRight_mk, tensorMulLeft_mk]
    simp only [TensorProduct.tmul_sub, TensorProduct.tmul_add]
    abel
  · change (0 : GhostAlg) = 0 • (1 : GhostAlg) + 0 • ghostSubGen
    simp

/-- Bracket of two generic degree-`0` elements `(ψ, E)` and `(φ, ℰ)` in `ℋ̂₀`. -/
theorem eigensystemBracket_gradeZero (ψ φ : ℋ) (E ℰ : ℂ) :
    eigensystemBracket ℋ (mkEigensystem ψ 0 0 0 E 0) (mkEigensystem φ 0 0 0 ℰ 0) =
      mkEigensystem (ℰ • ψ - E • φ) 0 0 0 0 0 := by
  simp

/-- Bracket of two generic degree-`1` elements `(θ ψ₁ + c ψ₂, c E)` and `(θ φ₁ + c φ₂, c ℰ)`
in `ℋ̂₁`. -/
theorem eigensystemBracket_gradeOne (ψ₁ ψ₂ φ₁ φ₂ : ℋ) (E ℰ : ℂ) :
    eigensystemBracket ℋ (mkEigensystem 0 ψ₁ ψ₂ 0 0 E) (mkEigensystem 0 φ₁ φ₂ 0 0 ℰ) =
      -mkEigensystem 0 0 0 (ℰ • ψ₁ + E • φ₁) 0 0 := by
  simp [sub_eq_add_neg, add_comm]

private lemma grading_cases {p : ℤ} {Ψ : EigensystemSuperspace ℋ}
    (h : Ψ ∈ eigensystemGrading ℋ p) :
    (p = 0 ∧ Ψ = mkEigensystem (comp1 Ψ) 0 0 0 (compScalar0 Ψ) 0) ∨
    (p = 1 ∧ Ψ = mkEigensystem 0 (compTheta Ψ) (compGhost Ψ) 0 0 (compScalarGhost Ψ)) ∨
    (p = 2 ∧ Ψ = mkEigensystem 0 0 0 (compGhostTheta Ψ) 0 0) ∨
    Ψ = 0 := by
  by_cases hp0 : p = 0
  · subst hp0
    rw [mem_eigensystemGrading_zero_iff] at h
    exact Or.inl ⟨rfl, by rw [eigensystem_ext_iff]; simp [h.1, h.2.1, h.2.2.1, h.2.2.2]⟩
  · by_cases hp1 : p = 1
    · subst hp1
      rw [mem_eigensystemGrading_one_iff] at h
      exact Or.inr (Or.inl ⟨rfl, by rw [eigensystem_ext_iff]; simp [h.1, h.2.1, h.2.2]⟩)
    · by_cases hp2 : p = 2
      · subst hp2
        rw [mem_eigensystemGrading_two_iff] at h
        exact Or.inr (Or.inr (Or.inl ⟨rfl,
          by rw [eigensystem_ext_iff]; simp [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]⟩))
      · right; right; right
        rw [eigensystemGrading_of_ne hp0 hp1 hp2, Submodule.mem_bot] at h; exact h

/-- Graded-antisymmetry of `{·, ·}` on homogeneous elements of degrees `p, q ∈ ℤ`. -/
theorem eigensystemBracket_graded_antisymm {p q : ℤ} {Ψ Φ : EigensystemSuperspace ℋ}
    (hΨ : Ψ ∈ eigensystemGrading ℋ p) (hΦ : Φ ∈ eigensystemGrading ℋ q) :
    eigensystemBracket ℋ Φ Ψ = -((p * q).negOnePow • eigensystemBracket ℋ Ψ Φ) := by
  rcases grading_cases hΨ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | rfl <;>
    rcases grading_cases hΦ with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | rfl <;>
    try (simp; done)
  · rw [h1, h2]; simp [sub_eq_add_neg]
  · rw [h1, h2]; simp [sub_eq_add_neg]
  · rw [h1, h2]; simp
  · rw [h1, h2]; simp [sub_eq_add_neg]
  · rw [h1, h2]
    simp only [eigensystemBracket_mkEigensystem, smul_zero, sub_self, zero_smul, add_zero,
      zero_sub, sub_zero, mul_one, Int.negOnePow_one, Units.neg_smul, one_smul, mkEigensystem_neg,
      neg_zero, neg_sub, sub_neg_eq_add, neg_add_rev, mkEigensystem_inj, and_self, and_true,
      true_and]
    rw [add_comm, ← sub_eq_add_neg]
  · rw [h1, h2]; simp
  · rw [h1, h2]; simp
  · rw [h1, h2]; simp
  · rw [h1, h2]; simp

/-- Symmetric bracket on odd elements (`Ψ, Φ ∈ ℋ̂_odd`). -/
theorem eigensystemBracket_symm_of_odd {Ψ Φ : EigensystemSuperspace ℋ}
    (hΨ : Ψ ∈ eigensystemZ2Grading ℋ 1) (hΦ : Φ ∈ eigensystemZ2Grading ℋ 1) :
    eigensystemBracket ℋ Φ Ψ = eigensystemBracket ℋ Ψ Φ := by
  simpa using eigensystemBracket_graded_antisymm hΨ hΦ

/-- Antisymmetric bracket when the first element is even (`Ψ ∈ ℋ̂_even`). -/
theorem eigensystemBracket_antisymm_of_even_left {Ψ Φ : EigensystemSuperspace ℋ}
    (hΨ : Ψ ∈ eigensystemZ2Grading ℋ 0) (hΦ : Φ ∈ eigensystemZ2Grading ℋ 0 ∨
      Φ ∈ eigensystemZ2Grading ℋ 1) :
    eigensystemBracket ℋ Φ Ψ = -eigensystemBracket ℋ Ψ Φ := by
  change Ψ ∈ eigensystemGrading ℋ 0 ⊔ eigensystemGrading ℋ 2 at hΨ
  rw [Submodule.mem_sup] at hΨ
  rcases hΨ with ⟨a, ha, b, hb, rfl⟩
  simp only [map_add, LinearMap.add_apply]
  rcases hΦ with hΦ | hΦ
  · change Φ ∈ eigensystemGrading ℋ 0 ⊔ eigensystemGrading ℋ 2 at hΦ
    rw [Submodule.mem_sup] at hΦ
    rcases hΦ with ⟨c, hc, d, hd, rfl⟩
    simp only [map_add, LinearMap.add_apply]
    have hac := eigensystemBracket_graded_antisymm ha hc
    have had := eigensystemBracket_graded_antisymm ha hd
    have hbc := eigensystemBracket_graded_antisymm hb hc
    have hbd := eigensystemBracket_graded_antisymm hb hd
    simp only [mul_zero, zero_mul, Int.negOnePow_zero, one_smul,
      show (2 * 2 : ℤ).negOnePow = 1 by decide] at hac had hbc hbd
    rw [hac, had, hbc, hbd]; abel
  · have hac := eigensystemBracket_graded_antisymm ha hΦ
    have hbc := eigensystemBracket_graded_antisymm hb hΦ
    simp only [zero_mul, Int.negOnePow_zero, one_smul,
      show (2 * 1 : ℤ).negOnePow = 1 by decide] at hac hbc
    rw [hac, hbc]; abel

/-- The degree-`1` differential `Q = diag(c H, 0)` on `ℋ̂`. -/
noncomputable def eigensystemDiff (H : ℋ →ₗ[ℂ] ℋ) :
    EigensystemSuperspace ℋ →ₗ[ℂ] EigensystemSuperspace ℋ where
  toFun Ψ := (LinearMap.lTensor GrassmannAlg H ((mulGhost.rTensor ℋ) Ψ.1), 0)
  map_add' Ψ Φ := by
    simp only [Prod.fst_add, map_add, Prod.mk_add_mk, add_zero]
  map_smul' z Ψ := by
    simp only [Prod.smul_fst, map_smul, Prod.smul_mk, smul_zero]; rfl

@[simp] theorem eigensystemDiff_mkEigensystem (H : ℋ →ₗ[ℂ] ℋ)
    (ψ₁ ψ₂ ψ₃ ψ₄ : ℋ) (E₁ E₂ : ℂ) :
    eigensystemDiff H (mkEigensystem ψ₁ ψ₂ ψ₃ ψ₄ E₁ E₂) =
      mkEigensystem 0 0 (H ψ₁) (H ψ₂) 0 0 := by
  simp only [eigensystemDiff, mkEigensystem, LinearMap.coe_mk, AddHom.coe_mk,
    map_add, LinearMap.rTensor_tmul, mulGhost_apply, mul_one, ← ghostTheta_def,
    ghostGen_mul_self, ghostGen_mul_ghostTheta, TensorProduct.zero_tmul, add_zero,
    LinearMap.lTensor_tmul, TensorProduct.tmul_zero, zero_add]
  apply Prod.ext
  · abel
  · simp

private lemma eigensystem_bracket_mem_aux {p q : ℤ} {Ψ Φ : EigensystemSuperspace ℋ}
    (hΨ : Ψ ∈ eigensystemGrading ℋ p) (hΦ : Φ ∈ eigensystemGrading ℋ q) :
    eigensystemBracket ℋ Ψ Φ ∈ eigensystemGrading ℋ (p + q + 0) := by
  rcases grading_cases hΨ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | rfl <;>
    rcases grading_cases hΦ with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | rfl <;>
    (try rw [h1]) <;> (try rw [h2]) <;> simp

private lemma eigensystem_jacobi_0x (ψ₁ : ℋ) (E₁ : ℂ)
    (φ₁ φ₂ φ₃ φ₄ χ₁ χ₂ χ₃ χ₄ : ℋ) (F₁ F₂ G₁ G₂ : ℂ) :
    eigensystemBracket ℋ (mkEigensystem ψ₁ 0 0 0 E₁ 0)
        (eigensystemBracket ℋ (mkEigensystem φ₁ φ₂ φ₃ φ₄ F₁ F₂)
          (mkEigensystem χ₁ χ₂ χ₃ χ₄ G₁ G₂)) =
      eigensystemBracket ℋ
          (eigensystemBracket ℋ (mkEigensystem ψ₁ 0 0 0 E₁ 0)
            (mkEigensystem φ₁ φ₂ φ₃ φ₄ F₁ F₂))
          (mkEigensystem χ₁ χ₂ χ₃ χ₄ G₁ G₂) +
        eigensystemBracket ℋ (mkEigensystem φ₁ φ₂ φ₃ φ₄ F₁ F₂)
          (eigensystemBracket ℋ (mkEigensystem ψ₁ 0 0 0 E₁ 0)
            (mkEigensystem χ₁ χ₂ χ₃ χ₄ G₁ G₂)) := by
  simp only [eigensystemBracket_mkEigensystem, mkEigensystem_add, mkEigensystem_inj,
    zero_smul, zero_mul, sub_zero, zero_sub, add_zero, smul_sub, smul_smul, smul_add]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_comm F₁ E₁, mul_comm G₁ E₁, mul_comm G₁ F₁]; abel
  · rw [mul_comm F₁ E₁, mul_comm G₁ E₁, mul_comm G₁ F₁]; abel
  · rw [mul_comm F₁ E₁, mul_comm F₂ E₁, mul_comm G₁ E₁, mul_comm G₁ F₁, mul_comm G₂ E₁,
      mul_comm G₂ F₁, mul_comm G₁ F₂]
    abel_nf
  · rw [mul_comm F₁ E₁, mul_comm F₂ E₁, mul_comm G₁ E₁, mul_comm G₁ F₁, mul_comm G₂ E₁,
      mul_comm G₂ F₁]
    abel_nf
    simp only [smul_zero, add_zero, and_self]

private lemma eigensystem_jacobi_10x (ψ₂ ψ₃ : ℋ) (E₂ : ℂ) (φ₁ : ℋ) (F₁ : ℂ)
    (χ₁ χ₂ χ₃ χ₄ : ℋ) (G₁ G₂ : ℂ) :
    eigensystemBracket ℋ (mkEigensystem 0 ψ₂ ψ₃ 0 0 E₂)
        (eigensystemBracket ℋ (mkEigensystem φ₁ 0 0 0 F₁ 0)
          (mkEigensystem χ₁ χ₂ χ₃ χ₄ G₁ G₂)) =
      eigensystemBracket ℋ
          (eigensystemBracket ℋ (mkEigensystem 0 ψ₂ ψ₃ 0 0 E₂)
            (mkEigensystem φ₁ 0 0 0 F₁ 0))
          (mkEigensystem χ₁ χ₂ χ₃ χ₄ G₁ G₂) +
        eigensystemBracket ℋ (mkEigensystem φ₁ 0 0 0 F₁ 0)
          (eigensystemBracket ℋ (mkEigensystem 0 ψ₂ ψ₃ 0 0 E₂)
            (mkEigensystem χ₁ χ₂ χ₃ χ₄ G₁ G₂)) := by
  simp only [eigensystemBracket_mkEigensystem, mkEigensystem_add, mkEigensystem_inj,
    zero_smul, smul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add,
    smul_sub, smul_neg, smul_smul]
  refine ⟨?_, ?_, ?_⟩
  · simp
  · rw [mul_comm F₁ G₁]; abel
  · rw [mul_comm F₁ G₁, mul_comm F₁ G₂, mul_comm E₂ F₁, mul_comm E₂ G₁]
    simp only [neg_zero, and_true]
    refine ⟨?_, ?_⟩
    · abel
    · abel

private lemma eigensystem_jacobi_aux {p q r : ℤ} {Ψ₁ Ψ₂ Ψ₃ : EigensystemSuperspace ℋ}
    (hΨ₁ : Ψ₁ ∈ eigensystemGrading ℋ p) (hΨ₂ : Ψ₂ ∈ eigensystemGrading ℋ q)
    (hΨ₃ : Ψ₃ ∈ eigensystemGrading ℋ r) :
    eigensystemBracket ℋ Ψ₁ (eigensystemBracket ℋ Ψ₂ Ψ₃) =
      eigensystemBracket ℋ (eigensystemBracket ℋ Ψ₁ Ψ₂) Ψ₃ +
        ((p + 0) * (q + 0)).negOnePow •
          eigensystemBracket ℋ Ψ₂ (eigensystemBracket ℋ Ψ₁ Ψ₃) := by
  rcases grading_cases hΨ₁ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | rfl
  · rw [h1]
    conv_lhs => rw [eigensystem_decompose Ψ₂, eigensystem_decompose Ψ₃]
    conv_rhs => rw [eigensystem_decompose Ψ₂, eigensystem_decompose Ψ₃]
    simpa only [add_zero, zero_mul, Int.negOnePow_zero, one_smul] using
      eigensystem_jacobi_0x (comp1 Ψ₁) (compScalar0 Ψ₁)
        (comp1 Ψ₂) (compTheta Ψ₂) (compGhost Ψ₂) (compGhostTheta Ψ₂)
        (comp1 Ψ₃) (compTheta Ψ₃) (compGhost Ψ₃) (compGhostTheta Ψ₃)
        (compScalar0 Ψ₂) (compScalarGhost Ψ₂)
        (compScalar0 Ψ₃) (compScalarGhost Ψ₃)
  · rcases grading_cases hΨ₂ with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | rfl
    · rw [h1, h2]
      conv_lhs => rw [eigensystem_decompose Ψ₃]
      conv_rhs => rw [eigensystem_decompose Ψ₃]
      simpa only [add_zero, mul_zero, Int.negOnePow_zero, one_smul] using
        eigensystem_jacobi_10x (compTheta Ψ₁) (compGhost Ψ₁) (compScalarGhost Ψ₁)
          (comp1 Ψ₂) (compScalar0 Ψ₂)
          (comp1 Ψ₃) (compTheta Ψ₃) (compGhost Ψ₃) (compGhostTheta Ψ₃)
          (compScalar0 Ψ₃) (compScalarGhost Ψ₃)
    · rcases grading_cases hΨ₃ with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | rfl
      · rw [h1, h2, h3]
        simp [smul_smul, mul_comm, sub_eq_add_neg, add_assoc]
      · rw [h1, h2, h3]; simp
      · rw [h1, h2, h3]; simp
      · simp
    · rcases grading_cases hΨ₃ with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | rfl
      · rw [h1, h2, h3]; simp
      · rw [h1, h2, h3]; simp
      · rw [h1, h2, h3]; simp
      · simp
    · simp
  · rcases grading_cases hΨ₂ with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | rfl <;>
      rcases grading_cases hΨ₃ with ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩ | rfl <;>
      try (simp; done)
    · rw [h1, h2, h3]; simp [smul_smul, mul_comm]
    · rw [h1, h2, h3]; simp
    · rw [h1, h2, h3]; simp
    · rw [h1, h2, h3]; simp
    · rw [h1, h2, h3]; simp
    · rw [h1, h2, h3]; simp
    · rw [h1, h2, h3]; simp
    · rw [h1, h2, h3]; simp
    · rw [h1, h2, h3]; simp
  · simp

private lemma eigensystem_leibniz_aux (H : ℋ →ₗ[ℂ] ℋ) {p : ℤ} {Ψ : EigensystemSuperspace ℋ}
    (hΨ : Ψ ∈ eigensystemGrading ℋ p) (Φ : EigensystemSuperspace ℋ) :
    eigensystemDiff H (eigensystemBracket ℋ Ψ Φ) =
      eigensystemBracket ℋ (eigensystemDiff H Ψ) Φ +
        (p + 0).negOnePow • eigensystemBracket ℋ Ψ (eigensystemDiff H Φ) := by
  rw [eigensystem_decompose Φ]
  rcases grading_cases hΨ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | rfl
  · rw [h1]
    simp only [eigensystemBracket_mkEigensystem, eigensystemDiff_mkEigensystem, add_zero,
      Int.negOnePow_zero, one_smul, mkEigensystem_add, mkEigensystem_inj, map_sub, map_smul,
      zero_smul, smul_zero, sub_zero, zero_sub, add_zero, zero_add, and_self, and_true, true_and]
    refine ⟨?_, ?_⟩
    · abel
    · simp only [map_zero, map_neg, smul_zero, zero_add, map_smul]
  · rw [h1]
    simp only [eigensystemBracket_mkEigensystem, eigensystemDiff_mkEigensystem, add_zero,
      Int.negOnePow_one, Units.neg_smul, one_smul, mkEigensystem_neg, mkEigensystem_add,
      mkEigensystem_inj, map_smul, zero_smul, smul_zero, sub_zero, zero_sub, add_zero, neg_zero,
      and_self, and_true, true_and]
    simp only [map_zero, smul_zero]
  · rw [h1]; simp
  · simp

/-- `ℋ̂` equipped with `Q = eigensystemDiff H` and `{·, ·} = eigensystemBracket ℋ` is a
differential graded Lie algebra of degree `0` (`TauCeti.IsDGLieAlgebra`). -/
theorem isDGLieAlgebra_eigensystem (H : ℋ →ₗ[ℂ] ℋ) :
    TauCeti.IsDGLieAlgebra (eigensystemGrading ℋ) 0 (eigensystemBracket ℋ)
      (eigensystemDiff H) where
  bracket_mem {_ _ _ _} hΨ hΦ := eigensystem_bracket_mem_aux hΨ hΦ
  skew {_ _ _ _} hΨ hΦ := by
    simpa only [add_zero] using eigensystemBracket_graded_antisymm hΨ hΦ
  jacobi {_ _ _ _ _ _} hΨ₁ hΨ₂ hΨ₃ := eigensystem_jacobi_aux hΨ₁ hΨ₂ hΨ₃
  map_mem {p Ψ} hΨ := by
    rcases grading_cases hΨ with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | rfl
    · rw [h1]; simp
    · rw [h1]; simp
    · rw [h1]; simp
    · simp
  sq_zero Ψ := by
    rw [eigensystem_decompose Ψ]
    simp [map_zero]
  leibniz {_ _} hΨ Φ := eigensystem_leibniz_aux H hΨ Φ

end SuperspaceStructure

end Papers.arxiv_2401_17476
